"""
Tasker v1 Subscriber Desktop Overlay (Windows / macOS / Linux)
--------------------------------------------------------------
Always-on-top PC overlay for paying subscribers.
- Zero Gemini API key needed on the user's PC.
- Snaps the whole screen first, opens a DPI-safe visual Crop Editor,
  and attaches cropped screenshots into a Gemini-style chat composer.
- Supports custom instructions, multi-part scrolled screenshots, follow-up
  chat turns, humanized rewrites, and global Click-to-Type autotyping.
"""

import base64
from datetime import datetime, timezone
import hashlib
import io
import json
import math
import os
import platform
import random
import re
import ssl
import subprocess
import sys
import tempfile
import threading
import time
import tkinter as tk
from tkinter import ttk, simpledialog, filedialog, messagebox
import urllib.error
import urllib.request
import uuid


def _build_ssl_context():
    """Build a verified HTTPS SSLContext using certifi or the OS CA bundle (fixes macOS PyInstaller SSL errors)."""
    try:
        import certifi
        ca_path = certifi.where()
        if ca_path and os.path.exists(ca_path):
            return ssl.create_default_context(cafile=ca_path)
    except Exception:
        pass
    for candidate in (
        "/etc/ssl/cert.pem",
        "/private/etc/ssl/cert.pem",
        "/etc/ssl/certs/ca-certificates.crt",
    ):
        if os.path.exists(candidate):
            try:
                return ssl.create_default_context(cafile=candidate)
            except Exception:
                pass
    return ssl.create_default_context()


_SSL_CONTEXT = _build_ssl_context()

IS_WIN = sys.platform == "win32"
IS_MAC = sys.platform == "darwin"
UI_FONT = "Helvetica Neue" if IS_MAC else ("Segoe UI" if IS_WIN else "DejaVu Sans")
PASTE_SHORTCUT_LABEL = "Cmd+V" if IS_MAC else "Ctrl+V"

if IS_WIN:
    try:
        import ctypes
        try:
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            ctypes.windll.user32.SetProcessDPIAware()
    except Exception:
        pass

if IS_MAC:
    # Native macOS Aqua tk.Button ignores bg/fg colors and draws white pills;
    # MacFlatButton preserves crisp dark-mode colors, hover feedback, and disabled states.
    class MacFlatButton(tk.Label):
        def __init__(self, master=None, **kwargs):
            self._command = kwargs.pop("command", None)
            self._active_bg = kwargs.pop("activebackground", None)
            self._active_fg = kwargs.pop("activeforeground", None)
            self._state = kwargs.pop("state", "normal")
            kwargs.pop("relief", None)
            kwargs.pop("overrelief", None)
            kwargs.pop("default", None)
            self._base_bg = kwargs.get("bg", "#1e293b")
            self._base_fg = kwargs.get("fg", "#f8fafc")
            if "cursor" not in kwargs:
                kwargs["cursor"] = "hand2" if self._state != "disabled" else "arrow"
            if "padx" not in kwargs:
                kwargs["padx"] = 8
            if "pady" not in kwargs:
                kwargs["pady"] = 4
            super().__init__(master, **kwargs)
            self.bind("<Enter>", self._on_enter)
            self.bind("<Leave>", self._on_leave)
            self.bind("<ButtonPress-1>", self._on_press)
            self.bind("<ButtonRelease-1>", self._on_release)

        def _on_enter(self, _e=None):
            if self._state != "disabled" and self._active_bg:
                super().configure(bg=self._active_bg)
                if self._active_fg:
                    super().configure(fg=self._active_fg)

        def _on_leave(self, _e=None):
            super().configure(bg=self._base_bg, fg=self._base_fg)

        def _on_press(self, _e=None):
            if self._state != "disabled" and self._active_bg:
                super().configure(bg=self._active_bg)

        def _on_release(self, event=None):
            super().configure(bg=self._base_bg, fg=self._base_fg)
            if self._state == "disabled" or not callable(self._command):
                return
            if event is not None:
                if not (0 <= event.x <= self.winfo_width() and 0 <= event.y <= self.winfo_height()):
                    return
            self._command()

        def configure(self, cnf=None, **kwargs):
            if isinstance(cnf, dict):
                merged = dict(cnf)
                merged.update(kwargs)
                kwargs = merged
            if "command" in kwargs:
                self._command = kwargs.pop("command")
            if "activebackground" in kwargs:
                self._active_bg = kwargs.pop("activebackground")
            if "activeforeground" in kwargs:
                self._active_fg = kwargs.pop("activeforeground")
            if "state" in kwargs:
                self._state = kwargs.pop("state")
                kwargs["cursor"] = "hand2" if self._state != "disabled" else "arrow"
            kwargs.pop("relief", None)
            if "bg" in kwargs:
                self._base_bg = kwargs["bg"]
            if "background" in kwargs:
                self._base_bg = kwargs["background"]
            if "fg" in kwargs:
                self._base_fg = kwargs["fg"]
            if "foreground" in kwargs:
                self._base_fg = kwargs["foreground"]
            if kwargs:
                super().configure(**kwargs)

        config = configure

    tk.Button = MacFlatButton

import mss
from PIL import Image, ImageGrab
if not IS_MAC:
    from pynput import keyboard as pynput_keyboard
    from pynput import mouse as pynput_mouse
    Quartz = None
else:
    # On modern macOS (15+), pynput calls HIToolbox TSMGetInputSourceProperty on
    # background threads which triggers a fatal dispatch_assert_queue SIGTRAP crash.
    # Use native Quartz CoreGraphics directly instead.
    pynput_keyboard = None
    pynput_mouse = None
    try:
        import Quartz
    except Exception:
        Quartz = None


def _mac_is_accessibility_trusted() -> bool:
    """Main-thread safe check for macOS Accessibility permission."""
    if not IS_MAC:
        return True
    try:
        import ctypes
        app_services = ctypes.CDLL(
            "/System/Library/Frameworks/ApplicationServices.framework/ApplicationServices"
        )
        app_services.AXIsProcessTrusted.restype = ctypes.c_bool
        return bool(app_services.AXIsProcessTrusted())
    except Exception:
        return True


class _MacQuartzTyper:
    """Thread-safe macOS keyboard typer using Quartz CoreGraphics directly (zero HIToolbox)."""

    def __init__(self):
        self._Q = Quartz

    def _post_keycode(self, keycode: int, unicode_char: str = ""):
        Q = self._Q
        if Q is None:
            return
        src = Q.CGEventSourceCreate(Q.kCGEventSourceStateHIDSystemState)
        ev_down = Q.CGEventCreateKeyboardEvent(src, keycode, True)
        ev_up = Q.CGEventCreateKeyboardEvent(src, keycode, False)
        if ev_down is not None:
            Q.CGEventSetFlags(ev_down, 0)
            if unicode_char:
                utf16_len = len(unicode_char.encode("utf-16-le")) // 2
                Q.CGEventKeyboardSetUnicodeString(ev_down, utf16_len, unicode_char)
            Q.CGEventPost(Q.kCGHIDEventTap, ev_down)
        time.sleep(0.002)
        if ev_up is not None:
            Q.CGEventSetFlags(ev_up, 0)
            if unicode_char:
                utf16_len = len(unicode_char.encode("utf-16-le")) // 2
                Q.CGEventKeyboardSetUnicodeString(ev_up, utf16_len, unicode_char)
            Q.CGEventPost(Q.kCGHIDEventTap, ev_up)

    def type_char(self, ch: str):
        if not ch:
            return
        if ch == "\n":
            self._post_keycode(36)  # kVK_Return
        elif ch == "\t":
            self._post_keycode(48)  # kVK_Tab
        elif ch == " ":
            self._post_keycode(49, " ")  # kVK_Space
        else:
            self._post_keycode(0, ch)

    def backspace(self):
        self._post_keycode(51)  # kVK_Delete (Backspace)

try:
    from PIL import ImageTk
    HAS_IMAGETK = True
except Exception:
    ImageTk = None
    HAS_IMAGETK = False

DEFAULT_SERVER_URL = "https://georesumes.com"
LICENSE_CACHE_PATH = os.path.join(os.path.expanduser("~"), ".tasker_license")
LEGACY_LICENSE_CACHE_PATH = os.path.join(os.path.expanduser("~"), ".cadence_license")
SERVER_CACHE_PATH = os.path.join(os.path.expanduser("~"), ".tasker_server_url")
LEGACY_SERVER_CACHE_PATH = os.path.join(os.path.expanduser("~"), ".cadence_server_url")

QWERTY_NEIGHBORS = {
    "a": "qwsz", "b": "vghn", "c": "xdfv", "d": "serfcx", "e": "wsdr",
    "f": "drtgvc", "g": "ftyhbv", "h": "gyujnb", "i": "ujko", "j": "huikmn",
    "k": "jiolm", "l": "kop", "m": "njk", "n": "bhjm", "o": "iklp",
    "p": "ol", "q": "wa", "r": "edft", "s": "awedxz", "t": "rfgy",
    "u": "yhji", "v": "cfgb", "w": "qase", "x": "zsdc", "y": "tghu", "z": "asx",
}

FAST_BIGRAMS = {
    "th", "he", "in", "er", "an", "re", "ed", "on", "es", "st",
    "en", "at", "to", "nt", "ha", "nd", "ou", "ea", "ng", "as",
    "or", "ti", "is", "et", "it", "ar", "te", "se", "of", "al",
}

COMMON_WORDS = {
    "the", "and", "for", "that", "with", "this", "from", "they", "have",
    "just", "like", "into", "more", "also", "when", "what", "your", "will",
    "about", "would", "there", "their", "which", "could", "other", "than",
    "then", "them", "some", "make", "most", "even", "only", "well", "very",
}


def load_saved_license() -> str:
    for path in (LICENSE_CACHE_PATH, LEGACY_LICENSE_CACHE_PATH):
        try:
            if os.path.exists(path):
                with open(path, "r", encoding="utf-8") as fh:
                    val = fh.read().strip()
                    if val:
                        return val
        except OSError:
            pass
    return ""


def save_license_locally(license_key: str) -> None:
    try:
        with open(LICENSE_CACHE_PATH, "w", encoding="utf-8") as fh:
            fh.write(license_key.strip())
    except OSError:
        pass


def load_saved_server_url() -> str:
    env_url = (os.environ.get("TASKER_SERVER_URL") or os.environ.get("CADENCE_SERVER_URL") or "").strip()
    if env_url:
        return env_url.rstrip("/")
    for path in (SERVER_CACHE_PATH, LEGACY_SERVER_CACHE_PATH):
        try:
            if os.path.exists(path):
                with open(path, "r", encoding="utf-8") as fh:
                    saved = fh.read().strip().rstrip("/")
                    if saved.startswith("http://") or saved.startswith("https://"):
                        return saved
        except OSError:
            pass
    return DEFAULT_SERVER_URL.rstrip("/")


def save_server_url_locally(url: str) -> None:
    try:
        with open(SERVER_CACHE_PATH, "w", encoding="utf-8") as fh:
            fh.write(url.strip().rstrip("/"))
    except OSError:
        pass


DEVICE_CACHE_PATH = os.path.join(os.path.expanduser("~"), ".tasker_device_id")
LEGACY_DEVICE_CACHE_PATH = os.path.join(os.path.expanduser("~"), ".cadence_device_id")


def get_device_fingerprint():
    machine_guid = ""
    if IS_WIN:
        try:
            import winreg
            key = winreg.OpenKey(
                winreg.HKEY_LOCAL_MACHINE,
                r"SOFTWARE\Microsoft\Cryptography",
            )
            machine_guid, _ = winreg.QueryValueEx(key, "MachineGuid")
            winreg.CloseKey(key)
        except Exception:
            machine_guid = ""
    elif IS_MAC:
        try:
            out = subprocess.check_output(
                ["ioreg", "-rd1", "-c", "IOPlatformExpertDevice"],
                text=True,
                timeout=3,
            )
            match = re.search(r'"IOPlatformUUID"\s*=\s*"([^"]+)"', out)
            if match:
                machine_guid = match.group(1).strip()
        except Exception:
            machine_guid = ""

    if not machine_guid:
        for path in (DEVICE_CACHE_PATH, LEGACY_DEVICE_CACHE_PATH):
            try:
                if os.path.exists(path):
                    with open(path, "r", encoding="utf-8") as fh:
                        val = fh.read().strip()
                        if val:
                            machine_guid = val
                            break
            except OSError:
                pass
    if not machine_guid:
        machine_guid = str(uuid.uuid4())
        try:
            with open(DEVICE_CACHE_PATH, "w", encoding="utf-8") as fh:
                fh.write(machine_guid)
        except OSError:
            pass

    raw = f"{sys.platform}|{platform.machine()}|{machine_guid}|{uuid.getnode()}"
    device_id = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    host = (platform.node() or "PC").strip()[:32]
    device_label = f"{platform.system()} ({host})"
    return device_id, device_label


class DarkSlider(tk.Canvas):
    def __init__(
        self,
        parent,
        from_: int,
        to: int,
        variable: tk.IntVar,
        command=None,
        width: int = 116,
        height: int = 22,
        bg: str = "#111827",
    ):
        super().__init__(
            parent,
            width=width,
            height=height,
            bg=bg,
            highlightthickness=0,
            bd=0,
            cursor="hand2",
        )
        self.from_ = int(from_)
        self.to = int(to)
        self.variable = variable
        self.command = command
        self.pad_x = 9
        self.bind("<ButtonPress-1>", self._on_pointer)
        self.bind("<B1-Motion>", self._on_pointer)
        self.bind("<Configure>", lambda _e: self.redraw())
        self.redraw()

    def _value_to_x(self, val: float, w: int) -> float:
        span = max(1, self.to - self.from_)
        pct = max(0.0, min(1.0, (val - self.from_) / float(span)))
        usable = max(1, w - (self.pad_x * 2))
        return self.pad_x + pct * usable

    def _on_pointer(self, event):
        w = max(40, self.winfo_width())
        usable = max(1, w - (self.pad_x * 2))
        pct = max(0.0, min(1.0, (event.x - self.pad_x) / float(usable)))
        val = int(round(self.from_ + pct * (self.to - self.from_)))
        if self.variable.get() != val:
            self.variable.set(val)
        if self.command is not None:
            self.command(val)
        self.redraw()

    def redraw(self):
        self.delete("all")
        w = max(int(self["width"]), self.winfo_width())
        h = max(int(self["height"]), self.winfo_height())
        cy = h // 2
        x0 = self.pad_x
        x1 = max(x0 + 10, w - self.pad_x)
        thumb_x = self._value_to_x(float(self.variable.get()), w)

        # Visible track & border
        self.create_rectangle(
            x0, cy - 3, x1, cy + 3, fill="#334155", outline="#64748b", width=1
        )
        # Active blue progress fill
        if thumb_x > x0:
            self.create_rectangle(
                x0, cy - 3, thumb_x, cy + 3, fill="#2563eb", outline=""
            )
        # Bright sky-blue circular thumb with crisp white ring
        r = 7
        self.create_oval(
            thumb_x - r,
            cy - r,
            thumb_x + r,
            cy + r,
            fill="#38bdf8",
            outline="#ffffff",
            width=2,
        )


class TaskerOverlayApp:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("Tasker v1 Overlay")
        self.root.attributes("-topmost", True)
        if IS_MAC:
            # macOS Tk uses logical points and scales automatically on Retina displays
            self.dpi_scale = 1.0
        else:
            try:
                self.dpi_scale = max(1.0, float(self.root.winfo_fpixels("1i")) / 96.0)
            except Exception:
                self.dpi_scale = 1.0
        screen_w = self.root.winfo_screenwidth()
        screen_h = self.root.winfo_screenheight()
        win_w = min(int(540 * self.dpi_scale), max(490, int(screen_w * 0.46)))
        win_h = min(int(760 * self.dpi_scale), max(600, int(screen_h * 0.90)))
        self.root.geometry(f"{win_w}x{win_h}+60+40")
        self.root.minsize(int(470 * self.dpi_scale), int(580 * self.dpi_scale))
        self.root.configure(bg="#0b1120")

        self.server_url = load_saved_server_url()
        self.license_key = load_saved_license()
        self.license_verified = False
        self.license_expires_at = None
        self.license_remaining_quota = 0
        self.device_id, self.device_label = get_device_fingerprint()

        self.wpm_var = tk.IntVar(value=70)
        self.typo_var = tk.DoubleVar(value=0.018)
        self.opacity_var = tk.IntVar(value=96)
        self.voice_var = tk.StringVar(value="casual")
        self.humanize_var = tk.StringVar(value="natural")
        self.wpm_label_var = tk.StringVar(value="70 WPM")
        self.opacity_label_var = tk.StringVar(value="96%")
        self.answer_len_var = tk.StringVar(value="0 chars")
        self.selected_choice_var = tk.StringVar(value="")
        self.status_var = tk.StringVar(
            value="Checking license..."
            if self.license_key
            else "Locked — Click 'License' above and paste your active TSK-... key to unlock."
        )

        self.attached_images = []  # List[{"image": PIL.Image, "thumb": PhotoImage|None}]
        self.conversation_history = []  # List[{"role": "user"|"assistant", "text": str}]
        self.solved_items = []  # List[{"id": int, "time": str, "user_display": str, "prompt_text": str, "thumbs": list, "detected_question": str, "selected_choice": str, "answer": str, "extracted_links": list}]
        self.pending_request = None  # Active in-flight or failed turn rendered live at the bottom of Chat
        self._thinking_job = None
        self._thinking_dots = 0
        self._thinking_status_lbl = None
        self._chat_wrap_labels = []
        self._chat_canvas_width = 430
        self.active_item_index = -1
        self.active_tab = "chat"  # "chat" | "answer"
        self.context_summary_var = tk.StringVar(
            value="Take a screenshot or paste (Ctrl+V), then click Send to Tasker."
        )
        self.nav_label_var = tk.StringVar(value="")
        self.error_banner_var = tk.StringVar(value="")
        self.links_summary_var = tk.StringVar(value="")
        self.quiz_context_id = None
        self.quiz_context_info = None
        self.quiz_pdf_summary_var = tk.StringVar(value="")
        self.is_uploading_pdf = False
        self.is_sending = False
        self._prompt_placeholder = "Optional: paste a link (https://...) or add instructions..."
        self._has_placeholder = False
        self._locked_answer_notice = (
            "License Required — Paste an active Tasker v1 key (Click 'License' above) "
            "to unlock screenshots, AI solving, and Click-to-Type autotyping.\n"
            "Get an instant M-Pesa pass at georesumes.com/tasker"
        )

        # Thread-safe autotyper state machine
        self._state_lock = threading.Lock()
        self._typing_state = "idle"  # "idle" | "armed" | "typing" | "paused"
        self._session_id = 0
        self._typing_started_at = 0.0
        self._win_bounds = (60, 40, win_w, win_h)
        self.typing_source_text = ""
        self.typing_cursor = 0
        self.mouse_listener = None
        self.key_listener = None
        self._mac_poll_after_id = None
        self._mac_prev_left_down = False
        self._mac_prev_right_down = False
        self._mac_prev_esc_down = False

        self._build_ui()
        self._apply_lock_state()
        self._apply_opacity(self.opacity_var.get())
        self.root.bind("<Control-v>", self._on_paste_shortcut)
        if IS_MAC:
            self.root.bind("<Command-v>", self._on_paste_shortcut)
        self.root.bind("<Configure>", self._update_cached_bounds)
        self.root.protocol("WM_DELETE_WINDOW", self._on_app_close)
        if not self.license_key:
            self._set_license_badge("License Needed", "#78350f", "#fde68a")
            self.root.after(250, self.prompt_license_key)
        else:
            self._set_license_badge("Verifying...", "#1e293b", "#cbd5e1")
            self.root.after(250, lambda: threading.Thread(target=self._verify_license, args=(False,), daemon=True).start())

    def _is_license_active(self) -> bool:
        if not self.license_key or not self.license_verified:
            return False
        if self.license_expires_at is not None:
            try:
                if datetime.now(timezone.utc) >= self.license_expires_at:
                    self.license_verified = False
                    self._apply_lock_state()
                    return False
            except Exception:
                pass
        return True

    def _require_verified_license(self) -> bool:
        if self._is_license_active():
            return True
        self.stop_typing_action(silent=True)
        self._apply_lock_state()
        self.status_var.set("Active Tasker v1 license required. Click 'License' to activate.")
        if messagebox.askyesno(
            "Active License Required",
            "Tasker v1 requires an active, server-verified license key before you can "
            "capture screenshots, paste text, or use the Click-to-Type autotyper.\n\n"
            "Get an instant M-Pesa pass at georesumes.com/tasker.\n\n"
            "Would you like to enter your License Key now?",
            parent=self.root,
        ):
            self.prompt_license_key()
        return False

    def _apply_lock_state(self):
        unlocked = bool(self.license_verified and self.license_key)
        if unlocked and self.license_expires_at is not None:
            try:
                if datetime.now(timezone.utc) >= self.license_expires_at:
                    unlocked = False
                    self.license_verified = False
            except Exception:
                pass

        try:
            if unlocked:
                self.answer_box.config(state="normal", fg="#f8fafc")
                cur_ans = self.answer_box.get("1.0", "end").strip()
                if cur_ans == self._locked_answer_notice.strip():
                    self.answer_box.delete("1.0", "end")
                    self._update_answer_char_count()
                self.prompt_input.config(state="normal")
                cur_prompt = self.prompt_input.get("1.0", "end").strip()
                if not cur_prompt or cur_prompt.startswith("Locked — "):
                    self.prompt_input.delete("1.0", "end")
                    self._has_placeholder = False
                    self._show_prompt_placeholder()
                self.send_btn.config(state="normal", bg="#2563eb", fg="#ffffff")
            else:
                self.stop_typing_action(silent=True)
                self._set_choice_text("")
                self.choice_banner.pack_forget()
                self.links_summary_var.set("")
                self.links_banner.pack_forget()
                self.answer_box.config(state="normal")
                self.answer_box.delete("1.0", "end")
                self.answer_box.insert("1.0", self._locked_answer_notice)
                self.answer_box.config(state="disabled", fg="#94a3b8")
                self.answer_len_var.set("Locked")
                self.prompt_input.config(state="normal")
                self.prompt_input.delete("1.0", "end")
                self.prompt_input.insert("1.0", "Locked — activate a valid Tasker v1 License Key above...")
                self.prompt_input.config(state="disabled", fg="#64748b")
                self._has_placeholder = True
                self.send_btn.config(state="disabled", bg="#1e293b", fg="#64748b")
            self._refresh_typer_buttons()
            if hasattr(self, "chat_list_frame"):
                self._render_chat_feed(scroll_to_bottom=False)
        except Exception:
            pass

    def _set_license_badge(self, text: str, bg: str, fg: str):
        try:
            self.license_badge.config(text=f"● {text}", bg=bg, fg=fg)
        except Exception:
            pass

    def _set_quota_badge(self, remaining_quota):
        if isinstance(remaining_quota, int) and remaining_quota <= 0:
            self._set_license_badge("Quota 0 left", "#7f1d1d", "#fecaca")
        elif isinstance(remaining_quota, int) and remaining_quota <= 10:
            self._set_license_badge(f"Low · {remaining_quota} left", "#78350f", "#fde68a")
        else:
            self._set_license_badge(f"Active · {remaining_quota} left", "#064e3b", "#6ee7b7")

    def _build_ui(self):
        # Dark styling for Scrollbar widgets
        try:
            style = ttk.Style(self.root)
            style.theme_use("clam")
            style.configure(
                "Tasker.Vertical.TScrollbar",
                troughcolor="#0f172a",
                background="#334155",
                darkcolor="#1e293b",
                lightcolor="#475569",
                bordercolor="#1e293b",
                arrowcolor="#cbd5e1",
                gripcount=0,
                width=11,
            )
            style.map(
                "Tasker.Vertical.TScrollbar",
                background=[("active", "#475569"), ("pressed", "#64748b")],
            )
            style.configure(
                "TaskerChoice.Vertical.TScrollbar",
                troughcolor="#064e3b",
                background="#10b981",
                darkcolor="#047857",
                lightcolor="#34d399",
                bordercolor="#065f46",
                arrowcolor="#ecfdf5",
                gripcount=0,
                width=11,
            )
            style.map(
                "TaskerChoice.Vertical.TScrollbar",
                background=[("active", "#34d399"), ("pressed", "#6ee7b7")],
            )
        except Exception:
            pass

        # 1. Top Header (Row 1: Brand + License Status + Utility Buttons; Row 2: Capture Actions)
        top_wrap = tk.Frame(self.root, bg="#0b1120", padx=14, pady=10)
        top_wrap.pack(side="top", fill="x")

        header_row1 = tk.Frame(top_wrap, bg="#0b1120")
        header_row1.pack(fill="x", pady=(0, 8))

        brand_left = tk.Frame(header_row1, bg="#0b1120")
        brand_left.pack(side="left", fill="x", expand=True)

        tk.Label(
            brand_left,
            text="Tasker v1",
            font=("Segoe UI", 12, "bold"),
            fg="#f8fafc",
            bg="#0b1120",
        ).pack(side="left")

        self.license_badge = tk.Label(
            brand_left,
            text="● Checking...",
            font=("Segoe UI", 8, "bold"),
            fg="#cbd5e1",
            bg="#1e293b",
            padx=8,
            pady=3,
        )
        self.license_badge.pack(side="left", padx=(8, 0))

        util_btns = tk.Frame(header_row1, bg="#0b1120")
        util_btns.pack(side="right")

        top_actions = [
            ("License", self.prompt_license_key),
            ("Server", self.prompt_server_url),
            ("New", self.clear_chat),
        ]
        if IS_MAC:
            top_actions.insert(0, ("Mac Setup", self.show_mac_permissions_dialog))

        for label, cmd in top_actions:
            tk.Button(
                util_btns,
                text=label,
                command=cmd,
                bg="#1e293b",
                fg="#e2e8f0",
                activebackground="#334155",
                activeforeground="#ffffff",
                relief="flat",
                cursor="hand2",
                padx=7,
                pady=3,
                font=(UI_FONT, 8, "bold"),
            ).pack(side="left", padx=(4, 0))

        header_row2 = tk.Frame(top_wrap, bg="#0b1120")
        header_row2.pack(fill="x")

        tk.Button(
            header_row2,
            text="Take Screenshot",
            command=self.start_screen_capture,
            bg="#2563eb",
            fg="#ffffff",
            activebackground="#1d4ed8",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=14,
            pady=7,
            font=(UI_FONT, 9, "bold"),
        ).pack(side="left", fill="x", expand=True, padx=(0, 6))

        tk.Button(
            header_row2,
            text=f"Load Image ({PASTE_SHORTCUT_LABEL})",
            command=self.load_image_file,
            bg="#1e293b",
            fg="#f8fafc",
            activebackground="#334155",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=10,
            pady=7,
            font=(UI_FONT, 9, "bold"),
        ).pack(side="left", padx=(0, 6))

        self.quiz_pdf_btn = tk.Button(
            header_row2,
            text="Quiz PDF",
            command=self.upload_quiz_pdf,
            bg="#4338ca",
            fg="#ffffff",
            activebackground="#4f46e5",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=10,
            pady=7,
            font=("Segoe UI", 9, "bold"),
        )
        self.quiz_pdf_btn.pack(side="left")

        # 2. Bottom Status & Autotyper Footer (packed side="bottom" first so they never clip)
        tk.Label(
            self.root,
            textvariable=self.status_var,
            fg="#94a3b8",
            bg="#080d1a",
            anchor="w",
            padx=14,
            pady=6,
            font=("Segoe UI", 8),
        ).pack(side="bottom", fill="x")

        controls = tk.Frame(
            self.root,
            bg="#111827",
            padx=12,
            pady=9,
            highlightbackground="#1e293b",
            highlightthickness=1,
        )
        controls.pack(side="bottom", fill="x", padx=14, pady=(0, 6))

        # Sliders row: high-contrast custom track & thumb sliders
        sliders_row = tk.Frame(controls, bg="#111827")
        sliders_row.pack(fill="x", pady=(0, 8))

        tk.Label(sliders_row, text="Speed:", fg="#cbd5e1", bg="#111827", font=("Segoe UI", 8, "bold")).pack(side="left")
        self.speed_slider = DarkSlider(
            sliders_row,
            from_=35,
            to=115,
            variable=self.wpm_var,
            command=lambda v: self.wpm_label_var.set(f"{int(v)} WPM"),
            width=116,
            height=22,
            bg="#111827",
        )
        self.speed_slider.pack(side="left", padx=(6, 4))
        tk.Label(
            sliders_row,
            textvariable=self.wpm_label_var,
            fg="#38bdf8",
            bg="#111827",
            font=("Segoe UI", 8, "bold"),
            width=7,
            anchor="w",
        ).pack(side="left", padx=(0, 12))

        tk.Label(sliders_row, text="Opacity:", fg="#cbd5e1", bg="#111827", font=("Segoe UI", 8, "bold")).pack(side="left")
        self.opacity_slider = DarkSlider(
            sliders_row,
            from_=35,
            to=100,
            variable=self.opacity_var,
            command=self._on_opacity_change,
            width=116,
            height=22,
            bg="#111827",
        )
        self.opacity_slider.pack(side="left", padx=(6, 4))
        tk.Label(
            sliders_row,
            textvariable=self.opacity_label_var,
            fg="#38bdf8",
            bg="#111827",
            font=("Segoe UI", 8, "bold"),
            width=5,
            anchor="w",
        ).pack(side="left")

        # Action buttons row: Arm/Start, Pause/Resume, Stop
        btn_row = tk.Frame(controls, bg="#111827")
        btn_row.pack(fill="x")

        self.arm_btn = tk.Button(
            btn_row,
            text="Arm Click-to-Type",
            command=self.on_arm_button_click,
            bg="#16a34a",
            fg="#ffffff",
            activebackground="#15803d",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=14,
            pady=6,
            font=("Segoe UI", 9, "bold"),
        )
        self.arm_btn.pack(side="right")

        self.pause_btn = tk.Button(
            btn_row,
            text="Pause",
            command=self.toggle_pause_resume,
            state="disabled",
            bg="#1e293b",
            fg="#94a3b8",
            relief="flat",
            cursor="hand2",
            padx=11,
            pady=6,
            font=("Segoe UI", 9, "bold"),
        )
        self.pause_btn.pack(side="right", padx=(0, 6))

        self.stop_btn = tk.Button(
            btn_row,
            text="Stop",
            command=self.stop_typing_action,
            bg="#1e293b",
            fg="#e2e8f0",
            relief="flat",
            cursor="hand2",
            padx=11,
            pady=6,
            font=("Segoe UI", 9),
        )
        self.stop_btn.pack(side="right", padx=(0, 6))

        tk.Label(
            btn_row,
            text="Esc pauses · Click away pauses",
            fg="#64748b",
            bg="#111827",
            font=("Segoe UI", 8),
        ).pack(side="left")

        # 3. Question Composer Card (Attached Screenshots + Prompt + Voice/Tone + Send)
        composer = tk.Frame(
            self.root,
            bg="#111827",
            padx=10,
            pady=8,
            highlightbackground="#1e293b",
            highlightthickness=1,
        )
        composer.pack(side="bottom", fill="x", padx=14, pady=(0, 8))

        self.attach_bar = tk.Frame(composer, bg="#111827")
        self.attach_bar.pack(fill="x", pady=(0, 6))

        attach_top = tk.Frame(self.attach_bar, bg="#111827")
        attach_top.pack(fill="x")
        self.attach_count_label = tk.Label(
            attach_top,
            text="Question Composer — no screenshots attached",
            fg="#94a3b8",
            bg="#111827",
            font=("Segoe UI", 8, "bold"),
        )
        self.attach_count_label.pack(side="left")

        self.clear_attach_btn = tk.Button(
            attach_top,
            text="Clear",
            command=self.clear_attachments,
            bg="#1e293b",
            fg="#cbd5e1",
            relief="flat",
            cursor="hand2",
            padx=7,
            pady=1,
            font=("Segoe UI", 7, "bold"),
        )

        tk.Button(
            attach_top,
            text="+ Add File",
            command=self.load_image_file,
            bg="#1e293b",
            fg="#93c5fd",
            relief="flat",
            cursor="hand2",
            padx=7,
            pady=1,
            font=("Segoe UI", 7, "bold"),
        ).pack(side="right", padx=(4, 0))

        self.thumb_row = tk.Frame(self.attach_bar, bg="#111827")

        self.prompt_input = tk.Text(
            composer,
            wrap="word",
            bg="#0b1120",
            fg="#f8fafc",
            insertbackground="#38bdf8",
            relief="flat",
            highlightbackground="#334155",
            highlightthickness=1,
            padx=8,
            pady=6,
            font=("Segoe UI", 9),
            height=2,
        )
        self.prompt_input.pack(fill="x", pady=(2, 6))
        self.prompt_input.bind("<Return>", self._on_prompt_enter)
        self.prompt_input.bind("<FocusIn>", self._on_prompt_focus_in)
        self.prompt_input.bind("<FocusOut>", self._on_prompt_focus_out)
        self._show_prompt_placeholder()

        composer_controls = tk.Frame(composer, bg="#111827")
        composer_controls.pack(fill="x")

        tk.Label(composer_controls, text="Voice:", fg="#cbd5e1", bg="#111827", font=("Segoe UI", 8, "bold")).pack(side="left")
        voice_menu = tk.OptionMenu(
            composer_controls,
            self.voice_var,
            "casual",
            "student",
            "professional",
            "technical",
        )
        voice_menu.config(
            bg="#1e293b",
            fg="#ffffff",
            activebackground="#2563eb",
            activeforeground="#ffffff",
            highlightthickness=1,
            highlightbackground="#3b82f6",
            bd=0,
            relief="flat",
            cursor="hand2",
            font=("Segoe UI", 8, "bold"),
            padx=8,
            pady=3,
        )
        voice_menu["menu"].config(
            bg="#0f172a",
            fg="#f8fafc",
            activebackground="#2563eb",
            activeforeground="#ffffff",
            font=("Segoe UI", 9),
        )
        voice_menu.pack(side="left", padx=(5, 10))

        tk.Label(composer_controls, text="Tone:", fg="#cbd5e1", bg="#111827", font=("Segoe UI", 8, "bold")).pack(side="left")
        tone_menu = tk.OptionMenu(
            composer_controls,
            self.humanize_var,
            "light",
            "natural",
            "deep",
        )
        tone_menu.config(
            bg="#1e293b",
            fg="#ffffff",
            activebackground="#2563eb",
            activeforeground="#ffffff",
            highlightthickness=1,
            highlightbackground="#3b82f6",
            bd=0,
            relief="flat",
            cursor="hand2",
            font=("Segoe UI", 8, "bold"),
            padx=8,
            pady=3,
        )
        tone_menu["menu"].config(
            bg="#0f172a",
            fg="#f8fafc",
            activebackground="#2563eb",
            activeforeground="#ffffff",
            font=("Segoe UI", 9),
        )
        tone_menu.pack(side="left", padx=(5, 8))

        self.send_btn = tk.Button(
            composer_controls,
            text="Send to Tasker",
            command=self.send_chat_message,
            bg="#2563eb",
            fg="#ffffff",
            activebackground="#1d4ed8",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=14,
            pady=5,
            font=("Segoe UI", 9, "bold"),
        )
        self.send_btn.pack(side="right")

        # 4. Focused Multi-Question Workspace (fills the entire middle area — zero duplicate text!)
        workspace_wrap = tk.Frame(self.root, bg="#0b1120")
        workspace_wrap.pack(side="top", fill="both", expand=True, padx=14, pady=(0, 8))

        # Top Tab + Question Navigator Bar
        tab_bar = tk.Frame(workspace_wrap, bg="#0b1120")
        tab_bar.pack(side="top", fill="x", pady=(0, 6))

        tab_pills = tk.Frame(tab_bar, bg="#111827", padx=2, pady=2)
        tab_pills.pack(side="left")

        self.tab_chat_btn = tk.Button(
            tab_pills,
            text="Chat (0)",
            command=lambda: self._switch_tab("chat"),
            bg="#2563eb",
            fg="#ffffff",
            activebackground="#1d4ed8",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=10,
            pady=3,
            font=("Segoe UI", 8, "bold"),
        )
        self.tab_chat_btn.pack(side="left")

        self.tab_answer_btn = tk.Button(
            tab_pills,
            text="Edit Draft",
            command=lambda: self._switch_tab("answer"),
            bg="#111827",
            fg="#94a3b8",
            activebackground="#1e293b",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=10,
            pady=3,
            font=("Segoe UI", 8, "bold"),
        )
        self.tab_answer_btn.pack(side="left", padx=(2, 0))

        # Compact Q1 / Q2 / Q3 switcher on the right of the tab bar
        self.nav_controls = tk.Frame(tab_bar, bg="#0b1120")
        self.prev_q_btn = tk.Button(
            self.nav_controls,
            text="◀",
            command=self._prev_question,
            bg="#1e293b",
            fg="#e2e8f0",
            activebackground="#334155",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=6,
            pady=2,
            font=("Segoe UI", 8, "bold"),
        )
        self.prev_q_btn.pack(side="left")

        tk.Label(
            self.nav_controls,
            textvariable=self.nav_label_var,
            fg="#cbd5e1",
            bg="#0b1120",
            font=("Segoe UI", 8, "bold"),
            padx=6,
        ).pack(side="left")

        self.next_q_btn = tk.Button(
            self.nav_controls,
            text="▶",
            command=self._next_question,
            bg="#1e293b",
            fg="#e2e8f0",
            activebackground="#334155",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=6,
            pady=2,
            font=("Segoe UI", 8, "bold"),
        )
        self.next_q_btn.pack(side="left")

        # Slim Dismissible Error Banner (only visible when an error happens)
        self.error_banner = tk.Frame(
            workspace_wrap,
            bg="#450a0a",
            padx=10,
            pady=6,
            highlightbackground="#dc2626",
            highlightthickness=1,
        )
        tk.Label(
            self.error_banner,
            textvariable=self.error_banner_var,
            fg="#fecaca",
            bg="#450a0a",
            anchor="w",
            justify="left",
            wraplength=390,
            font=("Segoe UI", 8),
        ).pack(side="left", fill="x", expand=True)
        tk.Button(
            self.error_banner,
            text="×",
            command=self._hide_error_banner,
            bg="#7f1d1d",
            fg="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=5,
            pady=0,
            font=("Segoe UI", 8, "bold"),
        ).pack(side="right", padx=(6, 0))

        # Pinned Quiz Instructions PDF Banner (stays visible above Answer/History when active)
        self.quiz_pdf_banner = tk.Frame(
            workspace_wrap,
            bg="#1e1b4b",
            padx=9,
            pady=5,
            highlightbackground="#6366f1",
            highlightthickness=1,
        )
        tk.Label(
            self.quiz_pdf_banner,
            textvariable=self.quiz_pdf_summary_var,
            fg="#e0e7ff",
            bg="#1e1b4b",
            anchor="w",
            font=("Segoe UI", 8, "bold"),
        ).pack(side="left", fill="x", expand=True)
        tk.Button(
            self.quiz_pdf_banner,
            text="Clear",
            command=self.clear_quiz_pdf,
            bg="#312e81",
            fg="#c7d2fe",
            activebackground="#3730a3",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=7,
            pady=1,
            font=("Segoe UI", 7, "bold"),
        ).pack(side="right", padx=(4, 0))
        tk.Button(
            self.quiz_pdf_banner,
            text="Replace",
            command=self.upload_quiz_pdf,
            bg="#4f46e5",
            fg="#ffffff",
            activebackground="#4338ca",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=7,
            pady=1,
            font=("Segoe UI", 7, "bold"),
        ).pack(side="right")

        # --- TAB 2: Focused Draft Editor (shown when user clicks Edit Draft) ---
        self.answer_tab_frame = tk.Frame(workspace_wrap, bg="#0b1120")

        # Single-line subtle context summary for the active question
        self.context_bar = tk.Label(
            self.answer_tab_frame,
            textvariable=self.context_summary_var,
            fg="#94a3b8",
            bg="#0f172a",
            anchor="w",
            padx=9,
            pady=5,
            font=("Segoe UI", 8),
        )
        self.context_bar.pack(side="top", fill="x", pady=(0, 6))

        # Slim Extracted Links Bar (shown automatically when a link was spotted in the question/screenshot)
        self.links_banner = tk.Frame(
            self.answer_tab_frame,
            bg="#1e1b4b",
            padx=9,
            pady=5,
            highlightbackground="#4f46e5",
            highlightthickness=1,
        )
        tk.Label(
            self.links_banner,
            textvariable=self.links_summary_var,
            fg="#c7d2fe",
            bg="#1e1b4b",
            anchor="w",
            font=("Segoe UI", 8, "bold"),
        ).pack(side="left", fill="x", expand=True)
        tk.Button(
            self.links_banner,
            text="Copy URL",
            command=self._copy_first_extracted_url,
            bg="#312e81",
            fg="#e0e7ff",
            activebackground="#3730a3",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=6,
            pady=1,
            font=("Segoe UI", 7, "bold"),
        ).pack(side="right", padx=(4, 0))
        tk.Button(
            self.links_banner,
            text="View Link",
            command=self._open_links_viewer,
            bg="#4f46e5",
            fg="#ffffff",
            activebackground="#4338ca",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=7,
            pady=1,
            font=("Segoe UI", 7, "bold"),
        ).pack(side="right")

        # Highlight Card for Multiple-Choice / Select-an-Answer Questions (scrollable so long lists never clip!)
        self.choice_expanded = False
        self.choice_banner = tk.Frame(
            self.answer_tab_frame,
            bg="#064e3b",
            padx=10,
            pady=7,
            highlightbackground="#10b981",
            highlightthickness=1,
        )
        choice_top = tk.Frame(self.choice_banner, bg="#064e3b")
        choice_top.pack(fill="x")
        tk.Label(
            choice_top,
            text="SELECT THIS OPTION ON SCREEN",
            fg="#6ee7b7",
            bg="#064e3b",
            font=("Segoe UI", 7, "bold"),
        ).pack(side="left")
        tk.Button(
            choice_top,
            text="Copy Choice",
            command=self._copy_selected_choice,
            bg="#047857",
            fg="#ffffff",
            activebackground="#059669",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=7,
            pady=1,
            font=("Segoe UI", 7, "bold"),
        ).pack(side="right")
        self.choice_expand_btn = tk.Button(
            choice_top,
            text="Expand",
            command=self._toggle_choice_expand,
            bg="#065f46",
            fg="#a7f3d0",
            activebackground="#047857",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=7,
            pady=1,
            font=("Segoe UI", 7, "bold"),
        )
        self.choice_expand_btn.pack(side="right", padx=(0, 5))

        choice_body = tk.Frame(self.choice_banner, bg="#064e3b")
        choice_body.pack(fill="x", pady=(4, 0))
        choice_scroll = ttk.Scrollbar(
            choice_body,
            orient="vertical",
            style="TaskerChoice.Vertical.TScrollbar",
        )
        self.choice_text = tk.Text(
            choice_body,
            wrap="word",
            bg="#064e3b",
            fg="#ffffff",
            selectbackground="#10b981",
            selectforeground="#022c22",
            relief="flat",
            bd=0,
            highlightthickness=0,
            padx=2,
            pady=2,
            font=("Segoe UI", 9, "bold"),
            height=3,
            state="disabled",
            cursor="arrow",
            yscrollcommand=choice_scroll.set,
        )
        choice_scroll.config(command=self.choice_text.yview)
        choice_scroll.pack(side="right", fill="y", padx=(4, 0))
        self.choice_text.pack(side="left", fill="x", expand=True)
        self.choice_text.bind("<MouseWheel>", self._on_choice_mousewheel)

        # Answer Box Container (expands to fill all remaining vertical space!)
        self.answer_section = tk.Frame(self.answer_tab_frame, bg="#0b1120")
        self.answer_section.pack(side="top", fill="both", expand=True)

        draft_header = tk.Frame(self.answer_section, bg="#0b1120")
        draft_header.pack(side="top", fill="x", pady=(0, 4))
        tk.Label(
            draft_header,
            text="Humanized Answer (Ready to Autotype)",
            fg="#e2e8f0",
            bg="#0b1120",
            font=("Segoe UI", 8, "bold"),
        ).pack(side="left")

        tk.Button(
            draft_header,
            text="Copy",
            command=self._copy_humanized_answer,
            bg="#1e293b",
            fg="#cbd5e1",
            activebackground="#334155",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=8,
            pady=1,
            font=("Segoe UI", 7, "bold"),
        ).pack(side="right")

        tk.Label(
            draft_header,
            textvariable=self.answer_len_var,
            fg="#64748b",
            bg="#0b1120",
            font=("Segoe UI", 8),
        ).pack(side="right", padx=(0, 8))

        answer_inner = tk.Frame(
            self.answer_section,
            bg="#0f172a",
            highlightbackground="#334155",
            highlightthickness=1,
        )
        answer_inner.pack(side="top", fill="both", expand=True)

        answer_scroll = ttk.Scrollbar(answer_inner, orient="vertical", style="Tasker.Vertical.TScrollbar")
        self.answer_box = tk.Text(
            answer_inner,
            wrap="word",
            bg="#0f172a",
            fg="#f8fafc",
            insertbackground="#38bdf8",
            relief="flat",
            padx=11,
            pady=9,
            font=("Segoe UI", 10),
            height=7,
            yscrollcommand=answer_scroll.set,
        )
        answer_scroll.config(command=self.answer_box.yview)
        answer_scroll.pack(side="right", fill="y")
        self.answer_box.pack(side="left", fill="both", expand=True)
        self.answer_box.bind("<FocusIn>", self._on_internal_field_focus)
        self.answer_box.bind("<KeyRelease>", self._on_answer_edited)

        # --- TAB 1 (Default): Modern Chronological Chat Feed ---
        self.chat_tab_frame = tk.Frame(
            workspace_wrap,
            bg="#0b1120",
            highlightbackground="#1e293b",
            highlightthickness=1,
        )
        self.chat_tab_frame.pack(side="top", fill="both", expand=True)

        self.chat_canvas = tk.Canvas(
            self.chat_tab_frame,
            bg="#0b1120",
            highlightthickness=0,
            bd=0,
        )
        chat_scroll = ttk.Scrollbar(
            self.chat_tab_frame,
            orient="vertical",
            style="Tasker.Vertical.TScrollbar",
            command=self.chat_canvas.yview,
        )
        self.chat_list_frame = tk.Frame(self.chat_canvas, bg="#0b1120")
        self._chat_window_id = self.chat_canvas.create_window(
            (0, 0), window=self.chat_list_frame, anchor="nw"
        )
        self.chat_canvas.configure(yscrollcommand=chat_scroll.set)
        chat_scroll.pack(side="right", fill="y")
        self.chat_canvas.pack(side="left", fill="both", expand=True)

        self.chat_list_frame.bind(
            "<Configure>",
            lambda _e: self.chat_canvas.configure(scrollregion=self.chat_canvas.bbox("all")),
        )
        self.chat_canvas.bind("<Configure>", self._on_chat_canvas_configure)
        self.chat_canvas.bind("<MouseWheel>", self._on_chat_mousewheel)
        self._render_chat_feed(scroll_to_bottom=False)

    def _show_prompt_placeholder(self):
        current = self.prompt_input.get("1.0", "end").strip()
        if not current:
            self.prompt_input.delete("1.0", "end")
            self.prompt_input.insert("1.0", self._prompt_placeholder)
            self.prompt_input.config(fg="#64748b")
            self._has_placeholder = True

    def _clear_prompt_placeholder(self):
        if self._has_placeholder:
            self.prompt_input.delete("1.0", "end")
            self.prompt_input.config(fg="#f8fafc")
            self._has_placeholder = False

    def _on_prompt_focus_in(self, event=None):
        if not self._is_license_active():
            return
        self._clear_prompt_placeholder()
        self._on_internal_field_focus(event)

    def _on_prompt_focus_out(self, _event=None):
        if not self._is_license_active():
            return
        self._show_prompt_placeholder()

    def _on_opacity_change(self, val):
        pct = int(float(val))
        self.opacity_label_var.set(f"{pct}%")
        self._apply_opacity(pct)

    def _on_answer_edited(self, _event=None):
        self._update_answer_char_count()
        if 0 <= self.active_item_index < len(self.solved_items) and self._is_license_active():
            updated = self.answer_box.get("1.0", "end").strip()
            self.solved_items[self.active_item_index]["answer"] = updated
            self.typing_source_text = updated
            self._refresh_typer_buttons()

    def _on_chat_canvas_configure(self, event):
        try:
            w = max(240, int(event.width))
            self._chat_canvas_width = w
            self.chat_canvas.itemconfigure(self._chat_window_id, width=w)
            wrap_w = max(180, w - 86)
            for lbl in list(self._chat_wrap_labels):
                try:
                    if lbl.winfo_exists():
                        lbl.config(wraplength=wrap_w)
                except Exception:
                    pass
        except Exception:
            pass

    def _scroll_units_from_event(self, event) -> int:
        if getattr(event, "num", None) == 4:
            return -2
        if getattr(event, "num", None) == 5:
            return 2
        raw = getattr(event, "delta", 0) or 0
        if raw == 0:
            return 0
        if IS_MAC:
            return int(-1 * raw)
        step = int(-1 * (raw / 120))
        return step if step != 0 else (-1 if raw > 0 else 1)

    def _on_chat_mousewheel(self, event):
        try:
            delta = self._scroll_units_from_event(event)
            if delta != 0:
                self.chat_canvas.yview_scroll(delta, "units")
        except Exception:
            pass

    def _bind_chat_scroll(self, widget):
        try:
            widget.bind("<MouseWheel>", self._on_chat_mousewheel, add="+")
            if not IS_WIN and not IS_MAC:
                widget.bind("<Button-4>", self._on_chat_mousewheel, add="+")
                widget.bind("<Button-5>", self._on_chat_mousewheel, add="+")
            for child in widget.winfo_children():
                self._bind_chat_scroll(child)
        except Exception:
            pass

    def _scroll_chat_to_bottom(self):
        try:
            self.chat_list_frame.update_idletasks()
            self.chat_canvas.configure(scrollregion=self.chat_canvas.bbox("all"))
            self.chat_canvas.yview_moveto(1.0)
        except Exception:
            pass

    def _active_workspace_frame(self):
        return self.chat_tab_frame if self.active_tab == "chat" else self.answer_tab_frame

    def _show_error_banner(self, message: str):
        self.error_banner_var.set(message)
        if not self.error_banner.winfo_ismapped():
            self.error_banner.pack(
                side="top", fill="x", pady=(0, 6), before=self._active_workspace_frame()
            )

    def _hide_error_banner(self):
        self.error_banner_var.set("")
        self.error_banner.pack_forget()

    def _switch_tab(self, tab_name: str):
        self.active_tab = tab_name
        if tab_name == "chat":
            self.answer_tab_frame.pack_forget()
            self.chat_tab_frame.pack(side="top", fill="both", expand=True)
            self.tab_chat_btn.config(bg="#2563eb", fg="#ffffff")
            self.tab_answer_btn.config(bg="#111827", fg="#94a3b8")
            self._render_chat_feed(scroll_to_bottom=False)
        else:
            self.chat_tab_frame.pack_forget()
            self.answer_tab_frame.pack(side="top", fill="both", expand=True)
            self.tab_chat_btn.config(bg="#111827", fg="#94a3b8")
            self.tab_answer_btn.config(bg="#2563eb", fg="#ffffff")

    def _update_nav_bar(self):
        total = len(self.solved_items)
        self.tab_chat_btn.config(text=f"Chat ({total})")
        if total == 0:
            self.nav_controls.pack_forget()
            self.nav_label_var.set("")
            return
        cur = max(1, self.active_item_index + 1)
        self.nav_label_var.set(f"Q {cur}/{total}")
        self.prev_q_btn.config(
            state="normal" if self.active_item_index > 0 else "disabled",
            fg="#e2e8f0" if self.active_item_index > 0 else "#475569",
        )
        self.next_q_btn.config(
            state="normal" if self.active_item_index < total - 1 else "disabled",
            fg="#e2e8f0" if self.active_item_index < total - 1 else "#475569",
        )
        if not self.nav_controls.winfo_ismapped():
            self.nav_controls.pack(side="right")

    def _prev_question(self):
        if self.active_item_index > 0:
            self._select_solved_item(
                self.active_item_index - 1,
                switch_to_answer=(self.active_tab == "answer"),
            )

    def _next_question(self):
        if self.active_item_index < len(self.solved_items) - 1:
            self._select_solved_item(
                self.active_item_index + 1,
                switch_to_answer=(self.active_tab == "answer"),
            )

    def _copy_text_to_clipboard(self, text: str, label: str = "Copied to clipboard."):
        if not self._require_verified_license():
            return
        clean = (text or "").strip()
        if not clean:
            return
        self.root.clipboard_clear()
        self.root.clipboard_append(clean)
        self.status_var.set(label)

    def _use_item_in_typer(self, index: int):
        if not (0 <= index < len(self.solved_items)):
            return
        self._select_solved_item(index, switch_to_answer=False, scroll_to_bottom=False)
        q_num = self.solved_items[index]["id"]
        self.status_var.set(f"Loaded Q{q_num} into Click-to-Type. Click Arm Click-to-Type when ready.")

    def _open_links_for_item(self, index: int):
        if not (0 <= index < len(self.solved_items)):
            return
        self._select_solved_item(index, switch_to_answer=False, scroll_to_bottom=False)
        self._open_links_viewer()

    def _dismiss_pending_error(self):
        if self.pending_request and self.pending_request.get("error"):
            self.pending_request = None
            self._hide_error_banner()
            self._render_chat_feed(scroll_to_bottom=False)

    def _stop_thinking_timer(self):
        if self._thinking_job is not None:
            try:
                self.root.after_cancel(self._thinking_job)
            except Exception:
                pass
            self._thinking_job = None

    def _start_thinking_timer(self):
        self._stop_thinking_timer()
        self._thinking_dots = 0
        self._tick_thinking_indicator()

    def _tick_thinking_indicator(self):
        if not self.is_sending or not self.pending_request:
            self._thinking_job = None
            return
        self._thinking_dots = (self._thinking_dots % 3) + 1
        dots = "." * self._thinking_dots
        elapsed = max(0, int(time.monotonic() - self.pending_request.get("started_at", time.monotonic())))
        lbl = self._thinking_status_lbl
        if lbl is not None:
            try:
                if lbl.winfo_exists():
                    q_num = self.pending_request["id"]
                    lbl.config(
                        text=f"Analyzing your input & crafting Q{q_num}{dots} ({elapsed}s)"
                    )
            except Exception:
                pass
        self._thinking_job = self.root.after(500, self._tick_thinking_indicator)

    def _format_choice_display(self, raw_choice: str) -> str:
        clean = (raw_choice or "").strip()
        if " | " in clean:
            parts = [p.strip() for p in clean.split(" | ") if p.strip()]
            return "\n".join(parts)
        return clean

    def _select_solved_item(
        self,
        index: int,
        switch_to_answer: bool = False,
        scroll_to_bottom: bool = False,
    ):
        if not (0 <= index < len(self.solved_items)):
            return
        self.active_item_index = index
        item = self.solved_items[index]

        q_num = item["id"]
        snippet_src = item["detected_question"] or item["user_display"] or "Question"
        clean_src = " ".join(snippet_src.split())
        if len(clean_src) > 68:
            clean_src = clean_src[:65].rstrip() + "..."
        self.context_summary_var.set(f"Q{q_num} · {item['time']} · {clean_src}")

        choice = item.get("selected_choice", "").strip()
        if choice:
            self.choice_expanded = False
            self._set_choice_text(choice)
            if not self.choice_banner.winfo_ismapped():
                self.choice_banner.pack(
                    side="top", fill="x", pady=(0, 6), before=self.answer_section
                )
        else:
            self._set_choice_text("")
            self.choice_banner.pack_forget()

        links = item.get("extracted_links") or []
        if links:
            first_title = (links[0].get("title") or links[0].get("url") or "Link").strip()
            if len(first_title) > 34:
                first_title = first_title[:31].rstrip() + "..."
            fetched_n = sum(1 for l in links if l.get("status") == "fetched")
            label_prefix = (
                f"Link read: {first_title}"
                if len(links) == 1 and fetched_n == 1
                else f"{len(links)} links ({fetched_n} read): {first_title}"
            )
            self.links_summary_var.set(label_prefix)
            anchor_before = (
                self.choice_banner
                if self.choice_banner.winfo_ismapped()
                else self.answer_section
            )
            self.links_banner.pack_forget()
            self.links_banner.pack(
                side="top", fill="x", pady=(0, 6), before=anchor_before
            )
        else:
            self.links_summary_var.set("")
            self.links_banner.pack_forget()

        self.stop_typing_action(silent=True)
        ans = item.get("answer", "")
        self.typing_source_text = ans
        self.typing_cursor = 0
        if self._is_license_active():
            self.answer_box.config(state="normal", fg="#f8fafc")
            self.answer_box.delete("1.0", "end")
            self.answer_box.insert("1.0", ans)
            self._update_answer_char_count()
        self._update_nav_bar()
        self._render_chat_feed(scroll_to_bottom=scroll_to_bottom)
        self._refresh_typer_buttons()
        if switch_to_answer:
            self._switch_tab("answer")

    def _render_user_bubble(self, parent, q_id: int, time_str: str, prompt_text: str, user_display: str, thumbs, wrap_w: int, status_tag: str = ""):
        row = tk.Frame(parent, bg="#0b1120")
        row.pack(fill="x", padx=(38, 10), pady=(8, 4))

        bubble = tk.Frame(
            row,
            bg="#172554",
            padx=10,
            pady=8,
            highlightbackground="#2563eb",
            highlightthickness=1,
        )
        bubble.pack(side="right", fill="x", expand=True)

        hdr = tk.Frame(bubble, bg="#172554")
        hdr.pack(fill="x")

        tk.Label(
            hdr,
            text=f"You · Q{q_id} · {time_str}",
            fg="#93c5fd",
            bg="#172554",
            font=("Segoe UI", 7, "bold"),
        ).pack(side="left")

        if status_tag:
            tk.Label(
                hdr,
                text=status_tag,
                fg="#fde68a",
                bg="#1e3a8a",
                padx=5,
                pady=1,
                font=("Segoe UI", 7, "bold"),
            ).pack(side="right")

        if thumbs:
            thumb_wrap = tk.Frame(bubble, bg="#172554")
            thumb_wrap.pack(fill="x", pady=(6, 2))
            for idx_t, t_img in enumerate(thumbs[:4]):
                cell = tk.Frame(
                    thumb_wrap,
                    bg="#0f172a",
                    highlightbackground="#3b82f6",
                    highlightthickness=1,
                    padx=2,
                    pady=2,
                )
                cell.pack(side="left", padx=(0, 5))
                if t_img is not None:
                    tk.Label(cell, image=t_img, bg="#0f172a", bd=0).pack()
                else:
                    tk.Label(
                        cell,
                        text=f"Img {idx_t + 1}",
                        fg="#93c5fd",
                        bg="#0f172a",
                        padx=6,
                        pady=4,
                        font=("Segoe UI", 7, "bold"),
                    ).pack()
            if len(thumbs) > 4:
                tk.Label(
                    thumb_wrap,
                    text=f"+{len(thumbs) - 4}",
                    fg="#bfdbfe",
                    bg="#1e3a8a",
                    padx=5,
                    pady=2,
                    font=("Segoe UI", 7, "bold"),
                ).pack(side="left")

        body_txt = (prompt_text or "").strip()
        if not body_txt:
            n_imgs = len(thumbs) if thumbs else 0
            if n_imgs > 0:
                body_txt = f"Sent {n_imgs} {'screenshot' if n_imgs == 1 else 'screenshots'}"
            else:
                body_txt = (user_display or "Question sent").strip()

        u_lbl = tk.Label(
            bubble,
            text=body_txt,
            fg="#f8fafc" if prompt_text else "#dbeafe",
            bg="#172554",
            anchor="w",
            justify="left",
            wraplength=wrap_w,
            font=("Segoe UI", 9),
        )
        u_lbl.pack(fill="x", pady=(4, 0))
        self._chat_wrap_labels.append(u_lbl)
        return row

    def _render_chat_feed(self, scroll_to_bottom: bool = False):
        if not hasattr(self, "chat_list_frame"):
            return
        for child in self.chat_list_frame.winfo_children():
            child.destroy()
        self._chat_wrap_labels = []
        self._thinking_status_lbl = None

        wrap_w = max(180, self._chat_canvas_width - 86)

        if not self._is_license_active() and not self.solved_items and not self.pending_request:
            lock_card = tk.Frame(
                self.chat_list_frame,
                bg="#111827",
                padx=14,
                pady=16,
                highlightbackground="#334155",
                highlightthickness=1,
            )
            lock_card.pack(fill="x", padx=12, pady=18)
            tk.Label(
                lock_card,
                text="License Required",
                fg="#f8fafc",
                bg="#111827",
                font=("Segoe UI", 10, "bold"),
            ).pack(anchor="w")
            l_lbl = tk.Label(
                lock_card,
                text=self._locked_answer_notice,
                fg="#94a3b8",
                bg="#111827",
                anchor="w",
                justify="left",
                wraplength=wrap_w,
                font=("Segoe UI", 9),
            )
            l_lbl.pack(fill="x", pady=(6, 0))
            self._chat_wrap_labels.append(l_lbl)
            self._bind_chat_scroll(self.chat_list_frame)
            return

        if not self.solved_items and not self.pending_request:
            empty_card = tk.Frame(
                self.chat_list_frame,
                bg="#0f172a",
                padx=14,
                pady=18,
                highlightbackground="#1e293b",
                highlightthickness=1,
            )
            empty_card.pack(fill="x", padx=12, pady=18)
            tk.Label(
                empty_card,
                text="Ready for your next task",
                fg="#e2e8f0",
                bg="#0f172a",
                font=("Segoe UI", 10, "bold"),
            ).pack(anchor="w")
            e_lbl = tk.Label(
                empty_card,
                text="Take a screenshot, paste an image (Ctrl+V), or pin a Quiz PDF above — then click Send to Tasker.\n\nYour sent screenshots, live progress, and chronological answers will appear right here.",
                fg="#94a3b8",
                bg="#0f172a",
                anchor="w",
                justify="left",
                wraplength=wrap_w,
                font=("Segoe UI", 9),
            )
            e_lbl.pack(fill="x", pady=(6, 0))
            self._chat_wrap_labels.append(e_lbl)
            self._bind_chat_scroll(self.chat_list_frame)
            return

        # Chronological feed: oldest at top -> newest at bottom (modern chat style)
        for idx, item in enumerate(self.solved_items):
            self._render_user_bubble(
                self.chat_list_frame,
                q_id=item["id"],
                time_str=item["time"],
                prompt_text=item.get("prompt_text", ""),
                user_display=item.get("user_display", ""),
                thumbs=item.get("thumbs") or [],
                wrap_w=wrap_w,
            )

            is_active = idx == self.active_item_index and not self.is_sending
            card_bg = "#131c31" if is_active else "#111827"
            border_col = "#3b82f6" if is_active else "#1e293b"

            a_row = tk.Frame(self.chat_list_frame, bg="#0b1120")
            a_row.pack(fill="x", padx=(10, 22), pady=(0, 8))

            a_bubble = tk.Frame(
                a_row,
                bg=card_bg,
                padx=10,
                pady=8,
                highlightbackground=border_col,
                highlightthickness=1,
            )
            a_bubble.pack(fill="x")

            top_row = tk.Frame(a_bubble, bg=card_bg)
            top_row.pack(fill="x")

            tk.Label(
                top_row,
                text=f"Tasker · Q{item['id']}",
                bg="#2563eb" if is_active else "#1e293b",
                fg="#ffffff" if is_active else "#cbd5e1",
                padx=6,
                pady=1,
                font=("Segoe UI", 7, "bold"),
            ).pack(side="left")

            tk.Label(
                top_row,
                text=f" {item['time']}",
                fg="#64748b",
                bg=card_bg,
                font=("Segoe UI", 7),
            ).pack(side="left", padx=(3, 0))

            # Compact per-bubble actions (right side)
            tk.Button(
                top_row,
                text="Edit",
                command=lambda i=idx: self._select_solved_item(i, switch_to_answer=True),
                bg="#1e293b",
                fg="#93c5fd",
                activebackground="#334155",
                activeforeground="#ffffff",
                relief="flat",
                cursor="hand2",
                padx=6,
                pady=1,
                font=("Segoe UI", 7, "bold"),
            ).pack(side="right", padx=(4, 0))

            ans_text = (item.get("answer") or "").strip()
            if ans_text:
                tk.Button(
                    top_row,
                    text="Copy",
                    command=lambda t=ans_text, q=item["id"]: self._copy_text_to_clipboard(
                        t, f"Copied Q{q} answer to clipboard."
                    ),
                    bg="#1e293b",
                    fg="#e2e8f0",
                    activebackground="#334155",
                    activeforeground="#ffffff",
                    relief="flat",
                    cursor="hand2",
                    padx=6,
                    pady=1,
                    font=("Segoe UI", 7, "bold"),
                ).pack(side="right", padx=(4, 0))

            tk.Button(
                top_row,
                text="✓ In Typer" if is_active else "Use in Typer",
                command=lambda i=idx: self._use_item_in_typer(i),
                bg="#065f46" if is_active else "#1e293b",
                fg="#6ee7b7" if is_active else "#cbd5e1",
                activebackground="#047857" if is_active else "#334155",
                activeforeground="#ffffff",
                relief="flat",
                cursor="hand2",
                padx=7,
                pady=1,
                font=("Segoe UI", 7, "bold"),
            ).pack(side="right")

            det_q = " ".join((item.get("detected_question") or "").split())
            if det_q:
                if len(det_q) > 95:
                    det_q = det_q[:92].rstrip() + "..."
                dq_lbl = tk.Label(
                    a_bubble,
                    text=f"Q: {det_q}",
                    fg="#94a3b8",
                    bg=card_bg,
                    anchor="w",
                    justify="left",
                    wraplength=wrap_w,
                    font=("Segoe UI", 8, "italic"),
                )
                dq_lbl.pack(fill="x", pady=(4, 0))
                self._chat_wrap_labels.append(dq_lbl)

            links = item.get("extracted_links") or []
            if links:
                lnk_bar = tk.Frame(
                    a_bubble,
                    bg="#1e1b4b",
                    padx=8,
                    pady=4,
                    highlightbackground="#4f46e5",
                    highlightthickness=1,
                )
                lnk_bar.pack(fill="x", pady=(5, 0))
                fetched_n = sum(1 for l in links if l.get("status") == "fetched")
                first_title = (links[0].get("title") or links[0].get("url") or "Link").strip()
                if len(first_title) > 30:
                    first_title = first_title[:27].rstrip() + "..."
                tk.Label(
                    lnk_bar,
                    text=f"🔗 {len(links)} link ({fetched_n} read): {first_title}",
                    fg="#c7d2fe",
                    bg="#1e1b4b",
                    anchor="w",
                    font=("Segoe UI", 7, "bold"),
                ).pack(side="left", fill="x", expand=True)
                tk.Button(
                    lnk_bar,
                    text="View",
                    command=lambda i=idx: self._open_links_for_item(i),
                    bg="#3730a3",
                    fg="#e0e7ff",
                    relief="flat",
                    cursor="hand2",
                    padx=6,
                    pady=1,
                    font=("Segoe UI", 7, "bold"),
                ).pack(side="right")

            choice = (item.get("selected_choice") or "").strip()
            if choice:
                ch_box = tk.Frame(
                    a_bubble,
                    bg="#064e3b",
                    padx=8,
                    pady=6,
                    highlightbackground="#10b981",
                    highlightthickness=1,
                )
                ch_box.pack(fill="x", pady=(6, 0))
                ch_hdr = tk.Frame(ch_box, bg="#064e3b")
                ch_hdr.pack(fill="x")
                tk.Label(
                    ch_hdr,
                    text="SELECT THIS OPTION ON SCREEN",
                    fg="#6ee7b7",
                    bg="#064e3b",
                    font=("Segoe UI", 7, "bold"),
                ).pack(side="left")
                tk.Button(
                    ch_hdr,
                    text="Copy Choice",
                    command=lambda c=choice, q=item["id"]: self._copy_text_to_clipboard(
                        c, f"Copied Q{q} choice to clipboard."
                    ),
                    bg="#047857",
                    fg="#ecfdf5",
                    activebackground="#059669",
                    relief="flat",
                    cursor="hand2",
                    padx=6,
                    pady=1,
                    font=("Segoe UI", 7, "bold"),
                ).pack(side="right")
                ch_lbl = tk.Label(
                    ch_box,
                    text=self._format_choice_display(choice),
                    fg="#ffffff",
                    bg="#064e3b",
                    anchor="w",
                    justify="left",
                    wraplength=max(160, wrap_w - 20),
                    font=("Segoe UI", 9, "bold"),
                )
                ch_lbl.pack(fill="x", pady=(4, 0))
                self._chat_wrap_labels.append(ch_lbl)

            if ans_text:
                ans_lbl = tk.Label(
                    a_bubble,
                    text=ans_text,
                    fg="#f8fafc",
                    bg=card_bg,
                    anchor="w",
                    justify="left",
                    wraplength=wrap_w,
                    font=("Segoe UI", 10),
                )
                ans_lbl.pack(fill="x", pady=(6, 0))
                self._chat_wrap_labels.append(ans_lbl)

        # Live pending user message + Tasker Thinking / Error bubble at the bottom
        if self.pending_request:
            p = self.pending_request
            err_msg = p.get("error")
            self._render_user_bubble(
                self.chat_list_frame,
                q_id=p["id"],
                time_str=p["time"],
                prompt_text=p.get("prompt_text", ""),
                user_display=p.get("user_display", ""),
                thumbs=p.get("thumbs") or [],
                wrap_w=wrap_w,
                status_tag="Failed" if err_msg else "Sent",
            )

            p_row = tk.Frame(self.chat_list_frame, bg="#0b1120")
            p_row.pack(fill="x", padx=(10, 22), pady=(0, 8))

            if err_msg:
                err_bubble = tk.Frame(
                    p_row,
                    bg="#450a0a",
                    padx=10,
                    pady=8,
                    highlightbackground="#dc2626",
                    highlightthickness=1,
                )
                err_bubble.pack(fill="x")
                eh = tk.Frame(err_bubble, bg="#450a0a")
                eh.pack(fill="x")
                tk.Label(
                    eh,
                    text=f"Tasker · Q{p['id']} Error",
                    fg="#fecaca",
                    bg="#7f1d1d",
                    padx=6,
                    pady=1,
                    font=("Segoe UI", 7, "bold"),
                ).pack(side="left")
                tk.Button(
                    eh,
                    text="Dismiss",
                    command=self._dismiss_pending_error,
                    bg="#7f1d1d",
                    fg="#fecaca",
                    relief="flat",
                    cursor="hand2",
                    padx=6,
                    pady=1,
                    font=("Segoe UI", 7, "bold"),
                ).pack(side="right")
                err_lbl = tk.Label(
                    err_bubble,
                    text=err_msg,
                    fg="#fecaca",
                    bg="#450a0a",
                    anchor="w",
                    justify="left",
                    wraplength=wrap_w,
                    font=("Segoe UI", 9),
                )
                err_lbl.pack(fill="x", pady=(5, 0))
                self._chat_wrap_labels.append(err_lbl)
            else:
                think_bubble = tk.Frame(
                    p_row,
                    bg="#0f1d35",
                    padx=10,
                    pady=9,
                    highlightbackground="#38bdf8",
                    highlightthickness=1,
                )
                think_bubble.pack(fill="x")
                th = tk.Frame(think_bubble, bg="#0f1d35")
                th.pack(fill="x")
                tk.Label(
                    th,
                    text=f"Tasker · Q{p['id']}",
                    bg="#0284c7",
                    fg="#ffffff",
                    padx=6,
                    pady=1,
                    font=("Segoe UI", 7, "bold"),
                ).pack(side="left")
                tk.Label(
                    th,
                    text="Working...",
                    fg="#38bdf8",
                    bg="#0f1d35",
                    font=("Segoe UI", 7, "bold"),
                ).pack(side="right")
                elapsed = max(0, int(time.monotonic() - p.get("started_at", time.monotonic())))
                dots = "." * max(1, self._thinking_dots)
                t_lbl = tk.Label(
                    think_bubble,
                    text=f"Analyzing your input & crafting Q{p['id']}{dots} ({elapsed}s)",
                    fg="#bae6fd",
                    bg="#0f1d35",
                    anchor="w",
                    justify="left",
                    wraplength=wrap_w,
                    font=("Segoe UI", 9),
                )
                t_lbl.pack(fill="x", pady=(5, 0))
                self._thinking_status_lbl = t_lbl
                self._chat_wrap_labels.append(t_lbl)

        tk.Frame(self.chat_list_frame, bg="#0b1120", height=10).pack(fill="x")
        self._bind_chat_scroll(self.chat_list_frame)
        if scroll_to_bottom:
            self.root.after(20, self._scroll_chat_to_bottom)

    def _update_answer_char_count(self):
        txt = self.answer_box.get("1.0", "end").strip()
        self.answer_len_var.set(f"{len(txt)} chars")

    def _copy_humanized_answer(self):
        if not self._require_verified_license():
            return
        txt = self.answer_box.get("1.0", "end").strip()
        if not txt:
            return
        self.root.clipboard_clear()
        self.root.clipboard_append(txt)
        self.status_var.set("Copied humanized explanation/answer to clipboard.")

    def _copy_first_extracted_url(self):
        if not self._require_verified_license():
            return
        if not (0 <= self.active_item_index < len(self.solved_items)):
            return
        links = self.solved_items[self.active_item_index].get("extracted_links") or []
        if not links:
            return
        url = (links[0].get("url") or "").strip()
        if url:
            self.root.clipboard_clear()
            self.root.clipboard_append(url)
            self.status_var.set("Copied extracted link URL to clipboard.")

    def _open_links_viewer(self):
        if not self._require_verified_license():
            return
        if not (0 <= self.active_item_index < len(self.solved_items)):
            return
        item = self.solved_items[self.active_item_index]
        links = item.get("extracted_links") or []
        if not links:
            return

        win = tk.Toplevel(self.root)
        win.title(f"Extracted Link Content — Q{item['id']}")
        win.attributes("-topmost", True)
        win.configure(bg="#0b1120")
        win.geometry("560x480+110+90")
        win.minsize(420, 320)

        top = tk.Frame(win, bg="#0b1120", padx=12, pady=10)
        top.pack(fill="x")
        tk.Label(
            top,
            text=f"Extracted Links for Q{item['id']} ({len(links)})",
            fg="#f8fafc",
            bg="#0b1120",
            font=("Segoe UI", 10, "bold"),
        ).pack(side="left")
        tk.Button(
            top,
            text="Close",
            command=win.destroy,
            bg="#1e293b",
            fg="#e2e8f0",
            relief="flat",
            cursor="hand2",
            padx=10,
            pady=3,
            font=("Segoe UI", 8, "bold"),
        ).pack(side="right")

        body_wrap = tk.Frame(win, bg="#0f172a", padx=10, pady=8)
        body_wrap.pack(fill="both", expand=True, padx=12, pady=(0, 12))

        scroll = ttk.Scrollbar(body_wrap, orient="vertical", style="Tasker.Vertical.TScrollbar")
        viewer = tk.Text(
            body_wrap,
            wrap="word",
            bg="#0f172a",
            fg="#e2e8f0",
            relief="flat",
            padx=10,
            pady=8,
            font=("Consolas", 9),
            yscrollcommand=scroll.set,
        )
        scroll.config(command=viewer.yview)
        scroll.pack(side="right", fill="y")
        viewer.pack(side="left", fill="both", expand=True)

        viewer.tag_configure("hdr", foreground="#818cf8", font=("Segoe UI", 9, "bold"))
        viewer.tag_configure("url", foreground="#38bdf8", font=("Segoe UI", 8))
        viewer.tag_configure("warn", foreground="#fcd34d", font=("Segoe UI", 8, "italic"))
        viewer.tag_configure("txt", foreground="#f1f5f9", font=("Consolas", 9))

        for i, lnk in enumerate(links):
            title = (lnk.get("title") or f"Link {i + 1}").strip()
            url = (lnk.get("url") or "").strip()
            status = lnk.get("status", "failed")
            content = (lnk.get("content") or "").strip()
            note = (lnk.get("note") or "").strip()
            viewer.insert("end", f"Link {i + 1}: {title}\n", "hdr")
            viewer.insert("end", f"{url}\n", "url")
            if status == "fetched" and content:
                viewer.insert("end", f"Status: Read ({len(content)} chars)\n\n", "url")
                viewer.insert("end", f"{content}\n\n", "txt")
            else:
                viewer.insert("end", f"Notice: {note or 'Could not fetch link content.'}\n\n", "warn")
            if i < len(links) - 1:
                viewer.insert("end", "-" * 60 + "\n\n", "url")
        viewer.config(state="disabled")

    def _on_choice_mousewheel(self, event):
        try:
            delta = self._scroll_units_from_event(event)
            if delta != 0:
                self.choice_text.yview_scroll(delta, "units")
        except Exception:
            pass
        return "break"

    def _toggle_choice_expand(self):
        self.choice_expanded = not self.choice_expanded
        self._set_choice_text(self.selected_choice_var.get().strip())

    def _set_choice_text(self, raw_choice: str):
        clean = (raw_choice or "").strip()
        self.selected_choice_var.set(clean)
        if not hasattr(self, "choice_text"):
            return
        # Put multi-question pipe-separated items ("1. ... | 2. ...") onto clean separate lines
        if " | " in clean:
            parts = [p.strip() for p in clean.split(" | ") if p.strip()]
            display_text = "\n".join(parts)
        else:
            display_text = clean

        # Estimate visual lines so compact view stays bounded (2-6 lines) and never hides the answer box
        est_lines = 0
        for line in display_text.splitlines() or [""]:
            est_lines += max(1, (len(line) + 52) // 53)
        max_h = 13 if self.choice_expanded else 6
        target_h = max(2, min(max_h, est_lines))

        self.choice_text.config(state="normal", height=target_h)
        self.choice_text.delete("1.0", "end")
        self.choice_text.insert("1.0", display_text)
        self.choice_text.yview_moveto(0.0)
        self.choice_text.config(state="disabled")

        if hasattr(self, "choice_expand_btn"):
            if est_lines > 6:
                self.choice_expand_btn.config(
                    text="Compact" if self.choice_expanded else "Expand"
                )
                if not self.choice_expand_btn.winfo_ismapped():
                    self.choice_expand_btn.pack(side="right", padx=(0, 5))
            else:
                self.choice_expand_btn.pack_forget()

    def _copy_selected_choice(self):
        if not self._require_verified_license():
            return
        choice = self.selected_choice_var.get().strip()
        if not choice:
            return
        self.root.clipboard_clear()
        self.root.clipboard_append(choice)
        preview = choice if len(choice) <= 80 else choice[:77] + "..."
        self.status_var.set(f"Copied choice: {preview}")

    def _on_prompt_enter(self, event):
        if event.state & 0x1:  # Shift held -> allow newline
            return None
        self.send_chat_message()
        return "break"

    def prompt_server_url(self):
        entered = simpledialog.askstring(
            "Tasker Server URL",
            "Paste your published Tasker app URL (e.g. https://georesumes.com):",
            initialvalue=self.server_url,
            parent=self.root,
        )
        if entered and entered.strip():
            cleaned = entered.strip().rstrip("/")
            if cleaned.startswith("http://") or cleaned.startswith("https://"):
                self.server_url = cleaned
                save_server_url_locally(cleaned)
                self.status_var.set(f"Server URL saved: {cleaned}")
                if self.license_key:
                    threading.Thread(target=self._verify_license, args=(True,), daemon=True).start()
            else:
                self.status_var.set("Server URL must start with https:// or http://")

    def prompt_license_key(self):
        entered = simpledialog.askstring(
            "Activate Tasker v1",
            "Paste your FULL Tasker v1 License Key (from georesumes.com/admin or your checkout receipt, starting with TSK-):",
            initialvalue=self.license_key,
            parent=self.root,
        )
        if entered and entered.strip():
            cleaned = entered.strip().strip('"').strip("'").replace(" ", "")
            if "•" in cleaned or "*" in cleaned:
                messagebox.showerror(
                    "Masked Key Hint Detected",
                    "You pasted the masked key hint (with dots) instead of the full License Key.\n\n"
                    "Copy the full TSK-... key shown when you generate or purchase a pass.",
                    parent=self.root,
                )
                return
            self.license_key = cleaned
            self.license_verified = False
            self.license_expires_at = None
            save_license_locally(self.license_key)
            self._apply_lock_state()
            self._set_license_badge("Verifying...", "#1e293b", "#cbd5e1")
            self.status_var.set("Verifying license key...")
            threading.Thread(target=self._verify_license, args=(True,), daemon=True).start()

    def _decode_json_response(self, raw_body: str):
        stripped = raw_body.lstrip()
        if not stripped or stripped.startswith("<"):
            raise ValueError(
                "This server URL is a private preview requiring browser sign-in. "
                "Click 'Server' above and enter https://georesumes.com."
            )
        return json.loads(raw_body)

    def _on_license_verified_ok(self, plan: str, left, expires_iso):
        self.license_verified = True
        self.license_remaining_quota = left if isinstance(left, int) else 0
        parsed_exp = None
        if isinstance(expires_iso, str) and expires_iso.strip():
            try:
                parsed_exp = datetime.fromisoformat(expires_iso.strip().replace("Z", "+00:00"))
            except Exception:
                parsed_exp = None
        self.license_expires_at = parsed_exp
        self._set_quota_badge(left)
        self._apply_lock_state()
        self.status_var.set(f"{plan} active ({left} solves remaining)")

    def _on_license_invalid(self, badge_text: str, badge_bg: str, badge_fg: str, status_msg: str):
        self.license_verified = False
        self.license_expires_at = None
        self._set_license_badge(badge_text, badge_bg, badge_fg)
        self._apply_lock_state()
        self.status_var.set(status_msg)

    def _verify_license(self, show_popup_on_error: bool = False):
        req = urllib.request.Request(
            f"{self.server_url}/api/desktop/verify",
            headers={
                "Authorization": f"Bearer {self.license_key}",
                "X-Tasker-Device": self.device_id,
                "X-Tasker-Device-Label": self.device_label,
                "X-Cadence-Device": self.device_id,
                "X-Cadence-Device-Label": self.device_label,
            },
            method="GET",
        )
        try:
            with urllib.request.urlopen(req, timeout=15, context=_SSL_CONTEXT) as resp:
                raw_body = resp.read().decode("utf-8", errors="ignore")
                data = self._decode_json_response(raw_body)
                if not data.get("valid"):
                    raise ValueError("Server did not confirm an active license.")
                plan = data.get("planName", "Subscriber")
                left = data.get("remainingQuota", "?")
                expires_iso = data.get("expiresAt")
                self.root.after(0, lambda p=plan, q=left, e=expires_iso: self._on_license_verified_ok(p, q, e))
        except urllib.error.HTTPError as err:
            body = err.read().decode("utf-8", errors="ignore")
            try:
                msg = json.loads(body).get("error", f"HTTP {err.code}")
            except Exception:
                msg = f"HTTP {err.code}"
            self.root.after(
                0,
                lambda m=msg: self._on_license_invalid("Invalid Key", "#7f1d1d", "#fecaca", f"License error: {m}"),
            )
            if show_popup_on_error:
                self.root.after(
                    0,
                    lambda m=msg: messagebox.showerror(
                        "License Verification Failed",
                        f"{m}\n\nServer: {self.server_url}\n"
                        "Make sure you created an active key in georesumes.com/admin and pasted the full TSK-... string.",
                        parent=self.root,
                    ),
                )
        except ValueError as exc:
            self.root.after(
                0,
                lambda m=str(exc): self._on_license_invalid("Server URL Error", "#7f1d1d", "#fecaca", m),
            )
            if show_popup_on_error:
                self.root.after(0, lambda m=str(exc): messagebox.showerror("Server Error", m, parent=self.root))
        except Exception as exc:
            self.root.after(
                0,
                lambda e=str(exc): self._on_license_invalid("Offline", "#78350f", "#fde68a", f"Connection error: {e}"),
            )
            if show_popup_on_error:
                self.root.after(0, lambda e=str(exc): messagebox.showerror("Connection Error", e, parent=self.root))

    def clear_attachments(self):
        self.attached_images.clear()
        self._refresh_attachments_ui()
        self.status_var.set("Cleared attached screenshots.")

    def upload_quiz_pdf(self):
        if self.is_uploading_pdf:
            return
        if not self._require_verified_license():
            return
        file_path = filedialog.askopenfilename(
            title="Select Quiz Instructions / Rubric PDF",
            filetypes=[
                ("Quiz Guides", "*.pdf *.txt *.md *.csv"),
                ("PDF Documents", "*.pdf"),
                ("Text Files", "*.txt *.md *.csv"),
                ("All Files", "*.*"),
            ],
            parent=self.root,
        )
        if not file_path:
            return
        try:
            size_bytes = os.path.getsize(file_path)
            if size_bytes > 15 * 1024 * 1024:
                self._show_error_banner("File is larger than 15 MB. Please upload a smaller Quiz PDF.")
                return
            if size_bytes == 0:
                self._show_error_banner("Selected file is empty.")
                return
        except Exception as exc:
            self._show_error_banner(f"Could not read file: {exc}")
            return

        self._hide_error_banner()
        self.is_uploading_pdf = True
        if hasattr(self, "quiz_pdf_btn"):
            self.quiz_pdf_btn.config(state="disabled", text="Indexing...")
        short_name = os.path.basename(file_path)
        self.status_var.set(f"Indexing Quiz Guide '{short_name}' (1-10p free, 11-40p 1 cr, 41-120p 2 cr)...")

        threading.Thread(
            target=self._upload_quiz_pdf_worker,
            args=(file_path,),
            daemon=True,
        ).start()

    def _upload_quiz_pdf_worker(self, file_path: str):
        try:
            file_name = os.path.basename(file_path)
            lower = file_name.lower()
            mime = (
                "application/pdf"
                if lower.endswith(".pdf")
                else "text/markdown"
                if lower.endswith(".md")
                else "text/csv"
                if lower.endswith(".csv")
                else "text/plain"
            )
            with open(file_path, "rb") as fh:
                raw_bytes = fh.read()
            b64 = base64.b64encode(raw_bytes).decode("ascii")
            payload = json.dumps({
                "fileName": file_name,
                "mimeType": mime,
                "base64": b64,
            }).encode("utf-8")

            req = urllib.request.Request(
                f"{self.server_url}/api/tasker/context",
                data=payload,
                headers={
                    "Content-Type": "application/json",
                    "Authorization": f"Bearer {self.license_key}",
                    "X-Tasker-Device": self.device_id,
                    "X-Tasker-Device-Label": self.device_label,
                    "X-Cadence-Device": self.device_id,
                    "X-Cadence-Device-Label": self.device_label,
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=75, context=_SSL_CONTEXT) as resp:
                raw_body = resp.read().decode("utf-8", errors="ignore")
                data = json.loads(raw_body)
            self.root.after(0, lambda d=data: self._on_quiz_pdf_uploaded(d))
        except urllib.error.HTTPError as err:
            raw_err = err.read().decode("utf-8", errors="ignore")
            try:
                msg = json.loads(raw_err).get("error") or f"HTTP {err.code}"
            except Exception:
                msg = f"HTTP {err.code}: {raw_err[:140]}"
            self.root.after(0, lambda m=msg: self._on_quiz_pdf_error(m))
        except Exception as exc:
            self.root.after(0, lambda m=str(exc): self._on_quiz_pdf_error(f"PDF upload failed: {m}"))

    def _on_quiz_pdf_uploaded(self, data: dict):
        self.is_uploading_pdf = False
        if hasattr(self, "quiz_pdf_btn"):
            self.quiz_pdf_btn.config(state="normal", text="Quiz PDF")

        self.quiz_context_id = data.get("contextId")
        self.quiz_context_info = data
        fname = str(data.get("fileName") or "Quiz_Guide.pdf")
        if len(fname) > 30:
            fname = fname[:27] + "..."
        pages = int(data.get("pageCount") or 1)
        cost = int(data.get("creditCost") or 0)
        remaining = data.get("remainingQuota")
        if isinstance(remaining, int):
            self.license_remaining_quota = remaining
            self._set_quota_badge(remaining)

        self.quiz_pdf_summary_var.set(f"PDF Guide: {fname} ({pages}p · Active)")
        if not self.quiz_pdf_banner.winfo_ismapped():
            anchor = self._active_workspace_frame()
            self.quiz_pdf_banner.pack(side="top", fill="x", pady=(0, 6), before=anchor)

        cost_note = "Free (0 credits)" if cost == 0 else f"{cost} {'credit' if cost == 1 else 'credits'} used"
        self.status_var.set(f"Pinned Quiz Guide ({pages} pages · {cost_note}). Every question now follows it.")

    def _on_quiz_pdf_error(self, msg: str):
        self.is_uploading_pdf = False
        if hasattr(self, "quiz_pdf_btn"):
            self.quiz_pdf_btn.config(state="normal", text="Quiz PDF")
        self._show_error_banner(msg)
        self.status_var.set(msg)

    def clear_quiz_pdf(self):
        old_id = self.quiz_context_id
        self.quiz_context_id = None
        self.quiz_context_info = None
        self.quiz_pdf_summary_var.set("")
        if hasattr(self, "quiz_pdf_banner"):
            self.quiz_pdf_banner.pack_forget()
        self.status_var.set("Cleared pinned Quiz Guide PDF.")
        if old_id and self.license_key:
            def _delete_remote():
                try:
                    req = urllib.request.Request(
                        f"{self.server_url}/api/tasker/context/{old_id}",
                        headers={"Authorization": f"Bearer {self.license_key}"},
                        method="DELETE",
                    )
                    urllib.request.urlopen(req, timeout=10, context=_SSL_CONTEXT).read()
                except Exception:
                    pass
            threading.Thread(target=_delete_remote, daemon=True).start()

    def clear_chat(self):
        self.stop_typing_action(silent=True)
        self._stop_thinking_timer()
        self.typing_source_text = ""
        self.typing_cursor = 0
        self.attached_images.clear()
        self.conversation_history.clear()
        self.solved_items.clear()
        self.pending_request = None
        self.active_item_index = -1
        self._refresh_attachments_ui()
        self._hide_error_banner()
        self._set_choice_text("")
        self.choice_banner.pack_forget()
        self.links_summary_var.set("")
        self.links_banner.pack_forget()
        self.context_summary_var.set("Fresh session started. Capture a screenshot or type below.")
        if self._is_license_active():
            self.answer_box.config(state="normal")
            self.answer_box.delete("1.0", "end")
            self._update_answer_char_count()
            self.prompt_input.config(state="normal")
            self.prompt_input.delete("1.0", "end")
            self._has_placeholder = False
            self._show_prompt_placeholder()
        else:
            self._apply_lock_state()
        self._update_nav_bar()
        self._render_chat_feed(scroll_to_bottom=False)
        self._switch_tab("chat")
        self._refresh_typer_buttons()
        self.status_var.set("Started a fresh session.")

    def _remove_attachment(self, index: int):
        if 0 <= index < len(self.attached_images):
            self.attached_images.pop(index)
            self._refresh_attachments_ui()

    def _refresh_attachments_ui(self):
        for widget in self.thumb_row.winfo_children():
            widget.destroy()

        count = len(self.attached_images)
        if count == 0:
            self.thumb_row.pack_forget()
            self.clear_attach_btn.pack_forget()
            self.attach_count_label.config(
                text="Question Composer — no screenshots attached",
                fg="#94a3b8",
            )
            return

        self.attach_count_label.config(
            text=f"Attached screenshots ({count}/6) — ready to Send",
            fg="#93c5fd",
        )
        self.clear_attach_btn.pack(side="right", padx=(4, 0))
        self.thumb_row.pack(fill="x", pady=(4, 0))

        for idx, item in enumerate(self.attached_images):
            card = tk.Frame(self.thumb_row, bg="#1e293b", padx=4, pady=3)
            card.pack(side="left", padx=(0, 6))

            if item.get("thumb") is not None:
                lbl = tk.Label(card, image=item["thumb"], bg="#1e293b")
                lbl.image = item["thumb"]
                lbl.pack(side="left", padx=(0, 4))

            tk.Label(
                card,
                text=f"Img {idx + 1}",
                fg="#e2e8f0",
                bg="#1e293b",
                font=("Segoe UI", 8),
            ).pack(side="left")

            tk.Button(
                card,
                text="×",
                command=lambda i=idx: self._remove_attachment(i),
                bg="#334155",
                fg="#f8fafc",
                relief="flat",
                padx=4,
                pady=0,
                font=("Segoe UI", 8, "bold"),
            ).pack(side="left", padx=(5, 0))

    def _add_cropped_attachment(self, cropped_img: Image.Image):
        if len(self.attached_images) >= 6:
            self.status_var.set("Maximum 6 screenshots attached per message.")
            return
        thumb = None
        if HAS_IMAGETK and ImageTk is not None:
            try:
                thumb_copy = cropped_img.convert("RGB")
                thumb_copy.thumbnail((int(60 * self.dpi_scale), int(38 * self.dpi_scale)))
                thumb = ImageTk.PhotoImage(thumb_copy, master=self.root)
            except Exception:
                thumb = None

        self.attached_images.append({"image": cropped_img, "thumb": thumb})
        self._refresh_attachments_ui()
        count = len(self.attached_images)
        self.status_var.set(
            f"Loaded screenshot {count} into chat. Add instructions or more screenshots, then click Send."
        )

    def _on_paste_shortcut(self, _event=None):
        if not self._is_license_active():
            self._require_verified_license()
            return "break"
        try:
            clip = ImageGrab.grabclipboard()
        except Exception:
            clip = None
        if isinstance(clip, Image.Image):
            self._open_visual_crop_editor(clip.convert("RGB"))
            return "break"
        if isinstance(clip, list) and clip:
            first_path = clip[0]
            if isinstance(first_path, str) and os.path.isfile(first_path):
                try:
                    img = Image.open(first_path).convert("RGB")
                    self._open_visual_crop_editor(img)
                    return "break"
                except Exception:
                    pass
        return None

    def load_image_file(self):
        if not self._require_verified_license():
            return
        path = filedialog.askopenfilename(
            parent=self.root,
            title="Select a Screenshot to Load",
            filetypes=[
                ("Image files", "*.png *.jpg *.jpeg *.webp *.bmp"),
                ("All files", "*.*"),
            ],
        )
        if not path:
            return
        try:
            img = Image.open(path).convert("RGB")
            self._open_visual_crop_editor(img)
        except Exception as exc:
            self.status_var.set(f"Could not open image: {exc}")

    def _open_mac_privacy_pane(self, pane_key: str):
        if not IS_MAC:
            return
        allowed = {
            "screen": "x-apple.systempreferences:com.apple.preference.security?Privacy_ScreenCapture",
            "accessibility": "x-apple.systempreferences:com.apple.preference.security?Privacy_Accessibility",
        }
        target = allowed.get(pane_key)
        if not target:
            return
        try:
            subprocess.Popen(["open", target])
        except Exception:
            pass

    def show_mac_permissions_dialog(self, note: str = ""):
        win = tk.Toplevel(self.root)
        win.title("macOS Permissions Setup")
        win.attributes("-topmost", True)
        win.configure(bg="#0b1120")
        win.geometry("450x335+120+100")

        tk.Label(
            win,
            text="macOS Permissions for Tasker v1",
            fg="#f8fafc",
            bg="#0b1120",
            font=(UI_FONT, 11, "bold"),
        ).pack(anchor="w", padx=16, pady=(14, 4))

        intro = note or "macOS requires two one-time privacy toggles for desktop capture and Click-to-Type:"
        tk.Label(
            win,
            text=intro,
            fg="#cbd5e1",
            bg="#0b1120",
            justify="left",
            wraplength=415,
            font=(UI_FONT, 9),
        ).pack(anchor="w", padx=16, pady=(0, 10))

        steps = (
            "1. Drag TaskerOverlay into Applications first (don't run from inside the DMG).\n"
            "2. Screen Recording — lets Take Screenshot capture questions on your screen.\n"
            "3. Accessibility — lets Arm Click-to-Type type naturally into your target box.\n\n"
            "After updating the app, toggle TaskerOverlay OFF then ON again in Accessibility."
        )
        tk.Label(
            win,
            text=steps,
            fg="#94a3b8",
            bg="#111827",
            justify="left",
            wraplength=375,
            padx=10,
            pady=10,
            font=(UI_FONT, 8),
        ).pack(fill="x", padx=16, pady=(0, 12))

        btns = tk.Frame(win, bg="#0b1120")
        btns.pack(fill="x", padx=16, pady=(0, 14))

        tk.Button(
            btns,
            text="Open Screen Recording",
            command=lambda: self._open_mac_privacy_pane("screen"),
            bg="#2563eb",
            fg="#ffffff",
            activebackground="#1d4ed8",
            relief="flat",
            padx=10,
            pady=6,
            font=(UI_FONT, 8, "bold"),
        ).pack(side="left", padx=(0, 8))

        tk.Button(
            btns,
            text="Open Accessibility",
            command=lambda: self._open_mac_privacy_pane("accessibility"),
            bg="#059669",
            fg="#ffffff",
            activebackground="#047857",
            relief="flat",
            padx=10,
            pady=6,
            font=(UI_FONT, 8, "bold"),
        ).pack(side="left")

        tk.Button(
            btns,
            text="Done",
            command=win.destroy,
            bg="#1e293b",
            fg="#e2e8f0",
            activebackground="#334155",
            relief="flat",
            padx=10,
            pady=6,
            font=(UI_FONT, 8, "bold"),
        ).pack(side="right")

    def start_screen_capture(self):
        if not self._require_verified_license():
            return

        saved_geo = self.root.geometry()
        self.root.withdraw()
        self.root.update_idletasks()
        time.sleep(0.32 if IS_MAC else 0.28)

        full_img = None
        capture_error = None
        try:
            with mss.mss() as sct:
                monitor = sct.monitors[1]
                raw = sct.grab(monitor)
                full_img = Image.frombytes("RGB", raw.size, raw.bgra, "raw", "BGRX")
        except Exception as exc:
            capture_error = exc
            if IS_MAC:
                tmp_png = None
                try:
                    fd, tmp_png = tempfile.mkstemp(prefix="tasker_snap_", suffix=".png")
                    os.close(fd)
                    subprocess.run(
                        ["screencapture", "-x", "-t", "png", tmp_png],
                        check=True,
                        timeout=6,
                    )
                    if os.path.exists(tmp_png) and os.path.getsize(tmp_png) > 0:
                        with Image.open(tmp_png) as loaded:
                            full_img = loaded.convert("RGB")
                        capture_error = None
                except Exception as mac_exc:
                    capture_error = mac_exc
                finally:
                    if tmp_png and os.path.exists(tmp_png):
                        try:
                            os.unlink(tmp_png)
                        except OSError:
                            pass

        self.root.deiconify()
        self.root.geometry(saved_geo)
        self.root.attributes("-topmost", True)

        if full_img is None:
            if IS_MAC:
                self.status_var.set("Screen Recording permission needed on macOS. Click 'Mac Setup' above.")
                self.show_mac_permissions_dialog(
                    "macOS blocked screen capture. Enable Screen Recording for Tasker v1, then reopen the app:"
                )
            else:
                self._show_error_banner(f"Could not capture screen: {capture_error}")
            return

        self._open_visual_crop_editor(full_img)

    def _open_visual_crop_editor(self, full_img: Image.Image):
        if not HAS_IMAGETK or ImageTk is None:
            self._add_cropped_attachment(full_img)
            return

        crop_win = tk.Toplevel(self.root)
        crop_win.title("Crop or Attach Screenshot")
        crop_win.attributes("-topmost", True)
        crop_win.configure(bg="#020617")

        screen_w = self.root.winfo_screenwidth()
        screen_h = self.root.winfo_screenheight()
        max_w = max(int(640 * self.dpi_scale), int(screen_w * 0.80))
        max_h = max(int(400 * self.dpi_scale), int(screen_h * 0.72))

        ratio = min(max_w / float(full_img.width), max_h / float(full_img.height), 1.0)
        preview_w = max(240, int(round(full_img.width * ratio)))
        preview_h = max(160, int(round(full_img.height * ratio)))

        min_win_w = max(preview_w + 24, int(680 * self.dpi_scale))
        crop_win.minsize(min_win_w, preview_h + int(90 * self.dpi_scale))

        resized = full_img.resize((preview_w, preview_h), Image.Resampling.LANCZOS)
        photo = ImageTk.PhotoImage(resized, master=crop_win)
        crop_win._photo_ref = photo

        toolbar = tk.Frame(crop_win, bg="#0f172a", padx=12, pady=8)
        toolbar.pack(fill="x")

        btn_box = tk.Frame(toolbar, bg="#0f172a")
        btn_box.pack(side="right", padx=(12, 0))

        tk.Label(
            toolbar,
            text="Drag a box to crop, or click Attach Full Screen to load as-is",
            fg="#e2e8f0",
            bg="#0f172a",
            anchor="w",
            font=("Segoe UI", 9),
        ).pack(side="left", fill="x", expand=True)

        state = {"x1": 0, "y1": 0, "x2": 0, "y2": 0, "rect": None, "has_box": False}

        canvas = tk.Canvas(
            crop_win,
            width=preview_w,
            height=preview_h,
            bg="#020617",
            highlightthickness=1,
            highlightbackground="#334155",
            cursor="cross",
        )
        canvas.pack(padx=10, pady=10)
        canvas.create_image(0, 0, anchor="nw", image=photo)

        def reset_selection():
            if state["rect"] is not None:
                canvas.delete(state["rect"])
            state["rect"] = None
            state["has_box"] = False
            attach_crop_btn.config(state="disabled", bg="#1e293b", fg="#64748b")

        def attach_result(use_crop: bool):
            try:
                result_img = full_img
                if use_crop and state["has_box"]:
                    cx1 = max(0, min(preview_w, min(state["x1"], state["x2"])))
                    cy1 = max(0, min(preview_h, min(state["y1"], state["y2"])))
                    cx2 = max(0, min(preview_w, max(state["x1"], state["x2"])))
                    cy2 = max(0, min(preview_h, max(state["y1"], state["y2"])))
                    if cx2 - cx1 >= 12 and cy2 - cy1 >= 12:
                        sx = full_img.width / float(preview_w)
                        sy = full_img.height / float(preview_h)
                        px1 = max(0, min(full_img.width - 1, int(round(cx1 * sx))))
                        py1 = max(0, min(full_img.height - 1, int(round(cy1 * sy))))
                        px2 = max(px1 + 10, min(full_img.width, int(round(cx2 * sx))))
                        py2 = max(py1 + 10, min(full_img.height, int(round(cy2 * sy))))
                        result_img = full_img.crop((px1, py1, px2, py2))
                crop_win.destroy()
                self._add_cropped_attachment(result_img)
            except Exception as exc:
                try:
                    crop_win.destroy()
                except Exception:
                    pass
                self.status_var.set(f"Could not attach screenshot: {exc}")

        tk.Button(
            btn_box,
            text="Cancel",
            command=crop_win.destroy,
            bg="#1e293b",
            fg="#cbd5e1",
            relief="flat",
            padx=10,
            pady=4,
            font=("Segoe UI", 8),
        ).pack(side="right")

        tk.Button(
            btn_box,
            text="Clear Crop",
            command=reset_selection,
            bg="#1e293b",
            fg="#cbd5e1",
            relief="flat",
            padx=10,
            pady=4,
            font=("Segoe UI", 8),
        ).pack(side="right", padx=(0, 6))

        tk.Button(
            btn_box,
            text="Attach Full Screen",
            command=lambda: attach_result(False),
            bg="#334155",
            fg="#f8fafc",
            relief="flat",
            padx=10,
            pady=4,
            font=("Segoe UI", 8, "bold"),
        ).pack(side="right", padx=(0, 6))

        attach_crop_btn = tk.Button(
            btn_box,
            text="Attach Crop",
            command=lambda: attach_result(True),
            state="disabled",
            bg="#1e293b",
            fg="#64748b",
            relief="flat",
            padx=12,
            pady=4,
            font=("Segoe UI", 9, "bold"),
        )
        attach_crop_btn.pack(side="right", padx=(0, 6))

        def on_press(event):
            state["x1"], state["y1"] = event.x, event.y
            state["x2"], state["y2"] = event.x, event.y
            if state["rect"] is not None:
                canvas.delete(state["rect"])
            state["rect"] = canvas.create_rectangle(
                event.x, event.y, event.x, event.y, outline="#38bdf8", width=2
            )
            state["has_box"] = False
            attach_crop_btn.config(state="disabled", bg="#1e293b", fg="#64748b")

        def on_drag(event):
            if state["rect"] is None:
                return
            cx = max(0, min(preview_w, event.x))
            cy = max(0, min(preview_h, event.y))
            state["x2"], state["y2"] = cx, cy
            canvas.coords(state["rect"], state["x1"], state["y1"], cx, cy)
            if abs(cx - state["x1"]) >= 12 and abs(cy - state["y1"]) >= 12:
                state["has_box"] = True
                attach_crop_btn.config(state="normal", bg="#2563eb", fg="#ffffff")

        canvas.bind("<ButtonPress-1>", on_press)
        canvas.bind("<B1-Motion>", on_drag)
        crop_win.bind("<Escape>", lambda _e: crop_win.destroy())

    def send_chat_message(self):
        if self.is_sending:
            return
        if not self._require_verified_license():
            return

        prompt_text = (
            ""
            if self._has_placeholder
            else self.prompt_input.get("1.0", "end").strip()
        )
        if not self.attached_images and not prompt_text:
            self.status_var.set("Take a screenshot or type an instruction first.")
            return

        images_to_send = [item["image"] for item in self.attached_images]
        # Keep lightweight chat thumbnails on the main thread so sent screenshots show right inside the user bubble
        chat_thumbs = []
        for img in images_to_send:
            t_photo = None
            try:
                if ImageTk is not None:
                    t_copy = img.copy()
                    t_copy.thumbnail((76, 52), Image.LANCZOS)
                    t_photo = ImageTk.PhotoImage(t_copy)
            except Exception:
                t_photo = None
            chat_thumbs.append(t_photo)

        history_snapshot = list(self.conversation_history[-6:])

        user_summary_parts = []
        if images_to_send:
            n = len(images_to_send)
            user_summary_parts.append(f"[{n} cropped {'screenshot' if n == 1 else 'screenshots'}]")
        if prompt_text:
            user_summary_parts.append(prompt_text)
        user_display = " ".join(user_summary_parts)

        self.stop_typing_action(silent=True)
        self._hide_error_banner()
        self.attached_images.clear()
        self._refresh_attachments_ui()
        self.prompt_input.delete("1.0", "end")
        self._has_placeholder = False
        self._show_prompt_placeholder()

        next_q_id = len(self.solved_items) + 1
        self.is_sending = True
        self.send_btn.config(state="disabled", text="Thinking...")
        self.pending_request = {
            "id": next_q_id,
            "time": datetime.now().strftime("%H:%M"),
            "prompt_text": prompt_text,
            "user_display": user_display,
            "thumbs": chat_thumbs,
            "started_at": time.monotonic(),
            "error": None,
        }
        self.context_summary_var.set(f"Solving Q{next_q_id} · {user_display}...")
        self.status_var.set(f"Q{next_q_id} sent — Tasker is analyzing your input...")

        if self.active_tab != "chat":
            self._switch_tab("chat")
        else:
            self._render_chat_feed(scroll_to_bottom=True)
        self._start_thinking_timer()
        self.root.after(30, self._scroll_chat_to_bottom)

        threading.Thread(
            target=self._solve_via_server,
            args=(images_to_send, prompt_text, history_snapshot, user_display),
            daemon=True,
        ).start()

    def _solve_via_server(self, images, prompt_text: str, history_snapshot, user_display: str):
        encoded_parts = []
        for img in images:
            send_img = img
            max_dim = 1600
            if send_img.width > max_dim or send_img.height > max_dim:
                send_img = send_img.copy()
                send_img.thumbnail((max_dim, max_dim), Image.LANCZOS)
            buf = io.BytesIO()
            send_img.save(buf, format="PNG", optimize=True)
            b64 = base64.b64encode(buf.getvalue()).decode("ascii")
            encoded_parts.append({"base64": b64, "mimeType": "image/png"})

        payload_obj = {
            "images": encoded_parts,
            "prompt": prompt_text,
            "conversationHistory": history_snapshot,
            "voiceProfile": self.voice_var.get(),
            "humanizeLevel": self.humanize_var.get(),
            "reasoningMode": "deep_stem",
            "deviceId": self.device_id,
            "deviceLabel": self.device_label,
        }
        if self.quiz_context_id:
            payload_obj["contextId"] = self.quiz_context_id
        payload = json.dumps(payload_obj).encode("utf-8")

        req = urllib.request.Request(
            f"{self.server_url}/api/desktop/solve",
            data=payload,
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {self.license_key}",
                "X-Tasker-Device": self.device_id,
                "X-Tasker-Device-Label": self.device_label,
                "X-Cadence-Device": self.device_id,
                "X-Cadence-Device-Label": self.device_label,
            },
            method="POST",
        )

        try:
            with urllib.request.urlopen(req, timeout=65, context=_SSL_CONTEXT) as resp:
                raw_body = resp.read().decode("utf-8", errors="ignore")
                data = self._decode_json_response(raw_body)
                answer = (data.get("humanizedAnswer") or "").strip()
                selected_choice = (data.get("selectedChoice") or "").strip()
                detected_q = (data.get("detectedQuestion") or "").strip()
                extracted_links = data.get("extractedLinks") or []
                left = data.get("remainingQuota", "?")
                self.root.after(
                    0,
                    lambda: self._on_solve_success(
                        user_display, detected_q, selected_choice, answer, left, extracted_links
                    ),
                )
        except urllib.error.HTTPError as err:
            body = err.read().decode("utf-8", errors="ignore")
            try:
                msg = json.loads(body).get("error", f"HTTP {err.code}")
            except Exception:
                msg = f"HTTP {err.code}"
            is_auth_err = err.code in (401, 403)
            self.root.after(0, lambda m=msg, a=is_auth_err: self._on_solve_error(f"Server error: {m}", a))
        except ValueError as exc:
            self.root.after(0, lambda m=str(exc): self._on_solve_error(m, False))
        except Exception as exc:
            self.root.after(0, lambda e=str(exc): self._on_solve_error(f"Network error: {e}", False))

    def _on_solve_success(
        self,
        user_display: str,
        detected_q: str,
        selected_choice: str,
        answer: str,
        remaining_quota,
        extracted_links=None,
    ):
        self.is_sending = False
        self._stop_thinking_timer()
        pending = self.pending_request or {}
        self.pending_request = None
        self.send_btn.config(state="normal", text="Send to Tasker")
        self._set_quota_badge(remaining_quota)
        self._hide_error_banner()

        user_hist = f"{user_display}\nQuestion: {detected_q}" if detected_q else user_display
        assistant_hist = f"Selected: {selected_choice}\n{answer}" if selected_choice else answer
        self.conversation_history.append({"role": "user", "text": user_hist})
        self.conversation_history.append({"role": "assistant", "text": assistant_hist})

        item = {
            "id": len(self.solved_items) + 1,
            "time": pending.get("time") or datetime.now().strftime("%H:%M"),
            "user_display": user_display,
            "prompt_text": pending.get("prompt_text", ""),
            "thumbs": pending.get("thumbs") or [],
            "detected_question": detected_q,
            "selected_choice": selected_choice,
            "answer": answer,
            "extracted_links": extracted_links if isinstance(extracted_links, list) else [],
        }
        self.solved_items.append(item)
        self._select_solved_item(
            len(self.solved_items) - 1,
            switch_to_answer=False,
            scroll_to_bottom=True,
        )
        link_note = (
            f" · {len(item['extracted_links'])} link read"
            if item["extracted_links"]
            else ""
        )
        self.status_var.set(
            f"Q{item['id']} ready ({remaining_quota} left{link_note}) — {'pick option above, then ' if selected_choice else ''}click Arm Click-to-Type"
        )

    def _on_solve_error(self, message: str, is_auth_error: bool = False):
        self.is_sending = False
        self._stop_thinking_timer()
        if self.pending_request is not None:
            self.pending_request["error"] = message
        if is_auth_error:
            self.license_verified = False
            self.license_expires_at = None
            self._set_license_badge("Invalid Key", "#7f1d1d", "#fecaca")
            self._apply_lock_state()
        else:
            self.send_btn.config(state="normal", text="Send to Tasker")
        self._render_chat_feed(scroll_to_bottom=True)
        self._show_error_banner(message)
        self.status_var.set(message)
        if is_auth_error:
            if messagebox.askyesno(
                "License Key Needed",
                f"{message}\n\nWould you like to enter a valid License Key now?",
                parent=self.root,
            ):
                self.prompt_license_key()

    def _apply_opacity(self, pct: int):
        try:
            alpha = max(0.35, min(1.0, float(pct) / 100.0))
            self.root.attributes("-alpha", alpha)
        except Exception:
            pass

    def _update_cached_bounds(self, _event=None):
        try:
            self._win_bounds = (
                self.root.winfo_rootx(),
                self.root.winfo_rooty(),
                self.root.winfo_width(),
                self.root.winfo_height(),
            )
        except Exception:
            pass

    def _is_point_in_overlay(self, x: int, y: int) -> bool:
        wx, wy, ww, wh = self._win_bounds
        pad = 6
        return (wx - pad) <= x <= (wx + ww + pad) and (wy - pad) <= y <= (wy + wh + pad)

    def _on_internal_field_focus(self, _event=None):
        with self._state_lock:
            is_typing = self._typing_state == "typing"
        if is_typing:
            self._pause_typing_internal(reason="Paused (clicked inside overlay).")

    def _on_app_close(self):
        self.stop_typing_action(silent=True)
        try:
            self.root.destroy()
        except Exception:
            pass

    def _stop_global_listeners(self):
        if self._mac_poll_after_id is not None:
            try:
                self.root.after_cancel(self._mac_poll_after_id)
            except Exception:
                pass
            self._mac_poll_after_id = None

        ml = self.mouse_listener
        self.mouse_listener = None
        if ml is not None:
            try:
                ml.stop()
            except Exception:
                pass
        kl = self.key_listener
        self.key_listener = None
        if kl is not None:
            try:
                kl.stop()
            except Exception:
                pass

    def _mac_poll_global_input(self):
        self._mac_poll_after_id = None
        with self._state_lock:
            state = self._typing_state
            started_at = self._typing_started_at

        if state not in ("armed", "typing") or Quartz is None:
            return

        try:
            src_state = Quartz.kCGEventSourceStateCombinedSessionState
            esc_down = bool(Quartz.CGEventSourceKeyState(src_state, 53))  # 53 = kVK_Escape
            if esc_down and not self._mac_prev_esc_down:
                self._mac_prev_esc_down = True
                self._on_escape_pressed()
                return
            self._mac_prev_esc_down = esc_down

            left_down = bool(Quartz.CGEventSourceButtonState(src_state, Quartz.kCGMouseButtonLeft))
            right_down = bool(Quartz.CGEventSourceButtonState(src_state, Quartz.kCGMouseButtonRight))
            left_clicked = left_down and not self._mac_prev_left_down
            right_clicked = right_down and not self._mac_prev_right_down
            self._mac_prev_left_down = left_down
            self._mac_prev_right_down = right_down

            if left_clicked or right_clicked:
                ev = Quartz.CGEventCreate(None)
                if ev is not None:
                    loc = Quartz.CGEventGetLocation(ev)
                    px, py = int(loc.x), int(loc.y)
                    if not self._is_point_in_overlay(px, py):
                        if state == "armed" and left_clicked:
                            self._begin_typing_after_click()
                        elif state == "typing" and (time.monotonic() - started_at) > 0.35:
                            self._pause_typing_internal(
                                reason="Auto-paused (you clicked elsewhere on the page). Click Resume then click your text box."
                            )
                            return
        except Exception:
            pass

        with self._state_lock:
            still_active = self._typing_state in ("armed", "typing")
        if still_active:
            self._mac_poll_after_id = self.root.after(20, self._mac_poll_global_input)

    def _start_global_listeners(self):
        self._stop_global_listeners()

        if IS_MAC:
            if Quartz is None:
                self.status_var.set("macOS Quartz framework unavailable — reinstall TaskerOverlay.")
                return
            try:
                src_state = Quartz.kCGEventSourceStateCombinedSessionState
                self._mac_prev_left_down = bool(Quartz.CGEventSourceButtonState(src_state, Quartz.kCGMouseButtonLeft))
                self._mac_prev_right_down = bool(Quartz.CGEventSourceButtonState(src_state, Quartz.kCGMouseButtonRight))
                self._mac_prev_esc_down = bool(Quartz.CGEventSourceKeyState(src_state, 53))
            except Exception:
                self._mac_prev_left_down = False
                self._mac_prev_right_down = False
                self._mac_prev_esc_down = False
            self._mac_poll_after_id = self.root.after(20, self._mac_poll_global_input)
            return

        def on_click(x, y, button, pressed):
            if not pressed:
                return True
            if self._is_point_in_overlay(x, y):
                return True

            with self._state_lock:
                state = self._typing_state
                started_at = self._typing_started_at

            if state == "armed" and button == pynput_mouse.Button.left:
                self.root.after(0, self._begin_typing_after_click)
                return True

            if state == "typing":
                # Grace window so the click that started typing doesn't immediately pause it
                if (time.monotonic() - started_at) > 0.35:
                    self.root.after(
                        0,
                        lambda: self._pause_typing_internal(
                            reason="Auto-paused (you clicked elsewhere on the page). Click Resume then click your text box."
                        ),
                    )
                return True

            return True

        def on_key_press(key):
            if key == pynput_keyboard.Key.esc:
                with self._state_lock:
                    active = self._typing_state in ("armed", "typing")
                if active:
                    self.root.after(0, self._on_escape_pressed)
            return True

        try:
            self.mouse_listener = pynput_mouse.Listener(on_click=on_click)
            self.mouse_listener.daemon = True
            self.mouse_listener.start()
        except Exception:
            self.mouse_listener = None

        try:
            self.key_listener = pynput_keyboard.Listener(on_press=on_key_press)
            self.key_listener.daemon = True
            self.key_listener.start()
        except Exception:
            self.key_listener = None

    def _on_escape_pressed(self):
        with self._state_lock:
            state = self._typing_state
        if state == "typing":
            self._pause_typing_internal(reason="Paused with Esc. Click Resume to continue or Stop to reset.")
        elif state == "armed":
            self.stop_typing_action()

    def _refresh_typer_buttons(self):
        if not self._is_license_active():
            self.arm_btn.config(text="License Required", bg="#92400e", fg="#fef3c7")
            self.pause_btn.config(text="Pause", state="disabled", bg="#1e293b", fg="#64748b")
            self.stop_btn.config(bg="#1e293b", fg="#64748b")
            return

        with self._state_lock:
            state = self._typing_state

        if state == "armed":
            self.arm_btn.config(text="Cancel Arm", bg="#d97706", fg="#ffffff")
            self.pause_btn.config(text="Pause", state="disabled", bg="#334155", fg="#94a3b8")
            self.stop_btn.config(bg="#991b1b", fg="#ffffff")
        elif state == "typing":
            self.arm_btn.config(text="Typing...", bg="#0f766e", fg="#ffffff")
            self.pause_btn.config(text="Pause", state="normal", bg="#d97706", fg="#ffffff")
            self.stop_btn.config(bg="#991b1b", fg="#ffffff")
        elif state == "paused":
            self.arm_btn.config(text="Restart", bg="#334155", fg="#f8fafc")
            self.pause_btn.config(text="Resume", state="normal", bg="#2563eb", fg="#ffffff")
            self.stop_btn.config(bg="#991b1b", fg="#ffffff")
        else:
            has_progress = (
                bool(self.typing_source_text)
                and 0 < self.typing_cursor < len(self.typing_source_text)
            )
            self.arm_btn.config(
                text="Resume / Start" if has_progress else "Arm Click-to-Type",
                bg="#16a34a",
                fg="#ffffff",
            )
            self.pause_btn.config(text="Pause", state="disabled", bg="#334155", fg="#94a3b8")
            self.stop_btn.config(bg="#334155", fg="#f8fafc")

    def on_arm_button_click(self):
        if not self._require_verified_license():
            return

        with self._state_lock:
            state = self._typing_state

        if state == "armed":
            self.stop_typing_action()
            return
        if state == "typing":
            return
        if state == "paused":
            # Clicking Restart while paused resets cursor to beginning and arms
            self.typing_cursor = 0
            self._arm_from_cursor(start_idx=0)
            return

        text = self.answer_box.get("1.0", "end").strip()
        if not text:
            self.status_var.set("Generate or enter an answer before arming.")
            return

        # If the user stopped partway through this exact answer, ask Continue vs Start Over
        if text == self.typing_source_text and 0 < self.typing_cursor < len(text):
            pct = int(round((self.typing_cursor / float(len(text))) * 100))
            snippet = text[max(0, self.typing_cursor - 28):self.typing_cursor].replace("\n", " ").strip()
            choice = messagebox.askyesnocancel(
                "Continue or Start Over?",
                f"You stopped at {pct}% (right after \"...{snippet}\").\n\n"
                "Click YES to continue from where you left off.\n"
                "Click NO to start over from the beginning.",
                parent=self.root,
            )
            if choice is None:
                return
            start_idx = self.typing_cursor if choice else 0
        else:
            self.typing_source_text = text
            self.typing_cursor = 0
            start_idx = 0

        self._arm_from_cursor(start_idx=start_idx)

    def toggle_pause_resume(self):
        if not self._require_verified_license():
            return
        with self._state_lock:
            state = self._typing_state
        if state == "typing":
            self._pause_typing_internal(reason="Paused. Click Resume, then click where to continue.")
        elif state == "paused":
            text = self.answer_box.get("1.0", "end").strip()
            if not text:
                self.stop_typing_action()
                return
            if text != self.typing_source_text:
                self.typing_source_text = text
                self.typing_cursor = 0
            self._arm_from_cursor(start_idx=self.typing_cursor)

    def _arm_from_cursor(self, start_idx: int):
        if not self._require_verified_license():
            return
        text = self.answer_box.get("1.0", "end").strip()
        if not text:
            self.status_var.set("Generate or enter an answer before arming.")
            return

        if IS_MAC and not _mac_is_accessibility_trusted():
            self.status_var.set(
                "Enable Accessibility for TaskerOverlay in System Settings (toggle OFF/ON after updates)."
            )
            self.show_mac_permissions_dialog(
                "macOS Accessibility permission is OFF for this build of TaskerOverlay.\n"
                "Open Accessibility Settings below and enable TaskerOverlay (if already checked from an older version, toggle it OFF then ON again), then click Arm Click-to-Type."
            )
            return

        self._update_cached_bounds()
        self.typing_source_text = text
        self.typing_cursor = max(0, min(start_idx, len(text)))

        with self._state_lock:
            self._session_id += 1
            self._typing_state = "armed"

        self._start_global_listeners()
        self._refresh_typer_buttons()

        if self.typing_cursor > 0:
            pct = int(round((self.typing_cursor / float(len(text))) * 100))
            self.status_var.set(
                f"Armed to resume from {pct}% — click inside your text box to continue (Esc to cancel)"
            )
        else:
            self.status_var.set(
                "Armed — click inside any PC form field to start typing (Esc to cancel)"
            )

    def _begin_typing_after_click(self):
        if not self._is_license_active():
            self.stop_typing_action(silent=True)
            self._apply_lock_state()
            return
        with self._state_lock:
            if self._typing_state != "armed":
                return
            self._typing_state = "typing"
            self._typing_started_at = time.monotonic()
            session_id = self._session_id

        self._update_cached_bounds()
        self._refresh_typer_buttons()
        text = self.typing_source_text
        start_idx = self.typing_cursor

        threading.Thread(
            target=self._type_humanized,
            args=(text, start_idx, session_id),
            daemon=True,
        ).start()

    def _pause_typing_internal(self, reason: str = "Paused."):
        with self._state_lock:
            if self._typing_state != "typing":
                return
            self._session_id += 1
            self._typing_state = "paused"

        self._stop_global_listeners()
        self._refresh_typer_buttons()
        total = max(1, len(self.typing_source_text))
        pct = int(round((self.typing_cursor / float(total)) * 100))
        self.status_var.set(f"{reason} ({pct}% typed)")

    def stop_typing_action(self, silent: bool = False):
        with self._state_lock:
            prev_state = self._typing_state
            self._session_id += 1
            self._typing_state = "idle"

        self._stop_global_listeners()
        if not silent:
            self._refresh_typer_buttons()
            total = len(self.typing_source_text)
            if prev_state in ("typing", "paused") and 0 < self.typing_cursor < total:
                pct = int(round((self.typing_cursor / float(total)) * 100))
                self.status_var.set(
                    f"Stopped at {pct}%. Click Resume / Start to continue or restart."
                )
            else:
                self.typing_cursor = 0
                self._refresh_typer_buttons()
                self.status_var.set("Stopped.")

    def _sleep_interruptible(self, seconds: float, session_id: int) -> bool:
        end_at = time.monotonic() + max(0.0, seconds)
        while time.monotonic() < end_at:
            with self._state_lock:
                if self._typing_state != "typing" or self._session_id != session_id:
                    return False
            remaining = end_at - time.monotonic()
            time.sleep(min(0.025, max(0.005, remaining)))
        with self._state_lock:
            return self._typing_state == "typing" and self._session_id == session_id

    def _safe_type_char(self, kb, ch: str):
        try:
            if IS_MAC:
                kb.type_char(ch)
            elif ch == "\n":
                kb.press(pynput_keyboard.Key.enter)
                kb.release(pynput_keyboard.Key.enter)
            else:
                kb.type(ch)
        except Exception:
            pass

    def _safe_backspace(self, kb):
        try:
            if IS_MAC:
                kb.backspace()
            else:
                kb.press(pynput_keyboard.Key.backspace)
                kb.release(pynput_keyboard.Key.backspace)
        except Exception:
            pass

    def _type_humanized(self, text: str, start_idx: int, session_id: int):
        kb = _MacQuartzTyper() if IS_MAC else pynput_keyboard.Controller()
        total = len(text)
        if start_idx >= total:
            self.root.after(0, lambda: self._on_typing_finished(session_id))
            return

        # Natural human reaction pause after clicking into the target field
        if not self._sleep_interruptible(random.uniform(0.24, 0.42), session_id):
            return

        self.root.after(
            0,
            lambda: self.status_var.set(
                f"Typing naturally... ({int(round(start_idx / float(max(1, total)) * 100))}%)"
            ),
        )

        # Precompute word spans for realistic burst/long-word cadence
        word_lengths = {}
        word_texts = {}
        i = 0
        while i < total:
            if text[i].isalpha():
                j = i
                while j < total and text[j].isalpha():
                    j += 1
                w = text[i:j].lower()
                for k in range(i, j):
                    word_lengths[k] = j - i
                    word_texts[k] = w
                i = j
            else:
                i += 1

        words_since_think = 0
        next_think_after = random.randint(11, 22)
        drift_phase = random.uniform(0.0, 6.28)
        idx = start_idx

        while idx < total:
            with self._state_lock:
                if self._typing_state != "typing" or self._session_id != session_id:
                    return

            ch = text[idx]
            prev_ch = text[idx - 1] if idx > 0 else ""
            next_ch = text[idx + 1] if idx + 1 < total else ""
            bigram = (prev_ch + ch).lower()

            # Read live WPM slider so user can adjust speed dynamically
            target_wpm = max(30, min(130, self.wpm_var.get()))
            # Smooth natural speed wave (+/- 12%) like real human flow
            drift_factor = 1.0 + 0.12 * math.sin(drift_phase + idx * 0.065)
            base_delay = (60.0 / (target_wpm * 5.0)) * drift_factor

            # Occasional realistic human typos + natural recovery
            typo_chance = self.typo_var.get()
            can_typo = (
                typo_chance > 0
                and ch.lower() in QWERTY_NEIGHBORS
                and 2 < idx < total - 3
                and random.random() < typo_chance
            )

            if can_typo:
                typo_roll = random.random()
                wrong_base = random.choice(QWERTY_NEIGHBORS[ch.lower()])
                wrong = wrong_base.upper() if ch.isupper() else wrong_base

                if typo_roll < 0.22 and next_ch.isalpha():
                    # Delayed notice: types wrong letter + next letter, notices, backspaces twice
                    self._safe_type_char(kb, wrong)
                    if not self._sleep_interruptible(base_delay * random.uniform(0.75, 1.15), session_id):
                        return
                    self._safe_type_char(kb, next_ch)
                    if not self._sleep_interruptible(random.uniform(0.19, 0.36), session_id):
                        return
                    self._safe_backspace(kb)
                    if not self._sleep_interruptible(random.uniform(0.07, 0.13), session_id):
                        return
                    self._safe_backspace(kb)
                    if not self._sleep_interruptible(random.uniform(0.08, 0.16), session_id):
                        return
                elif typo_roll < 0.36:
                    # Accidental double-tap of the intended key, then corrects one
                    self._safe_type_char(kb, ch)
                    if not self._sleep_interruptible(random.uniform(0.05, 0.09), session_id):
                        return
                    self._safe_type_char(kb, ch)
                    if not self._sleep_interruptible(random.uniform(0.15, 0.28), session_id):
                        return
                    self._safe_backspace(kb)
                    self.typing_cursor = idx + 1
                    idx += 1
                    if not self._sleep_interruptible(base_delay * random.uniform(0.85, 1.25), session_id):
                        return
                    continue
                else:
                    # Standard adjacent-key slip + brief reaction + backspace
                    self._safe_type_char(kb, wrong)
                    if not self._sleep_interruptible(random.uniform(0.15, 0.31), session_id):
                        return
                    self._safe_backspace(kb)
                    if not self._sleep_interruptible(random.uniform(0.07, 0.15), session_id):
                        return

            # Type actual character
            self._safe_type_char(kb, ch)
            self.typing_cursor = idx + 1

            if idx % 10 == 0 or idx + 1 == total:
                pct = int(round((self.typing_cursor / float(total)) * 100))
                self.root.after(
                    0,
                    lambda p=pct, c=self.typing_cursor, t=total: self.status_var.set(
                        f"Typing naturally... {p}% ({c}/{t} chars) · Esc to pause"
                    ),
                )

            # Compute biomechanically realistic inter-keystroke delay
            gauss = max(0.58, min(1.65, random.gauss(1.0, 0.22)))
            delay = base_delay * gauss

            cur_word = word_texts.get(idx, "")
            cur_word_len = word_lengths.get(idx, 0)

            if bigram in FAST_BIGRAMS:
                delay *= 0.78
            elif cur_word in COMMON_WORDS:
                delay *= 0.86
            elif cur_word_len >= 8:
                delay *= 1.14

            if ch == prev_ch and ch.isalpha():
                delay *= 0.84
            if ch.isupper():
                delay *= 1.22
            elif ch.isdigit() or ch in "@#$%^&*()_+-=[]{}|;:'\",/<>?":
                delay *= 1.18

            if ch == " ":
                words_since_think += 1
                delay *= random.uniform(1.05, 1.28)
                # Natural human thinking micro-pause between thoughts/clauses
                if words_since_think >= next_think_after and idx < total - 15:
                    delay += random.uniform(0.42, 0.95)
                    words_since_think = 0
                    next_think_after = random.randint(12, 24)
            elif ch in ",;:":
                delay += random.uniform(0.14, 0.32)
            elif ch in ".!?":
                delay += random.uniform(0.28, 0.62)
            elif ch == "\n":
                delay += random.uniform(0.45, 0.88)
            elif random.random() < 0.022:
                delay += random.uniform(0.18, 0.38)

            idx += 1
            if not self._sleep_interruptible(delay, session_id):
                return

        self.root.after(0, lambda: self._on_typing_finished(session_id))

    def _on_typing_finished(self, session_id: int):
        with self._state_lock:
            if self._session_id != session_id:
                return
            self._typing_state = "idle"
            self.typing_cursor = 0

        self._stop_global_listeners()
        self._refresh_typer_buttons()
        self.status_var.set("Finished typing answer.")


if __name__ == "__main__":
    app_root = tk.Tk()
    TaskerOverlayApp(app_root)
    app_root.mainloop()
