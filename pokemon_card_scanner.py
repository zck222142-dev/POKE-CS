"""
Pokemon Card Scanner - desktop app
==================================
Hold a Pokémon card up to your webcam (or send a photo from your phone), and the
app finds the card, straightens it, reads the name and the number at the bottom
(like 025/165), and suggests the most likely printings with their pictures. You
confirm the right one, pick the finish (normal, holo, reverse holo ...), and it is
added to your list.

Ways to add a card:
  * Webcam - press Space, or switch to Auto and just hold the card still
  * Phone  - scan a QR code, take a photo, it appears on the PC
  * Photo file, or type a name, or the number (025/165, or SVI 25)

Card data comes from the Pokémon TCG API. Prices are OFF by default: that database
stopped updating them in October 2026, so they are last-known prices only.

Everything is saved on your own computer in:

    Documents/Pokemon Card Scanner/
        Decks/          <- your card lists (saved automatically)
        settings.json   <- your settings
        card_names.json <- a cached list of all card names (for suggestions)
        Scans/          <- a photo of every card you scanned
        Exports/        <- default place for exported text files

Normal users: just run the installer (Pokemon-Card-Scanner-Setup.exe). Nothing
else needs to be installed - the app includes its own card-name reader.

Developers can run it from source:
    pip install -r requirements.txt
    python pokemon_card_scanner.py
"""

import csv
import datetime
import difflib
import hashlib
import heapq
import io
import json
import os
import math
import queue
import random
import re
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import unicodedata
import zipfile
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, quote, urlparse

import tkinter as tk
from tkinter import ttk, messagebox, filedialog, colorchooser

import cv2
import numpy as np
import requests
from PIL import Image, ImageTk

# ------------------------------------------------------- card-name reader (OCR)
# RapidOCR ships its own models inside the app, so there is nothing extra to
# install. It is loaded in the background at start-up so the window opens
# instantly; if it can't load, you just type the name instead.
_OCR = {"engine": None, "error": None}
OCR_READY = threading.Event()


def _load_ocr():
    try:
        from rapidocr_onnxruntime import RapidOCR
        engine = RapidOCR()
        engine(np.full((48, 240, 3), 255, np.uint8))     # warm-up run
        _OCR["engine"] = engine
    except Exception as e:  # noqa: BLE001
        _OCR["error"] = e
    finally:
        OCR_READY.set()


def start_ocr_warmup():
    threading.Thread(target=_load_ocr, daemon=True).start()


def _get_ocr_engine():
    OCR_READY.wait(timeout=120)
    if _OCR["engine"] is None:
        raise RuntimeError("the card-name reader isn't available")
    return _OCR["engine"]


def ocr_available():
    return not (OCR_READY.is_set() and _OCR["engine"] is None)


# ----------------------------------------------------------------- settings
APP_NAME = "Pokemon Card Scanner"
DATA_DIR = Path.home() / "Documents" / "Pokemon Card Scanner"
SCANS_DIR = DATA_DIR / "Scans"
EXPORT_DIR = DATA_DIR / "Exports"
DEBUG_DIR = DATA_DIR / "Debug"
BACKUP_DIR = DATA_DIR / "Backups"
RECENT_FILE = DATA_DIR / "recent_adds.json"
CARDS_FILE = DATA_DIR / "cards.json"          # the old single list; becomes the first deck
DECKS_DIR = DATA_DIR / "Decks"
DEFAULT_DECK = "My Collection"
SETTINGS_FILE = DATA_DIR / "settings.json"
NAMES_FILE = DATA_DIR / "card_names.json"
SETS_FILE = DATA_DIR / "sets.json"

PREVIEW_W, PREVIEW_H = 640, 360
RESOLUTIONS = [("1280 x 720", 1280, 720),
               ("1920 x 1080 (sharper)", 1920, 1080),
               ("640 x 480", 640, 480)]
CARD_W, CARD_H = 630, 880            # size of a straightened card image
CARD_RATIO = 63 / 88                 # width / height of a real card
BOX_HEIGHT_FRACTION = 0.92           # size of the guide frame

# Version. The installer build (GitHub Actions) writes build_info.txt next to the app with
# the full version (for example 1.3.27) and the name of your GitHub repository, so the
# app knows what it is and where to look for updates. Running from source: version x.y.0.
APP_BASE_VERSION = "0.2"


def app_dir():
    return Path(getattr(sys, "_MEIPASS", Path(__file__).resolve().parent))


def read_build_info():
    info = {}
    try:
        for line in (app_dir() / "build_info.txt").read_text(encoding="utf-8").splitlines():
            if "=" in line:
                k, v = line.split("=", 1)
                info[k.strip()] = v.strip()
    except OSError:
        pass
    return info


BUILD_INFO = read_build_info()
APP_VERSION = BUILD_INFO.get("version") or f"{APP_BASE_VERSION}.0"
IS_BUILT = bool(getattr(sys, "frozen", False))
HEADERS = {"User-Agent": f"PokemonCardScannerApp/{APP_VERSION}", "Accept": "application/json"}
API = "https://api.pokemontcg.io/v2"


def line_total(c):
    return c["price"] * c.get("qty", 1)


def _num_sort(n):
    """Sort collector numbers naturally (2 before 10, TG05 after the plain numbers)."""
    m = re.match(r"^([A-Za-z]*)(\d*)", str(n))
    return (m.group(1).upper(), int(m.group(2) or 0), str(n))


SORT_MODES = [
    ("Value: high to low", lambda c: -line_total(c)),
    ("Value: low to high", lambda c: line_total(c)),
    ("Name: A to Z",       lambda c: c["name"].lower()),
    ("Set: A to Z",        lambda c: (c["set"].lower(), _num_sort(c.get("number", "")))),
    ("Quantity: most first", lambda c: (-c["qty"], c["name"].lower())),
    ("Scan order",         lambda c: c["scanned_at"]),
]
SORT_FUNCS = dict(SORT_MODES)

TYPE_FILTERS = ["All", "Pokémon", "Trainer", "Energy"]
ENERGY_TYPES = ["Grass", "Fire", "Water", "Lightning", "Psychic", "Fighting", "Darkness", "Metal",
                "Fairy", "Dragon", "Colorless"]
COLOR_FILTERS = ["All"] + ENERGY_TYPES


# ------------------------------------------------------------ local storage
def ensure_dirs():
    for d in (DATA_DIR, SCANS_DIR, EXPORT_DIR, DECKS_DIR):
        d.mkdir(parents=True, exist_ok=True)


def load_json(path, default):
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return default


def save_json(path, data):
    tmp = Path(str(path) + ".tmp")
    tmp.write_text(json.dumps(data, indent=2), encoding="utf-8")
    os.replace(tmp, path)  # safe write: never leaves a half-written file


_BAD_NAME = re.compile(r'[<>:"/\\|?*\x00-\x1f]')
_RESERVED = {"con", "prn", "aux", "nul", *(f"com{i}" for i in range(1, 10)),
             *(f"lpt{i}" for i in range(1, 10))}


def clean_deck_name(text):
    """A name that is safe to use as a file name on Windows."""
    n = _BAD_NAME.sub(" ", str(text or ""))
    n = re.sub(r"\s+", " ", n).strip(" .")
    return n[:60].strip(" .")


def deck_name_problem(name, existing=(), current=None):
    """None if the name is fine, otherwise a sentence saying what is wrong."""
    n = clean_deck_name(name)
    if not n:
        return "Type a name for the deck."
    if n.lower() in _RESERVED or n.lower().split(".")[0] in _RESERVED:
        return "Windows doesn't allow that name. Try another."
    if any(e.lower() == n.lower() and e != current for e in existing):
        return f"You already have a deck called {n}."
    return None


def deck_path(name):
    return DECKS_DIR / f"{name}.json"


def list_decks():
    try:
        return sorted((p.stem for p in DECKS_DIR.glob("*.json")), key=str.lower)
    except OSError:
        return []


def prepare_decks():
    """Make sure at least one deck exists. The old cards.json becomes the first deck
    (and is left where it is, as a backup)."""
    DECKS_DIR.mkdir(parents=True, exist_ok=True)
    if list_decks():
        return
    target = deck_path(DEFAULT_DECK)
    if CARDS_FILE.exists():
        target.write_bytes(CARDS_FILE.read_bytes())
    else:
        save_json(target, [])


def load_cards(path=None):
    path = Path(path or CARDS_FILE)
    cards = []
    if path.exists():
        try:
            cards = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            try:    # unreadable: keep a copy so a later save can't destroy it
                shutil.copy2(path, str(path) + f".damaged-{int(time.time())}")
            except OSError:
                pass
            cards = []
    if not isinstance(cards, list):
        cards = []
    for i, c in enumerate(cards):
        c.setdefault("id", f"c{time.time_ns()}{i}")
        c.setdefault("name", "?")
        c.setdefault("set", "?")
        c.setdefault("number", "")
        c.setdefault("rarity", "")
        c.setdefault("type_line", "")
        c.setdefault("supertype", "")
        c.setdefault("subtypes", [])
        c.setdefault("types", [])
        c.setdefault("set_code", "")
        c.setdefault("set_total", 0)
        if not isinstance(c.get("prices"), dict):
            c["prices"] = {}
        c.setdefault("finish", "normal")
        c.setdefault("price", 0.0)
        c.setdefault("scanned_at", 0)
        try:
            c["qty"] = max(1, int(c.get("qty") or 1))
        except (TypeError, ValueError):
            c["qty"] = 1
    return cards


def same_card(a, b):
    """Same printing and finish -> scanning it again just adds to the quantity."""
    return (a["set"] != "?" and
            (a["name"], a["set"], a["number"], a["finish"], a.get("custom_price")) ==
            (b["name"], b["set"], b["number"], b["finish"], b.get("custom_price")))


def open_folder(path):
    try:
        if sys.platform.startswith("win"):
            os.startfile(str(path))  # type: ignore[attr-defined]
        elif sys.platform == "darwin":
            subprocess.Popen(["open", str(path)])
        else:
            subprocess.Popen(["xdg-open", str(path)])
    except Exception:
        messagebox.showinfo(APP_NAME, f"Your files are in:\n{path}")


def write_image(path, img):
    """cv2.imwrite fails on non-English folder names on Windows; this doesn't."""
    ok, buf = cv2.imencode(".jpg", img, [cv2.IMWRITE_JPEG_QUALITY, 92])
    if ok:
        buf.tofile(str(path))


# -------------------------------------------------------------------- theme
C = dict(bg="#13151b", panel="#1b1e27", panel2="#252938", hover="#2f3548",
         line="#313648", text="#e9ebf2", muted="#8f96a8", accent="#6d8bff",
         accent_hi="#8aa2ff", accent_lo="#5671d6", good="#38d996",
         warn="#ffb547", bad="#ff6b6b", gold="#ffd479", stripe="#1f232d")
UI_FONT = "Segoe UI" if os.name == "nt" else "TkDefaultFont"
FONT_SCALE = 1.0
ROW_HEIGHT = 30
BASE_C = dict(C, on_accent="#ffffff")


def F(size=10, weight="normal"):
    return (UI_FONT, max(7, int(round(size * FONT_SCALE))), weight)


# ------------------------------------------------------------ looks: themes, art, motion
THEMES = {
    "Midnight": {},
    "Lightning": dict(bg="#17150f", panel="#221f16", panel2="#2f2b1f", hover="#3b3627", line="#443e2c",
                   accent="#d9b45a", accent_hi="#e7c777", accent_lo="#b8923c", stripe="#1d1a12",
                   gold="#fff1c2"),
    "Water": dict(bg="#0e1620", panel="#142130", panel2="#1c2e43", hover="#25405c", line="#2a4059",
                   accent="#4aa3e8", accent_hi="#6fb8f0", accent_lo="#3586c4", stripe="#111d2a"),
    "Psychic": dict(bg="#120f16", panel="#1b1621", panel2="#271f30", hover="#352a41", line="#3a2d48",
                  accent="#9b6bd1", accent_hi="#b184e0", accent_lo="#7d52ae", stripe="#16121b"),
    "Fire": dict(bg="#18110f", panel="#231915", panel2="#33231d", hover="#44302a", line="#533a31",
                     accent="#e0643c", accent_hi="#ef7f58", accent_lo="#bd4a26", stripe="#1d1512"),
    "Grass": dict(bg="#0f1611", panel="#16211a", panel2="#1f3025", hover="#2a4332", line="#2f4a37",
                   accent="#4cb86a", accent_hi="#6fcb89", accent_lo="#369552", stripe="#121b15"),
    "High contrast": dict(bg="#000000", panel="#0a0a0a", panel2="#1a1a1a", hover="#333333",
                          line="#8a8a8a", text="#ffffff", muted="#d0d0d0", accent="#ffd400",
                          accent_hi="#ffe45c", accent_lo="#c9a600", stripe="#101010", gold="#ffd400"),
}
THEME_NAMES = list(THEMES)

# Performance: how much work the live picture does. "ms" = time between preview frames,
# "detect_every" = look for the card outline on every Nth frame, "buffer" = recent frames kept
# for picking the sharpest one, "pause_busy" = freeze the preview while a card is being read.
PERF_LEVELS = {
    "Smooth": dict(ms=33, detect_every=3, buffer=6, pause_busy=False, fast_resize=False, art_motion=True),
    "Balanced": dict(ms=50, detect_every=4, buffer=5, pause_busy=True, fast_resize=True, art_motion=True),
    "Light": dict(ms=100, detect_every=8, buffer=4, pause_busy=True, fast_resize=True, art_motion=False),
}
PERF_TEXT = {
    "Smooth": "Smooth - live picture at about 30 frames a second. For a computer with a few cores to spare.",
    "Balanced": "Balanced - about 20 frames a second, and the picture holds still while a card is read.",
    "Light": "Light - about 10 frames a second, the card outline is checked less often, header motion is "
             "off. For older laptops and basic office PCs.",
}


def suggest_perf(cpus=None):
    n = cpus if cpus is not None else (os.cpu_count() or 4)
    return "Light" if n <= 2 else "Balanced" if n <= 4 else "Smooth"


def load_perf(settings):
    v = settings.get("performance") if isinstance(settings, dict) else None
    return v if v in PERF_LEVELS else suggest_perf()
TEXT_SIZES = {"Small": 0.9, "Normal": 1.0, "Large": 1.15}
ROW_HEIGHTS = {"Compact": 24, "Normal": 30, "Roomy": 38}
ART_MODES = [("theme", "Theme art"), ("none", "No art"), ("custom", "My picture")]
LOOK_DEFAULTS = {"theme": "Midnight", "accent": "", "art": "theme", "art_path": "", "art_dim": 45,
                 "animations": True, "anim_speed": "Normal", "text_size": "Normal", "rows": "Normal",
                 "sound": False}
PARTICLE_STYLES = {"Midnight": "twinkle", "Lightning": "motes", "Water": "bubbles", "Psychic": "mist",
                   "Fire": "embers", "Grass": "fireflies", "High contrast": None}


def _rgb(h):
    h = h.lstrip("#")
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


def _hex(rgb):
    return "#%02x%02x%02x" % tuple(max(0, min(255, int(round(v)))) for v in rgb)


def mix(a, b, t):
    """Colour a blended toward colour b by t (0..1)."""
    return _hex([x + (y - x) * t for x, y in zip(_rgb(a), _rgb(b), strict=True)])


def luminance(h):
    r, g, b = (v / 255.0 for v in _rgb(h))
    return 0.2126 * r + 0.7152 * g + 0.0722 * b


def valid_hex(text):
    return isinstance(text, str) and re.fullmatch(r"#[0-9a-fA-F]{6}", text) is not None


def theme_palette(name, accent=None):
    """The full colour set for a theme, optionally with the person's own accent colour."""
    p = dict(BASE_C)
    p.update(THEMES.get(name, {}))
    if valid_hex(accent):
        p["accent"] = accent.lower()
        p["accent_hi"] = mix(accent, "#ffffff", 0.25)
        p["accent_lo"] = mix(accent, "#000000", 0.2)
    p["on_accent"] = "#0d1117" if luminance(p["accent"]) > 0.55 else "#ffffff"
    return p


def apply_palette(palette):
    """Switch the app's colours. Returns the colours that were in use."""
    old = dict(C)
    C.update(palette)
    return old


def load_look(settings):
    """Appearance settings from settings.json, with anything odd replaced by the default."""
    raw = settings.get("look") if isinstance(settings, dict) else None
    raw = raw if isinstance(raw, dict) else {}
    look = dict(LOOK_DEFAULTS)
    if raw.get("theme") in THEMES:
        look["theme"] = raw["theme"]
    if valid_hex(raw.get("accent")):
        look["accent"] = raw["accent"].lower()
    if raw.get("art") in dict(ART_MODES):
        look["art"] = raw["art"]
    if isinstance(raw.get("art_path"), str):
        look["art_path"] = raw["art_path"]
    look["art_dim"] = int(_num(raw.get("art_dim", 45), 45, 0, 80))
    for k in ("animations", "sound"):
        if isinstance(raw.get(k), bool):
            look[k] = raw[k]
    if raw.get("anim_speed") in ("Calm", "Normal"):
        look["anim_speed"] = raw["anim_speed"]
    if raw.get("text_size") in TEXT_SIZES:
        look["text_size"] = raw["text_size"]
    if raw.get("rows") in ROW_HEIGHTS:
        look["rows"] = raw["rows"]
    return look


def set_look_globals(look):
    global FONT_SCALE, ROW_HEIGHT
    FONT_SCALE = TEXT_SIZES[look["text_size"]]
    ROW_HEIGHT = ROW_HEIGHTS[look["rows"]]


_COLOR_OPTS = ("bg", "background", "fg", "foreground", "activebackground", "activeforeground",
               "highlightbackground", "highlightcolor", "insertbackground", "selectbackground",
               "troughcolor", "disabledforeground")


def recolor_widgets(root, old, new):
    """Give every plain-tk widget the new colours (ttk widgets follow their style on their own)."""
    table = {}
    for k, v in old.items():
        if k in new and isinstance(v, str) and v.startswith("#") and v.lower() != str(new[k]).lower():
            table.setdefault(v.lower(), new[k])
    changed, stack = 0, [root]
    while stack:
        w = stack.pop()
        try:
            stack.extend(w.winfo_children())
        except Exception:  # noqa: BLE001
            pass
        try:
            if isinstance(w, ttk.Widget):
                continue
        except Exception:  # noqa: BLE001 - no ttk.Widget to compare with
            pass
        for opt in _COLOR_OPTS:
            try:
                cur = str(w.cget(opt)).lower()
            except Exception:  # noqa: BLE001
                continue
            if cur in table:
                try:
                    w.configure(**{opt: table[cur]})
                    changed += 1
                except Exception:  # noqa: BLE001
                    pass
    return changed


def banner_image(w, h, palette, theme="Midnight", custom=None, dim=0.45):
    """The header artwork as an RGB array: soft coloured glows for the theme, or the person's
    own picture (cropped to fit and darkened so the text stays readable)."""
    w, h = max(2, int(w)), max(2, int(h))
    bg = np.array(_rgb(palette["bg"]), float)
    xx, yy = np.meshgrid(np.arange(w, dtype=float), np.arange(h, dtype=float))
    if custom is not None:
        ih, iw = custom.shape[:2]
        sc = max(w / iw, h / ih)
        big = cv2.resize(custom, (max(w, int(iw * sc + 0.5)), max(h, int(ih * sc + 0.5))), interpolation=cv2.INTER_AREA)
        y0, x0 = (big.shape[0] - h) // 2, (big.shape[1] - w) // 2
        img = big[y0:y0 + h, x0:x0 + w, ::-1].astype(float)
        img = img * (1 - dim) + bg * dim
    else:
        panel2 = np.array(_rgb(palette["panel2"]), float)
        t = (yy / max(1, h - 1))[..., None]
        img = bg * (1 - t * 0.6) + panel2 * t * 0.45
        rnd = np.random.default_rng(sum(ord(c) for c in theme))
        cols = [np.array(_rgb(palette["accent"]), float), np.array(_rgb(palette["accent_hi"]), float)]
        for i in range(5):
            cx, cy = rnd.uniform(0.3, 1.0) * w, rnd.uniform(0.05, 0.95) * h
            r = rnd.uniform(0.07, 0.2) * w
            g = np.exp(-(((xx - cx) ** 2) / (2 * r * r) + ((yy - cy) ** 2) / (2 * (0.5 * r) ** 2)))[..., None]
            k = rnd.uniform(0.12, 0.3) * (0.55 if theme == "High contrast" else 1.0)
            img = img * (1 - g * k) + cols[i % 2] * g * k
    left = np.clip(0.6 + 0.4 * (xx / (0.45 * w)), 0.6, 1.0)[..., None]          # keeps the title readable
    edge = np.clip(1.0 - 0.35 * (np.abs(xx / w - 0.5) * 2) ** 3, 0.65, 1.0)[..., None]
    return np.clip(img * left * edge, 0, 255).astype(np.uint8)


def make_particles(w, h, n=34, seed=1):
    rnd = random.Random(seed)
    return [{"x": rnd.uniform(0, w), "y": rnd.uniform(0, h), "r": rnd.uniform(1.2, 3.0),
             "ph": rnd.uniform(0, 6.28), "sp": rnd.uniform(0.6, 1.4)} for _ in range(n)]


def step_particles(parts, w, h, dt, style):
    vel = {"embers": (6, -30), "bubbles": (0, -14), "motes": (3, -6), "mist": (14, 0),
           "fireflies": (0, 0), "twinkle": (0, 0)}.get(style, (0, 0))
    for p in parts:
        p["ph"] += dt * p["sp"] * (2.5 if style in ("twinkle", "fireflies") else 1.0)
        dx, dy = vel
        if style == "fireflies":
            dx, dy = math.sin(p["ph"] * 0.7) * 12, math.cos(p["ph"] * 0.5) * 8
        elif style == "embers":
            dx += math.sin(p["ph"] * 2) * 8
        p["x"] += dx * p["sp"] * dt
        p["y"] += dy * p["sp"] * dt
        if p["x"] > w + 5:
            p["x"] = -5.0
        elif p["x"] < -5:
            p["x"] = w + 5.0
        if p["y"] < -5:
            p["y"] = h + 5.0
        elif p["y"] > h + 5:
            p["y"] = -5.0


def particle_color(p, style, palette):
    base = {"embers": "#ff9a52", "bubbles": "#9fd4ff", "motes": "#fff0b8", "mist": "#b79cd8",
            "fireflies": "#c8ff8a"}.get(style, palette["accent_hi"])
    b = 0.25 + 0.75 * (0.5 + 0.5 * math.sin(p["ph"]))
    return mix(palette["bg"], base, 0.9 * b)


def play_scan_sound():
    try:
        import winsound
        winsound.MessageBeep(winsound.MB_OK)
    except Exception:  # noqa: BLE001 - no sound is fine
        pass


def apply_theme(root):
    s = ttk.Style(root)
    try:
        s.theme_use("clam")
    except tk.TclError:
        pass
    root.configure(bg=C["bg"])
    s.configure(".", background=C["bg"], foreground=C["text"], fieldbackground=C["panel2"],
                bordercolor=C["line"], lightcolor=C["bg"], darkcolor=C["bg"],
                troughcolor=C["panel"], focuscolor=C["bg"], font=F(10))

    s.configure("TFrame", background=C["bg"])
    s.configure("Panel.TFrame", background=C["panel"])
    s.configure("TLabel", background=C["bg"], foreground=C["text"])
    s.configure("Panel.TLabel", background=C["panel"], foreground=C["text"])
    s.configure("Muted.TLabel", background=C["bg"], foreground=C["muted"])
    s.configure("PanelMuted.TLabel", background=C["panel"], foreground=C["muted"], font=F(9))
    s.configure("Title.TLabel", font=F(19, "bold"))
    s.configure("Section.TLabel", font=F(10, "bold"))
    s.configure("StatNum.TLabel", background=C["panel"], font=F(17, "bold"))
    s.configure("StatCap.TLabel", background=C["panel"], foreground=C["muted"], font=F(9))

    s.configure("TButton", background=C["panel2"], foreground=C["text"], borderwidth=0,
                focusthickness=0, padding=(14, 9), relief="flat")
    s.map("TButton",
          background=[("disabled", C["panel"]), ("pressed", C["line"]), ("active", C["hover"])],
          foreground=[("disabled", C["muted"])])
    s.configure("Accent.TButton", background=C["accent"], foreground=C["on_accent"],
                font=F(11, "bold"), padding=(14, 12))
    s.map("Accent.TButton",
          background=[("disabled", C["line"]), ("pressed", C["accent_lo"]),
                      ("active", C["accent_hi"])])
    s.configure("Danger.TButton", foreground=C["bad"])
    s.configure("Small.TButton", padding=(10, 6))
    s.configure("Link.TButton", background=C["panel"], foreground=C["muted"], padding=(2, 4))
    s.map("Link.TButton", foreground=[("active", C["text"])],
          background=[("active", C["panel"])])

    # segmented toggle (used for Non-foil / Foil and Manual / Auto)
    s.configure("Seg.Toolbutton", background=C["panel2"], foreground=C["muted"],
                padding=(18, 8), borderwidth=0, relief="flat", anchor="center")
    s.map("Seg.Toolbutton",
          background=[("selected", C["accent"]), ("active", C["hover"])],
          foreground=[("selected", C["on_accent"]), ("active", C["text"])])

    for w in ("TCheckbutton", "TRadiobutton"):
        s.configure(w, background=C["panel"], foreground=C["text"],
                    indicatorbackground=C["panel2"], indicatorcolor=C["panel2"])
        s.map(w, background=[("active", C["panel"])],
              indicatorcolor=[("selected", C["accent"]), ("pressed", C["accent"])],
              indicatorbackground=[("selected", C["accent"])])

    s.configure("TCombobox", fieldbackground=C["panel2"], background=C["panel2"],
                foreground=C["text"], arrowcolor=C["muted"], bordercolor=C["line"],
                lightcolor=C["panel2"], darkcolor=C["panel2"], padding=6,
                selectbackground=C["panel2"], selectforeground=C["text"])
    s.map("TCombobox",
          fieldbackground=[("readonly", C["panel2"]), ("focus", C["panel2"])],
          foreground=[("readonly", C["text"])],
          selectbackground=[("readonly", C["panel2"])],
          selectforeground=[("readonly", C["text"])],
          arrowcolor=[("active", C["text"])],
          bordercolor=[("focus", C["accent"])])
    root.option_add("*TCombobox*Listbox.background", C["panel2"])
    root.option_add("*TCombobox*Listbox.foreground", C["text"])
    root.option_add("*TCombobox*Listbox.selectBackground", C["accent"])
    root.option_add("*TCombobox*Listbox.selectForeground", C["on_accent"])
    root.option_add("*TCombobox*Listbox.font", F(10))

    for w in ("TEntry", "TSpinbox"):
        s.configure(w, fieldbackground=C["panel2"], foreground=C["text"],
                    insertcolor=C["text"], bordercolor=C["line"], lightcolor=C["panel2"],
                    darkcolor=C["panel2"], arrowcolor=C["muted"], background=C["panel2"],
                    padding=7)
        s.map(w, bordercolor=[("focus", C["accent"])],
              lightcolor=[("focus", C["accent"])], darkcolor=[("focus", C["accent"])])

    s.configure("Treeview", background=C["panel"], fieldbackground=C["panel"],
                foreground=C["text"], rowheight=ROW_HEIGHT, borderwidth=0, relief="flat", font=F(10))
    s.map("Treeview", background=[("selected", C["accent"])],
          foreground=[("selected", C["on_accent"])])
    s.configure("Treeview.Heading", background=C["panel2"], foreground=C["muted"],
                relief="flat", borderwidth=0, padding=(8, 8), font=F(9, "bold"))
    s.map("Treeview.Heading", background=[("active", C["hover"])])
    s.layout("Treeview", [("Treeview.treearea", {"sticky": "nswe"})])
    s.configure("Cand.Treeview", rowheight=58)

    s.configure("Vertical.TScrollbar", background=C["panel2"], troughcolor=C["panel"],
                bordercolor=C["panel"], arrowcolor=C["muted"], lightcolor=C["panel2"],
                darkcolor=C["panel2"], gripcount=0, relief="flat")
    s.map("Vertical.TScrollbar", background=[("active", C["line"])])
    s.configure("Horizontal.TScale", background=C["panel"], troughcolor=C["panel2"],
                lightcolor=C["panel2"], darkcolor=C["panel2"])
    s.configure("TNotebook", background=C["bg"], borderwidth=0, tabmargins=(0, 0, 0, 0))
    s.configure("TNotebook.Tab", background=C["panel2"], foreground=C["muted"],
                padding=(18, 9), borderwidth=0)
    s.map("TNotebook.Tab", background=[("selected", C["accent"]), ("active", C["hover"])],
          foreground=[("selected", C["on_accent"]), ("active", C["text"])])
    s.configure("Horizontal.TProgressbar", troughcolor=C["panel2"], background=C["accent"],
                bordercolor=C["panel"], lightcolor=C["accent"], darkcolor=C["accent"])


# ------------------------------------------------------- card data (Pokémon TCG API)
# Names, sets, numbers, pictures and (optional) prices come from the Pokémon TCG API
# (api.pokemontcg.io). Its owners have deprecated it: no new sign-ups, existing keys work until
# 1 March 2027, and its prices stopped updating in October 2026. EVERYTHING that talks to it is in
# this section, so a different source can replace it later without touching the rest of the app.
def _money(v):
    try:
        return float(v) if v else 0.0
    except (TypeError, ValueError):
        return 0.0


# The finishes the price data knows about, in the order they are offered.
FINISHES = [("normal", "Normal"), ("holofoil", "Holo"), ("reverseHolofoil", "Reverse holo"),
            ("1stEditionHolofoil", "1st Edition holo"), ("1stEditionNormal", "1st Edition"),
            ("unlimitedHolofoil", "Unlimited holo"), ("unlimitedNormal", "Unlimited"),
            ("textureFoil", "Texture foil")]
FINISH_LABELS = dict(FINISHES)
FINISH_KEYS = [k for k, _ in FINISHES]
BASIC_FINISHES = ["normal", "holofoil", "reverseHolofoil", "textureFoil"]   # always on offer for new scans
ALWAYS_FINISHES = ["textureFoil"]   # the price data doesn't list it, so every printing offers it


def finish_label(key):
    if key in FINISH_LABELS:
        return FINISH_LABELS[key]
    words = re.sub(r"(?<!^)(?=[A-Z])", " ", str(key or "?"))
    return words[:1].upper() + words[1:].lower()


def finish_key(label):
    """'Reverse holo' -> 'reverseHolofoil' (unknown labels are returned as they are)."""
    for k, v in FINISH_LABELS.items():
        if v == label:
            return k
    return label


def _card_prices(c):
    """{finish: price} from the TCGplayer part of a card (market price, else mid, else low)."""
    out = {}
    prices = ((c.get("tcgplayer") or {}).get("prices") or {})
    if isinstance(prices, dict):
        for fin, p in prices.items():
            if isinstance(p, dict):
                out[str(fin)] = _money(p.get("market")) or _money(p.get("mid")) or _money(p.get("low"))
    return out


def card_finishes(card):
    """The finishes this printing comes in (from its price data), in a sensible order. Texture foil
    is always offered too: the price data has no entry for it, so it can't say which cards have it."""
    have = list((card.get("prices") or {}).keys())
    if not have:
        return list(BASIC_FINISHES)
    have += [f for f in ALWAYS_FINISHES if f not in have]
    return sorted(have, key=lambda k: FINISH_KEYS.index(k) if k in FINISH_KEYS else len(FINISH_KEYS))


def _int(v):
    try:
        return int(v)
    except (TypeError, ValueError):
        return 0


def _parse_card(c):
    """One card from the database -> the fields this app keeps."""
    s = c.get("set") or {}
    imgs = c.get("images") or {}
    subtypes = [str(x) for x in (c.get("subtypes") or [])]
    supertype = str(c.get("supertype") or "")
    return {
        "name": str(c.get("name") or "?"),
        "set": str(s.get("name") or "?"),
        "set_id": str(s.get("id") or "").lower(),
        "set_code": str(s.get("ptcgoCode") or "").upper(),
        "set_total": _int(s.get("printedTotal")),
        "series": str(s.get("series") or ""),
        "released": str(s.get("releaseDate") or ""),
        "number": str(c.get("number") or ""),
        "rarity": str(c.get("rarity") or ""),
        "supertype": supertype,
        "subtypes": subtypes,
        "type_line": supertype + (" - " + ", ".join(subtypes) if subtypes else ""),
        "types": [str(x) for x in (c.get("types") or [])],
        "hp": str(c.get("hp") or ""),
        "art_url": str(imgs.get("small") or ""),
        "image_large": str(imgs.get("large") or ""),
        "prices": _card_prices(c),
        "price_date": str((c.get("tcgplayer") or {}).get("updatedAt") or ""),
        "sid": str(c.get("id") or ""),
    }


def apply_finish(card, finish):
    """Set the finish and the price that goes with it (a custom value wins)."""
    card["finish"] = finish
    if card.get("custom_price") is not None:
        card["price"] = _money(card["custom_price"])
    else:
        card["price"] = _money((card.get("prices") or {}).get(finish))
    return card


class SourceBusy(Exception):
    """The card database asked us to slow down (or we are about to go over its limits)."""

    def __init__(self, seconds=30):
        self.seconds = max(1, int(seconds))
        super().__init__(f"The card database is busy - try again in about {self.seconds} seconds")


# Without a key the API allows far fewer requests than with one, so EVERY call goes through this
# one polite gatekeeper, from every thread: one request about every 2 seconds at most.
REQUEST_GAP = 2.1
MAX_QUEUE_WAIT = 15.0
_gate = threading.Lock()
_next_slot = {"t": 0.0}
_blocked_until = 0.0
API_KEY = {"key": ""}        # optional: only for someone who already has a key (new ones can't be made)


API_TRIES = 3


def card_api(path, params=None, timeout=30):
    """One request to the card database. The service is being wound down and often fails a
    request that works a moment later, so a server error, a timeout or a dropped connection is
    tried again (3 tries in all, waiting a little longer each time)."""
    r = None
    for attempt in range(1, API_TRIES + 1):
        try:
            r = _card_api_once(path, params, timeout)
        except requests.RequestException:
            if attempt == API_TRIES:
                raise
            time.sleep(1.5 * attempt)
            continue
        if r.status_code < 500 or attempt == API_TRIES:
            return r
        time.sleep(1.5 * attempt)
    return r


class SourceDown(Exception):
    """The card database answered with an error (not 'not found')."""


def _check(r):
    if r.status_code >= 500:
        raise SourceDown(f"the card database had a server error ({r.status_code})")
    r.raise_for_status()


def _card_api_once(path, params, timeout):
    global _blocked_until
    with _gate:
        now = time.time()
        if now < _blocked_until:
            raise SourceBusy(_blocked_until - now + 1)
        start = max(now, _next_slot["t"])
        if start - now > MAX_QUEUE_WAIT:
            raise SourceBusy(start - now)
        _next_slot["t"] = start + REQUEST_GAP
    wait = start - time.time()
    if wait > 0:
        time.sleep(wait)
    headers = dict(HEADERS)
    if API_KEY["key"]:
        headers["X-Api-Key"] = API_KEY["key"]
    r = requests.get(API + path, params=params, headers=headers, timeout=timeout)
    if r.status_code == 429:              # we were told to back off: do so for a while
        with _gate:
            _blocked_until = time.time() + 60
        raise SourceBusy(60)
    return r


CARD_FIELDS = "id,name,supertype,subtypes,hp,types,number,rarity,set,images,tcgplayer"


def _q(text):
    """Text that is safe inside a quoted search term."""
    return str(text or "").replace("\\", " ").replace('"', " ").strip()


def _search(q, limit=250, order="-set.releaseDate"):
    """One search. Returns parsed cards, [] when nothing matches, None if the search was refused."""
    r = card_api("/cards", {"q": q, "pageSize": max(1, min(250, limit)), "orderBy": order,
                            "select": CARD_FIELDS})
    if r.status_code == 400:
        return None
    if r.status_code == 404:
        return []
    _check(r)
    return [_parse_card(c) for c in r.json().get("data", [])][:limit]


_PRINT_CACHE = {}
_SEARCH_LOCKS = {}
_SEARCH_LOCKS_GUARD = threading.Lock()


def _cached(key, make):
    """Ask the database once per key (two threads asking the same thing share one call)."""
    if key in _PRINT_CACHE:
        return [dict(m) for m in _PRINT_CACHE[key]]
    with _SEARCH_LOCKS_GUARD:
        lock = _SEARCH_LOCKS.setdefault(key, threading.Lock())
    with lock:
        if key in _PRINT_CACHE:
            return [dict(m) for m in _PRINT_CACHE[key]]
        out = make()
        if out:
            if len(_PRINT_CACHE) > 60:
                _PRINT_CACHE.clear()
            _PRINT_CACHE[key] = [dict(m) for m in out]
        return out


def prints_for_names(names):
    """Every printing of up to 6 exact card names, newest first, in as few requests as possible."""
    names = [n for n in dict.fromkeys(_q(n) for n in names) if n][:6]
    if not names:
        return []

    def make():
        out = _search(" OR ".join(f'!name:"{n}"' for n in names))
        if out is None:                   # the combined search was refused: ask one name at a time
            out = []
            for n in names:
                out += _search(f'!name:"{n}"') or []
        # names with symbols (Nidoran ♀, ... δ) don't always match an exact search: for any that
        # came back empty, search the plain words and keep the cards whose name matches
        def same(a, b):                   # exact apart from spacing and capitals (keeps the ♀ / ♂)
            return re.sub(r"\s+", "", a).lower() == re.sub(r"\s+", "", b).lower()

        for n in names:
            if _has_symbol(n) and not any(same(m["name"], n) for m in out):
                plain = re.sub(r"[^\w\s'.\-]", " ", n).strip()
                if len(plain) >= 3:
                    extra = _search(f'name:"{plain}"') or []
                    seen = {m["sid"] for m in out}
                    out += [m for m in extra if norm(m["name"]) == norm(n) and m["sid"] not in seen]
        return out

    return _cached(("names",) + tuple(sorted(n.lower() for n in names)), make)


def _has_symbol(name):
    return any(not (ch.isalnum() or ch in " '.-:&") for ch in str(name))


def search_by_name(name):
    """Every printing of a card name. Forgiving: tries a looser search when the exact name fails."""
    name = _q(name)
    if not name:
        return []
    out = prints_for_names([name])
    if not out:
        out = _cached(("loose", name.lower()), lambda: _search(f'name:"{name}"', limit=120) or [])
    if not out and " " not in name and len(name) >= 3:
        out = _cached(("wild", name.lower()), lambda: _search(f"name:{name}*", limit=120) or [])
    return out


def norm_number(n):
    """For comparing collector numbers: '025' -> '25', 'TG05' -> 'TG5', 'sv001' -> 'SV1'."""
    m = re.match(r"^([A-Za-z]*)0*(\d+)([A-Za-z]?)$", str(n or "").strip())
    if not m:
        return str(n or "").strip().upper()
    return (m.group(1) + m.group(2) + m.group(3)).upper()


def card_by_id(cid):
    """One card by its id (like sv8pt5-36): the simplest request the database has."""
    def make():
        r = card_api("/cards/" + requests.utils.quote(cid, safe="-"))
        if r.status_code in (400, 404):
            return []
        _check(r)
        return [_parse_card(r.json().get("data") or {})]
    return _cached(("id", cid.lower()), make)


def cards_by_number(number, total=None, set_code=None, sets=None):
    """The printings with this collector number, narrowed by the set code printed on the card
    (like SVI) or by the set's printed total (the 165 in 025/165).
    With the set list loaded, the set is worked out here and the card is asked for by its id
    (set id + number, like sv8pt5-36). Otherwise every card with that number is fetched and the
    right set picked out here."""
    num = re.sub(r"[^A-Za-z0-9]", "", str(number or "")).upper()
    code = re.sub(r"[^A-Za-z0-9]", "", str(set_code or "")).upper()
    tot = _int(total) if str(total or "").isdigit() else 0
    if not num or not (code or tot):
        return []
    if sets is not None and getattr(sets, "ready", False):
        if code:
            cands = [sets.codes[code]] if code in sets.codes else \
                    [x for x in sets.sets.values() if x["id"].upper() == code]
        else:
            cands = [x for x in sets.sets.values() if x.get("total") == tot]
        gallery = num[:2] in ("TG", "GG")   # Trainer / Galarian Gallery numbers are like TG26
        cands = [x for x in cands if x["id"].lower().endswith(("tg", "gg")) == gallery] or cands
        cands = sorted(cands, key=lambda x: x.get("released", ""), reverse=True)[:6]
        out = []
        for st in cands:
            for v in dict.fromkeys([norm_number(num), num]):
                got = card_by_id(f"{st['id']}-{v}")
                if got:
                    out += got
                    break
        if out:
            return out
    variants = list(dict.fromkeys([num, norm_number(num)]))
    q = " OR ".join(f"number:{v}" for v in variants)
    found = _cached(("number", q), lambda: _search(q, limit=250) or [])
    want = norm_number(num)
    out = [m for m in found if norm_number(m["number"]) == want and
           ((code and (m["set_code"] == code or m["set_id"].upper() == code)) or
            (not code and m["set_total"] == tot))]
    return out


TYPED_PAIR_RE = re.compile(r"^\s*#?([A-Za-z]{0,4}\d{1,3}[A-Za-z]?)\s*/\s*([A-Za-z]{0,4}\d{1,3})\s*$")
TYPED_CODE_RE = re.compile(r"^\s*([A-Za-z][A-Za-z0-9.\-]{1,9})\s+#?([A-Za-z]{0,4}\d{1,3}[A-Za-z]?)\s*$")


def parse_typed_number(text):
    """What a person typed into the name box:
    '025/165' -> ('025', '165', None)   'SVI 25' -> ('25', None, 'SVI')   anything else -> None."""
    m = TYPED_PAIR_RE.match(text or "")
    if m:
        return m.group(1), m.group(2), None
    m = TYPED_CODE_RE.match(text or "")
    if m and any(ch.isdigit() for ch in m.group(2)):
        return m.group(2), None, m.group(1)
    return None


def name_autocomplete(text):
    """Card names that start with the text (used only until the local name list has loaded)."""
    t = _q(text)
    if len(t) < 2:
        return []
    q = f"name:{t}*" if " " not in t else f'name:"{t}"'
    r = card_api("/cards", {"q": q, "pageSize": 60, "select": "name", "orderBy": "name"})
    if r.status_code != 200:
        return []
    return list(dict.fromkeys(str(c.get("name")) for c in r.json().get("data", []) if c.get("name")))


def cards_by_ids(ids, progress=None):
    """Current records for card ids (40 per request, politely). Used to refresh prices."""
    ids = list(dict.fromkeys(i for i in ids if i))
    out = []
    for i in range(0, len(ids), 40):
        chunk = ids[i:i + 40]
        r = card_api("/cards", {"q": " OR ".join(f'id:"{_q(x)}"' for x in chunk), "pageSize": 250,
                                "select": CARD_FIELDS}, timeout=30)
        if r.status_code != 200:
            raise RuntimeError(f"the card database answered {r.status_code}")
        out.extend(_parse_card(c) for c in r.json().get("data", []))
        if progress:
            progress(min(len(ids), i + 40), len(ids))
    return out


def fetch_bytes(url):
    """Download a picture from the card image server."""
    try:
        r = requests.get(url, headers=HEADERS, timeout=15)
        r.raise_for_status()
        return r.content
    except requests.RequestException:
        return None


def decode_image(blob):
    if not blob:
        return None
    try:
        return cv2.imdecode(np.frombuffer(blob, np.uint8), cv2.IMREAD_COLOR)
    except Exception:
        return None


_IMG_CACHE = {}
_BLOB_CACHE = {}


def art_blob(url):
    """A card picture's bytes (kept for a while so thumbnails don't download it twice)."""
    if not url:
        return None
    if url in _BLOB_CACHE:
        return _BLOB_CACHE[url]
    blob = fetch_bytes(url)
    if blob and len(blob) < 400_000:
        if len(_BLOB_CACHE) > 150:
            _BLOB_CACHE.clear()
        _BLOB_CACHE[url] = blob
    return blob


def fetch_ref(url):
    """A small decoded copy of an official card picture (cached, so it is only fetched once).
    It is the whole card, the same shape as our straightened photo, so the same parts can be compared."""
    if url in _IMG_CACHE:
        return _IMG_CACHE[url]
    img = decode_image(art_blob(url))
    if img is None:
        return None
    img = cv2.resize(img, (CARD_W // 4, CARD_H // 4), interpolation=cv2.INTER_AREA)
    if len(_IMG_CACHE) > 300:
        _IMG_CACHE.clear()
    _IMG_CACHE[url] = img
    return img


# ------------------------------------------------------------------ updates
RELEASE_ASSET_SUFFIX = "-Setup.exe"
REPO_RE = re.compile(r"^[A-Za-z0-9_.-]{1,100}/[A-Za-z0-9_.-]{1,100}$")


class UpdateError(Exception):
    """A problem checking for or installing an update, in words a person can read."""


def parse_version(text):
    return tuple(int(x) for x in re.findall(r"\d+", text or ""))


def find_update(repo, current):
    """Ask GitHub for the newest release of `repo`. Returns None when `current` is
    up to date, otherwise {"version", "url", "size", "sha256", "notes"}."""
    if not REPO_RE.match(repo or ""):
        raise UpdateError("This copy doesn't know where to look for updates. Open Settings "
                          "and type your GitHub address (like yourname/your-repo).")
    try:
        r = requests.get(f"https://api.github.com/repos/{repo}/releases/latest",
                         headers={"User-Agent": HEADERS["User-Agent"],
                                  "Accept": "application/vnd.github+json"}, timeout=12)
    except requests.RequestException:
        raise UpdateError("Couldn't reach GitHub - check your internet connection.") from None
    if r.status_code == 404:
        raise UpdateError("No release found. The GitHub repository must be public, and its "
                          "build must have finished successfully.")
    if r.status_code in (403, 429):
        raise UpdateError("GitHub asked us to try again later. Wait a few minutes.")
    if r.status_code != 200:
        raise UpdateError(f"GitHub answered with an error ({r.status_code}).")
    data = r.json()
    latest = str(data.get("tag_name", "")).lstrip("vV")
    if not parse_version(latest) or parse_version(latest) <= parse_version(current):
        return None
    prefix = f"https://github.com/{repo}/releases/download/"
    for a in data.get("assets", []):
        url = str(a.get("browser_download_url", ""))
        if str(a.get("name", "")).endswith(RELEASE_ASSET_SUFFIX) and url.startswith(prefix):
            digest = str(a.get("digest") or "")
            return {"version": latest, "url": url, "size": int(a.get("size") or 0),
                    "sha256": digest.split(":", 1)[1].lower() if digest.startswith("sha256:") else "",
                    "notes": str(data.get("body") or "").strip()[:700]}
    raise UpdateError("The newest release has no installer attached yet. Try again in a few minutes.")


def download_update(info, progress=None):
    """Download the installer and check it is complete (and matches its checksum when
    GitHub provides one). Returns the file's path."""
    dest = Path(tempfile.mkdtemp(prefix="pokemon_update_")) / "Pokemon-Card-Scanner-Setup.exe"
    digest, got = hashlib.sha256(), 0
    try:
        with requests.get(info["url"], headers={"User-Agent": HEADERS["User-Agent"]},
                          stream=True, timeout=30) as r:
            r.raise_for_status()
            total = int(r.headers.get("Content-Length") or info.get("size") or 0)
            with open(dest, "wb") as f:
                for chunk in r.iter_content(65536):
                    f.write(chunk)
                    digest.update(chunk)
                    got += len(chunk)
                    if progress and total:
                        progress(min(1.0, got / total))
    except requests.RequestException:
        raise UpdateError("The download was interrupted. Check your connection and try again.") from None
    if info.get("size") and got != info["size"]:
        raise UpdateError("The download was incomplete, so it was not installed.")
    if info.get("sha256") and digest.hexdigest() != info["sha256"]:
        raise UpdateError("The download didn't match its checksum, so it was not installed.")
    with open(dest, "rb") as f:
        if f.read(2) != b"MZ":
            raise UpdateError("The downloaded file isn't a Windows installer, so it was not run.")
    return dest


def launch_installer(path):
    """Start the installer (it closes this app, upgrades it in place, and reopens it)."""
    subprocess.Popen([str(path), "/SILENT", "/CLOSEAPPLICATIONS", "/NORESTART",
                      "/SUPPRESSMSGBOXES"], close_fds=True)


# ---------------------------------------------------------------- key binds
# (id, what it does, default key). Keys are stored as Tk key names, e.g. "space",
# "Control-e", "F5". An empty string means "not assigned".
ACTIONS = [
    ("snap", "Snap a card with the camera", "space"),
    ("auto", "Switch Manual / Auto capture", "a"),
    ("finish", "Switch new scans Normal / Holo / Reverse holo / Texture foil", "t"),
    ("card_mode", "Switch card type Pokémon / Trainer / Energy", "m"),
    ("scan_action", "Switch scan action Add / Find", "s"),
    ("batch_mode", "Switch Batch mode on / off", "b"),
    ("phone", "Open the phone link", "p"),
    ("photo", "Add from a photo file", "o"),
    ("add_name", "Add by name or number", "n"),
    ("qty_up", "+1 on the selected cards", "plus"),
    ("qty_down", "-1 on the selected cards", "minus"),
    ("flip", "Change the finish of the selected cards", "f"),
    ("remove", "Remove the selected cards", "Delete"),
    ("new_deck", "Start a new deck", "Control-n"),
    ("next_deck", "Switch to the next deck", "d"),
    ("export_view", "Export the current view", "Control-e"),
    ("export_all", "Export all cards", ""),
    ("export_sites", "Export for other websites", ""),
    ("undo", "Undo the last card added", "Control-z"),
    ("settings", "Open Settings", "Control-comma"),
    ("update", "Check for updates", ""),
    ("exit", "Exit the app", "Control-q"),
]
DEFAULT_KEYS = {a: k for a, _, k in ACTIONS}
ACTION_LABELS = {a: label for a, label, _ in ACTIONS}
_MODIFIER_KEYS = {"Shift_L", "Shift_R", "Control_L", "Control_R", "Alt_L", "Alt_R", "Meta_L",
                  "Meta_R", "Caps_Lock", "Num_Lock", "Super_L", "Super_R", "ISO_Level3_Shift"}
_RESERVED_KEYS = {"Tab", "Return", "Escape", "Up", "Down", "Left", "Right", "Prior", "Next",
                  "Home", "End"}
_KEY_NAMES = {"space": "Space", "plus": "+", "minus": "-", "equal": "=", "comma": ",",
              "period": ".", "Delete": "Delete", "BackSpace": "Backspace", "Insert": "Insert"}


def format_key(key):
    if not key:
        return "(none)"
    *mods, sym = key.split("-")
    name = _KEY_NAMES.get(sym, sym.upper() if len(sym) == 1 else sym)
    return "+".join([("Ctrl" if m == "Control" else m) for m in mods] + [name])


def key_has_modifier(key):
    *mods, sym = key.split("-")
    return bool(mods) or (sym[:1] == "F" and sym[1:].isdigit())


def key_patterns(key):
    """The Tk binding strings for a stored key (letters work with Caps Lock too, and
    the plus / minus keys also answer to = and the number pad)."""
    *mods, sym = key.split("-")
    syms = [sym.lower(), sym.upper()] if len(sym) == 1 and sym.isalpha() else [sym]
    syms += {"plus": ["equal", "KP_Add"], "minus": ["KP_Subtract"]}.get(sym, [])
    return ["<" + "-".join(mods + ["Key", x]) + ">" for x in syms]


def event_to_key(event):
    """A key press -> stored key text, or None for a bare modifier / unusable key."""
    sym = event.keysym
    if sym in _MODIFIER_KEYS:
        return None
    mods = []
    if event.state & 0x4:
        mods.append("Control")
    if event.state & (0x20000 if os.name == "nt" else 0x8):
        mods.append("Alt")
    if len(sym) == 1 and sym.isalpha():
        sym = sym.lower()
    if sym in _RESERVED_KEYS and not mods:
        return "reserved"
    return "-".join(mods + [sym])


# --------------------------------------------------------------- card names
def norm(s):
    """Lowercase letters/digits/spaces only, accents removed."""
    s = s.lower().replace("æ", "ae")
    s = unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode("ascii")
    s = re.sub(r"[^a-z0-9 ]+", "", s)
    return re.sub(r"\s+", " ", s).strip()


def grams(s):
    s = f" {s} "
    return {s[i:i + 3] for i in range(len(s) - 2)}


def similarity(a, b):
    """0..1 - how alike two normalised names are (also credits partial reads)."""
    if a == b:
        return 1.0
    best = difflib.SequenceMatcher(None, a, b, autojunk=False).ratio()
    if len(a) + 2 < len(b):  # the reader may have caught only the start of a long name
        part = difflib.SequenceMatcher(None, a, b[:len(a) + 2], autojunk=False).ratio()
        best = max(best, part * 0.93)
    return best


_DIGIT_FIX = str.maketrans("0158", "olsb")


def read_variants(text):
    n = norm(text)
    fixed = norm(text.translate(_DIGIT_FIX))
    return [n] if fixed == n else [n, fixed]


class NameCatalog:
    """Every Pokémon card name (from the card database), cached on disk, for fuzzy matching.
    The database has no ready-made name list, so the first download pages through every card
    (about 80 requests, a few minutes in the background). It is refreshed every two weeks."""

    def __init__(self, path):
        self.path = Path(path)
        self.entries = []      # (normalised name, display name)
        self.postings = {}     # trigram -> entry indexes
        self.gcount = []       # number of trigrams in each entry
        self.ready = False
        self.progress = None   # (page, pages) while downloading
        self.failed = False

    def start(self):
        threading.Thread(target=self._run, daemon=True).start()

    def _run(self):
        names, age = None, None
        try:
            data = json.loads(self.path.read_text(encoding="utf-8"))
            names = data.get("names")
            age = time.time() - float(data.get("fetched", 0))
        except Exception:
            pass
        if names:
            self.build(names)              # use the saved list right away...
        if not names or (age is not None and age > 14 * 86400):
            try:                           # ...and refresh it in the background if old
                fresh = self._download()
                if fresh:
                    save_json(self.path, {"fetched": time.time(), "names": fresh})
                    self.build(fresh)
            except Exception:
                pass
            finally:
                self.progress = None

    def status(self):
        """One line for the screen about the name list."""
        if self.progress:
            return f"Downloading the card name list: page {self.progress[0]} of {self.progress[1]}"
        if self.ready:
            return f"Card name list ready ({len(self.entries):,} names)"
        if self.failed:
            return "The card name list couldn't be downloaded (the database had errors). It tries again next start."
        return "Card name list: starting..."

    def _download(self):
        part = self.path.with_name(self.path.stem + "_partial.json")
        found, page, pages = set(), 1, 1
        try:                       # carry on where a previous start stopped
            saved = json.loads(part.read_text(encoding="utf-8"))
            if time.time() - float(saved.get("started", 0)) < 7 * 86400:
                found, page = set(saved.get("names", [])), int(saved.get("next_page", 1))
                pages = max(page, int(saved.get("pages", page)))
        except Exception:
            pass
        started = time.time()
        while page <= pages:
            r = None
            for tries in range(10):        # the database is unreliable: be patient, page by page
                try:
                    r = card_api("/cards", {"select": "name", "pageSize": 250, "page": page,
                                            "orderBy": "id"}, timeout=60)
                    if r.status_code == 200:
                        break
                except SourceBusy as e:    # someone is scanning, or we were asked to wait
                    time.sleep(min(90, e.seconds))
                    continue
                except requests.RequestException:
                    pass
                r = None
                time.sleep(min(60, 5 * (tries + 1)))
            if r is None:
                self.failed = True
                return None
            js = r.json()
            found.update(str(c.get("name")) for c in js.get("data", []) if c.get("name"))
            pages = max(1, math.ceil(int(js.get("totalCount") or 0) / 250))
            self.progress = (page, pages)
            page += 1
            if page % 5 == 0:
                save_json(part, {"started": started, "names": sorted(found), "next_page": page, "pages": pages})
        try:
            part.unlink()
        except OSError:
            pass
        return sorted(found)

    def build(self, names):
        entries, seen = [], set()
        for full in names:
            n = norm(full or "")
            if n and (n, full) not in seen:
                seen.add((n, full))
                entries.append((n, full))
        postings, gcount = {}, []
        for i, (n, _) in enumerate(entries):
            gs = grams(n)
            gcount.append(len(gs))
            for g in gs:
                postings.setdefault(g, []).append(i)
        self.postings = postings
        self.gcount = gcount
        self.entries = entries
        self.ready = True

    def _shortlist(self, q, limit=300):
        """Entries sharing the most letter-triples with q (Dice score, so short
        exact names aren't crowded out by long names that merely contain them)."""
        qg = grams(q)
        counts = Counter()
        for g in qg:
            for i in self.postings.get(g, ()):
                counts[i] += 1
        nq = len(qg)
        best = heapq.nlargest(limit, ((2.0 * c / (nq + self.gcount[i]), i)
                                      for i, c in counts.items()))
        return [i for _, i in best]

    def rank(self, reads, limit=8):
        """reads: [(text, confidence)] -> [(card name, score 0..1)] best first."""
        if not self.ready:
            return []
        scores, agree = {}, {}
        for text, conf in reads:
            weight = 0.75 + 0.25 * max(0.0, min(1.0, conf))
            for q in read_variants(text):
                if len(q) < 3:
                    continue
                for i in self._shortlist(q):
                    nm, disp = self.entries[i]
                    s = similarity(q, nm)
                    if s * weight > scores.get(disp, 0.0):
                        scores[disp] = s * weight
                    if s >= 0.8:
                        agree[disp] = agree.get(disp, 0) + 1
        for disp in scores:
            scores[disp] = min(1.0, scores[disp] + min(0.06, 0.02 * (agree.get(disp, 1) - 1)))
        return sorted(scores.items(), key=lambda kv: -kv[1])[:limit]

    def suggest(self, text, limit=7):
        """Type-ahead: names starting with / containing what was typed, then close matches."""
        q = norm(text)
        if len(q) < 2 or not self.ready:
            return []
        out, seen = [], set()

        def add(disp):
            if disp not in seen and len(out) < limit:
                seen.add(disp)
                out.append(disp)

        starts = sorted((e for e in self.entries if e[0].startswith(q)), key=lambda e: len(e[0]))
        for _, disp in starts:
            add(disp)
        if len(out) < limit:
            words = sorted((e for e in self.entries if f" {q}" in e[0]), key=lambda e: len(e[0]))
            for _, disp in words:
                add(disp)
        if len(out) < limit:
            for _, disp in self.rank([(text, 0.6)], limit=limit):
                add(disp)
        return out


class SetCatalog:
    """Every set (cached on disk): its id, name, the code printed on newer cards (like SVI) and
    its printed card count (the 198 in 025/198). Used to check what was read from the small print."""

    def __init__(self, path):
        self.path = Path(path)
        self.sets = {}         # set id -> info
        self.codes = {}        # printed code -> info
        self.ready = False

    def start(self):
        threading.Thread(target=self._run, daemon=True).start()

    def _run(self):
        data, age = None, None
        try:
            saved = json.loads(self.path.read_text(encoding="utf-8"))
            data = saved.get("sets")
            age = time.time() - float(saved.get("fetched", 0))
        except Exception:
            pass
        if data:
            self.build(data)
        if not data or (age is not None and age > 14 * 86400):
            for _ in range(5):
                try:
                    r = card_api("/sets", {"pageSize": 250, "orderBy": "releaseDate"}, timeout=30)
                    r.raise_for_status()
                    fresh = [{"id": str(x.get("id") or "").lower(), "name": x.get("name", ""),
                              "code": str(x.get("ptcgoCode") or "").upper(),
                              "total": _int(x.get("printedTotal")), "series": x.get("series", ""),
                              "released": x.get("releaseDate", "")}
                             for x in r.json().get("data", []) if x.get("id")]
                    if fresh:
                        save_json(self.path, {"fetched": time.time(), "sets": fresh})
                        self.build(fresh)
                    break
                except SourceBusy as e:
                    time.sleep(min(90, e.seconds))
                except Exception:
                    break

    def build(self, sets):
        self.sets = {x["id"]: x for x in sets if x.get("id")}
        self.codes = {x["code"]: x for x in sets if x.get("code")}
        self.ready = bool(self.sets)

    def known_code(self, code):
        return str(code).upper() in self.codes

    def known_total(self, total):
        return any(x.get("total") == _int(total) for x in self.sets.values())


# ------------------------------------------------- finding and fixing a card
def order_quad(pts):
    """Order 4 points as top-left, top-right, bottom-right, bottom-left."""
    pts = np.asarray(pts, dtype="float32").reshape(4, 2)
    s = pts.sum(axis=1)
    d = pts[:, 0] - pts[:, 1]
    return np.array([pts[np.argmin(s)], pts[np.argmax(d)],
                     pts[np.argmax(s)], pts[np.argmin(d)]], dtype="float32")


def portrait_quad(q):
    wd = (np.linalg.norm(q[1] - q[0]) + np.linalg.norm(q[2] - q[3])) / 2
    ht = (np.linalg.norm(q[3] - q[0]) + np.linalg.norm(q[2] - q[1])) / 2
    return np.roll(q, -1, axis=0) if wd > ht else q


def _fit_quad(c, min_area, max_area):
    """A contour -> 4 card corners, or None. Rounded corners and fingers make the outline a
    few points too many, so the outline is simplified a little more each try until it has 4."""
    area = cv2.contourArea(c)
    if area < min_area or area > max_area:
        return None
    hull = cv2.convexHull(c)
    peri = cv2.arcLength(hull, True)
    pts = None
    for eps in (0.02, 0.03, 0.045, 0.06):
        approx = cv2.approxPolyDP(hull, eps * peri, True)
        if len(approx) == 4:
            pts = approx.reshape(4, 2)
            break
        if len(approx) < 4:
            break
    if pts is None:      # still not 4 corners: use the tightest rotated box if it fits well
        rect = cv2.minAreaRect(hull)
        rect_area = rect[1][0] * rect[1][1]
        if rect_area <= 0 or cv2.contourArea(hull) / rect_area < 0.85:
            return None
        pts = cv2.boxPoints(rect)
    q = order_quad(pts)
    wd = (np.linalg.norm(q[1] - q[0]) + np.linalg.norm(q[2] - q[3])) / 2
    ht = (np.linalg.norm(q[3] - q[0]) + np.linalg.norm(q[2] - q[1])) / 2
    if wd <= 0 or ht <= 0 or abs(min(wd, ht) / max(wd, ht) - CARD_RATIO) > 0.14:
        return None
    if not _card_shaped(q):
        return None
    if area / max(cv2.contourArea(q.astype("float32")), 1.0) < 0.85:
        return None          # the outline doesn't fill the 4 corners: a shadow or hand is attached
    return q


def _card_shaped(q):
    """A photographed card is a rectangle seen at a slight angle: corners near 90 degrees and
    opposite sides of similar length. A shadow stuck to the card makes a skewed shape instead."""
    sides = [np.linalg.norm(q[(i + 1) % 4] - q[i]) for i in range(4)]
    if min(sides) <= 0:
        return False
    for a, b in ((0, 2), (1, 3)):
        if min(sides[a], sides[b]) / max(sides[a], sides[b]) < 0.75:
            return False
    for i in range(4):
        v1, v2 = q[i - 1] - q[i], q[(i + 1) % 4] - q[i]
        cos = float(np.dot(v1, v2) / (np.linalg.norm(v1) * np.linalg.norm(v2)))
        if abs(cos) > 0.36:          # more than about 21 degrees away from square
            return False
    return True


def _card_masks(small):
    """Black-and-white pictures that separate the card from the table without relying on
    dark card borders: (1) how different each spot's colour is from the table, where the
    table's colour is taken from the edge of the picture, and (2) plain light / dark."""
    blur = cv2.GaussianBlur(small, (7, 7), 0)
    lab = cv2.cvtColor(blur, cv2.COLOR_BGR2LAB).astype(np.float32)
    h, w = lab.shape[:2]
    m = max(4, int(0.04 * min(h, w)))
    edge = np.concatenate([lab[:m].reshape(-1, 3), lab[-m:].reshape(-1, 3),
                           lab[:, :m].reshape(-1, 3), lab[:, -m:].reshape(-1, 3)])
    dist = np.linalg.norm(lab - np.median(edge, axis=0), axis=2)
    dist = np.clip(dist * (255.0 / max(float(dist.max()), 1.0)), 0, 255).astype(np.uint8)
    _, far = cv2.threshold(dist, 0, 255, cv2.THRESH_BINARY + cv2.THRESH_OTSU)
    gray = cv2.cvtColor(blur, cv2.COLOR_BGR2GRAY)
    _, light = cv2.threshold(gray, 0, 255, cv2.THRESH_BINARY + cv2.THRESH_OTSU)
    # colour strength: a yellow border is strongly coloured, a white or grey table and dark
    # shadows are not, even where their brightness is almost the same as the border's
    sat = cv2.cvtColor(blur, cv2.COLOR_BGR2HSV)[:, :, 1]
    _, vivid = cv2.threshold(sat, 0, 255, cv2.THRESH_BINARY + cv2.THRESH_OTSU)
    out = []
    for mask in (far, light, 255 - light, vivid):
        mask = cv2.morphologyEx(mask, cv2.MORPH_OPEN, np.ones((5, 5), np.uint8))
        mask = cv2.morphologyEx(mask, cv2.MORPH_CLOSE, np.ones((9, 9), np.uint8))
        out.append(mask)
    return out


def detect_card(frame):
    """Find a card-shaped outline in the picture. Returns 4 corner points (in the
    picture's own pixels) or None. Edges are tried first (good for dark borders); then the
    card is separated from the table by colour, which works for silver and yellow borders on
    a patterned table. The biggest card-shaped outline wins, so an outline drawn around the
    picture box or text box inside the card loses to the whole card."""
    h, w = frame.shape[:2]
    scale = 480.0 / max(h, w) if max(h, w) > 480 else 1.0
    small = cv2.resize(frame, None, fx=scale, fy=scale, interpolation=cv2.INTER_AREA) if scale != 1.0 else frame
    g = cv2.cvtColor(small, cv2.COLOR_BGR2GRAY)
    g = cv2.createCLAHE(clipLimit=3.0, tileGridSize=(8, 8)).apply(g)   # helps in dim rooms
    g = cv2.GaussianBlur(g, (5, 5), 0)
    sh, sw = g.shape
    lo_area, hi_area = 0.06 * sw * sh, 0.95 * sw * sh
    found = []
    for lo, hi in ((30, 90), (10, 45)):
        edges = cv2.Canny(g, lo, hi)
        edges = cv2.dilate(edges, np.ones((3, 3), np.uint8), iterations=1)
        cnts, _ = cv2.findContours(edges, cv2.RETR_LIST, cv2.CHAIN_APPROX_SIMPLE)
        for c in sorted(cnts, key=cv2.contourArea, reverse=True)[:10]:
            q = _fit_quad(c, lo_area, hi_area)
            if q is not None:
                found.append(q)
    for mask in _card_masks(small):
        cnts, _ = cv2.findContours(mask, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
        for c in sorted(cnts, key=cv2.contourArea, reverse=True)[:3]:
            q = _fit_quad(c, lo_area, hi_area)
            if q is not None:
                found.append(q)
    if not found:
        return None
    best = max(found, key=lambda q: _outline_score(q, sw, sh))
    centre = best.mean(axis=0)
    best = centre + (best - centre) * 1.015      # a sliver bigger, so text at the very edge isn't clipped
    best[:, 0] = np.clip(best[:, 0], 0, sw - 1)
    best[:, 1] = np.clip(best[:, 1], 0, sh - 1)
    return portrait_quad(best / scale)


def _skew_degrees(q):
    """How far the worst corner is from a right angle."""
    worst = 0.0
    for i in range(4):
        v1, v2 = q[i - 1] - q[i], q[(i + 1) % 4] - q[i]
        cos = float(np.dot(v1, v2) / max(np.linalg.norm(v1) * np.linalg.norm(v2), 1e-6))
        worst = max(worst, abs(np.degrees(np.arccos(max(-1.0, min(1.0, cos)))) - 90.0))
    return worst


def _edges_touched(q, w, h):
    """How many sides of the picture the outline runs into."""
    m = 0.015 * max(w, h)
    xs, ys = q[:, 0], q[:, 1]
    return int(xs.min() <= m) + int(xs.max() >= w - 1 - m) + int(ys.min() <= m) + int(ys.max() >= h - 1 - m)


def _outline_score(q, w=None, h=None):
    """Bigger is better, but:
    - a skewed outline (a shadow pulling a corner out) loses points: a few degrees is normal
      camera tilt, each degree beyond 6 costs 5% of the score;
    - an outline that runs into two or more sides of the picture is usually the table, not a card
      lying on it, so it keeps only a third of its score (it still wins if it is the only one)."""
    score = cv2.contourArea(q.astype("float32")) * max(0.05, 1.0 - max(0.0, _skew_degrees(q) - 6.0) / 20.0)
    if w is not None and _edges_touched(q, w, h) >= 2:
        score *= 0.33
    return score


def refine_quad(frame, quad):
    """Tighten a rough outline: run the single-card finder on a small crop around it."""
    h, w = frame.shape[:2]
    x, y, bw, bh = cv2.boundingRect(np.asarray(quad, dtype="int32"))
    pad = int(0.12 * max(bw, bh))
    x0, y0 = max(0, x - pad), max(0, y - pad)
    x1, y1 = min(w, x + bw + pad), min(h, y + bh + pad)
    if x1 - x0 < 40 or y1 - y0 < 40:
        return quad
    q = detect_card(frame[y0:y1, x0:x1])
    if q is None:
        return quad
    q = q + np.array([x0, y0], dtype="float32")
    old_a, new_a = cv2.contourArea(np.asarray(quad, dtype="float32")), cv2.contourArea(q.astype("float32"))
    if old_a <= 0 or not 0.75 <= new_a / old_a <= 1.3:
        return quad
    if np.linalg.norm(q.mean(axis=0) - np.asarray(quad).mean(axis=0)) > 0.12 * max(bw, bh):
        return quad
    # only small corrections: with cards close together the second look can reach into the
    # neighbouring card, so no corner may move more than 5% of the card's size
    moved = np.linalg.norm(order_quad(q) - order_quad(np.asarray(quad, dtype="float32")), axis=1).max()
    if moved > 0.05 * max(bw, bh):
        return quad
    return q


def find_cards(frame, max_cards=24):
    """Batch mode: find every card lying on a table in one picture.
    Returns a list of 4-corner outlines in reading order (rows top to bottom, left to right).
    Cards should be spread out so they don't touch, on a plain table. Pokémon card edges are
    yellow or silver, so a dark table should work best (not yet tested with real Pokémon cards)."""
    h, w = frame.shape[:2]
    scale = 1280.0 / max(h, w) if max(h, w) > 1280 else 1.0
    small = cv2.resize(frame, None, fx=scale, fy=scale, interpolation=cv2.INTER_AREA) if scale != 1.0 else frame
    g = cv2.cvtColor(small, cv2.COLOR_BGR2GRAY)
    g = cv2.createCLAHE(clipLimit=3.0, tileGridSize=(8, 8)).apply(g)
    g = cv2.GaussianBlur(g, (5, 5), 0)
    sh, sw = g.shape
    best = []          # outlines from every setting below; duplicates are dropped afterwards

    def consider(c, prio):
        q = _fit_quad(c, 0.004 * sw * sh, 0.6 * sw * sh)      # card-shaped, square-ish, filled
        if q is not None:
            best.append((prio, cv2.contourArea(q.astype("float32")), q))
            return
        for part in _split_touching(c, 0.004 * sw * sh, 0.6 * sw * sh, g):   # cards lying against each other
            best.append((prio, cv2.contourArea(part.astype("float32")), part))

    for lo, hi, close in ((30, 90, 5), (10, 45, 5), (20, 60, 11)):
        edges = cv2.Canny(g, lo, hi)
        edges = cv2.morphologyEx(edges, cv2.MORPH_CLOSE, np.ones((close, close), np.uint8))
        cnts, _ = cv2.findContours(edges, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
        for c in cnts:
            consider(c, 0)
    # edges after smoothing that keeps sharp edges but blurs wood grain: finds dark cards whose
    # thin silver border is the only thing that stands out from a dark table
    smooth = cv2.cvtColor(cv2.bilateralFilter(small, 9, 75, 75), cv2.COLOR_BGR2GRAY)
    for lo, hi in ((40, 120), (60, 160)):
        edges = cv2.morphologyEx(cv2.Canny(smooth, lo, hi), cv2.MORPH_CLOSE, np.ones((5, 5), np.uint8))
        cnts, _ = cv2.findContours(edges, cv2.RETR_LIST, cv2.CHAIN_APPROX_SIMPLE)
        for c in cnts:
            q = _fit_quad(c, 0.004 * sw * sh, 0.6 * sw * sh)
            if q is not None:
                best.append((1, cv2.contourArea(q.astype("float32")), q))
    # colour and light / dark separation (silver and yellow edges, patterned tables)
    for mask in _card_masks(small):
        cnts, _ = cv2.findContours(mask, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
        for c in cnts:
            consider(c, 1)      # used only where the edge search found nothing
    if not best:
        return []
    four = []
    for prio, a, q in best:      # card-shaped, but the table shows down the middle: a 2 x 2 group
        if _middle_line_darkness(q, g) < 0.6:
            oq = order_quad(q)
            tall = np.linalg.norm(oq[3] - oq[0]) >= np.linalg.norm(oq[1] - oq[0])
            for column in _split_quad(q, 2, g, side_by_side=tall):         # the two columns first
                four += [(prio, a / 4, piece) for piece in _split_quad(column, 2, g, side_by_side=False)]
    best += four
    med = float(np.median([a for _, a, _ in best]))
    grown = []
    for prio, a, q in best:      # a card-shaped outline 4 times the usual size: 4 cards in a square
        if 3.2 * med <= a <= 4.8 * med:
            for half in _split_quad(q, 2, g):
                grown += [(prio + 1, a / 4, piece) for piece in _split_quad(half, 2, g)]
        elif 1.6 * med <= a <= 2.4 * med and len(best) > 2:    # 2 cards side by side, looking card-shaped
            pieces = _split_quad(q, 2, g)
            if all(_card_ratio_ok(piece) for piece in pieces):
                grown += [(prio + 1, a / 2, piece) for piece in pieces]
    best += grown
    best = [t for t in best if 0.55 * med <= t[1] <= 1.8 * med]   # cards are all the same size
    best.sort(key=lambda t: (t[0], -t[1]))
    kept = []
    for _p, _a, q in best:      # drop outlines sitting inside one we already have
        cx, cy = q.mean(axis=0)
        if any(cv2.pointPolygonTest(k.astype("float32"), (float(cx), float(cy)), False) >= 0 for k in kept):
            continue
        kept.append(q)
    kept = kept[:max_cards]
    if not kept:
        return []
    row_h = float(np.median([np.linalg.norm(q[3] - q[0]) for q in kept]))
    kept.sort(key=lambda q: q.mean(axis=0)[1])
    rows, cur = [], [kept[0]]
    for q in kept[1:]:
        if abs(q.mean(axis=0)[1] - np.mean([x.mean(axis=0)[1] for x in cur])) <= 0.5 * row_h:
            cur.append(q)
        else:
            rows.append(cur)
            cur = [q]
    rows.append(cur)
    ordered = [q for r in rows for q in sorted(r, key=lambda x: x.mean(axis=0)[0])]
    return [refine_quad(frame, portrait_quad(q / scale)) for q in ordered]


def _card_ratio_ok(q):
    wd = (np.linalg.norm(q[1] - q[0]) + np.linalg.norm(q[2] - q[3])) / 2
    ht = (np.linalg.norm(q[3] - q[0]) + np.linalg.norm(q[2] - q[1])) / 2
    return wd > 0 and ht > 0 and abs(min(wd, ht) / max(wd, ht) - CARD_RATIO) <= 0.14


def _strip_of(q, gray, wide):
    """Straighten an outline so its long side (or, if wide, its width) runs down the picture.
    Returns (strip, matrix back to the photo) or (None, None)."""
    a, b, c, d = q
    long_len = int(max(np.linalg.norm(b - a), np.linalg.norm(c - d)) if wide else
                   max(np.linalg.norm(d - a), np.linalg.norm(c - b)))
    short_len = int(max(np.linalg.norm(d - a), np.linalg.norm(c - b)) if wide else
                    max(np.linalg.norm(b - a), np.linalg.norm(c - d)))
    if long_len < 20 or short_len < 10:
        return None, None
    src = np.array([a, d, c, b] if wide else [a, b, c, d], dtype="float32")
    dst = np.array([[0, 0], [short_len - 1, 0], [short_len - 1, long_len - 1], [0, long_len - 1]], dtype="float32")
    m = cv2.getPerspectiveTransform(src, dst)
    return cv2.warpPerspective(gray, m, (short_len, long_len)), np.linalg.inv(m)


def _split_quad(q, k, gray=None, side_by_side=None):
    """Cut a 4-corner outline into k pieces across its longer side, or side by side / one above
    the other when side_by_side is given. With the picture given, each cut goes along the darkest
    line near the even split (the strip of table or shadow between two cards), worked out on a
    straightened copy and mapped back, because a photo taken at an angle makes halfway on the
    card different from halfway along its edges in the photo."""
    q = order_quad(q)
    a, b, c, d = q                       # top-left, top-right, bottom-right, bottom-left
    wide = np.linalg.norm(b - a) + np.linalg.norm(c - d) >= np.linalg.norm(d - a) + np.linalg.norm(c - b)
    if side_by_side is not None:
        wide = side_by_side
    strip, back = _strip_of(q, gray, wide) if gray is not None else (None, None)
    if strip is None:                    # no picture: even, straight-line cuts
        t = [i / k for i in range(k + 1)]
        if wide:
            first = [a + (b - a) * f for f in t]
            second = [d + (c - d) * f for f in t]
        else:
            first = [a + (d - a) * f for f in t]
            second = [b + (c - b) * f for f in t]
    else:
        long_len, short_len = strip.shape[:2]
        prof = strip[:, int(short_len * 0.1):max(int(short_len * 0.9), int(short_len * 0.1) + 1)].mean(axis=1)
        prof = np.convolve(prof, np.ones(5) / 5.0, mode="same")
        rows = [0.0]
        for i in range(1, k):
            mid = int(long_len * i / k)
            win = max(3, int(long_len * 0.2 / k))
            lo, hi = max(1, mid - win), min(long_len - 1, mid + win)
            rows.append(float(lo + int(np.argmin(prof[lo:hi]))))
        rows.append(float(long_len - 1))

        def to_photo(x, y):
            v = back @ np.array([x, y, 1.0])
            return np.array([v[0] / v[2], v[1] / v[2]], dtype="float32")

        first = [to_photo(0, y) for y in rows]                 # along a-b (wide) or a-d (tall)
        second = [to_photo(short_len - 1, y) for y in rows]    # along d-c (wide) or b-c (tall)
        first[0], first[-1] = a, (b if wide else d)
        second[0], second[-1] = (d if wide else b), c
    if wide:
        return [order_quad([first[i], first[i + 1], second[i + 1], second[i]]) for i in range(k)]
    return [order_quad([first[i], second[i], second[i + 1], first[i + 1]]) for i in range(k)]


def _middle_line_darkness(q, gray):
    """Brightness of the line along the middle of an outline's short side (down the middle of a
    card's width, whichever way the card lies), against the outline's usual brightness. A single
    card is bright there (0.8 and up on testers' photos); two columns of cards have the table
    showing through (about 0.2). Measured across the short side, because across the long side
    every card has the dark edge of its picture box."""
    q = order_quad(q)
    a, b, c, d = q
    wd = (np.linalg.norm(b - a) + np.linalg.norm(c - d)) / 2
    ht = (np.linalg.norm(d - a) + np.linalg.norm(c - b)) / 2
    strip, _ = _strip_of(q, gray, wide=wd < ht)      # the short side runs down the strip
    if strip is None:
        return 1.0
    n, across = strip.shape[:2]
    prof = strip[:, int(across * 0.1):max(int(across * 0.9), int(across * 0.1) + 1)].mean(axis=1)
    prof = np.convolve(prof, np.ones(5) / 5.0, mode="same")
    mid, win = n // 2, max(3, int(n * 0.08))
    inner = prof[int(n * 0.08):int(n * 0.92)]
    base = float(np.median(inner)) if len(inner) else 0.0
    return float(prof[mid - win:mid + win].min()) / base if base > 0 else 1.0


def _split_touching(c, min_area, max_area, gray=None):
    """A blob that is 2 or 3 cards lying end to end (they touch, so they merge into one shape):
    if its outline is a well-filled rectangle 2 or 3 times as long as a card, cut it up."""
    area = cv2.contourArea(c)
    if area < 2 * min_area or area > 3 * max_area:
        return []
    hull = cv2.convexHull(c)
    rect = cv2.minAreaRect(hull)
    rw, rh = rect[1]
    if rw <= 0 or rh <= 0 or area / (rw * rh) < 0.85:
        return []
    ratio = min(rw, rh) / max(rw, rh)
    for k in (2, 3):
        if abs(ratio - CARD_RATIO / k) <= 0.06 / k:
            pieces = _split_quad(order_quad(cv2.boxPoints(rect)), k, gray)
            if all(_card_ratio_ok(piece) for piece in pieces):
                return pieces
    return []


def warp_card(frame, quad):
    """Straighten the card inside quad into a flat CARD_W x CARD_H picture."""
    dst = np.array([[0, 0], [CARD_W - 1, 0], [CARD_W - 1, CARD_H - 1], [0, CARD_H - 1]],
                   dtype="float32")
    m = cv2.getPerspectiveTransform(np.asarray(quad, dtype="float32"), dst)
    return cv2.warpPerspective(frame, m, (CARD_W, CARD_H), flags=cv2.INTER_CUBIC)


def card_box(frame, frac=BOX_HEIGHT_FRACTION):
    h, w = frame.shape[:2]
    bh = int(h * frac)
    bw = int(bh * CARD_RATIO)
    if bw > w:
        bw = w
        bh = int(bw / CARD_RATIO)
    x1, y1 = (w - bw) // 2, (h - bh) // 2
    return x1, y1, x1 + bw, y1 + bh


LAST_SOURCE = {"frame": None, "quad": None}     # the last photo a card was cut from (diagnostics)


def extract_card(frame, quad=None, frac=BOX_HEIGHT_FRACTION):
    """Best-effort flat picture of the card: outline if found, else the guide frame."""
    if quad is None:
        quad = detect_card(frame)
    LAST_SOURCE["frame"], LAST_SOURCE["quad"], LAST_SOURCE["quads"] = frame, quad, None
    if quad is not None:
        return warp_card(frame, quad)
    x1, y1, x2, y2 = card_box(frame, frac)
    return cv2.resize(frame[y1:y2, x1:x2], (CARD_W, CARD_H), interpolation=cv2.INTER_CUBIC)


def region_for(frame, quad):
    """The part of the picture to judge focus / brightness on."""
    h, w = frame.shape[:2]
    if quad is not None:
        x, y, bw, bh = cv2.boundingRect(np.asarray(quad, dtype="int32"))
        mx, my = int(bw * 0.1), int(bh * 0.1)
        x1, y1 = max(0, x + mx), max(0, y + my)
        x2, y2 = min(w, x + bw - mx), min(h, y + bh - my)
        if x2 - x1 > 20 and y2 - y1 > 20:
            return frame[y1:y2, x1:x2]
    x1, y1, x2, y2 = card_box(frame)
    return frame[y1:y2, x1:x2]


def sharpness_score(img):
    """Bigger = sharper. Drives the live focus check and picks the best frame."""
    g = cv2.cvtColor(img, cv2.COLOR_BGR2GRAY)
    g = cv2.resize(g, (320, max(1, int(g.shape[0] * 320 / g.shape[1]))))
    return float(cv2.Laplacian(g, cv2.CV_64F).var())


def brightness(img):
    return float(cv2.cvtColor(img, cv2.COLOR_BGR2GRAY).mean())


def enhance(card):
    """Brighten dark pictures and boost contrast so small text is readable."""
    lab = cv2.cvtColor(card, cv2.COLOR_BGR2LAB)
    l, a, b = cv2.split(lab)
    mean = float(l.mean())
    if mean < 105:
        gamma = np.log(125 / 255.0) / np.log(max(mean, 8.0) / 255.0)
        gamma = float(np.clip(gamma, 0.35, 1.0))
        lut = np.array([((i / 255.0) ** gamma) * 255 for i in range(256)], dtype="uint8")
        l = cv2.LUT(l, lut)
    l = cv2.createCLAHE(clipLimit=2.0, tileGridSize=(8, 8)).apply(l)
    return cv2.cvtColor(cv2.merge((l, a, b)), cv2.COLOR_LAB2BGR)


ART_BOX = (0.08, 0.10, 0.92, 0.52)           # the picture on a normal card (a first guess, tune it)


def art_region(card):
    """The same part of any whole-card picture: our straightened photo or the official image."""
    h, w = card.shape[:2]
    x0, y0, x1, y1 = ART_BOX
    return card[int(h * y0):int(h * y1), int(w * x0):int(w * x1)]


def art_similarity(photo, ref):
    """0..1 - how much two pictures of artwork look alike (layout and colour),
    tolerant of blur, brightness and colour casts."""
    def prep(img):
        img = cv2.resize(img, (48, 36), interpolation=cv2.INTER_AREA)
        img = cv2.GaussianBlur(img, (3, 3), 0)
        return cv2.cvtColor(img, cv2.COLOR_BGR2LAB).astype(np.float32)

    a, b = prep(photo), prep(ref)
    total, wsum = 0.0, 0.0
    for ch, wt in ((0, 0.5), (1, 0.25), (2, 0.25)):
        x = a[:, :, ch].ravel()
        y = b[:, :, ch].ravel()
        x = x - x.mean()
        y = y - y.mean()
        d = float(np.linalg.norm(x) * np.linalg.norm(y))
        if d < 1e-6:
            continue
        total += wt * float((x * y).sum() / d)
        wsum += wt
    return max(0.0, total / wsum) if wsum else 0.0


# ----------------------------------------------------------- reading a card
def clean_read(text):
    text = "".join(ch for ch in text if ch.isalnum() or ch in " ',-:.&")
    return re.sub(r"\s+", " ", text).strip(" .")


def ocr_lines(img):
    """[(text, confidence)] one entry per printed line, top to bottom."""
    try:
        result, _ = _get_ocr_engine()(img)
    except Exception:
        return []
    if not result:
        return []
    items = []
    for r in result:
        try:
            ys = [pt[1] for pt in r[0]]
            xs = [pt[0] for pt in r[0]]
            items.append((sum(ys) / len(ys), min(xs), max(ys) - min(ys), str(r[1]), float(r[2])))
        except (TypeError, ValueError, IndexError):
            continue
    items.sort()
    lines = []
    for y, x, h, text, conf in items:
        if lines and abs(y - lines[-1]["y"]) <= 0.6 * max(h, lines[-1]["h"], 1):
            lines[-1]["parts"].append((x, text, conf))
        else:
            lines.append({"y": y, "h": h, "parts": [(x, text, conf)]})
    out = []
    for ln in lines:
        parts = sorted(ln["parts"])
        out.append((" ".join(t for _, t, _ in parts), sum(c for _, _, c in parts) / len(parts)))
    return out


def _prep_strip(card, box, scale):
    h, w = card.shape[:2]
    x0, y0, x1, y1 = box
    strip = card[int(h * y0):int(h * y1), int(w * x0):int(w * x1)]
    return cv2.resize(strip, None, fx=scale, fy=scale, interpolation=cv2.INTER_CUBIC)


def _treatments(strip, grid=(4, 4)):
    gray = cv2.cvtColor(strip, cv2.COLOR_BGR2GRAY)
    clahe = cv2.createCLAHE(clipLimit=3.0, tileGridSize=grid).apply(gray)
    return {"plain": strip, "contrast": cv2.cvtColor(clahe, cv2.COLOR_GRAY2BGR),
            "inverted": cv2.cvtColor(255 - clahe, cv2.COLOR_GRAY2BGR)}


# ----------------------------------------------------- card types and small print
CARD_MODES = [("pokemon", "Pokémon"), ("trainer", "Trainer"), ("energy", "Energy")]
MODE_SUPERTYPE = {"pokemon": "Pokémon", "trainer": "Trainer", "energy": "Energy"}

# Where things are on a straightened card, as fractions (left, top, right, bottom). These are FIRST
# GUESSES: tune them from real photos with the crop_*.jpg pictures that 'Save diagnostic pictures'
# writes. Pokémon names sit top-left with HP top-right; Trainer and Energy names can sit lower.
TITLE_WIDE_BOX = (0.02, 0.0, 0.98, 0.20)     # tried when the normal strip gives nothing (older layouts)
TITLE_BOXES = {"pokemon": (0.03, 0.015, 0.80, 0.12),
               "trainer": (0.03, 0.02, 0.97, 0.20),
               "energy": (0.03, 0.02, 0.97, 0.20)}
NUMBER_BOX = (0.0, 0.905, 1.0, 0.998)       # the whole bottom edge, corner to corner: the number is
                                            # bottom-left on newer cards and bottom-right on older ones
NUMBER_BONUS_FULL = 0.35    # number AND set (code or printed total) agree: very strong evidence
NUMBER_BONUS_PART = 0.10    # only the number agrees
ART_COMPARE_LIMIT = 40      # how many printings get their picture compared per scan

_HP_RE = re.compile(r"\b[HN]\s?P\s*\d{0,3}\b|\b\d{2,3}\s*[HN]P\b")      # HP (holo shine can make it NP)
_SKIP_LINE_RE = re.compile(r"vo?lves|evolv|from\s?[A-Z][a-z]|put .* on|\bstage\s*\d\b.*\bfrom\b|nintendo|creatures|game\s*frea|illus", re.I)
TITLE_JUNK = {"basic", "stage", "stage1", "stage2", "trainer", "item", "supporter", "stadium",
              "tool", "pokemon", "hp", "lv", "level", "ace", "spec", "restored", "technical", "machine",
              "special"}


def title_variants(text):
    """A line read near the top of the card -> possible names (with and without words like BASIC)."""
    if _SKIP_LINE_RE.search(text):          # 'Evolves from Ivysaur' would match the wrong card
        return []
    # older cards print "LV.20 60 HP" after the name, often misread ("IV. 60HI"): stop there
    cut = re.split(r"\s(?=(?:[LI1l]\s?V\b|[LI1l]V[.,:]|\S*\d))", text, maxsplit=1)
    head = cut[0] if len(cut) > 1 and len(norm(cut[0])) >= 3 else None
    t = _HP_RE.sub(" ", text)
    t = re.sub(r"\b\d+\b", " ", t)          # stray numbers (HP without its letters, stage numbers)
    t = clean_read(t)
    words = [w for w in t.split() if norm(w) not in TITLE_JUNK and not _looks_like_label(w)]
    if not words:          # only a label like BASIC or STAGE 1: never a name ("Basic" matched Basic Energy)
        return []
    out = [t] if len(norm(t)) >= 3 else []
    # the small BASIC / STAGE label is often misread ("ASIS", "BAS1C"): when a line starts with a
    # short ALL-CAPS word followed by an ordinary name, also try the line without it
    if len(words) >= 2 and words[0].isupper() and 2 <= len(words[0]) <= 7 and not words[1].isupper():
        words = words[1:]
    kept = " ".join(words)
    if kept and kept != t and len(norm(kept)) >= 3:
        out.append(kept)
    if head:
        h = clean_read(" ".join(w for w in head.split() if norm(w) not in TITLE_JUNK and not _looks_like_label(w)))
        if len(norm(h)) >= 3 and h not in out:
            out.append(h)
    return out


def _looks_like_label(word):
    """A misread BASIC, STAGE or TRAINER label (all capitals, close in spelling)."""
    letters = [ch for ch in word if ch.isalpha()]
    if len(word) < 3 or not letters or sum(ch.isupper() for ch in letters) < 0.7 * len(letters):
        return False         # labels are printed in capitals (a misread may slip in one small letter)
    w = norm(word)
    return any(similarity(w, lab) >= 0.6 for lab in ("basic", "stage", "trainer", "supporter"))


def read_title_reads(card, mode, catalog=None, treatments=("plain", "contrast", "inverted"),
                     deadline=None, box=None):
    """[(text, confidence)] possible names read from the top of one picture, cheapest first."""
    if not ocr_available() or card is None:
        return []
    imgs = _treatments(_prep_strip(card, box or TITLE_BOXES.get(mode, TITLE_BOXES["pokemon"]), 2.0))
    reads = []
    for t in treatments:
        for text, conf in ocr_lines(imgs[t]):
            reads += [(v, conf) for v in title_variants(text)]
        if catalog is not None and catalog.ready and reads:
            top = catalog.rank(reads, limit=1)
            if top and top[0][1] >= 0.95:
                break
        if deadline and time.time() > deadline:
            break
    return reads


def read_name_reads(prepared, catalog, mode="pokemon"):
    """Read the name from each prepared picture, stopping once sure."""
    reads = []
    deadline = time.time() + 14          # never make the user wait much longer than this
    for n, card in enumerate(prepared[:2]):
        reads += read_title_reads(card, mode, catalog,
                                  ("plain", "contrast", "inverted") if n == 0 else ("contrast",), deadline)
        if catalog is not None and catalog.ready and reads:
            top = catalog.rank(reads, limit=1)
            if top and top[0][1] >= 0.95:
                break
        if time.time() > deadline:
            break
    if prepared and not reads:            # older layouts: look at the whole top of the card
        reads += read_title_reads(prepared[0], mode, catalog, ("plain", "contrast"), box=TITLE_WIDE_BOX)
    if prepared and (not reads or max(c for _, c in reads) < 0.5):
        reads += read_title_reads(cv2.rotate(prepared[0], cv2.ROTATE_180), mode, catalog,
                                  ("plain", "contrast"))          # upside down?
    return reads


def lookup_texts(reads, limit=3):
    """The reads most worth asking the database about: short, clean ones first (a label-free
    'Pupitar' beats a long misread line), then the first long word of the best read."""
    seen, out = set(), []
    ranked = sorted(reads, key=lambda r: (len(r[0].split()) > 2,
                                          any(len(w) > 13 for w in r[0].split()),   # words run together
                                          -round(r[1], 1), len(r[0].split())))
    for text, _ in ranked:
        k = norm(text)
        if len(k) >= 3 and k not in seen:
            seen.add(k)
            out.append(text)
    if reads:
        words = [w for w in max(reads, key=lambda r: r[1])[0].split() if len(w) >= 4 and not w.isupper()]
        if words and norm(words[0]) not in seen:
            out.append(words[0])
    return out[:limit]


def read_similarity(reads, name):
    """How well the best read fits a name (when the name didn't come from the name list)."""
    key = norm(name)
    return max((similarity(v, key) for t, _ in reads for v in read_variants(t)), default=0.0)


NUM_PAIR_RE = re.compile(r"(?<![A-Z0-9])((?:TG|GG|SV|RC|H)?[0-9OQDIL|]{1,3}[A-Z]?)\s*[/\\]\s*"
                         r"((?:TG|GG|SV|RC|H)?[0-9OQDIL|]{1,5})(?![0-9])")
PROMO_RE = re.compile(r"(?<![A-Z0-9])(SWSH|SVP|SM|XY|BW|DP|HGSS)\s*-?\s*([0-9OIL]{2,3})(?![0-9])")


def _fix_digits(s):
    """'O25' -> '025' but keep a prefix like TG or SV."""
    m = re.match(r"^(TG|GG|SV|RC|H)?(.*)$", s)
    return (m.group(1) or "") + m.group(2).translate(str.maketrans("OQDIL|", "000111"))


def _fix_total(tot, sets=None):
    """The rarity symbol after the number (a dot, diamond or star) is often read as one more digit:
    '33/124●' -> '1240'. No set has more than 3 digits of cards, so extra digits are dropped, and
    with the set list loaded a total that no set has is shortened if that gives a real one."""
    if not tot.isdigit():
        return tot
    tot = tot[:3]
    if sets is not None and getattr(sets, "ready", False) and not sets.known_total(tot):
        for shorter in (tot[:-1],):
            if len(shorter) >= 2 and sets.known_total(shorter):
                return shorter
    return tot


def parse_number(texts, sets=None):
    """Find the collector number in the small print along the bottom of a card.
    '025/165' -> [{'number': '025', 'total': '165', 'code': None}]. A set code printed on newer
    cards (like SVI) is only accepted when it is a real one. Most likely first, at most 3."""
    t = " ".join(texts).upper()
    out = []
    for a, b in NUM_PAIR_RE.findall(t):
        num, tot = _fix_digits(a), _fix_digits(b)
        if re.search(r"\d", num) and re.search(r"\d", tot):
            out.append({"number": num, "total": _fix_total(tot, sets), "code": None})
    if not out:
        for pre, digits in PROMO_RE.findall(t):
            out.append({"number": pre + _fix_digits(digits), "total": None, "code": None})
    if sets is not None and getattr(sets, "ready", False):
        # only words really printed in capitals (not "RS" out of an ordinary word), and the code
        # may be stuck to the language mark: "SCREN" is SCR + EN
        code = None
        for tok in re.findall(r"(?<![A-Za-z0-9])[A-Z][A-Z0-9]{1,6}(?![A-Za-z0-9])", " ".join(texts)):
            for v in (tok, tok[:-2] if len(tok) > 3 and tok.endswith("EN") else ""):
                if v and sets.known_code(v):
                    code = v
                    break
            if code:
                break
        if code:
            for g in out:
                g["code"] = code
    uniq, seen = [], set()
    for g in out:
        k = (norm_number(g["number"]), g["total"])
        if k not in seen:
            seen.add(k)
            uniq.append(g)
    return uniq[:3]


def read_number(card, sets=None):
    """OCR the small print along the bottom. Returns (guesses, raw lines)."""
    if not ocr_available() or card is None:
        return [], []
    imgs = _treatments(_prep_strip(card, NUMBER_BOX, 3.0), grid=(2, 8))
    raw = []
    for name in ("contrast", "plain", "inverted"):
        lines = [x for x, _ in ocr_lines(imgs[name])]
        raw.extend(lines)
        guesses = parse_number(lines, sets)
        if guesses:
            return guesses, raw
    guesses = parse_number(raw, sets)
    if guesses:
        return guesses, raw
    # the reader shrinks a long strip, so tiny print gets smaller still: read each corner on its own
    x0, y0, x1, y1 = NUMBER_BOX
    for corner in ((x0, y0, x0 + 0.45 * (x1 - x0), y1), (x1 - 0.45 * (x1 - x0), y0, x1, y1)):
        cimgs = _treatments(_prep_strip(card, corner, 4.0), grid=(2, 4))
        for name in ("contrast", "plain"):
            lines = [x for x, _ in ocr_lines(cimgs[name])]
            raw.extend(lines)
            guesses = parse_number(lines, sets)
            if guesses:
                return guesses, raw
    return [], raw


def number_fit(m, guesses):
    """How much the number read from the card supports this printing."""
    best = 0.0
    for g in guesses or []:
        tot = str(g.get("total") or "")
        same_set = bool((g.get("code") and g["code"] == m.get("set_code"))
                        or (tot.isdigit() and int(tot) == _int(m.get("set_total"))))
        if norm_number(g["number"]) != norm_number(m.get("number", "")):
            if same_set:
                best = max(best, 0.04)
            continue
        if same_set:
            return NUMBER_BONUS_FULL
        best = max(best, NUMBER_BONUS_PART)
    return best


def score_printing(m, name_scores, guesses, mode, art=None, art_stage=False):
    """How well one printing fits what was read: the name, the artwork and the number."""
    name_s = name_scores.get(m["name"])
    if name_s is None:
        name_s = max((s for n, s in name_scores.items() if norm(n) == norm(m["name"])), default=0.5)
    if art is None:
        base = 0.62 * name_s * (0.85 if art_stage else 1.0)    # couldn't compare its picture
    else:
        base = 0.5 * name_s + 0.5 * art
    hit = number_fit(m, guesses)
    base += hit
    if MODE_SUPERTYPE.get(mode) == m.get("supertype"):
        base += 0.03
    elif m.get("supertype") and name_s < 0.9:
        base -= 0.08       # e.g. an Energy card while scanning in Pokémon mode, on a weak name match
    detail = (f"name {int(round(name_s * 100))}  art " + (f"{int(round(art * 100))}" if art is not None else "-")
              + ("  no.ok" if hit >= NUMBER_BONUS_FULL else ""))
    return min(1.0, base), detail, hit


def number_text(m):
    num = str(m.get("number") or "")
    total = _int(m.get("set_total"))
    return f"{num}/{total}" if num and total else num


def lookup_names(ranked):
    """Which names to ask the database about. When the best name is clearly right, just that one
    (a smaller request, which the struggling database answers more reliably); else up to 4."""
    if ranked and ranked[0][1] >= 0.95:
        best = ranked[0][1]
        same = [n for n, s in ranked if abs(s - best) < 0.01]             # e.g. Nidoran ♂ and ♀
        rest = [s for n, s in ranked if abs(s - best) >= 0.01]
        if not rest or best - rest[0] >= 0.1:
            return same[:4]
    return [n for n, s in ranked[:4] if s >= 0.45] or [n for n, _ in ranked[:1]]


def _merge_prints(first, second):
    seen = {m.get("sid") for m in first}
    return first + [m for m in second if m.get("sid") not in seen]


def _rows(matches, limit=6):
    """The 'best guesses' list: the top printings."""
    rows = []
    for m in matches[:limit]:
        label = f"{m['name']}  -  {m.get('set', '?')} #{number_text(m)}"
        blob = _BLOB_CACHE.get(m.get("art_url", ""))
        rows.append({"name": m["name"], "label": label, "final": m.get("final"),
                     "name_score": m.get("final"), "art_score": m.get("art_score"),
                     "art_bytes": blob, "detail": m.get("detail", "")})
    return rows


def _warm_blobs(matches, limit=6):
    urls = [m["art_url"] for m in matches[:limit] if m.get("art_url")]
    with ThreadPoolExecutor(max_workers=6) as ex:
        list(ex.map(art_blob, urls))


def _payload(ms, reads, mode, note="", hit=None, confirmed=None):
    return {"cands": _rows(ms), "matches": ms, "reads": list(reads), "mode": mode,
            "note": note, "hit": hit, "confirmed": confirmed}


BATCH_MIN_CONF = 0.55       # batch mode: below this a card is "couldn't tell" and goes to the back


def _art_pass(ms, photo_art, limit):
    """Compare the picture for the first `limit` printings; stores art_score on each."""
    scores = rank_printings_by_art(photo_art, ms, limit=limit)
    for i, sc in scores.items():
        ms[i]["art_score"] = sc
    return scores


def recognize(cards, catalog, debug_dir=None, online=True, emit=None, mode="pokemon",
              sets=None, read_num=True):
    """Work out which card (and which printing) this is. cards: straightened pictures, sharpest first.
    mode: "pokemon", "trainer" or "energy" (where to look for the name, and a small preference).
    emit(kind, value) is called as results arrive so the screen can update early:
      "names" - first guesses (fast), "art" - printings with artwork and number compared.
    Returns {"reads", "cands", "matches": printings or None, "notes", "mode", "hit", "confirmed",
    "number_reads", "guesses", "note"}"""
    emit = emit or (lambda kind, value: None)
    mode = mode if mode in MODE_SUPERTYPE else "pokemon"
    prepared = [enhance(c) for c in cards]
    notes = []

    def names_from(reads):
        scores = dict(catalog.rank(reads, limit=8)) if catalog is not None and catalog.ready else {}
        if reads and online and (catalog is None or not catalog.ready or max(scores.values(), default=0.0) < 0.7):
            try:   # the local name list is unsure (or not loaded yet): ask the database too
                for text in lookup_texts(reads):
                    found = name_autocomplete(text)[:5]
                    for nm in found:
                        scores.setdefault(nm, max(0.45, read_similarity(reads, nm)))
                    if found:
                        break
            except SourceBusy as e:
                notes.append(str(e))
            except Exception:
                pass
        return scores

    reads = read_name_reads(prepared, catalog, mode) if prepared else []
    name_scores = names_from(reads)
    ranked = sorted(name_scores.items(), key=lambda kv: -kv[1])[:6]
    name_cands = [{"name": n, "name_score": s, "art_score": None, "final": s, "art_bytes": None}
                  for n, s in ranked]
    emit("names", {"cands": [dict(c) for c in name_cands], "reads": list(reads), "mode": mode})

    guesses, number_reads = (read_number(cards[0], sets) if (read_num and cards) else ([], []))
    if read_num and cards and not guesses and (not ranked or ranked[0][1] < 0.8):
        # nothing along the bottom and no sure name: is the card upside down in the photo?
        flipped = [cv2.rotate(c, cv2.ROTATE_180) for c in cards]
        g2, raw2 = read_number(flipped[0], sets)
        if g2:
            cards, guesses = flipped, g2
            number_reads = number_reads + ["(the card was upside down - turned it round)"] + raw2
            prepared = [enhance(c) for c in cards]
            reads2 = read_name_reads(prepared, catalog, mode)
            scores2 = names_from(reads2)
            if max(scores2.values(), default=0.0) >= max(name_scores.values(), default=0.0):
                reads, name_scores = reads2, scores2
                ranked = sorted(name_scores.items(), key=lambda kv: -kv[1])[:6]
                name_cands = [{"name": n, "name_score": s, "art_score": None, "final": s, "art_bytes": None}
                              for n, s in ranked]
                emit("names", {"cands": [dict(c) for c in name_cands], "reads": list(reads), "mode": mode})
    base = {"reads": reads, "notes": notes, "mode": mode, "number_reads": number_reads,
            "guesses": guesses, "hit": None, "confirmed": None,
            "name_list": catalog.status() if catalog is not None else ""}

    def finish(res):
        if debug_dir:
            try:
                save_debug(debug_dir, cards, res, mode)
            except Exception:
                pass
        return res

    if not online or not (ranked or guesses):
        note = ("No internet, so the card can't be looked up." if not online else
                "Couldn't read this card. Type a few letters of its name, or its number (like 025/165).")
        if online and catalog is not None and not catalog.ready:
            note += f" ({catalog.status()} - reading names works much better once it's done.)"
        return finish(dict(base, cands=name_cands, matches=None, note=note))

    ms = []
    failed = None
    try:
        top = lookup_names(ranked)
        if top:
            ms = prints_for_names(top)
    except SourceBusy as e:
        notes.append(str(e))
    except Exception as e:  # noqa: BLE001 - recorded, and explained on screen
        failed = e
        log_error("card lookup (by name)")
    if guesses and not any(number_fit(m, guesses) >= NUMBER_BONUS_FULL for m in ms):
        try:       # the name may be misread, or its printing missing: look the number up by itself
            for g in guesses[:2]:
                tot = g.get("total") if str(g.get("total") or "").isdigit() else None
                extra = cards_by_number(g["number"], tot, g.get("code"), sets)
                if extra:
                    for m in extra:
                        name_scores.setdefault(m["name"], max(0.4, read_similarity(reads, m["name"])))
                    ms = _merge_prints(ms, extra)
                    break
        except SourceBusy as e:
            notes.append(str(e))
        except Exception as e:  # noqa: BLE001
            log_error("card lookup (by number)")
            if not ms:
                failed = e
            else:
                notes.append("The number lookup failed (database error), so the set may be wrong.")
    if not ms and failed is not None and online:
        time.sleep(4)          # the database often fails for a few seconds: try once more by itself
        try:
            top = lookup_names(ranked)
            ms = prints_for_names(top) if top else []
            if not ms and guesses:
                g = guesses[0]
                tot = g.get("total") if str(g.get("total") or "").isdigit() else None
                ms = cards_by_number(g["number"], tot, g.get("code"), sets)
            if ms:
                failed = None
        except Exception:  # noqa: BLE001
            log_error("card lookup (second try)")
    if not ms:
        if failed is not None:
            note = ("The card database didn't answer properly (it is being shut down by its owners and "
                    "often has errors). Wait a moment and press Search, or type the number again.")
        else:
            note = ("Couldn't find that card in the card database. Type its name and press Search, "
                    "or type its number (like 025/165).")
        emit("names", {"cands": [dict(c) for c in name_cands], "reads": list(reads), "mode": mode, "note": note})
        return finish(dict(base, cands=name_cands, matches=None, note=note))

    def rescore(art_stage):
        for m in ms:
            m["final"], m["detail"], m["num_hit"] = score_printing(m, name_scores, guesses, mode,
                                                                   m.get("art_score"), art_stage)
        ms.sort(key=lambda m: -m["final"])

    rescore(False)
    emit("names", _payload(ms, reads, mode, f"Read as {ms[0]['name']}. Comparing pictures..."))
    if prepared:
        _art_pass(ms, art_region(prepared[0]), ART_COMPARE_LIMIT)
    rescore(True)
    _warm_blobs(ms)
    top = ms[0]
    hit = top if top.get("num_hit", 0) >= NUMBER_BONUS_FULL else None
    if hit:
        note = f"Read as {top['name']}. The number on the card matches {top['set']} #{number_text(top)}. "
    elif guesses:
        g = guesses[0]
        note = (f"Read as {top['name']}. The number read was {g['number']}"
                + (f"/{g['total']}" if g.get("total") else "") + ", which didn't match for sure, so check the set. ")
    else:
        note = (f"Read as {top['name']}. The number at the bottom couldn't be read, so check the set "
                "(or type the number, like 025/165). ")
    emit("art", _payload(ms, reads, mode, note, hit, hit["sid"] if hit else None))
    return finish(dict(base, cands=_rows(ms), matches=ms, hit=hit,
                       confirmed=hit["sid"] if hit else None, note=note))


def save_debug(debug_dir, cards, res, mode="pokemon"):
    d = Path(debug_dir) / datetime.datetime.now().strftime("%Y%m%d_%H%M%S_%f")
    d.mkdir(parents=True, exist_ok=True)
    for i, c in enumerate(cards):
        write_image(d / f"card{i}.jpg", c)
    src = LAST_SOURCE.get("frame")
    if src is not None:     # the whole photo, with the outline the app found drawn in green
        try:
            view = src.copy()
            if LAST_SOURCE.get("quads"):          # batch: every card outline found in the photo
                for i, bq in enumerate(LAST_SOURCE["quads"], 1):
                    cv2.polylines(view, [np.asarray(bq, np.int32)], True, (0, 255, 0), 4)
                    cx, cy = np.asarray(bq).mean(axis=0)
                    cv2.putText(view, str(i), (int(cx), int(cy)), cv2.FONT_HERSHEY_SIMPLEX, 2.0, (0, 255, 0), 4)
            elif LAST_SOURCE.get("quad") is not None:
                cv2.polylines(view, [np.asarray(LAST_SOURCE["quad"], np.int32)], True, (0, 255, 0), 4)
            else:
                cv2.putText(view, "no card outline found - used the guide box", (20, 50),
                            cv2.FONT_HERSHEY_SIMPLEX, 1.2, (0, 0, 255), 3)
            f = 1280.0 / max(view.shape[:2])
            if f < 1:
                view = cv2.resize(view, None, fx=f, fy=f, interpolation=cv2.INTER_AREA)
            write_image(d / "photo.jpg", view)
        except Exception:  # noqa: BLE001
            pass

    def pct(v):
        return "-" if v is None else f"{v:.2f}"

    lines = [f"App version: {APP_VERSION}", f"Card type: {mode}", res.get("name_list", ""), "",
             "Name reads (text, confidence):"]
    lines += [f"  {t!r}  {c:.2f}" for t, c in res.get("reads", [])]
    lines += ["", "Small print along the bottom (raw lines):"]
    lines += [f"  {t!r}" for t in res.get("number_reads", [])]
    lines += ["", "Numbers found: " + (", ".join(
        g["number"] + (f"/{g['total']}" if g.get("total") else "") + (f" ({g['code']})" if g.get("code") else "")
        for g in res.get("guesses", [])) or "none")]
    lines += ["", "Guesses:"]
    for m in (res.get("matches") or [])[:10]:
        lines.append(f"  {m['name']}  {m.get('set', '?')} #{number_text(m)}  {m.get('detail', '')}  "
                     f"final={pct(m.get('final'))}")
    if not res.get("matches"):
        lines += [f"  {c['name']}  name={pct(c.get('name_score'))}" for c in res.get("cands", [])]
    if res.get("note"):
        lines += ["", f"Note: {res['note']}"]
    (d / "result.txt").write_text("\n".join(lines), encoding="utf-8")
    if cards:   # the crops the reader looked at, to help tune where things are on a card
        for name, box in (("title", TITLE_BOXES.get(mode, TITLE_BOXES["pokemon"])),
                          ("number", NUMBER_BOX), ("art", ART_BOX)):
            try:
                write_image(d / f"crop_{name}.jpg", _prep_strip(cards[0], box, 2.0))
            except Exception:
                pass
    try:
        prune_debug(debug_dir, DEBUG_KEEP)
    except Exception:  # noqa: BLE001 - tidying up must never break a scan
        pass


def rank_printings_by_art(photo_art, matches, limit=12):
    """Compare the photographed artwork with each printing's official picture.
    Returns {index: score} for the printings that could be compared."""
    todo = [(i, m["art_url"]) for i, m in enumerate(matches[:limit]) if m.get("art_url")]
    if not todo or photo_art is None:
        return {}

    def score(item):
        i, url = item
        img = fetch_ref(url)
        return i, (art_similarity(photo_art, art_region(img)) if img is not None else None)

    best = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        for i, sc in ex.map(score, todo):
            if sc is not None:
                best[i] = sc
    return best


# ------------------------------------------------------- filtering/sorting
def matches_type(card, type_filter):
    return type_filter == "All" or card.get("supertype", "") == type_filter


def matches_color(card, energy_filter):
    return energy_filter == "All" or energy_filter in (card.get("types") or [])


def get_view(cards, sort_name, type_filter, energy_filter):
    rows = [c for c in cards
            if matches_type(c, type_filter) and matches_color(c, energy_filter)]
    return sorted(rows, key=SORT_FUNCS[sort_name])


def color_text(card):
    return "/".join(card.get("types") or []) or "-"


def main_type(card):
    return card.get("supertype") or "?"


def finish_text(card):
    return finish_label(card.get("finish", "normal"))


def money(v):
    return f"${v:,.2f}"


def write_export(path, rows, header_lines, show_prices=False):
    total = sum(line_total(c) for c in rows)
    count = sum(c["qty"] for c in rows)
    name_w = max([len(c["name"]) for c in rows] + [4])
    set_w = max([len(c["set"]) for c in rows] + [3])
    type_w = max([len(main_type(c)) for c in rows] + [4])
    col_w = max([len(color_text(c)) for c in rows] + [6])
    num_w = max([len(number_text(c)) for c in rows] + [3])
    fin_w = max([len(finish_text(c)) for c in rows] + [6])
    line_w = name_w + set_w + type_w + col_w + num_w + fin_w + 20 + (21 if show_prices else 0)

    with open(path, "w", encoding="utf-8") as f:
        f.write("Pokemon card collection export\n")
        for h in header_lines:
            f.write(h + "\n")
        f.write("=" * line_w + "\n")
        head = (f"{'#':>3}  {'Qty':>3}  {'Name':<{name_w}}  {'Type':<{type_w}}  {'Energy':<{col_w}}  "
                f"{'Set':<{set_w}}  {'No.':<{num_w}}  {'Finish':<{fin_w}}")
        f.write(head + (f" {'Each':>9} {'Total':>10}" if show_prices else "") + "\n")
        f.write("-" * line_w + "\n")
        for i, c in enumerate(rows, 1):
            line = (f"{i:>3}  {c['qty']:>3}  {c['name']:<{name_w}}  {main_type(c):<{type_w}}  "
                    f"{color_text(c):<{col_w}}  {c['set']:<{set_w}}  {number_text(c):<{num_w}}  "
                    f"{finish_text(c):<{fin_w}}")
            if show_prices:
                each = money(c["price"]) if c["price"] else "n/a"
                tot = money(line_total(c)) if c["price"] else "n/a"
                line += f" {each:>9} {tot:>10}"
            f.write(line + "\n")
        f.write("-" * line_w + "\n")
        f.write(f"{count} cards ({len(rows)} different)"
                + (f", total value {money(total)} (last-known prices)" if show_prices else "") + "\n")


# ---------------------------------------------- finding a card across decks
def front_key(name):
    return norm(str(name))


def locate_card(name, decks):
    """decks = {deck name: [cards]} -> [(deck name, card)] for every card with this name."""
    key = front_key(name)
    return [(d, c) for d, cs in decks.items() for c in cs if front_key(c["name"]) == key]


# ---------------------------------------------- export for other websites
LIVE_SECTIONS = ["Pokémon", "Trainer", "Energy"]


def site_text_lines(rows):
    """A list in the Pokémon TCG Live style, grouped by card type:
        Pokémon: 4
        4 Pikachu ex SVI 57
    Returns (lines, how many had no set code + number to give)."""
    groups = {s: [] for s in LIVE_SECTIONS}
    missing = 0
    for c in rows:
        line = f"{c['qty']} {c['name']}"
        if c.get("set_code") and c.get("number"):
            line += f" {c['set_code']} {c['number']}"
        else:
            missing += 1
        groups[c.get("supertype") if c.get("supertype") in groups else "Pokémon"].append((c["qty"], line))
    lines = []
    for s in LIVE_SECTIONS:
        if groups[s]:
            if lines:
                lines.append("")
            lines.append(f"{s}: {sum(q for q, _ in groups[s])}")
            lines += [ln for _, ln in groups[s]]
    lines += ["", f"Total Cards: {sum(c['qty'] for c in rows)}"]
    return lines, missing


SITE_CSV_HEADER = ["Quantity", "Name", "Set", "Set Code", "Card Number", "Printed Total", "Finish",
                   "Rarity", "Card ID"]


def write_site_text(path, rows):
    lines, missing = site_text_lines(rows)
    Path(path).write_text("\n".join(lines) + "\n", encoding="utf-8")   # no header, no BOM
    return missing


def write_site_csv(path, rows):
    missing = 0
    with open(path, "w", encoding="utf-8", newline="") as f:      # plain UTF-8: a BOM breaks some importers
        w = csv.writer(f)
        w.writerow(SITE_CSV_HEADER)
        for c in rows:
            missing += not (c.get("set_code") and c.get("number"))
            w.writerow([c["qty"], c["name"], "" if c.get("set") in (None, "?") else c["set"],
                        c.get("set_code", ""), c.get("number", ""), c.get("set_total") or "",
                        finish_text(c), c.get("rarity", ""), c.get("sid", "")])
    return missing


# ------------------------------------------------------ storage: diagnostics and backups
DEBUG_KEEP_CHOICES = [30, 20, 10, 5, 0]          # 0 = keep everything
DEBUG_KEEP_DEFAULT = 20
DEBUG_KEEP = DEBUG_KEEP_DEFAULT                  # the app sets this from Settings
_DEBUG_RUN_RE = re.compile(r"^\d{8}_\d{6}_\d{6}$")


def load_keep(settings):
    v = settings.get("keep_diagnostics") if isinstance(settings, dict) else None
    return v if v in DEBUG_KEEP_CHOICES else DEBUG_KEEP_DEFAULT


def dir_size(path):
    total = 0
    for root, _dirs, files in os.walk(path):
        for f in files:
            try:
                total += os.path.getsize(os.path.join(root, f))
            except OSError:
                pass
    return total


def format_size(n):
    if n < 1024 * 1024:
        return f"{max(1, n // 1024) if n else 0} KB"
    return f"{n / (1024 * 1024):.1f} MB"


def debug_runs(debug_dir):
    """The diagnostic folders (one per scan), oldest first."""
    try:
        return sorted(p for p in Path(debug_dir).iterdir() if p.is_dir() and _DEBUG_RUN_RE.match(p.name))
    except OSError:
        return []


def prune_debug(debug_dir, keep):
    """Delete all but the newest `keep` diagnostic scans. Returns (folders removed, bytes freed)."""
    if not keep or keep <= 0:
        return 0, 0
    runs = debug_runs(debug_dir)
    gone, freed = 0, 0
    for d in runs[:-keep] if len(runs) > keep else []:
        size = dir_size(d)
        shutil.rmtree(d, ignore_errors=True)
        if not d.exists():
            gone += 1
            freed += size
    return gone, freed


class BackupError(Exception):
    pass


_BACKUP_DECK_RE = re.compile(r"^Decks/([^/\\]+)\.json$")
_BACKUP_SCAN_RE = re.compile(r"^Scans/([^/\\]+\.jpg)$")


def make_backup(zip_path, include_scans=False):
    """Zip the decks and settings (and optionally the scan pictures). Returns (decks, bytes)."""
    zip_path = Path(zip_path)
    zip_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = Path(str(zip_path) + ".tmp")
    names = list_decks()
    with zipfile.ZipFile(tmp, "w", zipfile.ZIP_DEFLATED) as z:
        for n in names:
            z.write(deck_path(n), f"Decks/{n}.json")
        if SETTINGS_FILE.exists():
            z.write(SETTINGS_FILE, "settings.json")
        if include_scans and SCANS_DIR.exists():
            for f in sorted(SCANS_DIR.glob("*.jpg")):
                z.write(f, f"Scans/{f.name}")
        z.writestr("backup_info.json", json.dumps(
            {"app": APP_NAME, "version": APP_VERSION, "made": datetime.datetime.now().isoformat(timespec="seconds"),
             "decks": names, "scans": bool(include_scans)}, indent=2))
    os.replace(tmp, zip_path)
    return len(names), zip_path.stat().st_size


def inspect_backup(zip_path):
    """Check a backup is one of ours and safe to read. Returns {'decks': {name: card count}, 'scans': n}."""
    try:
        z = zipfile.ZipFile(zip_path)
    except (OSError, zipfile.BadZipFile):
        raise BackupError("That file isn't a backup made by this app.") from None
    with z:
        infos = z.infolist()
        if sum(i.file_size for i in infos) > 2_000_000_000:
            raise BackupError("That backup is far too large to be one of ours.")
        decks, scans = {}, 0
        for i in infos:
            m = _BACKUP_DECK_RE.match(i.filename)
            if m:
                name = m.group(1)
                if clean_deck_name(name) != name or deck_name_problem(name):
                    raise BackupError(f"The backup has a deck with an unusable name ({name!r}).")
                if i.file_size > 80_000_000:
                    raise BackupError("A deck in that backup is too large to be real.")
                try:
                    data = json.loads(z.read(i).decode("utf-8"))
                except (ValueError, UnicodeDecodeError, zipfile.BadZipFile):
                    raise BackupError(f"The deck {name} in that backup is damaged.") from None
                if not isinstance(data, list):
                    raise BackupError(f"The deck {name} in that backup isn't a card list.")
                decks[name] = len(data)
            elif _BACKUP_SCAN_RE.match(i.filename):
                scans += 1
        if not decks:
            raise BackupError("That file isn't a backup made by this app (no decks inside).")
    return {"decks": decks, "scans": scans}


def restore_backup(zip_path):
    """Put a backup's decks back. Decks with the same name are replaced; other decks stay.
    A safety copy of what you have now is saved in Backups first.
    Returns {'decks': [...], 'safety': Path}."""
    info = inspect_backup(zip_path)
    ensure_dirs()
    safety = BACKUP_DIR / f"before-restore-{datetime.datetime.now():%Y%m%d-%H%M%S}.zip"
    make_backup(safety)
    with zipfile.ZipFile(zip_path) as z:
        for name in info["decks"]:
            target = deck_path(name)
            tmp = Path(str(target) + ".tmp")
            tmp.write_bytes(z.read(f"Decks/{name}.json"))
            os.replace(tmp, target)
        for i in z.infolist():
            m = _BACKUP_SCAN_RE.match(i.filename)
            if m and not (SCANS_DIR / m.group(1)).exists():
                SCANS_DIR.mkdir(parents=True, exist_ok=True)
                (SCANS_DIR / m.group(1)).write_bytes(z.read(i))
    return {"decks": list(info["decks"]), "safety": safety}


AUTO_BACKUP_KEEP = 5


def auto_backup(keep=AUTO_BACKUP_KEEP):
    """A backup when the app closes; only the newest few are kept."""
    path = BACKUP_DIR / f"auto-backup-{datetime.datetime.now():%Y%m%d-%H%M%S}.zip"
    make_backup(path)
    olds = sorted(BACKUP_DIR.glob("auto-backup-*.zip"))
    for f in olds[:-keep] if len(olds) > keep else []:
        try:
            f.unlink()
        except OSError:
            pass
    return path


# ------------------------------------------------------------ prices over time
def apply_price_update(cards, records, now=None):
    """Write new (last-known) prices into the cards. Returns {'changed': [(card, old, new)], 'missing': n}.
    The first time a card is refreshed its old price becomes its 'price when added' baseline."""
    by_id = {r.get("sid"): r for r in records}
    changed, missing = [], 0
    for c in cards:
        rec = by_id.get(c.get("sid"))
        if rec is None:
            missing += 1
            continue
        old = c["price"]
        c.setdefault("price_added", old)
        c["prices"] = dict(rec.get("prices") or {})
        c["price_date"] = rec.get("price_date", "")
        for k in ("set_code", "set_total", "supertype", "subtypes", "types", "rarity"):
            if rec.get(k) and not c.get(k):
                c[k] = rec[k]
        apply_finish(c, c["finish"])
        c["price_checked"] = now if now is not None else time.time()
        changed.append((c, old, c["price"]))
    return {"changed": changed, "missing": missing}


def price_change(c):
    """Each-price change since the card was added (0 when nothing is known yet)."""
    base = c.get("price_added")
    return 0.0 if base is None else round(c["price"] - base, 2)


def format_change(c):
    d = price_change(c)
    return "" if abs(d) < 0.005 else (f"+${d:,.2f}" if d > 0 else f"-${-d:,.2f}")


def value_summary(cards):
    """(value now, value when added, change) for a list of cards."""
    now = sum(line_total(c) for c in cards)
    then = sum(c.get("price_added", c["price"]) * c["qty"] for c in cards)
    return round(now, 2), round(then, 2), round(now - then, 2)


def last_price_check(cards):
    t = max((c.get("price_checked", 0) for c in cards), default=0)
    return t or None


def newest_price_date(cards):
    """The newest 'prices updated' date the database gave for these cards (text like 2026/10/15)."""
    return max((str(c.get("price_date") or "") for c in cards), default="")


# ------------------------------------------------------------ recent adds and undo
RECENT_MAX = 20


def load_recent():
    items = load_json(RECENT_FILE, [])
    ok = [e for e in items if isinstance(e, dict) and e.get("deck") and e.get("row") and e.get("qty")] if isinstance(items, list) else []
    return ok[:RECENT_MAX]


def add_recent(recent, deck, stored, qty, image="", now=None):
    """New entry at the front (the list keeps the latest RECENT_MAX)."""
    entry = {"deck": deck, "row": stored["id"], "name": stored["name"], "set": stored.get("set", ""),
             "number": stored.get("number", ""), "finish": stored.get("finish", "normal"),
             "qty": int(qty), "image": image or "", "t": now if now is not None else time.time()}
    return ([entry] + list(recent))[:RECENT_MAX]


def undo_add(cards, entry):
    """Take an add back out of a card list. Returns None when the card can't be found, otherwise
    {'cards': new list, 'removed': bool, 'left': quantity left, 'drop_images': [file names]}."""
    row = next((c for c in cards if c.get("id") == entry["row"]), None)
    if row is None:
        row = next((c for c in cards if (c["name"], c["set"], c.get("number", ""), c["finish"]) ==
                    (entry["name"], entry["set"], entry.get("number", ""), entry["finish"])), None)
    if row is None:
        return None
    row["qty"] -= entry["qty"]
    drop = []
    if entry.get("image") and entry["image"] != row.get("image"):
        drop.append(entry["image"])                      # a picture only this add used
    if row["qty"] <= 0:
        if row.get("image"):
            drop.append(row["image"])
        return {"cards": [c for c in cards if c is not row], "removed": True, "left": 0, "drop_images": drop}
    return {"cards": cards, "removed": False, "left": row["qty"], "drop_images": drop}


# ------------------------------------------------------------ importing a deck list
_SECTION_RE = re.compile(r"^(pok[eé]mon|trainers?|energy|total cards|deck|main(?:board)?)\s*:?\s*\d*\s*$", re.I)
_LINE_RE = re.compile(r"^(\d+)\s*[xX]?\s+(.+?)(?:\s+([A-Z][A-Z0-9\-]{1,5})\s+([A-Za-z]{0,4}\d{1,3}[a-z]?))?\s*$")


def _parse_card_line(line):
    line = re.sub(r"^\*\s*", "", line.strip())
    m = _LINE_RE.match(line)
    if not m:
        return {"qty": 1, "name": line, "set": "", "number": "", "foil": False}
    return {"qty": max(1, int(m.group(1))), "name": m.group(2).strip(), "set": (m.group(3) or "").upper(),
            "number": m.group(4) or "", "foil": False}


def parse_decklist(text):
    """A pasted list (Pokémon TCG Live style, a plain list, or this app's own CSV) ->
    [{'qty','name','set','number','foil','section'}]."""
    lines = [ln.strip() for ln in str(text or "").replace("\r", "").split("\n")]
    entries = []
    first = next((ln for ln in lines if ln), "")
    if "," in first and re.search(r"\bname\b", first, re.I) and re.search(r"\b(count|qty|quantity)\b", first, re.I):
        for row in csv.DictReader(io.StringIO("\n".join(lines))):
            low = {str(k).strip().lower(): (v or "").strip() for k, v in row.items() if k}
            name = low.get("name", "")
            if not name:
                continue
            try:
                qty = max(1, int(float(low.get("quantity") or low.get("count") or low.get("qty") or 1)))
            except ValueError:
                qty = 1
            entries.append({"qty": qty, "name": name, "set": low.get("set code", "").upper(),
                            "number": low.get("card number", ""), "foil": False, "section": "main"})
        return entries
    for ln in lines:
        if not ln or ln.startswith(("//", "#")):
            continue
        if _SECTION_RE.match(ln):
            continue
        e = _parse_card_line(ln)
        if e["name"]:
            e["section"] = "main"
            entries.append(e)
    return entries


def compare_decklist(entries, owned_cards, include_side=True):
    """What you own against a wanted list (by card name, any printing).
    Returns {'rows': [...], 'need': n, 'have': n, 'short': n}; rows are missing first."""
    owned = {}
    for c in owned_cards:
        owned[front_key(c["name"])] = owned.get(front_key(c["name"]), 0) + c["qty"]
    need, names = {}, {}
    for e in entries:
        if e.get("section") == "side" and not include_side:
            continue
        k = front_key(e["name"])
        need[k] = need.get(k, 0) + e["qty"]
        names.setdefault(k, e["name"])
    rows = []
    for k, n in need.items():
        have = owned.get(k, 0)
        status = "have" if have >= n else ("some" if have else "missing")
        rows.append({"name": names[k], "need": n, "have": have, "short": max(0, n - have), "status": status})
    order = {"missing": 0, "some": 1, "have": 2}
    rows.sort(key=lambda r: (order[r["status"]], r["name"].lower()))
    return {"rows": rows, "need": sum(r["need"] for r in rows),
            "have": sum(min(r["need"], r["have"]) for r in rows), "short": sum(r["short"] for r in rows)}


def missing_text(rows):
    return "\n".join(f"{r['short']} {r['name']}" for r in rows if r["short"])


# ------------------------------------------------------------ deck statistics
def deck_stats(cards):
    """Counts (by quantity) of energy types, card types, rarities and sets, plus value facts."""
    types, supers, subs, rarity, sets = {}, {}, {}, {}, {}
    for c in cards:
        q = c["qty"]
        for t in (c.get("types") or []):
            types[t] = types.get(t, 0) + q
        st = c.get("supertype") or "Other"
        supers[st] = supers.get(st, 0) + q
        if st == "Trainer":
            for s in (c.get("subtypes") or ["Other"]):
                subs[s] = subs.get(s, 0) + q
        r = c.get("rarity") or "Unknown"
        rarity[r] = rarity.get(r, 0) + q
        sets[c.get("set", "?")] = sets.get(c.get("set", "?"), 0) + q
    by_value = sorted(cards, key=lambda c: -line_total(c))[:5]
    by_qty = sorted(cards, key=lambda c: (-c["qty"], c["name"].lower()))[:5]
    return {"cards": sum(c["qty"] for c in cards), "unique": len(cards),
            "value": round(sum(line_total(c) for c in cards), 2),
            "types": types, "supertypes": supers, "trainer_kinds": subs, "rarity": rarity, "sets": sets,
            "top": [(c["name"], c["qty"], line_total(c)) for c in by_value],
            "most": [(c["name"], c["qty"]) for c in by_qty]}


# ------------------------------------------------------------------ webcam
class CameraStream:
    """Reads the webcam in a background thread, so the window never waits on it
    (opening a camera can take a few seconds) and always shows the newest frame."""

    def __init__(self, index, width, height, autofocus, focus):
        self.index, self.width, self.height = index, width, height
        self.autofocus, self.focus = autofocus, focus
        self.state = "opening"                  # opening | live | none | lost
        self._frame, self._seq = None, 0
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self._cmds = queue.Queue()
        threading.Thread(target=self._run, daemon=True).start()

    @staticmethod
    def _open(idx):
        cap = cv2.VideoCapture(idx, cv2.CAP_DSHOW) if os.name == "nt" else cv2.VideoCapture(idx)
        if cap is not None and cap.isOpened():
            return cap
        if cap is not None:
            cap.release()
        return None

    def _apply_focus(self, cap, auto, value):
        try:  # not every camera supports these; failures are harmless
            cap.set(cv2.CAP_PROP_AUTOFOCUS, 1 if auto else 0)
            if not auto:
                cap.set(cv2.CAP_PROP_FOCUS, float(value))
        except Exception:
            pass

    def _run(self):
        cap = self._open(self.index)
        if cap is None:                          # try the other camera numbers too
            for i in range(4):
                if i != self.index:
                    cap = self._open(i)
                    if cap is not None:
                        self.index = i
                        break
        if cap is None:
            self.state = "none"
            return
        try:
            cap.set(cv2.CAP_PROP_FOURCC, cv2.VideoWriter_fourcc(*"MJPG"))
            cap.set(cv2.CAP_PROP_FRAME_WIDTH, self.width)
            cap.set(cv2.CAP_PROP_FRAME_HEIGHT, self.height)
        except Exception:
            pass
        self._apply_focus(cap, self.autofocus, self.focus)
        self.state = "live"
        misses = 0
        while not self._stop.is_set():
            self._do_commands(cap)
            ok, frame = cap.read()
            if ok and frame is not None:
                misses = 0
                with self._lock:
                    self._frame = frame
                    self._seq += 1
            else:
                misses += 1
                if misses > 150:
                    self.state = "lost"
                    break
                time.sleep(0.02)
        cap.release()

    def _do_commands(self, cap):
        while True:
            try:
                cmd = self._cmds.get_nowait()
            except queue.Empty:
                return
            try:
                if cmd[0] == "focus":
                    self._apply_focus(cap, cmd[1], cmd[2])
                elif cmd[0] == "settings":
                    cap.set(cv2.CAP_PROP_SETTINGS, 1)
            except Exception:
                pass

    def send(self, *cmd):
        self._cmds.put(cmd)

    def latest(self):
        with self._lock:
            return self._frame, self._seq

    def stop(self):
        self._stop.set()


# -------------------------------------------------------------- phone link
PHONE_PAGE = r"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>Pokemon Card Scanner</title>
<style>
 :root{color-scheme:dark}
 *{box-sizing:border-box}
 body{margin:0;font-family:system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;background:#13151b;color:#e9ebf2;text-align:center}
 .wrap{padding:14px 16px 24px;max-width:560px;margin:0 auto}
 h1{font-size:20px;margin:6px 0 2px}
 p{color:#8f96a8;line-height:1.4;margin:6px 0 12px;font-size:15px}
 #stage{position:relative;background:#000;border-radius:14px;overflow:hidden;display:none}
 video{width:100%;display:block;max-height:68vh;object-fit:cover}
 #guide{position:absolute;border:3px solid #e1e1e1;border-radius:10px;pointer-events:none;transition:border-color .15s}
 #pill{position:absolute;left:10px;right:10px;bottom:10px;padding:8px 10px;border-radius:999px;background:#252938;color:#c8cddc;font-weight:700;font-size:15px}
 #pill.good{background:#38d996;color:#0d1117}#pill.warn{background:#ffb547;color:#0d1117}
 button,label.btn{display:block;width:100%;border:0;background:#6d8bff;color:#fff;font-weight:700;font-size:18px;padding:16px;border-radius:14px;margin:10px 0;font-family:inherit}
 .alt{background:#252938!important;color:#c8cddc!important;font-size:15px!important;padding:12px!important;font-weight:600!important}
 #msg{font-size:17px;min-height:26px;margin:8px 0}
 .ok{color:#38d996}.warn{color:#ffb547}
 #sent{max-width:60%;max-height:20vh;border-radius:8px;margin:4px auto;display:none}
 .row{display:none;align-items:center;justify-content:space-between;background:#252938;border-radius:14px;padding:12px 14px;margin:10px 0;font-size:16px;font-weight:600;color:#c8cddc;text-align:left}
 .sw{position:relative;width:54px;height:30px;flex:none}
 .sw input{opacity:0;width:0;height:0}
 .knob{position:absolute;inset:0;background:#3a3f52;border-radius:999px;transition:background .15s}
 .knob:before{content:"";position:absolute;width:24px;height:24px;left:3px;top:3px;background:#fff;border-radius:50%;transition:transform .15s}
 .sw input:checked+.knob{background:#38d996}
 .sw input:checked+.knob:before{transform:translateX(24px)}
</style></head><body><div class="wrap">
<h1>Pokemon Card Scanner</h1>
<p id="intro">Starting the camera...</p>
<div id="stage"><video id="v" playsinline muted autoplay></video><div id="guide"></div><div id="pill">Starting...</div></div>
<div class="row" id="autorow"><span id="autotxt">Send automatically when the card is still</span>
<label class="sw"><input type="checkbox" id="auto" checked><span class="knob"></span></label></div>
<button id="now" class="alt" style="display:none">Send now</button>
<div id="msg"></div>
<img id="sent" alt="">
<label class="btn alt">Take a photo with the camera app<input id="cam" type="file" accept="image/*" capture="environment" hidden></label>
<label class="btn alt">Choose a saved photo<input id="pick" type="file" accept="image/*" hidden></label>
</div>
<canvas id="c" width="96" height="96" hidden></canvas>
<script>
const base = location.pathname.replace(/\/?$/, "/");
const $ = id => document.getElementById(id);
const msg = $("msg"), pill = $("pill"), guide = $("guide"), video = $("v");
function say(t, cls){ msg.textContent = t; msg.className = cls || ""; }
function setPill(t, cls){ pill.textContent = t; pill.className = cls || ""; guide.style.borderColor = cls === "good" ? "#38d996" : cls === "warn" ? "#ffb547" : "#e1e1e1"; }

let busy = false;            // a card is waiting for your OK on the computer
function showThumb(thumb){   // always a small picture: big ones fill up the phone's memory
  const img = $("sent");
  if(img.dataset.url){ URL.revokeObjectURL(img.dataset.url); delete img.dataset.url; }
  if(thumb){ img.src = thumb; img.style.display = "block"; } else { img.removeAttribute("src"); img.style.display = "none"; }
}
async function upload(blob, live, thumb){
  busy = true;
  showThumb(thumb);
  say("Sending...");
  try{
    const r = await fetch(base + "upload?live=" + (live ? 1 : 0), {method: "POST", body: blob});
    const j = await r.json();
    if(!r.ok) throw new Error(j.error || "upload failed");
    say("Sent! Confirm it on the computer.", "ok");
    poll(j.id);
  }catch(e){ say("Couldn't send: " + e.message, "warn"); busy = false; }
}
async function poll(id){
  for(let i = 0; i < 900; i++){
    await new Promise(r => setTimeout(r, 1000));
    try{
      const j = await (await fetch(base + "status?id=" + id)).json();
      if(j.state === "added"){ say("Added: " + j.text + "  - next card!", "ok"); done(); return; }
      if(j.state === "skipped"){ say("Skipped. Show the next card.", "warn"); done(); return; }
    }catch(e){}
  }
  done();
}
function done(){ busy = false; waitGone = auto; goneCount = 0; still = 0; }
async function smallThumb(file){        // a 240-pixel preview of a photo, without decoding it at full size if possible
  try{
    const bmp = await createImageBitmap(file, {resizeWidth: 240, resizeQuality: "low"});
    const c = document.createElement("canvas"); c.width = bmp.width; c.height = bmp.height;
    c.getContext("2d").drawImage(bmp, 0, 0); if(bmp.close) bmp.close();
    const url = c.toDataURL("image/jpeg", 0.6); c.width = c.height = 0;
    return url;
  }catch(e){ return null; }
}
async function fileSend(f){ if(f){ upload(f, false, await smallThumb(f)); } }
for(const id of ["cam", "pick"]) $(id).addEventListener("change", e => { fileSend(e.target.files[0]); e.target.value = ""; });

// ---------------- live camera: watches for a sharp, still card, then sends one frame
const W = 96, H = 96, cv = $("c"), cx = cv.getContext("2d", {willReadFrequently: true});
let prev = null, still = 0, bestSharp = 0, waitGone = false, goneCount = 0, refFrame = null, sharpHist = [];
let g = {x: 0, y: 0, w: 1, h: 1};     // card-shaped guide in video pixels

function layoutGuide(){
  const vw = video.videoWidth, vh = video.videoHeight; if(!vw) return;
  const bw0 = vh * 0.92 * 63 / 88, bw = Math.min(vw, bw0), bh = bw === bw0 ? vh * 0.92 : bw * 88 / 63;
  g = {x: (vw - bw) / 2, y: (vh - bh) / 2, w: bw, h: bh};
  const r = video.getBoundingClientRect(), s = Math.max(r.width / vw, r.height / vh);
  const ox = (r.width - vw * s) / 2, oy = (r.height - vh * s) / 2;
  Object.assign(guide.style, {left: (ox + g.x * s) + "px", top: (oy + g.y * s) + "px", width: (g.w * s) + "px", height: (g.h * s) + "px"});
}
function sample(){            // small grayscale picture of the guide area
  cx.drawImage(video, g.x, g.y, g.w, g.h, 0, 0, W, H);
  const d = cx.getImageData(0, 0, W, H).data, a = new Float32Array(W * H);
  for(let i = 0; i < a.length; i++) a[i] = 0.299 * d[i*4] + 0.587 * d[i*4+1] + 0.114 * d[i*4+2];
  return a;
}
function analyze(a){
  let lap = 0, edges = 0, n = 0;
  for(let y = 1; y < H - 1; y++) for(let x = 1; x < W - 1; x++){
    const i = y * W + x, l = 4 * a[i] - a[i-1] - a[i+1] - a[i-W] - a[i+W];
    lap += l * l; n++;
    if(Math.abs(a[i+1] - a[i-1]) + Math.abs(a[i+W] - a[i-W]) > 40) edges++;
  }
  return {sharp: lap / n, edge: edges / n};
}
function diff(a, b){ let s = 0; for(let i = 0; i < a.length; i++) s += Math.abs(a[i] - b[i]); return s / a.length; }

const big = document.createElement("canvas"), tiny = document.createElement("canvas");
function grab(){ // full-resolution frame -> jpeg (one canvas, reused for every card)
  big.width = video.videoWidth; big.height = video.videoHeight;
  big.getContext("2d").drawImage(video, 0, 0);
  tiny.width = 240; tiny.height = Math.round(240 * big.height / Math.max(1, big.width));
  tiny.getContext("2d").drawImage(big, 0, 0, tiny.width, tiny.height);
  const thumb = tiny.toDataURL("image/jpeg", 0.6);
  return new Promise(res => big.toBlob(b => res({blob: b, thumb: thumb}), "image/jpeg", 0.92));
}
async function sendNow(){
  if(busy) return;
  const f = await grab(); refFrame = sample();
  upload(f.blob, true, f.thumb);
}
$("now").addEventListener("click", sendNow);

// ---------------- Auto send switch (remembered on this phone)
let auto = true;
try{ auto = localStorage.getItem("autoSend") !== "0"; }catch(e){}
$("auto").checked = auto;
function applyAuto(){
  $("now").className = auto ? "alt" : "";
  $("now").textContent = auto ? "Send now" : "Send this card";
  $("autotxt").textContent = auto ? "Auto send is ON - sends by itself when the card is sharp and still"
                                  : "Auto send is OFF - press Send this card";
  if($("stage").style.display === "block"){
    $("intro").textContent = auto
      ? "Put a card inside the frame and hold it still. It is sent automatically, and you confirm it on the computer."
      : "Put a card inside the frame, wait for the green frame, then press Send this card. You confirm it on the computer.";
  }
  still = 0;
  if(!auto) waitGone = false;
}
$("auto").addEventListener("change", e => {
  auto = e.target.checked;
  try{ localStorage.setItem("autoSend", auto ? "1" : "0"); }catch(err){}
  applyAuto();
});

function tick(){
  if(!video.videoWidth) return;
  layoutGuide();
  const a = sample(), m = analyze(a);
  sharpHist.push(m.sharp); if(sharpHist.length > 25) sharpHist.shift();
  const best = Math.max(...sharpHist);
  const moved = prev ? diff(a, prev) : 99; prev = a;
  if(busy){ setPill("Waiting for you to confirm on the computer", ""); return; }
  if(waitGone){
    const changed = refFrame ? diff(a, refFrame) : 99;
    goneCount = (changed > 14 || m.edge < 0.04) ? goneCount + 1 : 0;
    if(goneCount >= 6){ waitGone = false; sharpHist = []; }
    else { setPill("Remove the card to scan the next one", ""); return; }
  }
  if(m.edge < 0.07){ still = 0; setPill("Hold a card inside the frame", ""); return; }
  if(moved > 5){ still = 0; setPill("Hold still...", "warn"); return; }
  if(m.sharp < 0.85 * best || m.sharp < 25){ still = 0; setPill("Not sharp yet - hold steady", "warn"); return; }
  if(!auto){ still = 0; setPill("Ready - press Send this card", "good"); return; }
  still++;
  setPill("Hold still...  " + Math.min(100, Math.round(still * 100 / 6)) + "%", "good");
  if(still >= 6){ still = 0; setPill("Captured!", "good"); sendNow(); }
}

let timer = null, stream = null;
function stopCamera(){
  if(timer){ clearInterval(timer); timer = null; }
  if(stream){ stream.getTracks().forEach(t => t.stop()); stream = null; }
  video.srcObject = null;
}
document.addEventListener("visibilitychange", () => {
  if(document.hidden){
    if(timer){ clearInterval(timer); timer = null; }        // no work while the screen is off
    return;
  }
  try{ if(navigator.wakeLock) navigator.wakeLock.request("screen").catch(() => {}); }catch(e){}
  const live = stream && stream.getVideoTracks().some(t => t.readyState === "live");
  if(!live){ stopCamera(); startCamera(); }                 // the phone stopped the camera: open it again
  else if(!timer){ prev = null; still = 0; timer = setInterval(tick, 110); video.play().catch(() => {}); }
});
window.addEventListener("pagehide", stopCamera);

async function startCamera(){
  if(!window.isSecureContext || !navigator.mediaDevices || !navigator.mediaDevices.getUserMedia){
    $("intro").textContent = "Live camera needs the secure link, so use the photo buttons below.";
    return;
  }
  try{
    const s = await navigator.mediaDevices.getUserMedia({audio: false, video: {
      facingMode: {ideal: "environment"}, width: {ideal: 1920}, height: {ideal: 1080}}});
    stream = s; video.srcObject = s; await video.play();
    $("stage").style.display = "block"; $("now").style.display = "block"; $("autorow").style.display = "flex";
    applyAuto();
    try{ const t = s.getVideoTracks()[0]; t.applyConstraints({advanced: [{focusMode: "continuous"}]}).catch(() => {}); }catch(e){}
    try{ if(navigator.wakeLock) navigator.wakeLock.request("screen").catch(() => {}); }catch(e){}
    if(!timer) timer = setInterval(tick, 110);
  }catch(e){
    $("intro").textContent = "Couldn't open the camera (" + (e.name || "error") + "). Allow camera access for this page, or use the photo buttons below.";
  }
}
startCamera();
</script></body></html>
"""


def lan_ip():
    """This computer's address on the home network (what a phone must connect to)."""
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("8.8.8.8", 80))           # no data is sent; it just picks the right network
        return s.getsockname()[0]
    except OSError:
        try:
            return socket.gethostbyname(socket.gethostname())
        except OSError:
            return "127.0.0.1"
    finally:
        s.close()


def make_qr_image(text, box=8):
    """A QR code as a picture (PIL image), or None if this OpenCV can't make one."""
    try:
        enc = (cv2.QRCodeEncoder.create() if hasattr(cv2.QRCodeEncoder, "create")
               else cv2.QRCodeEncoder_create())
        qr = enc.encode(text)
        if qr is None or qr.size == 0:
            return None
        qr = cv2.copyMakeBorder(qr, 4, 4, 4, 4, cv2.BORDER_CONSTANT, value=255)
        qr = cv2.resize(qr, None, fx=box, fy=box, interpolation=cv2.INTER_NEAREST)
        return Image.fromarray(qr).convert("RGB")
    except Exception:
        return None


CERT_DIR = DATA_DIR / "PhoneCertificate"


def ensure_certificate(ip, folder=None):
    """A self-signed certificate (so the phone can use https and open its camera).
    It is created once, kept in your files, and remade only if this PC's address changes.
    Returns (certificate file, key file)."""
    import ipaddress
    from cryptography import x509
    from cryptography.hazmat.primitives import hashes, serialization
    from cryptography.hazmat.primitives.asymmetric import rsa
    from cryptography.x509.oid import NameOID

    folder = Path(folder or CERT_DIR)
    folder.mkdir(parents=True, exist_ok=True)
    crt, key, meta = folder / "cert.pem", folder / "key.pem", folder / "meta.json"
    info = load_json(meta, {})
    fresh = False
    try:
        fresh = (crt.exists() and key.exists() and info.get("ip") == ip
                 and time.time() < float(info.get("expires", 0)))
    except (TypeError, ValueError):
        fresh = False
    if fresh:
        return crt, key
    private = rsa.generate_private_key(public_exponent=65537, key_size=2048)
    name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, "Pokemon Card Scanner")])
    now = datetime.datetime.now(datetime.timezone.utc)
    expires = now + datetime.timedelta(days=800)
    sans = [x509.DNSName("localhost"), x509.IPAddress(ipaddress.ip_address("127.0.0.1"))]
    try:
        sans.append(x509.IPAddress(ipaddress.ip_address(ip)))
    except ValueError:
        pass
    cert = (x509.CertificateBuilder().subject_name(name).issuer_name(name)
            .public_key(private.public_key()).serial_number(x509.random_serial_number())
            .not_valid_before(now - datetime.timedelta(days=1)).not_valid_after(expires)
            .add_extension(x509.SubjectAlternativeName(sans), critical=False)
            .add_extension(x509.BasicConstraints(ca=False, path_length=None), critical=True)
            .sign(private, hashes.SHA256()))
    crt.write_bytes(cert.public_bytes(serialization.Encoding.PEM))
    key.write_bytes(private.private_bytes(
        serialization.Encoding.PEM, serialization.PrivateFormat.TraditionalOpenSSL,
        serialization.NoEncryption()))
    save_json(meta, {"ip": ip, "expires": expires.timestamp() - 86400})
    return crt, key


class PhoneLink:
    """A tiny web page served from this PC. A phone on the same Wi-Fi opens it (via a
    QR code); the page watches the phone camera and, when a card is sharp and still,
    sends one full-resolution frame, which lands in `incoming`.
    It uses https (needed for the phone's camera). If a certificate can't be made it
    falls back to plain http, where the phone can only send photos."""
    MAX_BYTES = 40 * 1024 * 1024

    def __init__(self, cert_dir=None):
        self.token = secrets.token_urlsafe(9)     # makes the address impossible to guess
        self.incoming = queue.Queue()             # (job id, picture, came from live view?)
        self.status = {}                          # job id -> {"state", "text"}
        self.received = 0
        self.secure = False
        self.warning = ""
        self._next_id = 1
        self._lock = threading.Lock()
        self._cert_dir = cert_dir
        self.server = None
        self.url = ""

    def new_job(self, img, live=False):
        with self._lock:
            job = self._next_id
            self._next_id += 1
            self.status[job] = {"state": "waiting", "text": ""}
            self.received += 1
        self.incoming.put((job, img, live))
        return job

    def set_status(self, job, state, text=""):
        with self._lock:
            self.status[job] = {"state": state, "text": text}

    def get_status(self, job):
        with self._lock:
            return dict(self.status.get(job, {"state": "unknown", "text": ""}))

    def start(self):
        import ssl
        link = self
        base = f"/s/{self.token}/"
        ip = lan_ip()

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *args, **kwargs):
                pass

            def _reply(self, code, body, ctype="application/json"):
                data = body if isinstance(body, bytes) else body.encode("utf-8")
                self.send_response(code)
                self.send_header("Content-Type", ctype)
                self.send_header("Content-Length", str(len(data)))
                self.send_header("Cache-Control", "no-store")
                self.end_headers()
                self.wfile.write(data)

            def do_GET(self):
                u = urlparse(self.path)
                if u.path.rstrip("/") == base.rstrip("/"):
                    self._reply(200, PHONE_PAGE, "text/html; charset=utf-8")
                elif u.path == base + "status":
                    try:
                        job = int(parse_qs(u.query).get("id", ["0"])[0])
                    except ValueError:
                        job = 0
                    self._reply(200, json.dumps(link.get_status(job)))
                else:
                    self._reply(404, '{"error": "not found"}')

            def do_POST(self):
                u = urlparse(self.path)
                if u.path != base + "upload":
                    self._reply(404, '{"error": "not found"}')
                    return
                try:
                    n = int(self.headers.get("Content-Length", "0"))
                except ValueError:
                    n = 0
                if n <= 0 or n > link.MAX_BYTES:
                    self._reply(413, '{"error": "picture too big or empty"}')
                    return
                data = self.rfile.read(n)
                img = cv2.imdecode(np.frombuffer(data, np.uint8), cv2.IMREAD_COLOR)
                if img is None:
                    self._reply(400, '{"error": "that does not look like a picture"}')
                    return
                live = parse_qs(u.query).get("live", ["0"])[0] == "1"
                self._reply(200, json.dumps({"id": link.new_job(img, live)}))

        ctx = None
        try:
            crt, key = ensure_certificate(ip, self._cert_dir)
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            ctx.load_cert_chain(str(crt), str(key))
        except Exception as e:  # noqa: BLE001 - fall back to plain http, photos only
            ctx = None
            self.warning = f"Secure link unavailable ({type(e).__name__}); photos only."

        class Server(ThreadingHTTPServer):
            daemon_threads = True

            def get_request(self):
                sock, addr = self.socket.accept()
                if ctx is not None:      # the handshake happens in the worker thread, so a
                    sock = ctx.wrap_socket(sock, server_side=True,   # stalled phone can't block us
                                           do_handshake_on_connect=False)
                return sock, addr

            def handle_error(self, request, client_address):
                pass                     # phones drop connections while accepting the certificate

        server = None
        for port in (8765, 8766, 8767, 0):
            try:
                server = Server(("0.0.0.0", port), Handler)
                break
            except OSError:
                continue
        if server is None:
            raise OSError("couldn't open a network port")
        self.server = server
        self.secure = ctx is not None
        self.url = f"{'https' if self.secure else 'http'}://{ip}:{server.server_address[1]}{base}"
        threading.Thread(target=lambda: server.serve_forever(poll_interval=0.2),
                         daemon=True).start()

    def stop(self):
        if self.server is not None:
            threading.Thread(target=self.server.shutdown, daemon=True).start()
            try:
                self.server.server_close()
            except Exception:
                pass
            self.server = None


# ------------------------------------------------------------ small widgets
def stat_tile(parent, caption):
    f = ttk.Frame(parent, style="Panel.TFrame", padding=(18, 10))
    var = tk.StringVar(value="0")
    f.num = ttk.Label(f, textvariable=var, style="StatNum.TLabel")
    f.num.pack(anchor="w")
    ttk.Label(f, text=caption, style="StatCap.TLabel").pack(anchor="w")
    return f, var


def round_pts(x1, y1, x2, y2, r):
    """Corner points for a smooth rounded rectangle on a canvas."""
    return [x1 + r, y1, x2 - r, y1, x2, y1, x2, y1 + r, x2, y2 - r, x2, y2, x2 - r, y2,
            x1 + r, y2, x1, y2, x1, y2 - r, x1, y1 + r, x1, y1]


def text_width(text, size=10, bold=False):
    return int(len(text) * size * FONT_SCALE * (0.78 if bold else 0.66)) + 2


class CanvasButton:
    """A rounded button drawn on the header. Its shapes are made once and only recoloured or moved
    afterwards - deleting and redrawing a shape under the mouse makes Tk fire enter/leave events
    again and again."""
    H = 34

    def __init__(self, canvas, text, command, kind="normal"):
        self.canvas, self.command, self.kind, self.text = canvas, command, kind, text
        self.tag = f"btn{id(self)}"
        self.hover = False
        self.x = self.y = None
        self.shape = self.label = None
        canvas.tag_bind(self.tag, "<Enter>", lambda e: self._hover(True))
        canvas.tag_bind(self.tag, "<Leave>", lambda e: self._hover(False))
        canvas.tag_bind(self.tag, "<Button-1>", lambda e: self.command())

    @property
    def width(self):
        return text_width(self.text, 10, True) + 36

    def configure(self, text=None, style=None, **_):
        if text is not None:
            self.text = text
        if style is not None:
            self.kind = "accent" if style.startswith("Accent") else "normal"
        if self.x is not None:
            self.draw(self.x, self.y)

    def _hover(self, on):
        if on == self.hover:
            return
        self.hover = on
        try:
            self.canvas.configure(cursor="hand2" if on else "")
        except Exception:  # noqa: BLE001
            pass
        self.recolor()

    def _colors(self):
        if self.kind == "accent":
            return (C["accent_hi"] if self.hover else C["accent"]), C["accent_hi"], C["on_accent"]
        if self.kind == "danger":
            return (mix(C["panel"], C["bad"], 0.22 if self.hover else 0.1),
                    mix(C["bad"], C["bg"], 0.35), C["bad"])
        return ((C["hover"] if self.hover else C["panel"]),
                (C["accent"] if self.hover else C["line"]), C["text"])

    def recolor(self):
        if self.shape is None:
            return
        fill, line, fg = self._colors()
        self.canvas.itemconfigure(self.shape, fill=fill, outline=line)
        self.canvas.itemconfigure(self.label, fill=fg, text=self.text, font=F(10, "bold"))

    def draw(self, right, cy):
        """Place with the right edge at x=right, centred on cy (creates the shapes the first time)."""
        self.x, self.y = right, cy
        c, w, h = self.canvas, self.width, self.H
        pts = round_pts(right - w, cy - h / 2, right, cy + h / 2, 12)
        if self.shape is None:
            self.shape = c.create_polygon(pts, smooth=True, width=1, tags=(self.tag,))
            self.label = c.create_text(right - w / 2, cy, tags=(self.tag,))
        else:
            c.coords(self.shape, *pts)
            c.coords(self.label, right - w / 2, cy)
        self.recolor()


class CanvasTile:
    """A total (number over a caption) on a rounded card; set() changes the number."""
    H = 62

    def __init__(self, canvas, caption):
        self.canvas, self.caption, self.value = canvas, caption, "0"
        self.x = self.y = None
        self.shape = self.num = self.cap = None
        self.flashing = False

    @property
    def width(self):
        return max(112, max(text_width(self.value, 17, True), text_width(self.caption, 9)) + 36)

    def set(self, value):
        self.value = str(value)
        if self.x is not None:
            self.draw(self.x, self.y)

    def set_caption(self, caption):
        self.caption = str(caption)
        if self.x is not None:
            self.draw(self.x, self.y)

    def draw(self, right, cy):
        self.x, self.y = right, cy
        c, w, h = self.canvas, self.width, self.H
        pts = round_pts(right - w, cy - h / 2, right, cy + h / 2, 14)
        if self.shape is None:
            self.shape = c.create_polygon(pts, smooth=True)
            self.num = c.create_text(0, 0, anchor="w")
            self.cap = c.create_text(0, 0, anchor="w")
        else:
            c.coords(self.shape, *pts)
        c.coords(self.num, right - w + 18, cy - 10)
        c.coords(self.cap, right - w + 18, cy + 15)
        c.itemconfigure(self.shape, fill=C["panel"], outline=C["line"])
        c.itemconfigure(self.num, text=self.value, font=F(17, "bold"),
                        fill=C["gold"] if self.flashing else C["text"])
        c.itemconfigure(self.cap, text=self.caption, fill=C["muted"], font=F(9))

    def flash(self, on=True):
        self.flashing = on
        if self.x is not None:
            self.draw(self.x, self.y)


class Banner:
    """The header: artwork behind the title, the totals and the buttons, with optional slow motion."""
    HEIGHT = 112

    def __init__(self, parent, app):
        self.app = app
        self.root = app.root
        self.canvas = tk.Canvas(parent, height=self.HEIGHT, highlightthickness=0, bd=0, bg=C["bg"])
        self.bg_item = self.canvas.create_image(0, 0, anchor="nw")
        self.title_item = self.canvas.create_text(24, 40, anchor="w", text="Pokemon Card Scanner",
                                                  fill=C["text"], font=F(19, "bold"))
        self.sub_item = self.canvas.create_text(
            24, 72, anchor="w", fill=C["muted"], font=F(10),
            text=f"Scan, sort and keep track of your Pokémon cards   -   version {APP_VERSION}")
        self.items = []              # (widget, gap after it, canvas window id)
        self.w = 0
        self.photo = None
        self.custom = None
        self.custom_path = None
        self.parts, self.dots = [], []
        self.running = False
        self.last = time.time()
        self._resize_job = None
        self.canvas.bind("<Configure>", self._on_resize)

    def set_right(self, items):
        """items: [(part, gap after it)] listed left to right; drawn from the right edge."""
        self.items = list(items)
        self.layout()

    def layout(self):
        w = self.w or self.canvas.winfo_width()
        x = w - 24
        for i in range(len(self.items) - 1, -1, -1):
            part = self.items[i][0]
            part.draw(x, self.HEIGHT // 2)
            x -= part.width + (self.items[i - 1][1] if i > 0 else 0)    # gap after the part on its left

    def _on_resize(self, e):
        if self._resize_job:
            try:
                self.root.after_cancel(self._resize_job)
            except Exception:  # noqa: BLE001
                pass
        try:
            self.w = int(getattr(e, "width", 0) or 0)
            self.layout()
            self._resize_job = self.root.after(150, self.refresh)
        except Exception:  # noqa: BLE001 - a header problem must never close the app
            log_error("header resize")

    def _custom_image(self, path):
        if not path:
            return None
        if path != self.custom_path:
            self.custom_path = path
            try:
                self.custom = cv2.imdecode(np.fromfile(path, np.uint8), cv2.IMREAD_COLOR)
            except Exception:  # noqa: BLE001
                self.custom = None
        return self.custom

    def refresh(self):
        """Redraw the artwork and colours (after a resize or a settings change)."""
        try:
            self._refresh()
        except Exception:  # noqa: BLE001
            log_error("header art")
            self.running = False
            self.canvas.itemconfigure(self.bg_item, image="")

    def _refresh(self):
        look = self.app.look
        w = min(3000, int(self.w or self.canvas.winfo_width() or 0))
        self.canvas.configure(bg=C["bg"])
        self.canvas.itemconfigure(self.title_item, fill=C["text"], font=F(19, "bold"))
        self.canvas.itemconfigure(self.sub_item, fill=C["muted"], font=F(10))
        self.layout()
        if w > 20:
            art = look["art"]
            if art == "none":
                img = banner_image(w, self.HEIGHT, dict(C, panel2=C["bg"], accent=C["bg"], accent_hi=C["bg"]), "None")
            elif art == "custom" and self._custom_image(look["art_path"]) is not None:
                img = banner_image(w, self.HEIGHT, C, look["theme"], self.custom, look["art_dim"] / 100.0)
            else:
                img = banner_image(w, self.HEIGHT, C, look["theme"])
            self.photo = ImageTk.PhotoImage(Image.fromarray(img))
            self.canvas.itemconfigure(self.bg_item, image=self.photo)
            self.canvas.tag_lower(self.bg_item)
        self.set_animation()

    def set_animation(self):
        look = self.app.look
        style = PARTICLE_STYLES.get(look["theme"])
        w = int(self.w or self.canvas.winfo_width() or 0)
        want = bool(look["animations"] and style and look["art"] != "none" and w > 20
                    and PERF_LEVELS[getattr(self.app, "perf", "Smooth")]["art_motion"])
        for d in self.dots:
            self.canvas.delete(d)
        self.dots = []
        self.style = style
        if not want:
            self.running = False
            return
        self.parts = make_particles(w, self.HEIGHT, 34, seed=sum(ord(c) for c in look["theme"]))
        for _ in self.parts:
            self.dots.append(self.canvas.create_oval(0, 0, 1, 1, outline="", fill=C["bg"], tags=("dot",)))
        self.canvas.tag_lower("dot")                       # lights drift behind the buttons
        self.canvas.tag_lower(self.bg_item)
        self._draw_particles()
        if not self.running:
            self.running = True
            self.last = time.time()
            self.root.after(80, self._tick)

    def _draw_particles(self):
        for p, d in zip(self.parts, self.dots, strict=False):
            r = p["r"]
            self.canvas.coords(d, p["x"] - r, p["y"] - r, p["x"] + r, p["y"] + r)
            self.canvas.itemconfigure(d, fill=particle_color(p, self.style, C))

    def _tick(self):
        if not self.running:
            return
        look = self.app.look
        calm = look["anim_speed"] == "Calm"
        try:
            hidden = self.root.state() == "iconic" or not self.canvas.winfo_viewable()
        except Exception:  # noqa: BLE001
            hidden = False
        now = time.time()
        dt = min(0.25, now - self.last) * (0.5 if calm else 1.0)
        self.last = now
        if not hidden:
            try:
                step_particles(self.parts, self.w or 1000, self.HEIGHT, dt, self.style)
                self._draw_particles()
            except Exception:  # noqa: BLE001 - a drawing hiccup must never stop the app
                self.running = False
                return
        self.root.after(500 if hidden else (100 if calm else 66), self._tick)


def hex_to_bgr(h):
    h = h.lstrip("#")
    return (int(h[4:6], 16), int(h[2:4], 16), int(h[0:2], 16))


def center_on(win, parent):
    win.update_idletasks()
    try:
        x = parent.winfo_rootx() + (parent.winfo_width() - win.winfo_width()) // 2
        y = parent.winfo_rooty() + (parent.winfo_height() - win.winfo_height()) // 2
        win.geometry(f"+{max(x, 0)}+{max(y, 0)}")
    except tk.TclError:
        pass


# ------------------------------------------------------------ add-card popup
def batch_confident(res):
    """Did the reader find a card it is reasonably sure about?"""
    return bool(res and res.get("cands") and (res["cands"][0].get("final") or 0) >= BATCH_MIN_CONF)


ASIDE = "__set_aside__"           # returned when a card is put at the back of the batch line
SCAN_ACTIONS = [("add", "Add to deck"), ("find", "Find a card")]
PURPOSE_TEXT = {"add": ("Add a card", "Add card"),
                "find": ("Find a card in your decks", "Look it up")}


class DeckResultsWindow(tk.Toplevel):
    """A short list of decks (where a card is, or which decks it commands) with a Go button.
    rows: [(deck, card id, qty, finish, set, number, price)]"""

    def __init__(self, parent, title, info, rows, on_go):
        super().__init__(parent)
        self.configure(bg=C["bg"])
        self.title(title)
        self.transient(parent)
        self.resizable(False, False)
        self.rows, self.on_go = rows, on_go
        body = ttk.Frame(self, padding=18)
        body.pack(fill="both", expand=True)
        for i, line in enumerate(info):
            ttk.Label(body, text=line, style="Section.TLabel" if i == 0 else "Muted.TLabel",
                      wraplength=520, justify="left").pack(anchor="w", pady=(0, 2))
        cols = ("deck", "qty", "finish", "set", "no", "price")
        self.tree = ttk.Treeview(body, columns=cols, show="headings", height=min(8, max(2, len(rows))))
        for c, text, wd in (("deck", "Deck", 200), ("qty", "Qty", 40), ("finish", "Finish", 70),
                            ("set", "Set", 170), ("no", "No.", 50), ("price", "Each", 70)):
            self.tree.heading(c, text=text)
            self.tree.column(c, width=wd, anchor="w")
        self.tree.pack(fill="x", pady=(10, 10))
        for i, r in enumerate(rows):
            self.tree.insert("", "end", iid=str(i), values=(r[0], r[2], r[3], r[4], r[5], r[6]))
        if rows:
            self.tree.selection_set("0")
        row = ttk.Frame(body)
        row.pack(fill="x")
        ttk.Button(row, text="Go to deck", style="Accent.TButton", command=self.go).pack(side="right")
        ttk.Button(row, text="Close", command=self.destroy).pack(side="right", padx=(0, 8))
        self.tree.bind("<Double-1>", lambda e: self.go())
        self.bind("<Return>", lambda e: self.go())
        self.bind("<Escape>", lambda e: self.destroy())
        center_on(self, parent)

    def go(self):
        sel = self.tree.selection()
        if not sel:
            return
        deck, card_id = self.rows[int(sel[0])][:2]
        self.destroy()
        self.on_go(deck, card_id)


class BatchWindow(tk.Toplevel):
    """Progress while every card in a batch photo is being read in the background."""

    def __init__(self, parent, total, worker):
        super().__init__(parent)
        self.configure(bg=C["bg"])
        self.title("Batch scan")
        self.transient(parent)
        self.resizable(False, False)
        self.protocol("WM_DELETE_WINDOW", self.stop)
        self.total = total
        self.cancelled = False
        self.q = queue.Queue()
        self.msg = tk.StringVar(value=f"Found {total} cards. Reading them...")
        body = ttk.Frame(self, padding=18)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text="Reading the cards on the table", style="Section.TLabel").pack(anchor="w")
        ttk.Label(body, textvariable=self.msg, style="Muted.TLabel").pack(anchor="w", pady=(6, 8))
        self.bar = ttk.Progressbar(body, maximum=max(1, total), length=380)
        self.bar.pack(fill="x")
        ttk.Label(body, text="Then you confirm each card one by one. Cards it can't tell go to the "
                  "back of the line.", style="Muted.TLabel", wraplength=380,
                  justify="left").pack(anchor="w", pady=(8, 10))
        ttk.Button(body, text="Stop reading", command=self.stop).pack(anchor="e")
        center_on(self, parent)
        try:
            self.wait_visibility()
            self.grab_set()
        except tk.TclError:
            pass
        threading.Thread(target=self._run, args=(worker,), daemon=True).start()
        self.after(100, self._poll)

    def stop(self):
        self.cancelled = True
        self.msg.set("Stopping after this card...")

    def _run(self, worker):
        try:
            worker(lambda i, text: self.q.put(("p", i, text)), lambda: self.cancelled)
        except Exception as e:  # noqa: BLE001 - shown, not hidden
            self.q.put(("p", 0, f"Problem: {e}"))
        self.q.put(("d", 0, ""))

    def _poll(self):
        try:
            while True:
                kind, i, text = self.q.get_nowait()
                if kind == "d":
                    self.destroy()
                    return
                self.bar["value"] = i
                self.msg.set(text)
        except queue.Empty:
            pass
        except tk.TclError:
            return
        self.after(100, self._poll)


class SiteExportDialog(tk.Toplevel):
    """Pick what to export for other websites. result = (format, scope) or None."""

    def __init__(self, parent, deck):
        super().__init__(parent)
        self.configure(bg=C["bg"])
        self.title("Export for websites")
        self.transient(parent)
        self.resizable(False, False)
        self.result = None
        self.fmt = tk.StringVar(value="text")
        self.scope = tk.StringVar(value="all")
        body = ttk.Frame(self, padding=18)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text=f"Export the deck \"{deck}\"", style="Section.TLabel").pack(anchor="w")
        ttk.Label(body, text="Format", style="Muted.TLabel").pack(anchor="w", pady=(12, 2))
        ttk.Radiobutton(body, text="Text list  -  in the Pokémon TCG Live style (Pokémon / Trainer / Energy)",
                        value="text", variable=self.fmt).pack(anchor="w")
        ttk.Label(body, text="    Looks like:  4 Pikachu ex SVI 57   (the finish isn't part of this format)",
                  style="Muted.TLabel").pack(anchor="w")
        ttk.Radiobutton(body, text="CSV file  -  a spreadsheet with set, number, finish and rarity",
                        value="csv", variable=self.fmt).pack(anchor="w", pady=(6, 0))
        ttk.Label(body, text="Cards", style="Muted.TLabel").pack(anchor="w", pady=(12, 2))
        ttk.Radiobutton(body, text="The whole deck", value="all", variable=self.scope).pack(anchor="w")
        ttk.Radiobutton(body, text="Only what is shown now (the type / energy filters)",
                        value="view", variable=self.scope).pack(anchor="w")
        row = ttk.Frame(body)
        row.pack(fill="x", pady=(16, 0))
        ttk.Button(row, text="Save...", style="Accent.TButton", command=self.ok).pack(side="right")
        ttk.Button(row, text="Cancel", command=self.destroy).pack(side="right", padx=(0, 8))
        self.bind("<Escape>", lambda e: self.destroy())
        center_on(self, parent)
        try:
            self.wait_visibility()
            self.grab_set()
        except tk.TclError:
            pass

    def ok(self):
        self.result = (self.fmt.get(), self.scope.get())
        self.destroy()


class NameDialog(tk.Toplevel):
    """Asks for a deck name. validate(name) returns a problem sentence or None."""

    def __init__(self, parent, title, prompt, initial="", validate=None):
        super().__init__(parent)
        self.configure(bg=C["bg"])
        self.title(title)
        self.transient(parent)
        self.resizable(False, False)
        self.result = None
        self.validate = validate
        self.var = tk.StringVar(value=initial)
        self.msg = tk.StringVar()
        body = ttk.Frame(self, padding=18)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text=prompt, style="Section.TLabel").pack(anchor="w")
        self.entry = ttk.Entry(body, textvariable=self.var, width=36, font=F(12))
        self.entry.pack(fill="x", pady=(8, 4))
        ttk.Label(body, textvariable=self.msg, style="Muted.TLabel", wraplength=360,
                  justify="left").pack(anchor="w", pady=(0, 10))
        row = ttk.Frame(body)
        row.pack(fill="x")
        ttk.Button(row, text="OK", style="Accent.TButton", command=self.ok).pack(side="right")
        ttk.Button(row, text="Cancel", command=self.destroy).pack(side="right", padx=(0, 8))
        self.entry.bind("<Return>", lambda e: self.ok())
        self.bind("<Escape>", lambda e: self.destroy())
        center_on(self, parent)
        try:
            self.wait_visibility()
            self.grab_set()
        except tk.TclError:
            pass
        self.entry.focus_set()
        self.entry.select_range(0, "end")

    def ok(self):
        name = clean_deck_name(self.var.get())
        problem = self.validate(name) if self.validate else None
        if problem:
            self.msg.set(problem)
            return
        self.result = name
        self.destroy()


class AddCardDialog(tk.Toplevel):
    """Shown after a snap: reads the card, lists the best guesses with their pictures,
    lets you pick the printing, finish and quantity - or find it by its number."""

    def __init__(self, parent, cards, catalog, finish, debug_dir=None, mode="pokemon",
                 sets=None, read_number=True, purpose="add", replay=None, position="",
                 allow_aside=False, show_prices=False):
        super().__init__(parent)
        self.configure(bg=C["bg"])
        self.purpose = purpose if purpose in PURPOSE_TEXT else "add"
        self.aside = False
        self.title(PURPOSE_TEXT[self.purpose][0] + (f"   -   {position}" if position else ""))
        self.transient(parent)
        self.resizable(False, False)
        self.result = None
        self.cards = cards
        self.catalog = catalog
        self.debug_dir = debug_dir
        self.mode = mode
        self.sets, self.read_number = sets, read_number
        self.show_prices = show_prices
        self.finish_pref = finish
        self._want_sid = None
        self.matches = []
        self.cands = []
        self.cands_are_prints = False      # True when the guesses list IS the printings list
        self.loaded_name = ""
        self._thumbs = []
        self._job = 0
        self._typed = False
        self._suggest_after = None
        self.name_var = tk.StringVar()
        self.finish_var = tk.StringVar(value=finish_label(finish))
        self.value_var = tk.StringVar()
        self.qty_var = tk.StringVar(value="1")
        self.set_var = tk.StringVar()
        self.num_var = tk.StringVar()
        self.msg_var = tk.StringVar()
        self.photo_art = art_region(enhance(cards[0])) if cards else None

        body = ttk.Frame(self, padding=18)
        body.pack(fill="both", expand=True)

        # ---- left: what the camera saw
        left = ttk.Frame(body, style="Panel.TFrame", padding=12)
        left.grid(row=0, column=0, sticky="n", padx=(0, 18))
        if cards:
            pil = Image.fromarray(cv2.cvtColor(cards[0], cv2.COLOR_BGR2RGB))
            pil.thumbnail((240, 336))
            self._photo = ImageTk.PhotoImage(pil)
            ttk.Label(left, image=self._photo, style="Panel.TLabel").pack()
            ttk.Label(left, text="Your photo, straightened",
                      style="PanelMuted.TLabel").pack(pady=(8, 0))
        else:
            ttk.Label(left, text="Type a card name,\nor its number (025/165),\nto add it by hand",
                      style="PanelMuted.TLabel", justify="center").pack(padx=36, pady=120)

        # ---- right: name, guesses, printings
        right = ttk.Frame(body)
        right.grid(row=0, column=1, sticky="nsew")

        ttk.Label(right, text="Card name  (or the number, like 025/165 or SVI 25)",
                  style="Section.TLabel").pack(anchor="w")
        row = ttk.Frame(right)
        row.pack(fill="x", pady=(4, 0))
        self.entry = ttk.Entry(row, textvariable=self.name_var, width=44, font=F(12))
        self.entry.pack(side="left", fill="x", expand=True)
        ttk.Button(row, text="Search", command=self.search).pack(side="left", padx=(8, 0))
        ttk.Label(right, textvariable=self.msg_var, style="Muted.TLabel",
                  wraplength=600, justify="left").pack(anchor="w", pady=(8, 6))

        ttk.Label(right, text="Best guesses", style="Section.TLabel").pack(anchor="w")
        cf = ttk.Frame(right, style="Panel.TFrame")
        cf.pack(fill="x", pady=(4, 8))
        self.cand_tree = ttk.Treeview(cf, columns=("pct", "detail"), show="tree", height=3,
                                      style="Cand.Treeview", selectmode="browse")
        self.cand_tree.column("#0", width=380, stretch=True)
        self.cand_tree.column("pct", width=60, anchor="e", stretch=False)
        self.cand_tree.column("detail", width=150, anchor="e", stretch=False)
        csb = ttk.Scrollbar(cf, orient="vertical", command=self.cand_tree.yview)
        self.cand_tree.configure(yscrollcommand=csb.set)
        self.cand_tree.pack(side="left", fill="x", expand=True)
        csb.pack(side="right", fill="y")

        ttk.Label(right, text="Printings", style="Section.TLabel").pack(anchor="w")
        pf = ttk.Frame(right, style="Panel.TFrame")
        pf.pack(fill="x", pady=(4, 8))
        cols = [("set", "Set", 210), ("num", "No.", 70), ("rarity", "Rarity", 110),
                ("fins", "Finishes", 150)]
        if show_prices:
            cols.append(("price", "Last price", 80))
        self.tree = ttk.Treeview(pf, columns=[c[0] for c in cols], show="headings",
                                 height=4, selectmode="browse")
        for key, text, width in cols:
            self.tree.heading(key, text=text)
            self.tree.column(key, width=width, anchor="e" if key == "price" else "w")
        psb = ttk.Scrollbar(pf, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=psb.set)
        self.tree.pack(side="left", fill="x", expand=True)
        psb.pack(side="right", fill="y")

        numrow = ttk.Frame(right)
        numrow.pack(fill="x", pady=(0, 8))
        ttk.Label(numrow, text="Or by the number at the bottom of the card:",
                  style="Muted.TLabel").pack(side="left")
        ttk.Entry(numrow, textvariable=self.num_var, width=6).pack(side="left", padx=(8, 4))
        ttk.Label(numrow, text="/", style="Muted.TLabel").pack(side="left")
        ttk.Entry(numrow, textvariable=self.set_var, width=6).pack(side="left", padx=(4, 4))
        ttk.Label(numrow, text="(total, or set code like SVI)", style="Muted.TLabel").pack(side="left")
        ttk.Button(numrow, text="Find", style="Small.TButton",
                   command=self.find_by_number).pack(side="left", padx=(8, 0))

        opts = ttk.Frame(right)
        opts.pack(fill="x", pady=(0, 10))
        ttk.Label(opts, text="Finish", style="Muted.TLabel").pack(side="left", padx=(0, 6))
        self.finish_box = ttk.Combobox(opts, textvariable=self.finish_var, state="readonly", width=16,
                                       values=[finish_label(k) for k in BASIC_FINISHES])
        self.finish_box.pack(side="left")
        ttk.Label(opts, text="Quantity", style="Muted.TLabel").pack(side="left", padx=(20, 6))
        ttk.Spinbox(opts, from_=1, to=999, width=4, textvariable=self.qty_var).pack(side="left")
        ttk.Label(opts, text="Custom value $", style="Muted.TLabel").pack(side="left", padx=(20, 6))
        ttk.Entry(opts, textvariable=self.value_var, width=7).pack(side="left")

        btns = ttk.Frame(right)
        btns.pack(fill="x")
        ttk.Button(btns, text=PURPOSE_TEXT[self.purpose][1], style="Accent.TButton",
                   command=self.add).pack(side="right")
        ttk.Button(btns, text="Cancel" if not allow_aside else "Skip", command=self.destroy).pack(
            side="right", padx=(0, 8))
        if allow_aside:
            ttk.Button(btns, text="Set aside (do it last)", command=self._set_aside).pack(
                side="right", padx=(0, 8))

        self.entry.bind("<KeyRelease>", self._on_key)
        self.entry.bind("<Return>", lambda e: self.search())
        self.entry.bind("<Down>", self._focus_guesses)
        self.cand_tree.bind("<<TreeviewSelect>>", self._on_cand_select)
        self.tree.bind("<<TreeviewSelect>>", self._on_print_select)
        self.tree.bind("<Double-1>", lambda e: self.add())
        self.bind("<Escape>", lambda e: self.destroy())
        self.bind("<Control-Return>", lambda e: self.add())

        center_on(self, parent)
        try:
            self.wait_visibility()
            self.grab_set()
        except tk.TclError:
            pass
        self.entry.focus_set()

        if cards and replay:       # batch mode already read this card: show what it found
            self.msg_var.set("Check the guess below.")
            self.after(40, lambda: self._replay(list(replay)))
        elif cards:
            self.msg_var.set("Reading the card...")
            self._stream(lambda emit: recognize(self.cards, self.catalog, self.debug_dir, emit=emit,
                                                mode=self.mode, sets=self.sets,
                                                read_num=self.read_number),
                         self._on_stage)
        else:
            self.msg_var.set("Type a few letters of the card name - suggestions appear as you type.")

    def _set_aside(self):
        self.aside = True
        self.destroy()

    def _replay(self, events):
        if not self._alive():
            return
        for kind, val in events:
            self._on_stage(kind, val)
        self._on_stage("done", {"notes": []})

    # ---------------------------------------------------------- background work
    def _alive(self):
        try:
            return bool(self.winfo_exists())
        except tk.TclError:
            return False

    def _stream(self, fn, handler):
        """Run fn(emit) in a thread. handler(kind, value) is called on the screen
        thread for each emit(...), then once with "done" (or "error")."""
        q = queue.Queue()

        def run():
            try:
                q.put(("done", fn(lambda kind, value: q.put((kind, value)))))
            except Exception as e:  # noqa: BLE001 - shown to the user, not hidden
                q.put(("error", e))

        threading.Thread(target=run, daemon=True).start()

        def poll():
            if not self._alive():
                return
            while True:
                try:
                    kind, val = q.get_nowait()
                except queue.Empty:
                    self.after(60, poll)
                    return
                handler(kind, val)
                if kind in ("done", "error"):
                    return

        self.after(60, poll)

    def _bg(self, fn, done):
        """Run fn in a thread; call done(ok, value) back on the screen thread."""
        def handler(kind, val):
            if kind == "done":
                done(True, val)
            elif kind == "error":
                done(False, val)
        self._stream(lambda emit: fn(), handler)

    def _on_stage(self, kind, val):
        if kind == "error":
            self.msg_var.set("Couldn't read the card automatically. Type a few letters of "
                             "the name, or its number (like 025/165).")
            return
        if kind in ("names", "art", "number") and val.get("matches"):
            self._on_printing_stage(kind, val)
            return
        if kind == "names":
            self.cands = val["cands"]
            self.cands_are_prints = False
            self._show_candidates(self.cands)
            if val.get("reads") and not self._typed and not self.name_var.get().strip():
                best = self.cands[0]["name"] if self.cands and (self.cands[0].get("final") or 0) >= 0.6 else \
                    max(val["reads"], key=lambda r: (len(r[0].split()) == 1, r[1]))[0]
                self.name_var.set(best)
            if not self.cands:
                self.msg_var.set(val.get("note") or "Reading the number at the bottom...")
            else:
                self.msg_var.set(val.get("note") or "Looking up the printings...")
        elif kind == "done":
            val = val or {}
            if not self.matches and self.cands and not self.loaded_name:
                if val.get("note"):
                    self.msg_var.set(val["note"])
                self._pick_top()             # no printings came back: try the best name by itself
            elif not self.cands and val.get("note"):
                self.msg_var.set(val["note"])
            if val.get("notes"):
                self.msg_var.set(self.msg_var.get() + "  (The card database asked us to slow down, "
                                 "so some results may be missing.)")

    def _on_printing_stage(self, kind, val):
        """Results arrive as whole printings (best first), so show them directly."""
        self.cands = val["cands"]
        self.cands_are_prints = True
        self._show_candidates(self.cands)
        self.matches = val["matches"]
        self.loaded_name = self.matches[0]["name"]
        if not self._typed:
            self.name_var.set(self.loaded_name)
        self._fill_printings(self.matches)
        self.tree.selection_set("0")           # the list is already ordered best-first
        self.tree.see("0")
        self._on_print_select()
        h = val.get("hit")
        if h and val.get("confirmed"):
            self.num_var.set(str(h.get("number", "")))
            self.set_var.set(str(h.get("set_code") or h.get("set_total") or ""))
            self.msg_var.set(f"{val.get('note', '')}Check it matches, then press the green button (Ctrl+Enter).")
        else:
            self.msg_var.set((val.get("note") or "") + "Pick the printing that matches your card.")
        self.cand_tree.selection_set("0")

    # ------------------------------------------------------------ guesses list
    def _show_candidates(self, cands):
        self.cand_tree.delete(*self.cand_tree.get_children())
        self._thumbs = []
        for i, c in enumerate(cands):
            img = ""
            if c.get("art_bytes"):
                try:
                    im = Image.open(io.BytesIO(c["art_bytes"])).convert("RGB")
                    im.thumbnail((40, 56))
                    ph = ImageTk.PhotoImage(im)
                    self._thumbs.append(ph)
                    img = ph
                except Exception:
                    img = ""
            pct = f"{int(round(c['final'] * 100))}%" if c.get("final") is not None else ""
            detail = c.get("detail", "")
            if not detail and c.get("name_score") is not None:
                detail = f"name {int(round(c['name_score'] * 100))}"
            self.cand_tree.insert("", "end", iid=str(i), text="  " + c.get("label", c["name"]),
                                  image=img, values=(pct, detail))

    def _pick_top(self):
        """Highlight the best guess (unless the user has already taken over)."""
        if self._typed or not self.cands or self.cands[0].get("final") is None:
            return
        if self.cands[0]["final"] < 0.5:
            return
        self.cand_tree.selection_set("0")
        self._on_cand_select()          # make sure it loads even if the selection didn't change

    def _on_cand_select(self, event=None):
        sel = self.cand_tree.selection()
        if not sel:
            return
        idx = int(sel[0])
        if idx >= len(self.cands):
            return
        if self.cands_are_prints and idx < len(self.matches):
            self.tree.selection_set(str(idx))      # same printing, shown in the list below
            self.tree.see(str(idx))
            return
        name = self.cands[idx]["name"]
        if name == self.loaded_name:
            return
        self.name_var.set(name)
        self.load_printings(name)

    def _focus_guesses(self, event=None):
        kids = self.cand_tree.get_children()
        if kids:
            self.cand_tree.focus_set()
            self.cand_tree.selection_set(kids[0])
        return "break"

    # --------------------------------------------------------------- type-ahead
    def _on_key(self, event):
        if event.keysym in ("Return", "Escape", "Down", "Up", "Tab", "Shift_L", "Shift_R"):
            return
        self._typed = True
        if self._suggest_after is not None:
            self.after_cancel(self._suggest_after)
        self._suggest_after = self.after(220, self._suggest)

    def _suggest(self):
        self._suggest_after = None
        text = self.name_var.get().strip()
        if len(text) < 2 or parse_typed_number(text):
            return
        if self.catalog.ready:
            self._set_suggestions(self.catalog.suggest(text))
        else:
            self._job += 1
            token = self._job
            self._bg(lambda: name_autocomplete(text)[:7],
                     lambda ok, val: token == self._job and ok and self._set_suggestions(val))

    def _set_suggestions(self, names):
        self.cands = [{"name": n, "final": None, "art_bytes": None} for n in names]
        self.cands_are_prints = False
        self._show_candidates(self.cands)
        if names:
            self.msg_var.set("Pick a suggestion below, or press Search.")

    # --------------------------------------------------------------- printings
    def search(self):
        text = self.name_var.get().strip()
        if not text:
            return
        self._typed = True
        typed = parse_typed_number(text)
        if typed:                    # "025/165" or "SVI 25" -> that card; if not found, try it as a name
            num, total, code = typed
            self.num_var.set(num)
            self.set_var.set(code or total or "")
            self._lookup_number(num, total, code, fallback=text)
        else:
            self.load_printings(text)

    def find_by_number(self):
        num, other = self.num_var.get().strip(), self.set_var.get().strip()
        if not num or not other:
            self.msg_var.set("Type the number from the bottom of the card, for example 025 and 165 "
                             "(from 025/165), or 25 and SVI.")
            return
        self._typed = True
        if other.isdigit():
            self._lookup_number(num, other, None)
        else:
            self._lookup_number(num, None, other)

    def _lookup_number(self, num, total, code, fallback=None):
        self._job += 1
        token = self._job
        self.msg_var.set(f"Looking up #{num}" + (f"/{total}" if total else f" ({code})" if code else "") + "...")
        self._bg(lambda: cards_by_number(num, total, code, self.sets),
                 lambda ok, val: self._on_number(token, ok, val, num, total, code, fallback))

    def _on_number(self, token, ok, val, num, total, code, fallback):
        if token != self._job:
            return
        if not ok:
            self._explain_failure(val)
            return
        if not val:
            if fallback:
                self.load_printings(fallback)
            else:
                self.msg_var.set(f"No card found for #{num}" + (f"/{total}" if total else f" ({code})")
                                 + ". Check the number and the total (or set code) at the bottom of the card.")
            return
        self.matches = val
        self.cands_are_prints = False
        self.loaded_name = val[0]["name"]
        self.name_var.set(val[0]["name"])
        self._fill_printings(self.matches)
        self.tree.selection_set("0")
        self._on_print_select()
        if len(val) == 1:
            self.msg_var.set(f"Found {val[0]['name']} - {val[0]['set']} #{number_text(val[0])}.")
        else:
            self.msg_var.set(f"{len(val)} cards have that number. Pick the one you have.")

    def load_printings(self, name):
        self.loaded_name = name
        self._job += 1
        token = self._job
        self.msg_var.set(f"Looking up {name}...")
        self._fill_printings([])
        self._bg(lambda: search_by_name(name),
                 lambda ok, val: self._on_printings(token, ok, val))

    def _explain_failure(self, err):
        self.matches = []
        self.loaded_name = ""
        if isinstance(err, SourceBusy):
            self.msg_var.set(f"The card database asked us to slow down. Wait about {err.seconds} "
                             "seconds, then try again.")
        elif isinstance(err, SourceDown):
            log_error("card lookup (confirm window)", (type(err), err, err.__traceback__))
            self.msg_var.set("The card database had an error (it is being shut down by its owners and "
                             "often fails). Wait a few seconds and try again - it usually works on a "
                             "second try. You can also add the card by name only.")
        else:
            log_error("card lookup (confirm window)", (type(err), err, err.__traceback__))
            self.msg_var.set("Couldn't reach the card database - check your internet connection, then "
                             "try again. You can still add the card by name only.")

    def _on_printings(self, token, ok, val):
        if token != self._job:
            return
        if not ok:
            self._explain_failure(val)
            return
        self.matches = val
        self._fill_printings(val)
        if not val:
            self.msg_var.set("No card found with that name - check the spelling, use the number "
                             "at the bottom, or add it by name only.")
            return
        self.msg_var.set(f"{len(val)} printing(s) found. Pick the one you have.")
        self.tree.selection_set("0")
        self._on_print_select()
        want = next((i for i, m in enumerate(val) if self._want_sid and m.get("sid") == self._want_sid), None)
        if want is not None:
            self.tree.selection_set(str(want))
            self.tree.see(str(want))
            return
        if self.photo_art is not None and len(val) > 1:
            self.msg_var.set(f"{len(val)} printings found - comparing pictures...")
            self._bg(lambda: rank_printings_by_art(self.photo_art, val, limit=ART_COMPARE_LIMIT),
                     lambda ok2, scores: self._on_art(token, ok2, scores))

    def _on_art(self, token, ok, scores):
        if token != self._job or not ok:
            return
        self.msg_var.set(f"{len(self.matches)} printing(s) found. Pick the one you have.")
        if len(scores) < 2:
            return
        ordered = sorted(scores.items(), key=lambda kv: -kv[1])
        (best_i, best), (_, second) = ordered[0], ordered[1]
        if best >= 0.35 and best - second >= 0.07:
            self.tree.selection_set(str(best_i))
            self.tree.see(str(best_i))
            m = self.matches[best_i]
            self.msg_var.set(f"The picture looks most like {m['set']} #{number_text(m)} - "
                             "check that it matches your card.")

    def _fill_printings(self, matches):
        self.tree.delete(*self.tree.get_children())
        for i, m in enumerate(matches):
            fins = card_finishes(m)
            vals = [m["set"], number_text(m), m.get("rarity", ""),
                    ", ".join(finish_label(k) for k in fins) if m.get("prices") else "(not listed)"]
            if self.show_prices:
                p = (m.get("prices") or {})
                key = self.finish_pref if self.finish_pref in p else (fins[0] if fins else "")
                vals.append(money(p[key]) if p.get(key) else "n/a")
            self.tree.insert("", "end", iid=str(i), values=vals)

    def _on_print_select(self, event=None):
        """Offer the finishes the selected printing comes in."""
        sel = self.tree.selection()
        if not sel or not self.matches or int(sel[0]) >= len(self.matches):
            return
        fins = card_finishes(self.matches[int(sel[0])])
        labels = [finish_label(k) for k in fins]
        self.finish_box.configure(values=labels)
        cur = self.finish_var.get()
        if cur not in labels:
            pref = finish_label(self.finish_pref)
            self.finish_var.set(pref if pref in labels else labels[0])

    # --------------------------------------------------------------------- add
    def _quantity(self):
        try:
            q = int(self.qty_var.get().strip() or "1")
            if 1 <= q <= 999:
                return q
        except ValueError:
            pass
        messagebox.showerror(APP_NAME, "Quantity must be a whole number from 1 to 999.", parent=self)
        return None

    def add(self):
        qty = self._quantity()
        if qty is None:
            return
        sel = self.tree.selection()
        custom = self.value_var.get().strip().replace("$", "")
        if sel and self.matches and int(sel[0]) < len(self.matches):
            card = dict(self.matches[int(sel[0])])
        else:
            name = self.name_var.get().strip()
            if not name:
                messagebox.showinfo(APP_NAME, "Pick a printing from the list, or type a name.", parent=self)
                return
            if not messagebox.askyesno(APP_NAME, f"No printing is picked, so \"{name}\" will be added by "
                                       "name only, without a set or number. Add it?", parent=self):
                return
            card = {"name": name, "set": "?", "number": "", "rarity": "", "type_line": "",
                    "supertype": "", "subtypes": [], "types": [], "prices": {}}
        for k in ("final", "detail", "num_hit", "art_score"):
            card.pop(k, None)
        if custom:
            try:
                card["custom_price"] = float(custom)
            except ValueError:
                messagebox.showerror(APP_NAME, "The custom value must be a number, "
                                     "like 2.50", parent=self)
                return
        apply_finish(card, finish_key(self.finish_var.get()))
        card["qty"] = qty
        self.result = card
        self.destroy()


# ------------------------------------------------------------- phone window
class PhoneWindow(tk.Toplevel):
    """Shows the QR code to scan with a phone. Closing it turns the link off."""

    def __init__(self, parent, link, on_close):
        super().__init__(parent)
        self.configure(bg=C["bg"])
        self.title("Scan with your phone")
        self.resizable(False, False)
        self.link = link
        self.on_close_cb = on_close
        self.status_var = tk.StringVar(value="Waiting for your phone...")
        body = ttk.Frame(self, padding=20)
        body.pack()
        ttk.Label(body, text="Scan with your phone", style="Title.TLabel").pack(anchor="w")
        steps = ("1. Connect your phone to the same Wi-Fi as this computer.\n"
                 "2. Point your phone's camera at this code and open the link.\n"
                 "3. The first time, Safari says the connection isn't private: tap Show Details, "
                 "then visit this website. That's our own secure link.\n"
                 "4. Allow the camera, then hold a card in the frame. It is sent when it's sharp "
                 "and still, and you confirm it here.") if link.secure else (
                 "1. Connect your phone to the same Wi-Fi as this computer.\n"
                 "2. Point your phone's camera at this code and open the link.\n"
                 "3. Tap Take a photo. It appears here for you to confirm.\n\n"
                 + (link.warning or "The secure link isn't available, so live scanning is off."))
        ttk.Label(body, style="Muted.TLabel", justify="left", wraplength=380,
                  text=steps).pack(anchor="w", pady=(6, 12))
        qr = make_qr_image(link.url)
        panel = ttk.Frame(body, style="Panel.TFrame", padding=14)
        panel.pack()
        if qr is not None:
            qr.thumbnail((300, 300), Image.NEAREST)
            self._qr = ImageTk.PhotoImage(qr)
            ttk.Label(panel, image=self._qr, style="Panel.TLabel").pack()
        else:
            ttk.Label(panel, text="(Couldn't draw the QR code - type the address\nbelow into your phone's browser.)",
                      style="PanelMuted.TLabel", justify="center").pack()
        addr = ttk.Entry(body, width=44)
        addr.insert(0, link.url)
        addr.configure(state="readonly")
        addr.pack(fill="x", pady=(12, 4))
        ttk.Label(body, style="Muted.TLabel", justify="left", wraplength=360, text=(
            "If Windows asks about the firewall, choose Allow (private networks). "
            "The link only works while this window is open, and only for people "
            "with this exact address. Keep the phone screen on.")).pack(anchor="w", pady=(0, 8))
        ttk.Label(body, textvariable=self.status_var, style="Section.TLabel").pack(anchor="w")
        ttk.Button(body, text="Stop phone link", command=self.close).pack(anchor="e", pady=(10, 0))
        self.protocol("WM_DELETE_WINDOW", self.close)
        center_on(self, parent)

    def set_count(self, n):
        if n:
            self.status_var.set(f"Photos received: {n}. Keep sending - each one asks you to confirm.")

    def close(self):
        self.on_close_cb()
        self.destroy()


# ------------------------------------------------------------ settings window
def _num(value, default, lo, hi):
    try:
        return max(lo, min(hi, float(value)))
    except (TypeError, ValueError):
        return default


def set_debug_keep(n):
    global DEBUG_KEEP
    DEBUG_KEEP = n


def make_tree(parent, columns, heights=12):
    """A list with a scroll bar: columns = [(key, heading, width, anchor)]. Returns the tree."""
    frame = ttk.Frame(parent)
    frame.pack(fill="both", expand=True)
    frame.columnconfigure(0, weight=1)
    frame.rowconfigure(0, weight=1)
    tree = ttk.Treeview(frame, columns=[c[0] for c in columns], show="headings", height=heights,
                        selectmode="extended")
    for key, text, width, anchor in columns:
        tree.heading(key, text=text, anchor=anchor)
        tree.column(key, width=width, anchor=anchor, stretch=(key == columns[0][0] or anchor == "w"))
    sb = ttk.Scrollbar(frame, orient="vertical", command=tree.yview)
    tree.configure(yscrollcommand=sb.set)
    tree.grid(row=0, column=0, sticky="nsew")
    sb.grid(row=0, column=1, sticky="ns")
    return tree


def when_text(t):
    try:
        return datetime.datetime.fromtimestamp(t).strftime("%b %d, %I:%M %p").replace(" 0", " ")
    except (OSError, OverflowError, ValueError, TypeError):
        return "?"


class PricesWindow(tk.Toplevel):
    """Refresh the prices in the current deck and see what has moved since the cards were added."""

    def __init__(self, parent, app):
        super().__init__(parent)
        self.app = app
        self.configure(bg=C["bg"])
        self.title("Prices")
        self.transient(parent)
        self.q = queue.Queue()
        self.working = False
        self.protocol("WM_DELETE_WINDOW", self.close)
        body = ttk.Frame(self, padding=18)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text=f"Prices - {app.deck}", style="Section.TLabel").pack(anchor="w")
        ttk.Label(body, style="Muted.TLabel", wraplength=560, justify="left", text=(
            "Warning: these are LAST-KNOWN prices. They come from the Pokémon TCG API, which stopped "
            "updating them in October 2026, and some cards have none. Don't use them to buy, sell or trade. "
            "Refreshing only changes prices - your cards and counts stay as they are.")).pack(anchor="w", pady=(2, 10))
        self.info = tk.StringVar()
        ttk.Label(body, textvariable=self.info, font=F(11, "bold")).pack(anchor="w")
        self.when = tk.StringVar()
        ttk.Label(body, textvariable=self.when, style="Muted.TLabel").pack(anchor="w", pady=(0, 8))
        row = ttk.Frame(body)
        row.pack(fill="x", pady=(0, 10))
        self.go = ttk.Button(row, text="Refresh prices now", style="Accent.TButton", command=self.start)
        self.go.pack(side="left")
        self.prog = tk.StringVar()
        ttk.Label(row, textvariable=self.prog, style="Muted.TLabel").pack(side="left", padx=12)
        row = ttk.Frame(body)
        row.pack(fill="x", pady=(0, 10))
        ttk.Label(row, text="Highlight cards worth at least $", style="Muted.TLabel").pack(side="left")
        self.alert = tk.StringVar(value=(f"{app.price_alert:g}" if app.price_alert else "0"))
        e = ttk.Entry(row, textvariable=self.alert, width=8)
        e.pack(side="left", padx=6)
        e.bind("<Return>", lambda ev: self.set_alert())
        ttk.Button(row, text="Set", style="Small.TButton", command=self.set_alert).pack(side="left")
        ttk.Label(row, text="each   (0 = off)", style="Muted.TLabel").pack(side="left", padx=6)
        ttk.Label(body, text="Biggest changes since added", style="Muted.TLabel").pack(anchor="w")
        self.tree = make_tree(body, [("name", "Card", 220, "w"), ("qty", "Qty", 44, "e"), ("was", "Was", 70, "e"),
                                     ("now", "Now", 70, "e"), ("chg", "Change", 80, "e"), ("tot", "Total change", 96, "e")], 10)
        self.tree.tag_configure("up", foreground=C["good"])
        self.tree.tag_configure("down", foreground=C["bad"])
        row = ttk.Frame(body)
        row.pack(fill="x", pady=(12, 0))
        ttk.Button(row, text="Close", command=self.close).pack(side="right")
        self.bind("<Escape>", lambda e: self.close())
        self.fill()
        center_on(self, parent)

    def close(self):
        self.app.prices_window = None
        self.destroy()

    def fill(self):
        cards = self.app.cards
        now, then, chg = value_summary(cards)
        sign = "+" if chg >= 0 else "-"
        self.info.set(f"{money(now)} now  -  {money(then)} when added  ({sign}{money(abs(chg))})")
        t = last_price_check(cards)
        newest = newest_price_date(cards)
        self.when.set((f"Last refreshed: {when_text(t)}" if t else "Not refreshed yet.")
                      + (f"   -   newest price from the database: {newest}" if newest else ""))
        self.tree.delete(*self.tree.get_children())
        movers = sorted((c for c in cards if abs(price_change(c)) >= 0.005),
                        key=lambda c: -abs(price_change(c) * c["qty"]))[:100]
        for c in movers:
            d = price_change(c)
            tot = d * c["qty"]
            self.tree.insert("", "end", iid=c["id"], tags=("up" if d > 0 else "down",), values=(
                c["name"], c["qty"], money(c["price"] - d), money(c["price"]), format_change(c),
                ("+" if tot > 0 else "-") + money(abs(tot))))

    def set_alert(self):
        try:
            v = float(self.alert.get().replace("$", "").strip() or 0)
        except ValueError:
            messagebox.showinfo(APP_NAME, "Type an amount like 5 or 2.50 (or 0 to turn it off).", parent=self)
            return
        self.app.set_option("price_alert", max(0.0, v))
        self.app.refresh_table()
        self.prog.set("Highlighting cards worth $%g or more." % v if v else "Highlight is off.")

    def start(self):
        if self.working or not self.app.cards or not self.app.prices_on:
            if not self.app.prices_on:
                self.prog.set("Prices are turned off. Turn them on in Settings > Prices first.")
            elif not self.app.cards:
                self.prog.set("This deck has no cards yet.")
            return
        self.working = True
        self.go.state(["disabled"])
        self.deck = self.app.deck
        idents = [c.get("sid") for c in self.app.cards if c.get("sid")]
        self.prog.set("Asking the card database (about 2 seconds per 40 cards)...")
        q = self.q

        def work():
            try:
                recs = cards_by_ids(idents, lambda d, t: q.put(("progress", d, t)))
                q.put(("done", recs))
            except SourceBusy as e:
                q.put(("error", str(e)))
            except Exception as e:  # noqa: BLE001
                q.put(("error", f"Couldn't reach the card database ({type(e).__name__}). "
                                "Check your internet and try again."))

        threading.Thread(target=work, daemon=True).start()
        self.after(150, self.poll)

    def poll(self):
        try:
            if not self.winfo_exists():
                return
        except tk.TclError:
            return
        done = False
        while True:
            try:
                msg = self.q.get_nowait()
            except queue.Empty:
                break
            if msg[0] == "progress":
                self.prog.set(f"Checked {msg[1]} of {msg[2]} prices...")
            elif msg[0] == "error":
                self.prog.set(msg[1])
                done = True
            elif msg[0] == "done":
                done = True
                if self.app.deck != self.deck:
                    self.prog.set("You switched decks while this ran, so nothing was changed. Try again.")
                else:
                    res = self.app.apply_prices(msg[1])
                    moved = sum(1 for _c, o, n in res["changed"] if abs(n - o) >= 0.005)
                    self.prog.set(f"Done - {len(res['changed'])} cards checked, {moved} changed"
                                  + (f", {res['missing']} not found" if res["missing"] else "") + ".")
                    self.fill()
        if done:
            self.working = False
            self.go.state(["!disabled"])
        else:
            self.after(150, self.poll)


class RecentWindow(tk.Toplevel):
    """The last cards you added, each one can be taken back."""

    def __init__(self, parent, app):
        super().__init__(parent)
        self.app = app
        self.configure(bg=C["bg"])
        self.title("Recent adds")
        self.transient(parent)
        self.protocol("WM_DELETE_WINDOW", self.close)
        body = ttk.Frame(self, padding=18)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text="Recent adds", style="Section.TLabel").pack(anchor="w")
        ttk.Label(body, style="Muted.TLabel", wraplength=520, justify="left", text=(
            "The last 20 cards you added, newest first. Undo takes back just that add "
            "(a card you scanned twice goes back to one).")).pack(anchor="w", pady=(2, 10))
        self.tree = make_tree(body, [("when", "When", 110, "w"), ("deck", "Deck", 100, "w"), ("name", "Card", 200, "w"),
                                     ("qty", "Qty", 40, "e"), ("finish", "Finish", 70, "w")], 10)
        self.msg = tk.StringVar()
        ttk.Label(body, textvariable=self.msg, style="Muted.TLabel", wraplength=520, justify="left").pack(anchor="w", pady=(8, 0))
        row = ttk.Frame(body)
        row.pack(fill="x", pady=(10, 0))
        ttk.Button(row, text="Close", command=self.close).pack(side="right")
        ttk.Button(row, text="Undo selected", style="Accent.TButton", command=self.undo).pack(side="right", padx=(0, 8))
        self.bind("<Escape>", lambda e: self.close())
        self.fill()
        center_on(self, parent)

    def close(self):
        self.app.recent_window = None
        self.destroy()

    def fill(self):
        self.tree.delete(*self.tree.get_children())
        for i, e in enumerate(self.app.recent):
            self.tree.insert("", "end", iid=str(i), values=(
                when_text(e.get("t", 0)), e["deck"], e["name"], e["qty"],
                finish_label(e.get("finish", "normal"))))
        if not self.app.recent:
            self.msg.set("Nothing to undo yet - cards you add will show up here.")

    def undo(self):
        sel = [int(i) for i in self.tree.selection()]
        if not sel:
            self.msg.set("Click the add you want to take back first.")
            return
        notes = []
        for i in sorted(sel, reverse=True):        # newest index first keeps the others in place
            ok, text = self.app.undo_entry(self.app.recent[i])
            notes.append(text)
        self.msg.set("  ".join(notes))
        self.fill()


class ImportWindow(tk.Toplevel):
    """Paste a deck list from another site and see what you own and what you'd still need."""

    def __init__(self, parent, app):
        super().__init__(parent)
        self.app = app
        self.configure(bg=C["bg"])
        self.title("Import a list and compare")
        self.transient(parent)
        self.q = queue.Queue()
        self.rows = []
        self.protocol("WM_DELETE_WINDOW", self.close)
        self.scope = tk.StringVar(value="all")
        self.body = ttk.Frame(self, padding=18)
        self.body.pack(fill="both", expand=True)
        self._input()
        center_on(self, parent)

    def close(self):
        self.app.import_window = None
        self.destroy()

    def _clear(self):
        for w in self.body.winfo_children():
            w.destroy()

    def _input(self):
        self._clear()
        b = self.body
        ttk.Label(b, text="Compare a deck list with your cards", style="Section.TLabel").pack(anchor="w")
        ttk.Label(b, style="Muted.TLabel", wraplength=560, justify="left", text=(
            "Paste a list from Pokémon TCG Live or a plain text list, one card per line (like  "
            "4 Pikachu ex SVI 57  or just  4 Pikachu ex). Your own CSV exports work too.")
                  ).pack(anchor="w", pady=(2, 8))
        self.text = tk.Text(b, width=64, height=14, wrap="none", bg=C["panel2"], fg=C["text"],
                            insertbackground=C["text"], selectbackground=C["accent"], relief="flat",
                            font=F(10), padx=8, pady=8, highlightthickness=1, highlightbackground=C["line"])
        self.text.pack(fill="both", expand=True)
        row = ttk.Frame(b)
        row.pack(fill="x", pady=(10, 0))
        ttk.Label(row, text="Compare with", style="Muted.TLabel").pack(side="left", padx=(0, 6))
        ttk.Radiobutton(row, text="all my decks", value="all", variable=self.scope).pack(side="left")
        ttk.Radiobutton(row, text="this deck only", value="this", variable=self.scope).pack(side="left", padx=(8, 0))
        row = ttk.Frame(b)
        row.pack(fill="x", pady=(12, 0))
        ttk.Button(row, text="Compare", style="Accent.TButton", command=self.compare).pack(side="right")
        ttk.Button(row, text="Close", command=self.close).pack(side="right", padx=(0, 8))
        ttk.Button(row, text="Open a file...", command=self.open_file).pack(side="left")
        self.bind("<Escape>", lambda e: self.close())
        self.text.focus_set()

    def open_file(self):
        path = filedialog.askopenfilename(parent=self, title="Open a deck list",
                                          filetypes=[("Text or CSV", "*.txt *.csv"), ("All files", "*.*")])
        if path:
            try:
                data = Path(path).read_text(encoding="utf-8-sig", errors="replace")
            except OSError as e:
                messagebox.showerror(APP_NAME, f"Couldn't open that file:\n{e}", parent=self)
                return
            self.text.delete("1.0", "end")
            self.text.insert("1.0", data)

    def compare(self):
        entries = parse_decklist(self.text.get("1.0", "end"))
        if not entries:
            messagebox.showinfo(APP_NAME, "I couldn't find any cards in that. Paste a list with one card per line.", parent=self)
            return
        owned = list(self.app.cards)
        if self.scope.get() == "all":
            for n in list_decks():
                if n != self.app.deck:
                    owned += load_cards(deck_path(n))
        self.cmp = compare_decklist(entries, owned)
        self.rows = self.cmp["rows"]
        self._results()
        short = [r["name"] for r in self.rows if r["short"]]
        self.prices = {}
        if short and self.app.prices_on:
            self.sum_extra.set("Looking up last-known prices for the missing cards...")
            q = self.q

            def work():
                try:
                    found = {}                  # name -> the cheapest printing's lowest price
                    for i in range(0, len(short), 6):
                        for m in prints_for_names(short[i:i + 6]):
                            vals = [v for v in (m.get("prices") or {}).values() if v]
                            if vals:
                                k = front_key(m["name"])
                                found[k] = min(found.get(k, min(vals)), min(vals))
                    q.put(("prices", found))
                except Exception as e:  # noqa: BLE001
                    q.put(("noprice", str(e)))

            threading.Thread(target=work, daemon=True).start()
            self.after(200, self._poll)

    def _results(self):
        self._clear()
        b = self.body
        c = self.cmp
        pct = int(round(100.0 * c["have"] / c["need"])) if c["need"] else 100
        ttk.Label(b, text=f"You have {c['have']} of the {c['need']} cards ({pct}%)", style="Section.TLabel").pack(anchor="w")
        self.sum_extra = tk.StringVar(value="Nothing missing." if not c["short"] else f"Missing {c['short']} cards.")
        ttk.Label(b, textvariable=self.sum_extra, style="Muted.TLabel", wraplength=560, justify="left").pack(anchor="w", pady=(2, 8))
        self.tree = make_tree(b, [("status", "", 70, "w"), ("name", "Card", 250, "w"), ("need", "Need", 44, "e"),
                                  ("have", "Have", 44, "e"), ("each", "Each", 64, "e"), ("cost", "To buy", 72, "e")], 14)
        self.tree.tag_configure("missing", foreground=C["bad"])
        self.tree.tag_configure("some", foreground=C["warn"])
        self.tree.tag_configure("have", foreground=C["muted"])
        label = {"have": "Have", "some": "Some", "missing": "Missing"}
        for i, r in enumerate(self.rows):
            self.tree.insert("", "end", iid=str(i), tags=(r["status"],), values=(
                label[r["status"]], r["name"], r["need"], r["have"], "", ""))
        row = ttk.Frame(b)
        row.pack(fill="x", pady=(12, 0))
        ttk.Button(row, text="Close", command=self.close).pack(side="right")
        ttk.Button(row, text="Back", command=self._input).pack(side="right", padx=(0, 8))
        ttk.Button(row, text="Save missing list...", command=self.save_missing).pack(side="left")
        ttk.Button(row, text="Copy missing list", command=self.copy_missing).pack(side="left", padx=8)

    def _poll(self):
        try:
            if not self.winfo_exists():
                return
            msg = self.q.get_nowait()
        except queue.Empty:
            self.after(200, self._poll)
            return
        except tk.TclError:
            return
        if msg[0] == "noprice":
            self.sum_extra.set(f"Missing {self.cmp['short']} cards. (Prices couldn't be looked up right now.)")
            return
        total, unknown = 0.0, 0
        for i, r in enumerate(self.rows):
            if not r["short"]:
                continue
            each = _money(msg[1].get(front_key(r["name"])))
            if not each:
                unknown += 1
                continue
            total += each * r["short"]
            if self.tree.exists(str(i)):
                self.tree.set(str(i), "each", money(each))
                self.tree.set(str(i), "cost", money(each * r["short"]))
        self.sum_extra.set(f"Missing {self.cmp['short']} cards - about {money(total)} for the cheapest printing of each, at last-known prices"
                           + (f" ({unknown} had no price)." if unknown else "."))

    def copy_missing(self):
        text = missing_text(self.rows)
        if not text:
            messagebox.showinfo(APP_NAME, "Nothing is missing.", parent=self)
            return
        self.clipboard_clear()
        self.clipboard_append(text)
        self.update()
        messagebox.showinfo(APP_NAME, "Copied. Paste it into a store's list importer or a shopping list.", parent=self)

    def save_missing(self):
        text = missing_text(self.rows)
        if not text:
            messagebox.showinfo(APP_NAME, "Nothing is missing.", parent=self)
            return
        ensure_dirs()
        path = filedialog.asksaveasfilename(parent=self, title="Save the missing list", defaultextension=".txt",
                                            initialdir=str(EXPORT_DIR), initialfile="Missing cards.txt",
                                            filetypes=[("Text", "*.txt")])
        if path:
            try:
                Path(path).write_text(text + "\n", encoding="utf-8")
            except OSError as e:
                messagebox.showerror(APP_NAME, f"Couldn't save:\n{e}", parent=self)


TYPE_HEX = {"Grass": "#4cb86a", "Fire": "#e0643c", "Water": "#4aa3e8", "Lightning": "#f2c94c",
            "Psychic": "#b07cd8", "Fighting": "#c27c4a", "Darkness": "#6d6a86", "Metal": "#a8b2bd",
            "Fairy": "#ef8fc0", "Dragon": "#c9a33a", "Colorless": "#d8d8d0"}
SUPER_HEX = {"Pokémon": "#ffd479", "Trainer": "#6d8bff", "Energy": "#38d996"}


class StatsWindow(tk.Toplevel):
    """Card types, energy types, rarity and sets of the open deck. Updates as the deck changes."""
    W = 460

    def __init__(self, parent, app):
        super().__init__(parent)
        self.app = app
        self.title("Deck stats")
        self.configure(bg=C["bg"])
        self.transient(parent)
        self.resizable(False, False)
        self.protocol("WM_DELETE_WINDOW", self.close)
        self.cv = tk.Canvas(self, width=self.W, height=400, bg=C["bg"], highlightthickness=0)
        self.cv.pack()
        self.bind("<Escape>", lambda e: self.close())
        self.refresh()
        center_on(self, parent)

    def close(self):
        self.app.stats_window = None
        self.destroy()

    def _title(self, y, text):
        self.cv.create_text(18, y, anchor="w", text=text, fill=C["muted"], font=F(9, "bold"))
        return y + 20

    def _bars(self, y, rows):
        peak = max([v for _l, v, _c in rows] + [1])
        for label, v, color in rows:
            self.cv.create_text(18, y + 9, anchor="w", text=label[:16], fill=C["text"], font=F(10))
            w = int((self.W - 210) * v / peak)
            self.cv.create_rectangle(140, y + 2, 140 + max(w, 2 if v else 0), y + 16, fill=color, outline="")
            self.cv.create_text(146 + w, y + 9, anchor="w", text=str(v), fill=C["muted"], font=F(9))
            y += 22
        return y + 8

    def refresh(self):
        st = deck_stats(self.app.cards)
        prices = self.app.prices_on
        cv = self.cv
        cv.delete("all")
        cv.configure(bg=C["bg"])
        cv.create_text(18, 26, anchor="w", text=self.app.deck, fill=C["text"], font=F(14, "bold"))
        cv.create_text(18, 50, anchor="w", fill=C["muted"], font=F(10), text=(
            f"{st['cards']} cards ({st['unique']} different)"
            + (f"   -   {money(st['value'])} (last-known prices)" if prices else "")))
        y = 78
        if not st["cards"]:
            cv.create_text(18, y + 10, anchor="w", text="No cards in this deck yet.", fill=C["muted"], font=F(10))
            cv.configure(height=y + 40)
            return
        y = self._title(y, "CARD TYPES")
        y = self._bars(y, [(k, v, SUPER_HEX.get(k, C["accent"]))
                           for k, v in sorted(st["supertypes"].items(), key=lambda kv: -kv[1])])
        if st["trainer_kinds"]:
            y = self._title(y, "TRAINERS")
            y = self._bars(y, [(k, v, SUPER_HEX["Trainer"])
                               for k, v in sorted(st["trainer_kinds"].items(), key=lambda kv: -kv[1])])
        if st["types"]:
            y = self._title(y, "ENERGY TYPES (Pokémon)")
            y = self._bars(y, [(k, st["types"][k], TYPE_HEX.get(k, C["accent"]))
                               for k in ENERGY_TYPES if st["types"].get(k)]
                           + [(k, v, C["accent"]) for k, v in st["types"].items() if k not in ENERGY_TYPES])
        y = self._title(y, "RARITY")
        y = self._bars(y, [(k, v, C["gold"]) for k, v in sorted(st["rarity"].items(), key=lambda kv: -kv[1])[:8]])
        y = self._title(y, "SETS (top 6)")
        y = self._bars(y, [(k, v, C["accent_hi"]) for k, v in sorted(st["sets"].items(), key=lambda kv: -kv[1])[:6]])
        if prices:
            y = self._title(y, "MOST VALUABLE (last-known prices)")
            for name, qty, tot in st["top"]:
                cv.create_text(18, y + 9, anchor="w", text=(f"{qty}x " if qty > 1 else "") + name, fill=C["text"], font=F(10))
                cv.create_text(self.W - 18, y + 9, anchor="e", text=money(tot), fill=C["gold"], font=F(10, "bold"))
                y += 22
        else:
            y = self._title(y, "MOST COPIES")
            for name, qty in st["most"]:
                cv.create_text(18, y + 9, anchor="w", text=name, fill=C["text"], font=F(10))
                cv.create_text(self.W - 18, y + 9, anchor="e", text=f"{qty}x", fill=C["gold"], font=F(10, "bold"))
                y += 22
        cv.configure(height=y + 14)


class SettingsWindow(tk.Toplevel):
    """General options, scanning sensitivity and key binds. Changes apply at once."""

    def __init__(self, parent, app):
        super().__init__(parent)
        self.app = app
        self.configure(bg=C["bg"])
        self.title("Settings")
        self.transient(parent)
        self.resizable(False, False)
        self.protocol("WM_DELETE_WINDOW", self.close)
        self.hold_var = tk.DoubleVar(value=app.auto_hold_s)
        self.blur_var = tk.DoubleVar(value=app.blur_min)
        self.upd_var = tk.BooleanVar(value=app.check_updates)
        self.num_var = tk.BooleanVar(value=app.read_number)
        self.repo_var = tk.StringVar(value=app.settings.get("update_repo", ""))
        self.hold_text = tk.StringVar()
        self.blur_text = tk.StringVar()
        self.key_vars = {}

        outer = ttk.Frame(self, padding=16)
        outer.pack(fill="both", expand=True)
        nb = ttk.Notebook(outer)
        nb.pack(fill="both", expand=True)
        for title, build in (("General", self._general), ("Prices", self._prices),
                             ("Appearance", self._appearance),
                             ("Performance", self._performance), ("Data", self._data),
                             ("Scanning", self._scanning), ("Keys", self._keys)):
            page = ttk.Frame(nb, style="Panel.TFrame", padding=18)
            nb.add(page, text=title)
            build(page)
        ttk.Button(outer, text="Done", style="Accent.TButton", command=self.close).pack(
            anchor="e", pady=(14, 0))
        self.bind("<Escape>", lambda e: self.close())
        center_on(self, parent)

    def close(self):
        self._save_repo()
        if hasattr(self, "key_entry_var"):
            self._save_key()
        job = getattr(self, "_speed_job", None)
        if job:
            try:
                self.after_cancel(job)
            except Exception:  # noqa: BLE001
                pass
        self.app.settings_window = None
        self.destroy()

    # ---- tabs
    def _general(self, f):
        ttk.Label(f, text=f"Pokemon Card Scanner   version {APP_VERSION}",
                  style="Panel.TLabel", font=F(11, "bold")).pack(anchor="w")
        ttk.Label(f, style="PanelMuted.TLabel", justify="left", wraplength=460, text=(
            "Your cards, settings and scan photos are saved in your Documents folder and are "
            "kept when the app updates.")).pack(anchor="w", pady=(4, 6))
        ttk.Label(f, style="PanelMuted.TLabel", text=self.app.catalog.status()).pack(anchor="w", pady=(0, 14))
        ttk.Checkbutton(f, text="Read the card number at the bottom (like 025/165)",
                        variable=self.num_var,
                        command=lambda: self.app.set_option("read_number", bool(self.num_var.get()))
                        ).pack(anchor="w")
        ttk.Label(f, style="PanelMuted.TLabel", justify="left", wraplength=460, text=(
            "The number tells apart printings of the same card, so leave this on. Turn it off only "
            "if your camera is too blurry to read the small print and it slows you down.")).pack(
            anchor="w", pady=(2, 10), padx=(24, 0))
        self.phonecam_var = tk.BooleanVar(value=bool(self.app.settings.get("phone_camera_off", True)))
        ttk.Checkbutton(f, text="Turn the webcam off while scanning with the phone",
                        variable=self.phonecam_var,
                        command=lambda: self.app.set_option("phone_camera_off", bool(self.phonecam_var.get()))
                        ).pack(anchor="w")
        ttk.Label(f, style="PanelMuted.TLabel", justify="left", wraplength=460, text=(
            "On by default. While the phone window is open the webcam is switched off (its light goes "
            "out and the computer does less work). It comes back when you close the phone window.")).pack(
            anchor="w", pady=(2, 10), padx=(24, 0))
        ttk.Checkbutton(f, text="Look for updates when the app starts", variable=self.upd_var,
                        command=lambda: self.app.set_option("check_updates", bool(self.upd_var.get()))
                        ).pack(anchor="w")
        ttk.Label(f, text="Update source on GitHub (owner/name)", style="PanelMuted.TLabel").pack(
            anchor="w", pady=(14, 2))
        e = ttk.Entry(f, textvariable=self.repo_var, width=40)
        e.pack(anchor="w")
        e.bind("<FocusOut>", lambda ev: self._save_repo())
        e.bind("<Return>", lambda ev: self._save_repo())
        built = BUILD_INFO.get("repo", "")
        ttk.Label(f, style="PanelMuted.TLabel", wraplength=460, justify="left", text=(
            f"Leave blank to use the one built into this app ({built or 'none'}). The repository "
            "has to be public.")).pack(anchor="w", pady=(2, 14))
        row = ttk.Frame(f, style="Panel.TFrame")
        row.pack(anchor="w")
        ttk.Button(row, text="Check for updates now", command=self._check).pack(side="left")
        ttk.Button(row, text="Read me", command=self.app.open_readme).pack(side="left", padx=8)
        ttk.Button(row, text="My files", command=lambda: open_folder(DATA_DIR)).pack(side="left")

    def _prices(self, f):
        app = self.app
        warn = tk.Label(f, justify="left", wraplength=470, anchor="w", bg=mix(C["panel"], C["warn"], 0.18),
                        fg=C["text"], font=F(10), padx=12, pady=10, text=(
                            "Warning: prices are LAST-KNOWN prices, not current ones.\n\n"
                            "They come from the Pokémon TCG API, which stopped updating them in October 2026, "
                            "and many cards have no price at all. The API itself is being shut down by its "
                            "owners (it is only promised to work until March 2027). Use prices as a rough "
                            "guide at most - never to buy, sell, trade or insure cards."))
        warn.pack(fill="x")
        self.prices_var = tk.BooleanVar(value=app.prices_on)
        ttk.Checkbutton(f, text="Show prices (off by default)", variable=self.prices_var,
                        command=lambda: app.set_option("prices_on", bool(self.prices_var.get()))
                        ).pack(anchor="w", pady=(12, 0))
        ttk.Label(f, style="PanelMuted.TLabel", justify="left", wraplength=460, text=(
            "When this is off, the app is just for organising: the value columns, totals and price "
            "tools are hidden. Prices are still saved with each card, so turning this on later shows "
            "them straight away.")).pack(anchor="w", pady=(2, 14), padx=(24, 0))
        ttk.Label(f, text="Pokémon TCG API key (optional)", style="PanelMuted.TLabel").pack(anchor="w")
        self.key_entry_var = tk.StringVar(value=app.settings.get("api_key", ""))
        e = ttk.Entry(f, textvariable=self.key_entry_var, width=40, show="*")
        e.pack(anchor="w")
        e.bind("<FocusOut>", lambda ev: self._save_key())
        e.bind("<Return>", lambda ev: self._save_key())
        ttk.Label(f, style="PanelMuted.TLabel", justify="left", wraplength=460, text=(
            "Only if you already have one: it allows more lookups. New keys can't be made any more, "
            "and the app works without one.")).pack(anchor="w", pady=(2, 0))

    def _save_key(self):
        value = self.key_entry_var.get().strip()
        if value != self.app.settings.get("api_key", ""):
            self.app.set_option("api_key", value)

    def _appearance(self, f):
        app = self.app
        look = app.look
        P = "Panel.TLabel"
        self.look_vars = {
            "theme": tk.StringVar(value=look["theme"]),
            "art": tk.StringVar(value=look["art"]),
            "art_dim": tk.IntVar(value=look["art_dim"]),
            "animations": tk.BooleanVar(value=look["animations"]),
            "anim_speed": tk.StringVar(value=look["anim_speed"]),
            "text_size": tk.StringVar(value=look["text_size"]),
            "rows": tk.StringVar(value=look["rows"]),
            "sound": tk.BooleanVar(value=look["sound"]),
        }
        v = self.look_vars

        def combo(row, label, key, values):
            ttk.Label(row, text=label, style=P).pack(side="left", padx=(0, 8))
            cb = ttk.Combobox(row, textvariable=v[key], values=values, state="readonly", width=14)
            cb.pack(side="left")
            cb.bind("<<ComboboxSelected>>", lambda e: (app.set_look(**{key: v[key].get()}), self._swatches()))
            return cb

        r = ttk.Frame(f, style="Panel.TFrame")
        r.pack(fill="x")
        combo(r, "Theme", "theme", THEME_NAMES)
        self.swatch = tk.Canvas(r, width=120, height=18, highlightthickness=0, bg=C["panel"])
        self.swatch.pack(side="left", padx=12)
        self._swatches()

        r = ttk.Frame(f, style="Panel.TFrame")
        r.pack(fill="x", pady=(10, 0))
        ttk.Button(r, text="Accent colour...", command=self._pick_accent).pack(side="left")
        ttk.Button(r, text="Use the theme's", command=lambda: (app.set_look(accent=""), self._swatches())
                   ).pack(side="left", padx=8)

        ttk.Label(f, text="Header artwork", style=P).pack(anchor="w", pady=(14, 2))
        r = ttk.Frame(f, style="Panel.TFrame")
        r.pack(fill="x")
        for val, text in ART_MODES:
            ttk.Radiobutton(r, text=text, value=val, variable=v["art"], style="Seg.Toolbutton",
                            command=lambda: app.set_look(art=v["art"].get()), takefocus=0
                            ).pack(side="left", padx=(0, 2))
        ttk.Button(r, text="Choose picture...", command=self._pick_art).pack(side="left", padx=10)
        r = ttk.Frame(f, style="Panel.TFrame")
        r.pack(fill="x", pady=(6, 0))
        ttk.Label(r, text="Darken my picture", style=P).pack(side="left", padx=(0, 8))
        ttk.Scale(r, from_=0, to=80, variable=v["art_dim"], orient="horizontal", length=180,
                  command=lambda x: self._dim_changed()).pack(side="left")

        ttk.Label(f, text="Motion", style=P).pack(anchor="w", pady=(14, 2))
        r = ttk.Frame(f, style="Panel.TFrame")
        r.pack(fill="x")
        ttk.Checkbutton(r, text="Animations (drifting lights in the header, totals flash on add)",
                        variable=v["animations"],
                        command=lambda: app.set_look(animations=bool(v["animations"].get()))
                        ).pack(side="left")
        r = ttk.Frame(f, style="Panel.TFrame")
        r.pack(fill="x", pady=(6, 0))
        combo(r, "Speed", "anim_speed", ["Calm", "Normal"])
        ttk.Label(f, style="PanelMuted.TLabel", wraplength=460, justify="left", text=(
            "Animations pause by themselves while the window is minimised. Turn them off on a slow "
            "computer. The scanner itself is not affected either way.")).pack(anchor="w", pady=(4, 0))

        ttk.Label(f, text="Layout", style=P).pack(anchor="w", pady=(14, 2))
        r = ttk.Frame(f, style="Panel.TFrame")
        r.pack(fill="x")
        combo(r, "List rows", "rows", list(ROW_HEIGHTS))
        ttk.Label(r, text="   ", style=P).pack(side="left")
        combo(r, "Text size", "text_size", list(TEXT_SIZES))
        ttk.Label(f, style="PanelMuted.TLabel", text="Text size applies the next time the app starts."
                  ).pack(anchor="w", pady=(2, 0))
        ttk.Checkbutton(f, text="Play a soft sound when a card is added", variable=v["sound"],
                        command=lambda: app.set_look(sound=bool(v["sound"].get()))
                        ).pack(anchor="w", pady=(10, 0))
        ttk.Button(f, text="Reset appearance", command=self._reset_look).pack(anchor="w", pady=(12, 0))

    def _data(self, f):
        app = self.app
        P, M = "Panel.TLabel", "PanelMuted.TLabel"
        ttk.Label(f, text="Saving", style=P, font=F(11, "bold")).pack(anchor="w")
        ttk.Label(f, style=M, wraplength=470, justify="left", text=(
            "Your cards, decks and settings save by themselves every time something changes, so you "
            "never need to save when you close the app. Backups are for moving to another computer or "
            "for peace of mind.")).pack(anchor="w", pady=(2, 10))
        self.scans_var = tk.BooleanVar(value=False)
        self.auto_var = tk.BooleanVar(value=app.auto_backup_on)
        row = ttk.Frame(f, style="Panel.TFrame")
        row.pack(anchor="w")
        ttk.Button(row, text="Back up now...", command=self._backup).pack(side="left")
        ttk.Button(row, text="Restore from a backup...", command=self._restore).pack(side="left", padx=8)
        ttk.Checkbutton(f, text="Include the scan pictures (makes the backup bigger)", variable=self.scans_var
                        ).pack(anchor="w", pady=(8, 0))
        ttk.Checkbutton(f, text="Also back up automatically when the app closes (keeps the newest 5)",
                        variable=self.auto_var,
                        command=lambda: app.set_option("auto_backup", bool(self.auto_var.get()))
                        ).pack(anchor="w", pady=(4, 0))
        ttk.Button(f, text="Open the backups folder", style="Small.TButton",
                   command=lambda: (ensure_dirs(), BACKUP_DIR.mkdir(exist_ok=True), open_folder(BACKUP_DIR))
                   ).pack(anchor="w", pady=(8, 0))

        ttk.Label(f, text="Diagnostic pictures", style=P, font=F(11, "bold")).pack(anchor="w", pady=(18, 0))
        ttk.Label(f, style=M, wraplength=470, justify="left", text=(
            "When 'Save diagnostic pictures' is ticked on the main screen, every scan leaves a folder of "
            "pictures behind. To stop them piling up, only the newest few are kept. Each scan (or each "
            "card in a batch) counts as one.")).pack(anchor="w", pady=(2, 8))
        labels = {n: (f"Keep the newest {n}" if n else "Keep all of them") for n in DEBUG_KEEP_CHOICES}
        self._keep_labels = labels
        self.keep_var = tk.StringVar(value=labels[load_keep(app.settings)])
        row = ttk.Frame(f, style="Panel.TFrame")
        row.pack(anchor="w")
        cb = ttk.Combobox(row, textvariable=self.keep_var, values=[labels[n] for n in DEBUG_KEEP_CHOICES],
                          state="readonly", width=20)
        cb.pack(side="left")
        cb.bind("<<ComboboxSelected>>", lambda e: self._keep_changed())
        ttk.Button(row, text="Clean up now", style="Small.TButton", command=self._cleanup).pack(side="left", padx=8)
        ttk.Button(row, text="Delete them all...", style="Small.TButton", command=self._delete_all).pack(side="left")
        ttk.Button(f, text="Open the diagnostics folder", style="Small.TButton",
                   command=lambda: (ensure_dirs(), DEBUG_DIR.mkdir(parents=True, exist_ok=True), open_folder(DEBUG_DIR))
                   ).pack(anchor="w", pady=(8, 0))
        self.size_var = tk.StringVar()
        ttk.Label(f, textvariable=self.size_var, style=P).pack(anchor="w", pady=(8, 0))
        self._size()

    def _size(self):
        n = len(debug_runs(DEBUG_DIR))
        self.size_var.set(f"Diagnostic pictures now use {format_size(dir_size(DEBUG_DIR))} in {n} scans."
                          if DEBUG_DIR.exists() else "No diagnostic pictures saved.")

    def _keep_n(self):
        text = self.keep_var.get()
        return next((n for n, t in self._keep_labels.items() if t == text), DEBUG_KEEP_DEFAULT)

    def _keep_changed(self):
        self.app.set_option("keep_diagnostics", self._keep_n())
        self._size()

    def _cleanup(self):
        n = self._keep_n()
        if not n:
            self.size_var.set("'Keep all of them' is selected, so nothing was removed.")
            return
        gone, freed = prune_debug(DEBUG_DIR, n)
        self._size()
        self.size_var.set(self.size_var.get() + (f"  Removed {gone} old scans ({format_size(freed)})." if gone else ""))

    def _delete_all(self):
        runs = debug_runs(DEBUG_DIR)
        if not runs:
            self.size_var.set("There are no diagnostic scans to delete.")
            return
        if not messagebox.askyesno(APP_NAME, f"Delete all {len(runs)} diagnostic scans?\n\n"
                                   "Your cards and decks are not touched.", parent=self):
            return
        for d in runs:
            shutil.rmtree(d, ignore_errors=True)
        self._size()

    def _backup(self):
        ensure_dirs()
        start = Path.home() / "Documents"
        path = filedialog.asksaveasfilename(
            parent=self, title="Save a backup", defaultextension=".zip",
            initialdir=str(start if start.exists() else Path.home()),
            initialfile=f"Pokemon Card Scanner backup {datetime.datetime.now():%Y-%m-%d %H%M}.zip",
            filetypes=[("Backup", "*.zip")])
        if not path:
            return
        try:
            self.app.save_cards()
            n, size = make_backup(path, include_scans=bool(self.scans_var.get()))
        except OSError as e:
            messagebox.showerror(APP_NAME, f"Couldn't save the backup:\n{e}", parent=self)
            return
        messagebox.showinfo(APP_NAME, f"Backed up {n} decks ({format_size(size)}) to:\n{path}", parent=self)

    def _restore(self):
        path = filedialog.askopenfilename(parent=self, title="Choose a backup",
                                          filetypes=[("Backup", "*.zip"), ("All files", "*.*")])
        if not path:
            return
        try:
            info = inspect_backup(path)
        except BackupError as e:
            messagebox.showerror(APP_NAME, str(e), parent=self)
            return
        listing = "\n".join(f"   {n}  ({c} cards)" for n, c in info["decks"].items())
        clash = [n for n in info["decks"] if n in list_decks()]
        if not messagebox.askyesno(APP_NAME, (
                f"This backup has {len(info['decks'])} decks:\n{listing}\n\n"
                + (f"Decks with the same name will be replaced: {', '.join(clash)}.\n" if clash else "")
                + "Your other decks stay. A safety copy of what you have now is saved in the Backups "
                  "folder first.\n\nRestore it?"), parent=self):
            return
        try:
            res = restore_backup(path)
        except (BackupError, OSError) as e:
            messagebox.showerror(APP_NAME, f"Couldn't restore:\n{e}", parent=self)
            return
        self.app.after_restore(res)
        messagebox.showinfo(APP_NAME, f"Restored {len(res['decks'])} decks.", parent=self)

    def _performance(self, f):
        app = self.app
        self.perf_var = tk.StringVar(value=app.perf)
        ttk.Label(f, text="How hard should the live picture work?", style="Panel.TLabel",
                  font=F(11, "bold")).pack(anchor="w")
        ttk.Label(f, style="PanelMuted.TLabel", wraplength=460, justify="left", text=(
            "Pick a lighter level if the window stutters or the live picture lags. Reading a card "
            "takes the same time at every level, and your results are not affected.")
                  ).pack(anchor="w", pady=(2, 10))
        for name in PERF_LEVELS:
            ttk.Radiobutton(f, text=name, value=name, variable=self.perf_var,
                            command=lambda: self._set_perf(), takefocus=0).pack(anchor="w", pady=(4, 0))
            ttk.Label(f, text=PERF_TEXT[name], style="PanelMuted.TLabel", wraplength=430,
                      justify="left").pack(anchor="w", padx=(24, 0))
        ttk.Label(f, style="PanelMuted.TLabel", text=(
            f"Suggested for this computer: {suggest_perf()}   ({os.cpu_count() or '?'} processor threads)")
                  ).pack(anchor="w", pady=(12, 0))
        self.speed_var = tk.StringVar()
        ttk.Label(f, textvariable=self.speed_var, style="Panel.TLabel").pack(anchor="w", pady=(8, 0))
        ttk.Label(f, style="PanelMuted.TLabel", wraplength=460, justify="left", text=(
            "Still slow? Open Camera on the main screen and choose 1280 x 720 (or 640 x 480) - "
            "smaller pictures are much quicker to handle - and turn Animations off under Appearance."
        )).pack(anchor="w", pady=(8, 0))
        self._speed_tick()

    def _set_perf(self):
        self.app.set_perf(self.perf_var.get())

    def _speed_tick(self):
        try:
            ms = self.app.perf_ms
            lvl = PERF_LEVELS[self.app.perf]
            if ms <= 0:
                self.speed_var.set("Live picture speed: measuring...")
            else:
                verdict = ("fine" if ms < lvl["ms"] * 0.6 else
                           "busy" if ms < lvl["ms"] else "too slow - try a lighter level")
                self.speed_var.set(f"Live picture speed: {ms:.0f} ms per frame ({verdict})")
            self._speed_job = self.after(1000, self._speed_tick)
        except tk.TclError:
            pass

    def _swatches(self):
        try:
            self.swatch.delete("all")
            for i, k in enumerate(("bg", "panel2", "accent", "accent_hi", "good", "gold")):
                self.swatch.create_rectangle(i * 20, 0, i * 20 + 18, 18, fill=C[k], outline=C["line"])
        except tk.TclError:
            pass

    def _pick_accent(self):
        got = colorchooser.askcolor(color=C["accent"], parent=self, title="Accent colour")
        if got and valid_hex(got[1]):
            self.app.set_look(accent=got[1].lower())
            self._swatches()

    def _pick_art(self):
        path = filedialog.askopenfilename(
            parent=self, title="Choose a picture for the header",
            filetypes=[("Pictures", "*.jpg *.jpeg *.png *.bmp *.webp"), ("All files", "*.*")])
        if path:
            self.look_vars["art"].set("custom")
            self.app.set_look(art="custom", art_path=path)

    def _dim_changed(self):
        job = getattr(self, "_dim_job", None)
        if job:
            self.after_cancel(job)
        self._dim_job = self.after(200, lambda: self.app.set_look(art_dim=int(self.look_vars["art_dim"].get())))

    def _reset_look(self):
        self.app.reset_look()
        for k, var in self.look_vars.items():
            var.set(self.app.look[k])
        self._swatches()

    def _check(self):
        self._save_repo()
        self.app.start_update_check(manual=True)

    def _save_repo(self):
        value = self.repo_var.get().strip()
        if value != self.app.settings.get("update_repo", ""):
            self.app.set_option("update_repo", value)

    def _scanning(self, f):
        ttk.Label(f, text="Auto mode: how long a card must be held still", style="Panel.TLabel").pack(anchor="w")
        row = ttk.Frame(f, style="Panel.TFrame")
        row.pack(fill="x", pady=(4, 2))
        sc = ttk.Scale(row, from_=0.5, to=3.0, variable=self.hold_var, orient="horizontal",
                       length=260, command=lambda v: self._show())
        sc.pack(side="left")
        sc.bind("<ButtonRelease-1>", lambda e: self.app.set_option("auto_hold", round(self.hold_var.get(), 1)))
        ttk.Label(row, textvariable=self.hold_text, style="Panel.TLabel", width=12).pack(side="left", padx=10)
        ttk.Label(f, style="PanelMuted.TLabel", wraplength=460, justify="left", text=(
            "Shorter is faster but may grab a card while it is still moving.")).pack(anchor="w", pady=(0, 16))
        ttk.Label(f, text="How sharp the picture must be before it counts as ready",
                  style="Panel.TLabel").pack(anchor="w")
        row = ttk.Frame(f, style="Panel.TFrame")
        row.pack(fill="x", pady=(4, 2))
        sc = ttk.Scale(row, from_=20, to=90, variable=self.blur_var, orient="horizontal",
                       length=260, command=lambda v: self._show())
        sc.pack(side="left")
        sc.bind("<ButtonRelease-1>", lambda e: self.app.set_option("blur_min", round(self.blur_var.get())))
        ttk.Label(row, textvariable=self.blur_text, style="Panel.TLabel", width=12).pack(side="left", padx=10)
        ttk.Label(f, style="PanelMuted.TLabel", wraplength=460, justify="left", text=(
            "The small 'focus' number under the camera shows what your camera reaches with a "
            "card held steady. If the status keeps saying Blurry when it looks fine, lower this. "
            "If blurry cards slip through, raise it.")).pack(anchor="w", pady=(0, 16))
        ttk.Button(f, text="Reset these two", command=self._reset_scan).pack(anchor="w")
        self._show()

    def _show(self):
        self.hold_text.set(f"{self.hold_var.get():.1f} seconds")
        self.blur_text.set(f"{int(round(self.blur_var.get()))}")

    def _reset_scan(self):
        self.hold_var.set(1.0)
        self.blur_var.set(45)
        self.app.set_option("auto_hold", 1.0)
        self.app.set_option("blur_min", 45)
        self._show()

    def _keys(self, f):
        ttk.Label(f, style="PanelMuted.TLabel", wraplength=500, justify="left", text=(
            "Click Change, then press the key (or a combination like Ctrl+E). Single keys are "
            "ignored while you are typing in a box.")).pack(anchor="w", pady=(0, 10))
        grid = ttk.Frame(f, style="Panel.TFrame")
        grid.pack(anchor="w")
        for r, (aid, label, _) in enumerate(ACTIONS):
            ttk.Label(grid, text=label, style="Panel.TLabel", width=40).grid(row=r, column=0, sticky="w", pady=2)
            var = tk.StringVar()
            self.key_vars[aid] = var
            ttk.Label(grid, textvariable=var, style="Panel.TLabel", width=12, anchor="center").grid(row=r, column=1, padx=6)
            ttk.Button(grid, text="Change", style="Small.TButton",
                       command=lambda a=aid: self._capture(a)).grid(row=r, column=2, padx=2)
            ttk.Button(grid, text="Clear", style="Small.TButton",
                       command=lambda a=aid: self._clear(a)).grid(row=r, column=3, padx=2)
        ttk.Button(f, text="Reset all keys", command=self._reset_keys).pack(anchor="w", pady=(12, 0))
        self._refresh_keys()

    def _refresh_keys(self):
        keys = self.app.current_keys()
        for aid, var in self.key_vars.items():
            var.set(format_key(keys.get(aid, "")))

    def _clear(self, aid):
        self.app.set_key(aid, "")
        self._refresh_keys()

    def _reset_keys(self):
        self.app.reset_keys()
        self._refresh_keys()

    def _capture(self, aid):
        win = tk.Toplevel(self)
        win.configure(bg=C["bg"])
        win.title("Set key")
        win.transient(self)
        win.resizable(False, False)
        ttk.Label(win, text=f"Press the key for:\n{ACTION_LABELS[aid]}\n\n(Esc cancels)",
                  justify="center", padding=24).pack()
        info = tk.StringVar()
        ttk.Label(win, textvariable=info, style="Muted.TLabel", wraplength=280).pack(pady=(0, 14))

        def on_key(e):
            if e.keysym == "Escape":
                win.destroy()
                return "break"
            key = event_to_key(e)
            if key is None:
                return "break"
            if key == "reserved":
                info.set("That key is used to move around the lists. Pick another.")
                return "break"
            other = next((a for a, k in self.app.current_keys().items() if k == key and a != aid), None)
            if other and not messagebox.askyesno(
                    APP_NAME, f'{format_key(key)} is already used for "{ACTION_LABELS[other]}". '
                              "Use it here instead?", parent=win):
                return "break"
            if other:
                self.app.set_key(other, "")
            self.app.set_key(aid, key)
            win.destroy()
            self._refresh_keys()
            return "break"

        win.bind("<Key>", on_key)
        center_on(win, self)
        try:
            win.wait_visibility()
            win.grab_set()
        except tk.TclError:
            pass
        win.focus_force()


class UpdateDialog(tk.Toplevel):
    """Offers a new version, downloads it with a progress bar, and starts the installer."""

    def __init__(self, parent, app, info):
        super().__init__(parent)
        self.app, self.info = app, info
        self.configure(bg=C["bg"])
        self.title("Update available")
        self.transient(parent)
        self.resizable(False, False)
        self._q = queue.Queue()
        body = ttk.Frame(self, padding=20)
        body.pack()
        ttk.Label(body, text=f"Version {info['version']} is ready", style="Title.TLabel").pack(anchor="w")
        ttk.Label(body, style="Muted.TLabel", text=f"You have version {APP_VERSION}.").pack(anchor="w", pady=(2, 10))
        if info.get("notes"):
            ttk.Label(body, text=info["notes"], style="Muted.TLabel", wraplength=420,
                      justify="left").pack(anchor="w", pady=(0, 10))
        ttk.Label(body, style="PanelMuted.TLabel", wraplength=420, justify="left", text=(
            "The app will close, update itself and reopen. Your cards and settings are kept.")
                  ).pack(anchor="w", pady=(0, 10))
        self.bar = ttk.Progressbar(body, length=420, maximum=1.0)
        self.status = tk.StringVar()
        ttk.Label(body, textvariable=self.status, style="Muted.TLabel").pack(anchor="w")
        row = ttk.Frame(body)
        row.pack(fill="x", pady=(12, 0))
        self.go = ttk.Button(row, text="Update now", style="Accent.TButton", command=self.start)
        self.go.pack(side="right")
        self.later = ttk.Button(row, text="Later", command=self.destroy)
        self.later.pack(side="right", padx=(0, 8))
        self._body = body
        center_on(self, parent)

    def start(self):
        self.go.state(["disabled"])
        self.later.state(["disabled"])
        self.bar.pack(fill="x", pady=(4, 4), before=self._body.winfo_children()[-1])
        self.status.set("Downloading...")
        info, q = self.info, self._q

        def work():
            try:
                path = download_update(info, lambda f: q.put(("progress", f)))
                q.put(("done", path))
            except UpdateError as e:
                q.put(("error", str(e)))
            except Exception as e:  # noqa: BLE001
                q.put(("error", f"The update failed ({type(e).__name__})."))

        threading.Thread(target=work, daemon=True).start()
        self.after(100, self._poll)

    def _poll(self):
        try:
            if not self.winfo_exists():
                return
        except tk.TclError:
            return
        while True:
            try:
                kind, val = self._q.get_nowait()
            except queue.Empty:
                break
            if kind == "progress":
                self.bar["value"] = val
                self.status.set(f"Downloading...  {int(val * 100)}%")
            elif kind == "error":
                self.status.set(val)
                self.go.state(["!disabled"])
                self.later.state(["!disabled"])
                return
            elif kind == "done":
                self.status.set("Starting the installer...")
                try:
                    launch_installer(val)
                except OSError as e:
                    self.status.set(f"Couldn't start the installer: {e}")
                    self.later.state(["!disabled"])
                    return
                self.app.root.after(300, self.app.on_close)
                return
        self.after(100, self._poll)


# ---------------------------------------------------------------- main app
class ScannerApp:
    def __init__(self, root):
        self.root = root
        root.title(APP_NAME)
        try:
            sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
            root.geometry(f"{min(1440, sw - 40)}x{min(840, sh - 90)}+20+20")
        except (tk.TclError, TypeError):
            root.geometry("1380x800")
        root.minsize(1180, 640)
        ensure_dirs()
        self.settings = load_json(SETTINGS_FILE, {})
        if not isinstance(self.settings, dict):
            self.settings = {}
        self.look = load_look(self.settings)
        set_look_globals(self.look)
        apply_palette(theme_palette(self.look["theme"], self.look["accent"]))
        apply_theme(root)
        start_ocr_warmup()                 # everything slow loads in the background
        self.banner = None
        saved_keys = self.settings.get("keys", {})
        self.keys = dict(DEFAULT_KEYS)
        if isinstance(saved_keys, dict):
            self.keys.update({a: k for a, k in saved_keys.items()
                              if a in DEFAULT_KEYS and isinstance(k, str)})
        self.auto_hold_s = _num(self.settings.get("auto_hold", 1.0), 1.0, 0.5, 3.0)
        self.blur_min = _num(self.settings.get("blur_min", 45), 45.0, 20.0, 90.0)
        self.check_updates = bool(self.settings.get("check_updates", True))
        self.pending_update = None
        self.update_btn = None
        self.settings_window = None
        self._bound = []
        self._bgq = queue.Queue()
        prepare_decks()
        names = list_decks()
        self.deck = self.settings.get("deck") if self.settings.get("deck") in names else names[0]
        self.deck_var = tk.StringVar(value=self.deck)
        self.cards = load_cards(deck_path(self.deck))
        API_KEY["key"] = str(self.settings.get("api_key", "") or "").strip()
        self.catalog = NameCatalog(NAMES_FILE)
        self.catalog.start()
        self.sets = SetCatalog(SETS_FILE)
        self.sets.start()
        self.read_number = bool(self.settings.get("read_number", True))
        self.prices_on = bool(self.settings.get("prices_on", False))      # off unless turned on in Settings
        set_debug_keep(load_keep(self.settings))                  # tidy diagnostics: on by default
        threading.Thread(target=lambda: prune_debug(DEBUG_DIR, DEBUG_KEEP), daemon=True).start()
        self.auto_backup_on = bool(self.settings.get("auto_backup", False))
        self.price_alert = _num(self.settings.get("price_alert", 0), 0.0, 0.0, 1_000_000.0)
        self.recent = load_recent()
        self.prices_window = self.recent_window = self.import_window = self.stats_window = None
        self.scan_action = tk.StringVar(value=self.settings.get("scan_action")
                                        if self.settings.get("scan_action") in dict(SCAN_ACTIONS) else "add")
        self.card_mode = tk.StringVar(value=self.settings.get("card_mode", "pokemon")
                                      if self.settings.get("card_mode") in dict(CARD_MODES) else "pokemon")

        self.finish = tk.StringVar(value=self.settings.get("finish", "normal")
                                   if self.settings.get("finish") in BASIC_FINISHES else "normal")
        self.mode_var = tk.StringVar(value=self.settings.get("mode", "manual"))
        self.camera_var = tk.StringVar(value=str(self.settings.get("camera_index", 0)))
        self.res_var = tk.StringVar(value=self.settings.get("resolution", RESOLUTIONS[0][0]))
        self.autofocus = tk.BooleanVar(value=bool(self.settings.get("autofocus", True)))
        self.focus_value = tk.DoubleVar(value=float(self.settings.get("focus", 128)))
        self.debug_var = tk.BooleanVar(value=bool(self.settings.get("debug", False)))
        self.type_var = tk.StringVar(value="All")
        self.color_var = tk.StringVar(value="All")
        self.sort_var = tk.StringVar(value=SORT_MODES[0][0])
        self.status_var = tk.StringVar(value=f"Your cards are saved in: {DATA_DIR}")
        self.detail_var = tk.StringVar()

        self.stream = None
        self.camera_paused = False          # the webcam is off while the phone link is open
        self.last_frame = None
        self.photo = None
        self.busy = False
        self.quad = None
        self.quad_miss = 0
        self.quad_motion = 999.0
        self.frame_count = 0
        self.sharp_avg = 0.0
        self.perf = load_perf(self.settings)
        self.perf_ms = 0.0                    # measured time to draw one live frame
        self.frame_buffer = deque(maxlen=PERF_LEVELS[self.perf]["buffer"])   # recent (sharpness, frame, quad)
        self._pill_state = None
        self._seen_seq = -1
        self._opened_cam_settings = False
        self.auto_t0 = None                   # auto mode: when the card became ready and still
        self.auto_armed = True
        self.auto_gone = 0
        self.phone = None
        self.phone_window = None

        self.build_ui()
        self.root.title(f"{APP_NAME} - {self.deck}")
        self.start_camera()
        self.refresh_table()
        self.update_preview()
        self.apply_keybinds()
        root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.canvas.focus_set()
        root.after(300, self.poll_bg)
        if IS_BUILT and self.check_updates:        # quietly, a few seconds after start-up
            root.after(4000, lambda: self.start_update_check(False))

    # ---------------------------------------------------------------- UI
    def build_ui(self):
        root = self.root
        root.columnconfigure(0, weight=0)
        root.columnconfigure(1, weight=1)
        root.rowconfigure(1, weight=1)

        # ---- header
        self.banner = Banner(root, self)
        self.banner.canvas.grid(row=0, column=0, columnspan=2, sticky="ew")
        head = self.banner.canvas
        self.tile_count = CanvasTile(head, "Cards shown")
        self.tile_view = CanvasTile(head, "Different cards")
        self.tile_all = CanvasTile(head, "Whole deck")
        self.tiles = (self.tile_count, self.tile_view, self.tile_all)
        b_set = CanvasButton(head, "Settings", self.open_settings)
        self.update_btn = CanvasButton(head, "Check for updates", self.on_update_click)
        b_exit = CanvasButton(head, "Exit", self.on_close, "danger")
        self.banner.set_right([(self.tile_count, 10), (self.tile_view, 10), (self.tile_all, 26),
                               (b_set, 10), (self.update_btn, 22), (b_exit, 0)])
        root.after(200, self.banner.refresh)

        # ---- left: camera
        left = ttk.Frame(root, padding=(22, 8, 10, 12))
        left.grid(row=1, column=0, sticky="nsw")
        cam = ttk.Frame(left, style="Panel.TFrame", padding=14)
        cam.pack(fill="x")
        self.canvas = tk.Canvas(cam, width=PREVIEW_W, height=PREVIEW_H, bg="#0b0c10",
                                highlightthickness=0)
        self.canvas.pack()
        self.img_item = self.canvas.create_image(PREVIEW_W // 2, PREVIEW_H // 2)
        self.msg_item = self.canvas.create_text(
            PREVIEW_W // 2, PREVIEW_H // 2, text="Starting camera...", fill="#cfd3de",
            width=PREVIEW_W - 80, justify="center", font=F(12))

        pill_row = ttk.Frame(cam, style="Panel.TFrame")
        pill_row.pack(fill="x", pady=(10, 0))
        self.pill = tk.Label(pill_row, text="Starting camera...", font=F(10, "bold"),
                             bg=C["panel2"], fg=C["muted"], padx=14, pady=6)
        self.pill.pack(side="left")
        ttk.Label(pill_row, textvariable=self.detail_var,
                  style="PanelMuted.TLabel").pack(side="right")

        ttk.Button(cam, text="Snap card   (Space)", style="Accent.TButton",
                   command=self.snap, takefocus=0).pack(fill="x", pady=(12, 0))
        row = ttk.Frame(cam, style="Panel.TFrame")
        row.pack(fill="x", pady=(8, 0))
        for text, cmd in (("Phone...", self.open_phone), ("Photo file...", self.scan_file),
                          ("Add by name / number...", self.add_by_name)):
            ttk.Button(row, text=text, command=cmd, takefocus=0).pack(
                side="left", fill="x", expand=True, padx=(0, 6))

        opt = ttk.Frame(cam, style="Panel.TFrame")
        opt.pack(fill="x", pady=(12, 0))
        ttk.Label(opt, text="Capture", style="PanelMuted.TLabel").pack(side="left", padx=(0, 8))
        for text, val in (("Manual", "manual"), ("Auto", "auto"), ("Batch", "batch")):
            ttk.Radiobutton(opt, text=text, value=val, variable=self.mode_var,
                            style="Seg.Toolbutton", command=self.on_mode_change,
                            takefocus=0).pack(side="left", padx=(0, 2))
        optf = ttk.Frame(cam, style="Panel.TFrame")       # its own row: four finishes don't fit beside Capture
        optf.pack(fill="x", pady=(8, 0))
        ttk.Label(optf, text="New scans are", style="PanelMuted.TLabel").pack(side="left", padx=(0, 8))
        for val in BASIC_FINISHES:
            ttk.Radiobutton(optf, text=finish_label(val), value=val, variable=self.finish,
                            style="Seg.Toolbutton", command=self.on_finish_change,
                            takefocus=0).pack(side="left", padx=(0, 2))
        opt2 = ttk.Frame(cam, style="Panel.TFrame")
        opt2.pack(fill="x", pady=(8, 0))
        ttk.Label(opt2, text="Card type", style="PanelMuted.TLabel").pack(side="left", padx=(0, 8))
        for val, text in CARD_MODES:
            ttk.Radiobutton(opt2, text=text, value=val, variable=self.card_mode,
                            style="Seg.Toolbutton", command=self.on_card_mode_change,
                            takefocus=0).pack(side="left", padx=(0, 2))
        opt3 = ttk.Frame(cam, style="Panel.TFrame")
        opt3.pack(fill="x", pady=(8, 0))
        ttk.Label(opt3, text="When scanned", style="PanelMuted.TLabel").pack(side="left", padx=(0, 8))
        for val, text in SCAN_ACTIONS:
            ttk.Radiobutton(opt3, text=text, value=val, variable=self.scan_action,
                            style="Seg.Toolbutton", command=self.on_scan_action_change,
                            takefocus=0).pack(side="left", padx=(0, 2))
        self.cam_toggle = ttk.Button(opt, text="Camera  v", style="Link.TButton",
                                     command=self.toggle_camera_settings, takefocus=0)
        self.cam_toggle.pack(side="right")

        self.cam_frame = ttk.Frame(cam, style="Panel.TFrame")
        r1 = ttk.Frame(self.cam_frame, style="Panel.TFrame")
        r1.pack(fill="x", pady=(12, 0))
        ttk.Label(r1, text="Camera #", style="PanelMuted.TLabel").pack(side="left")
        cb = ttk.Combobox(r1, textvariable=self.camera_var, values=["0", "1", "2", "3"],
                          width=3, state="readonly")
        cb.pack(side="left", padx=(6, 16))
        cb.bind("<<ComboboxSelected>>", self.on_camera_change)
        ttk.Label(r1, text="Quality", style="PanelMuted.TLabel").pack(side="left")
        res = ttk.Combobox(r1, textvariable=self.res_var, values=[r[0] for r in RESOLUTIONS],
                           width=20, state="readonly")
        res.pack(side="left", padx=6)
        res.bind("<<ComboboxSelected>>", self.on_camera_change)
        r2 = ttk.Frame(self.cam_frame, style="Panel.TFrame")
        r2.pack(fill="x", pady=(10, 0))
        ttk.Checkbutton(r2, text="Auto-focus", variable=self.autofocus,
                        command=self.on_focus_change, takefocus=0).pack(side="left")
        ttk.Label(r2, text="   Manual focus", style="PanelMuted.TLabel").pack(side="left")
        self.focus_scale = ttk.Scale(r2, from_=0, to=255, variable=self.focus_value,
                                     orient="horizontal", length=170)
        self.focus_scale.pack(side="left", padx=8)
        self.focus_scale.bind("<ButtonRelease-1>", lambda e: self.on_focus_change())
        r3 = ttk.Frame(self.cam_frame, style="Panel.TFrame")
        r3.pack(fill="x", pady=(10, 0))
        ttk.Button(r3, text="Camera's own settings window", command=self.open_driver_settings,
                   takefocus=0).pack(side="left")
        ttk.Checkbutton(r3, text="Save diagnostic pictures", variable=self.debug_var,
                        command=self.on_debug_change, takefocus=0).pack(side="left", padx=14)

        ttk.Label(left, justify="left", style="Muted.TLabel", wraplength=PREVIEW_W, text=(
            "Tips: fill the frame with the card, hold it flat and steady, and keep light "
            "on it without glare. In Auto mode the app snaps when the card is sharp and "
            "still, then asks you to confirm - remove the card to scan the next one.")
                  ).pack(anchor="w", pady=(10, 0))

        # ---- right: collection
        right = ttk.Frame(root, padding=(10, 8, 22, 12))
        right.grid(row=1, column=1, sticky="nsew")
        panel = ttk.Frame(right, style="Panel.TFrame", padding=14)
        panel.pack(fill="both", expand=True)
        panel.columnconfigure(0, weight=1)
        panel.rowconfigure(1, weight=1)

        top = ttk.Frame(panel, style="Panel.TFrame")
        top.grid(row=0, column=0, sticky="ew", pady=(0, 10))
        deckbar = ttk.Frame(top, style="Panel.TFrame")
        deckbar.pack(fill="x", pady=(0, 8))
        ttk.Label(deckbar, text="Deck", style="PanelMuted.TLabel").pack(side="left", padx=(0, 6))
        self.deck_box = ttk.Combobox(deckbar, textvariable=self.deck_var, values=list_decks(),
                                     width=24, state="readonly")
        self.deck_box.pack(side="left", padx=(0, 10))
        self.deck_box.bind("<<ComboboxSelected>>", lambda e: self.switch_deck(self.deck_var.get()))
        for text, cmd in (("New deck", self.new_deck), ("Rename", self.rename_deck),
                          ("Delete", self.delete_deck)):
            ttk.Button(deckbar, text=text, style="Small.TButton", command=cmd,
                       takefocus=0).pack(side="left", padx=(0, 6))
        bar = ttk.Frame(top, style="Panel.TFrame")
        bar.pack(fill="x")
        for label, var, values, width in (
                ("Type", self.type_var, TYPE_FILTERS, 11),
                ("Energy", self.color_var, COLOR_FILTERS, 10),
                ("Sort", self.sort_var, [n for n, _ in SORT_MODES], 19)):
            ttk.Label(bar, text=label, style="PanelMuted.TLabel").pack(side="left", padx=(0, 6))
            c = ttk.Combobox(bar, textvariable=var, values=values, width=width,
                             state="readonly")
            c.pack(side="left", padx=(0, 14))
            c.bind("<<ComboboxSelected>>", self.on_filter_change)

        cols = [("qty", "Qty", 42, "e"), ("name", "Name", 170, "w"), ("type", "Type", 70, "w"),
                ("color", "Energy", 70, "w"), ("set", "Set", 130, "w"), ("num", "No.", 62, "w"),
                ("finish", "Finish", 90, "w"), ("each", "Each", 62, "e"), ("chg", "Change", 62, "e"),
                ("value", "Total", 72, "e")]
        self.table_cols = [c[0] for c in cols]
        tframe = ttk.Frame(panel, style="Panel.TFrame")
        tframe.grid(row=1, column=0, sticky="nsew")
        tframe.columnconfigure(0, weight=1)
        tframe.rowconfigure(0, weight=1)
        self.tree = ttk.Treeview(tframe, columns=[c[0] for c in cols], show="headings",
                                 selectmode="extended")
        for key, text, width, anchor in cols:
            self.tree.heading(key, text=text, anchor=anchor)
            self.tree.column(key, width=width, anchor=anchor, stretch=(key in ("name", "set")))
        self.tree.tag_configure("odd", background=C["stripe"])
        self.tree.tag_configure("foil", foreground=C["gold"])
        self.tree.tag_configure("hot", foreground=C["warn"], font=F(10, "bold"))
        sb = ttk.Scrollbar(tframe, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        self.tree.grid(row=0, column=0, sticky="nsew")
        sb.grid(row=0, column=1, sticky="ns")
        self.tree.bind("<<TreeviewSelect>>", lambda e: self.canvas.focus_set())

        btns = ttk.Frame(panel, style="Panel.TFrame")
        btns.grid(row=2, column=0, sticky="ew", pady=(12, 0))
        for text, cmd, style in (("+1", lambda: self.change_qty(1), "Small.TButton"),
                                 ("-1", lambda: self.change_qty(-1), "Small.TButton"),
                                 ("Change finish", self.flip_selected, "TButton"),
                                 ("Remove", self.remove_selected, "Danger.TButton"),
                                 ("Export view", self.export_view, "TButton"),
                                 ("Export all", self.export_all, "TButton"),
                                 ("My files", lambda: open_folder(DATA_DIR), "TButton")):
            ttk.Button(btns, text=text, command=cmd, style=style,
                       takefocus=0).pack(side="left", padx=(0, 6))

        btns2 = ttk.Frame(panel, style="Panel.TFrame")
        btns2.grid(row=3, column=0, sticky="ew", pady=(8, 0))
        ttk.Button(btns2, text="Export for websites...", command=self.export_sites,
                   takefocus=0).pack(side="left", padx=(0, 6))
        ttk.Button(btns2, text="Import a list...", command=self.open_import,
                   takefocus=0).pack(side="left")
        btns3 = ttk.Frame(panel, style="Panel.TFrame")
        btns3.grid(row=4, column=0, sticky="ew", pady=(8, 0))
        for text, cmd in (("Deck stats", self.open_stats), ("Prices...", self.open_prices),
                          ("Recent adds / Undo", self.open_recent)):
            b = ttk.Button(btns3, text=text, command=cmd, takefocus=0)
            b.pack(side="left", padx=(0, 6))
            if cmd == self.open_prices:
                self.prices_btn = b
        self.apply_price_visibility()

        tk.Label(root, textvariable=self.status_var, anchor="w", bg=C["panel"],
                 fg=C["muted"], font=F(9), padx=22, pady=6).grid(
            row=2, column=0, columnspan=2, sticky="ew")

    def toggle_camera_settings(self):
        if self.cam_frame.winfo_ismapped():
            self.cam_frame.pack_forget()
            self.cam_toggle.configure(text="Camera  v")
        else:
            self.cam_frame.pack(fill="x")
            self.cam_toggle.configure(text="Camera  ^")

    # ------------------------------------------------------------ camera
    def start_camera(self):
        if self.camera_paused:              # the phone is being used: the webcam starts when it closes
            return
        if self.stream is not None:
            self.stream.stop()
        _, rw, rh = next((r for r in RESOLUTIONS if r[0] == self.res_var.get()), RESOLUTIONS[0])
        self.stream = CameraStream(int(self.camera_var.get()), rw, rh,
                                   bool(self.autofocus.get()), float(self.focus_value.get()))
        self.last_frame = None
        self.quad = None
        self._seen_seq = -1
        self.frame_buffer.clear()
        self.apply_focus()

    def update_preview(self):
        lvl = PERF_LEVELS[self.perf]
        if lvl["pause_busy"] and self.busy:           # don't compete with the card reader
            self.root.after(150, self.update_preview)
            return
        t0 = time.perf_counter()
        try:
            self._update_preview_once()
        except Exception as e:  # keep the preview loop alive
            print("preview error:", e, file=sys.stderr)
        took = (time.perf_counter() - t0) * 1000.0
        self.perf_ms = took if self.perf_ms == 0 else 0.9 * self.perf_ms + 0.1 * took
        self.root.after(max(5, lvl["ms"] - int(took)), self.update_preview)

    def set_perf(self, level):
        if level not in PERF_LEVELS:
            return
        self.perf = level
        self.settings["performance"] = level
        save_json(SETTINGS_FILE, self.settings)
        self.frame_buffer = deque(list(self.frame_buffer)[-PERF_LEVELS[level]["buffer"]:],
                                  maxlen=PERF_LEVELS[level]["buffer"])
        if self.banner is not None:
            self.banner.set_animation()

    def _show_message(self, text, pill_text):
        self.canvas.itemconfig(self.img_item, image="")
        self.canvas.itemconfig(self.msg_item, state="normal", text=text)
        self.set_pill("warn" if "found" in pill_text or "lost" in pill_text else "idle", pill_text)
        self.detail_var.set("")

    def pause_camera(self):
        """Turn the webcam off (its light goes out) while the phone does the scanning."""
        self.camera_paused = True
        if self.stream is not None:
            self.stream.stop()
            self.stream = None
        self.last_frame = None
        self.quad = None
        self.frame_buffer.clear()

    def resume_camera(self):
        if self.camera_paused:
            self.camera_paused = False
            self.start_camera()

    def _update_preview_once(self):
        if self.stream is None:
            self.last_frame = None
            self._show_message("The webcam is off while the phone link is open.\n"
                               "Scan with your phone. The webcam comes back when you close the "
                               "phone window (Settings > General).", "Webcam off - using phone")
            return
        st = self.stream.state
        if st == "opening":
            self.last_frame = None
            self._show_message("Starting camera...", "Starting camera...")
            return
        if st in ("none", "lost"):
            self.last_frame = None
            if st == "none":
                self._show_message(
                    "No camera found.\nMake sure it's plugged in and not being used by another "
                    "app, then open Camera and try another camera number. You can still use "
                    "Phone..., Photo file... or Add by name / number...", "No camera found")
            else:
                self._show_message("The camera stopped sending pictures. Unplug it and plug it "
                                   "back in, then choose its number under Camera.", "Camera lost")
            if not self._opened_cam_settings:
                self._opened_cam_settings = True
                if not self.cam_frame.winfo_ismapped():
                    self.toggle_camera_settings()
            return
        frame, seq = self.stream.latest()
        if frame is None or seq == self._seen_seq:
            return                                   # nothing new to draw
        self._seen_seq = seq
        if str(self.stream.index) != self.camera_var.get():
            self.camera_var.set(str(self.stream.index))

        self.last_frame = frame
        self.frame_count += 1
        lvl = PERF_LEVELS[self.perf]
        if self.frame_count % lvl["detect_every"] == 0:   # look for the card outline
            q = detect_card(frame)
            if q is not None:
                self.quad_motion = float(np.abs(self.quad - q).max()) if self.quad is not None else 999.0
                if self.quad is not None and self.quad_motion < 40:
                    q = 0.5 * self.quad + 0.5 * q          # smooth the jitter
                self.quad, self.quad_miss = q.astype("float32"), 0
            else:
                self.quad_miss += 1
                if self.quad_miss > max(2, 18 // lvl["detect_every"]):
                    self.quad = None

        region = region_for(frame, self.quad)
        sharp = sharpness_score(region)
        bright = brightness(region)
        self.sharp_avg = sharp if self.sharp_avg == 0 else 0.85 * self.sharp_avg + 0.15 * sharp
        self.frame_buffer.append((sharp, frame, self.quad))

        state, text = self.assess(frame, bright)
        if self.mode_var.get() == "auto" and not self.busy:
            state, text = self.auto_step(frame, state, text)
        self.set_pill(state, text)
        if self.frame_count % 5 == 0:
            self.detail_var.set(f"focus {self.sharp_avg:.0f}   light {bright:.0f}")

        h, w = frame.shape[:2]
        scale = min(PREVIEW_W / w, PREVIEW_H / h)
        small = cv2.resize(frame, (int(w * scale), int(h * scale)),
                           interpolation=cv2.INTER_LINEAR if lvl["fast_resize"] else cv2.INTER_AREA)
        self.draw_guide(small, state, scale)
        rgb = cv2.cvtColor(small, cv2.COLOR_BGR2RGB)
        self.photo = ImageTk.PhotoImage(Image.fromarray(rgb))
        self.canvas.itemconfig(self.img_item, image=self.photo)
        self.canvas.itemconfig(self.msg_item, state="hidden")

    def assess(self, frame, bright):
        """Decide what to tell the user about the live picture."""
        if self.quad is None:
            return "idle", "Place the card inside the frame"
        h, w = frame.shape[:2]
        area = cv2.contourArea(self.quad.astype("float32")) / float(w * h)
        if area < 0.10:
            return "warn", "Move the card closer"
        if bright < 55:
            return "warn", "Too dark - add more light"
        if self.sharp_avg < self.blur_min:
            return "warn", "Blurry - hold steady or adjust focus"
        return "good", "Ready - press Space"

    def auto_step(self, frame, state, text):
        """Auto mode: when the card is ready AND still for a moment, capture it.
        The confirm window still opens, so nothing is added without your OK."""
        if self.quad is None:
            self.auto_t0 = None
            self.auto_gone += 1
            if self.auto_gone >= 8:
                self.auto_armed = True
            return "idle", "Auto: place a card in the frame"
        self.auto_gone = 0
        if not self.auto_armed:
            return "idle", "Remove the card to scan the next one (or press Space)"
        if state != "good":
            self.auto_t0 = None
            return state, text
        if self.quad_motion > max(6.0, frame.shape[1] * 0.006):
            self.auto_t0 = None
            return "warn", "Hold still..."
        now = time.time()
        if self.auto_t0 is None:
            self.auto_t0 = now
        progress = (now - self.auto_t0) / max(0.2, self.auto_hold_s)
        if progress >= 1.0:
            self.auto_t0 = None
            self.auto_armed = False                 # one scan per card placement
            self.root.after(10, self.snap)
            return "good", "Captured!"
        return "good", f"Hold still...  {int(100 * progress)}%"

    def set_pill(self, state, text):
        if (state, text) == self._pill_state:
            return
        self._pill_state = (state, text)
        bg = {"good": C["good"], "warn": C["warn"]}.get(state, C["panel2"])
        fg = "#0d1117" if state in ("good", "warn") else C["muted"]
        self.pill.configure(text=text, bg=bg, fg=fg)

    def draw_guide(self, img, state, scale):
        """Draw the card outline (when found) or the empty guide frame."""
        color = {"good": hex_to_bgr(C["good"]), "warn": hex_to_bgr(C["warn"])}.get(
            state, (225, 225, 225))
        if self.quad is not None:
            pts = (self.quad * scale).astype("int32")
            cv2.polylines(img, [pts], True, color, 3, cv2.LINE_AA)
            for p in pts:
                cv2.circle(img, tuple(int(v) for v in p), 6, color, -1, cv2.LINE_AA)
            return
        x1, y1, x2, y2 = card_box(img)
        n = 30
        for (cx, cy, dx, dy) in ((x1, y1, 1, 1), (x2, y1, -1, 1), (x1, y2, 1, -1), (x2, y2, -1, -1)):
            cv2.line(img, (cx, cy), (cx + dx * n, cy), color, 3, cv2.LINE_AA)
            cv2.line(img, (cx, cy), (cx, cy + dy * n), color, 3, cv2.LINE_AA)

    # ---------------------------------------------------------- handlers
    # ------------------------------------------------------------ key binds
    def current_keys(self):
        return dict(self.keys)

    def set_key(self, action, key):
        self.keys[action] = key
        self._save_keys()

    def reset_keys(self):
        self.keys = dict(DEFAULT_KEYS)
        self._save_keys()

    def _save_keys(self):
        self.settings["keys"] = {a: k for a, k in self.keys.items() if k != DEFAULT_KEYS[a]}
        save_json(SETTINGS_FILE, self.settings)
        self.apply_keybinds()

    def key_actions(self):
        return {"snap": self.snap, "auto": self.toggle_mode, "finish": self.toggle_finish, "card_mode": self.toggle_card_mode, "scan_action": self.toggle_scan_action,
            "batch_mode": self.toggle_batch,
                "phone": self.open_phone, "photo": self.scan_file, "add_name": self.add_by_name,
                "qty_up": lambda: self.change_qty(1), "qty_down": lambda: self.change_qty(-1),
                "new_deck": self.new_deck, "next_deck": self.next_deck, "flip": self.flip_selected, "remove": self.remove_selected,
                "export_view": self.export_view, "export_all": self.export_all, "export_sites": self.export_sites, "undo": self.undo_last,
                "settings": self.open_settings,
                "update": lambda: self.start_update_check(True), "exit": self.on_close}

    def apply_keybinds(self):
        for seq in self._bound:
            try:
                self.root.unbind(seq)
            except tk.TclError:
                pass
        self._bound = []
        for action, key in self.keys.items():
            if not key:
                continue
            for seq in key_patterns(key):
                try:
                    self.root.bind(seq, lambda e, a=action, k=key: self.on_key_action(a, k))
                    self._bound.append(seq)
                except tk.TclError:
                    pass

    def on_key_action(self, action, key):
        if not key_has_modifier(key):         # plain keys must not steal typing
            try:
                w = self.root.focus_get()
            except (KeyError, tk.TclError):
                w = None
            if isinstance(w, (tk.Entry, ttk.Entry, ttk.Combobox, ttk.Spinbox, tk.Text)):
                return None
        if self.busy and action != "exit":
            return None
        self.key_actions()[action]()
        return "break"

    def toggle_mode(self):
        self.mode_var.set("manual" if self.mode_var.get() == "auto" else "auto")
        self.on_mode_change()

    def toggle_finish(self):
        cur = self.finish.get()
        nxt = BASIC_FINISHES[(BASIC_FINISHES.index(cur) + 1) % len(BASIC_FINISHES)] if cur in BASIC_FINISHES else "normal"
        self.finish.set(nxt)
        self.on_finish_change()

    def on_scan_action_change(self):
        self.settings["scan_action"] = self.scan_action.get()
        save_json(SETTINGS_FILE, self.settings)
        self.set_status({"add": "Scanned cards are added to the deck you are showing.",
                         "find": "Scan a card to see which deck it is in and how many you have."
                         }[self.scan_action.get()])
        self.canvas.focus_set()

    def toggle_scan_action(self):
        ids = [a for a, _ in SCAN_ACTIONS]
        self.scan_action.set(ids[(ids.index(self.scan_action.get()) + 1) % len(ids)])
        self.on_scan_action_change()

    def toggle_batch(self):
        self.mode_var.set("manual" if self.mode_var.get() == "batch" else "batch")
        self.on_mode_change()

    def on_card_mode_change(self):
        self.settings["card_mode"] = self.card_mode.get()
        save_json(SETTINGS_FILE, self.settings)
        hint = {"pokemon": "Pokémon cards: the name is read at the top-left, then the number and picture.",
                "trainer": "Trainer cards: the name is looked for lower down, then the number and picture.",
                "energy": "Energy cards: basic Energy shares one name across many sets, so the number "
                          "and picture decide the printing."}
        self.set_status(hint[self.card_mode.get()])
        self.canvas.focus_set()

    def toggle_card_mode(self):
        ids = [m for m, _ in CARD_MODES]
        self.card_mode.set(ids[(ids.index(self.card_mode.get()) + 1) % len(ids)])
        self.on_card_mode_change()

    # ------------------------------------------------------ settings window
    def set_option(self, name, value):
        self.settings[name] = value
        save_json(SETTINGS_FILE, self.settings)
        if name == "auto_hold":
            self.auto_hold_s = _num(value, 1.0, 0.5, 3.0)
        elif name == "blur_min":
            self.blur_min = _num(value, 45.0, 20.0, 90.0)
        elif name == "check_updates":
            self.check_updates = bool(value)
        elif name == "read_number":
            self.read_number = bool(value)
        elif name == "phone_camera_off":
            if value and self.phone is not None:
                self.pause_camera()
            elif not value:
                self.resume_camera()
        elif name == "prices_on":
            self.prices_on = bool(value)
            self.apply_price_visibility()
            self.refresh_table()
        elif name == "api_key":
            API_KEY["key"] = str(value or "").strip()
        elif name == "keep_diagnostics":
            set_debug_keep(load_keep({"keep_diagnostics": value}))
            try:
                prune_debug(DEBUG_DIR, DEBUG_KEEP)
            except Exception:  # noqa: BLE001
                pass
        elif name == "auto_backup":
            self.auto_backup_on = bool(value)
        elif name == "price_alert":
            self.price_alert = _num(value, 0.0, 0.0, 1_000_000.0)

    def set_look(self, **changes):
        """Change appearance settings, save them and show the result straight away."""
        self.look.update(changes)
        self.settings["look"] = dict(self.look)
        save_json(SETTINGS_FILE, self.settings)
        self.apply_look()

    def reset_look(self):
        keep = self.look["text_size"]
        self.look = dict(LOOK_DEFAULTS, text_size=keep)
        self.settings["look"] = dict(self.look)
        save_json(SETTINGS_FILE, self.settings)
        self.apply_look()

    def apply_look(self):
        global ROW_HEIGHT
        ROW_HEIGHT = ROW_HEIGHTS[self.look["rows"]]       # text size waits for the next start
        old = apply_palette(theme_palette(self.look["theme"], self.look["accent"]))
        try:
            apply_theme(self.root)
            recolor_widgets(self.root, old, C)
            self.tree.tag_configure("odd", background=C["stripe"])
            self.tree.tag_configure("foil", foreground=C["gold"])
            self.tree.tag_configure("hot", foreground=C["warn"], font=F(10, "bold"))
        except (tk.TclError, AttributeError):
            pass
        if self.banner is not None:
            self.banner.refresh()

    def flash_tiles(self):
        """A brief gold flash on the totals when a card is added (only with animations on)."""
        if not self.look["animations"] or not PERF_LEVELS[self.perf]["art_motion"]:
            return
        try:
            for t in self.tiles:
                t.flash()
            self.root.after(450, lambda: [t.flash(False) for t in self.tiles])
        except (tk.TclError, AttributeError):
            pass

    # ------------------------------------------------- prices, undo, import, stats
    def _open_tool(self, attr, cls):
        if self.busy:
            return
        win = getattr(self, attr)
        if win is not None:
            try:
                win.lift()
                return
            except tk.TclError:
                setattr(self, attr, None)
        setattr(self, attr, cls(self.root, self))

    def open_prices(self):
        self._open_tool("prices_window", PricesWindow)

    def open_recent(self):
        self._open_tool("recent_window", RecentWindow)

    def open_import(self):
        self._open_tool("import_window", ImportWindow)

    def open_stats(self):
        self._open_tool("stats_window", StatsWindow)

    def apply_prices(self, records):
        res = apply_price_update(self.cards, records)
        self.save_cards()
        self.refresh_table()
        moved = sum(1 for _c, o, n in res["changed"] if abs(n - o) >= 0.005)
        self.set_status(f"Prices refreshed: {len(res['changed'])} cards checked, {moved} changed.")
        return res

    def log_add(self, stored, card):
        self.recent = add_recent(self.recent, self.deck, stored, card["qty"], card.get("image", ""))
        try:
            save_json(RECENT_FILE, self.recent)
        except OSError:
            pass

    def undo_entry(self, entry):
        """Take one recent add back. Returns (worked, sentence)."""
        deck = entry["deck"]
        if deck == self.deck:
            cards = self.cards
        elif deck_path(deck).exists():
            cards = load_cards(deck_path(deck))
        else:
            self._forget_recent(entry)
            return False, f"The deck {deck} no longer exists."
        out = undo_add(cards, entry)
        if out is None:
            self._forget_recent(entry)
            return False, f"{entry['name']} is no longer in {deck}, so there was nothing to undo."
        if deck == self.deck:
            self.cards = out["cards"]
            self.save_cards()
            self.refresh_table()
        else:
            save_json(deck_path(deck), out["cards"])
        for f in out["drop_images"]:
            try:
                (SCANS_DIR / f).unlink()
            except OSError:
                pass
        self._forget_recent(entry)
        return True, f"Took back {entry['qty']}x {entry['name']} ({deck})."

    def _forget_recent(self, entry):
        self.recent = [e for e in self.recent if e is not entry]
        try:
            save_json(RECENT_FILE, self.recent)
        except OSError:
            pass

    def undo_last(self):
        if not self.recent:
            self.set_status("Nothing to undo yet.")
            return
        ok, text = self.undo_entry(self.recent[0])
        self.set_status(text)

    def after_restore(self, res):
        names = list_decks()
        if self.deck not in names:
            self.deck = names[0]
            self.settings["deck"] = self.deck
            save_json(SETTINGS_FILE, self.settings)
        self.cards = load_cards(deck_path(self.deck))      # not _open_deck: that would save the old copy over it
        self._decks_changed()
        self.refresh_table()
        self.set_status(f"Restored {len(res['decks'])} decks from the backup.")

    def open_settings(self):
        if self.busy:
            return
        if self.settings_window is not None:
            try:
                self.settings_window.lift()
                return
            except tk.TclError:
                self.settings_window = None
        self.settings_window = SettingsWindow(self.root, self)

    def open_readme(self):
        base = Path(sys.executable).parent if IS_BUILT else Path(__file__).resolve().parent
        path = base / "README.md"
        if path.exists():
            open_folder(path)
        else:
            messagebox.showinfo(APP_NAME, "The read me wasn't found next to the app. "
                                "It is also on your GitHub page.")

    # ------------------------------------------------------------- updates
    def update_repo(self):
        return (self.settings.get("update_repo") or BUILD_INFO.get("repo") or "").strip()

    def start_update_check(self, manual):
        if not IS_BUILT:
            if manual:
                messagebox.showinfo(APP_NAME, "You're running from the source code. Updates are "
                                    "for the installed app.")
            return
        repo, current = self.update_repo(), APP_VERSION
        if manual:
            self.set_status("Checking for updates...")

        def work():
            try:
                self._bgq.put(("update", manual, find_update(repo, current)))
            except UpdateError as e:
                self._bgq.put(("update_error", manual, str(e)))
            except Exception as e:  # noqa: BLE001
                self._bgq.put(("update_error", manual, f"Couldn't check for updates ({type(e).__name__})."))

        threading.Thread(target=work, daemon=True).start()

    def poll_bg(self):
        try:
            while True:
                try:
                    item = self._bgq.get_nowait()
                except queue.Empty:
                    break
                self.handle_bg(*item)
        finally:
            self.root.after(300, self.poll_bg)

    def handle_bg(self, kind, manual, value):
        if kind == "update_error":
            if manual:
                self.set_status(value)
                messagebox.showerror(APP_NAME, value)
        elif kind == "update":
            self.pending_update = value
            if self.update_btn is not None:
                if value:
                    self.update_btn.configure(text=f"Update to {value['version']}", style="Accent.TButton")
                else:
                    self.update_btn.configure(text="Check for updates", style="Small.TButton")
            if value:
                self.set_status(f"Version {value['version']} is available - click Update in the top right.")
                if manual:
                    self.show_update_dialog()
            elif manual:
                self.set_status("You're up to date.")
                messagebox.showinfo(APP_NAME, f"You're up to date (version {APP_VERSION}).")

    def on_update_click(self):
        if self.pending_update:
            self.show_update_dialog()
        else:
            self.start_update_check(True)

    def show_update_dialog(self):
        if self.pending_update:
            UpdateDialog(self.root, self, self.pending_update)

    def on_mode_change(self):
        self.settings["mode"] = self.mode_var.get()
        save_json(SETTINGS_FILE, self.settings)
        self.auto_t0 = None
        self.auto_armed = True
        self.set_status({"auto": "Auto mode: hold a card still in the frame and it is captured for you "
                                 "to confirm.",
                         "batch": "Batch mode: spread several cards out on a plain, dark table without touching, "
                                  "keep them all in view and press Space once."
                         }.get(self.mode_var.get(), "Manual mode: press Space to snap."))
        self.canvas.focus_set()

    def on_finish_change(self):
        self.settings["finish"] = self.finish.get()
        save_json(SETTINGS_FILE, self.settings)
        self.set_status("New scans will be " + finish_label(self.finish.get()).upper()
                        + " (when the printing comes in that finish)")
        self.canvas.focus_set()

    def on_camera_change(self, event=None):
        self.settings["camera_index"] = int(self.camera_var.get())
        self.settings["resolution"] = self.res_var.get()
        save_json(SETTINGS_FILE, self.settings)
        self.start_camera()
        self.canvas.focus_set()

    def on_debug_change(self):
        self.settings["debug"] = bool(self.debug_var.get())
        save_json(SETTINGS_FILE, self.settings)
        if self.debug_var.get():
            try:
                DEBUG_DIR.mkdir(parents=True, exist_ok=True)      # so the folder is there to find straight away
            except OSError:
                pass
            self.set_status(f"Diagnostic pictures will be saved in: {DEBUG_DIR}  "
                            "(Settings > Data > Open the diagnostics folder)")

    def apply_focus(self):
        auto = self.autofocus.get()
        self.focus_scale.state(["disabled"] if auto else ["!disabled"])
        if self.stream is not None:
            self.stream.send("focus", auto, float(self.focus_value.get()))

    def on_focus_change(self):
        self.settings["autofocus"] = bool(self.autofocus.get())
        self.settings["focus"] = float(self.focus_value.get())
        save_json(SETTINGS_FILE, self.settings)
        self.apply_focus()
        self.canvas.focus_set()

    def open_driver_settings(self):
        """Opens the camera maker's own settings window (focus, brightness...)."""
        if self.stream is None or self.stream.state != "live":
            messagebox.showinfo(APP_NAME, "The camera isn't working yet.")
            return
        self.stream.send("settings")
        self.set_status("Opened the camera's own settings window (it may appear behind this window).")

    def on_filter_change(self, event=None):
        self.refresh_table()
        self.canvas.focus_set()

    def set_status(self, msg):
        self.status_var.set(msg)

    # ------------------------------------------------------------- table
    def current_view(self):
        return get_view(self.cards, self.sort_var.get(),
                        self.type_var.get(), self.color_var.get())

    def refresh_table(self, keep_selection=()):
        view = self.current_view()
        self.tree.delete(*self.tree.get_children())
        for n, c in enumerate(view):
            tags = []
            if n % 2:
                tags.append("odd")
            if c.get("finish", "normal") != "normal":
                tags.append("foil")
            if self.prices_on and self.price_alert and c["price"] >= self.price_alert:
                tags.append("hot")
            self.tree.insert("", "end", iid=c["id"], tags=tags, values=(
                c["qty"], c["name"], main_type(c), color_text(c), c["set"], number_text(c),
                finish_text(c), money(c["price"]) if c["price"] else "n/a", format_change(c),
                money(line_total(c))))
        keep = [i for i in keep_selection if self.tree.exists(i)]
        if keep:
            self.tree.selection_set(keep)
        shown = sum(c["qty"] for c in view)
        total = sum(c["qty"] for c in self.cards)
        self.tile_count.set(f"{shown}" if shown == total else f"{shown} of {total}")
        if self.prices_on:
            self.tile_view.set(money(sum(line_total(c) for c in view)))
            self.tile_all.set(money(sum(line_total(c) for c in self.cards)))
        else:
            self.tile_view.set(str(len(view)))
            self.tile_all.set(str(len(list_decks())))
        if self.stats_window is not None:
            try:
                self.stats_window.refresh()
            except tk.TclError:
                self.stats_window = None

    def apply_price_visibility(self):
        """Prices are off by default: hide the value columns, tiles and tools until turned on."""
        on = self.prices_on
        cols = [c for c in self.table_cols if on or c not in ("each", "chg", "value")]
        try:
            self.tree.configure(displaycolumns=cols)
            if on:
                self.tile_view.set_caption("Value of this view")
                self.tile_all.set_caption("Whole deck (last-known)")
            else:
                self.tile_view.set_caption("Different cards")
                self.tile_all.set_caption("Decks")
            btn = getattr(self, "prices_btn", None)
            if btn is not None:
                btn.state(["!disabled"] if on else ["disabled"])
            if self.banner is not None:
                self.banner.layout()
        except (tk.TclError, AttributeError):
            pass

    def selected_cards(self):
        ids = set(self.tree.selection())
        return [c for c in self.cards if c["id"] in ids]

    def save_cards(self):
        save_json(deck_path(self.deck), self.cards)

    # ------------------------------------------------------------- decks
    def _ask_deck_name(self, title, prompt, initial, validate):
        dlg = NameDialog(self.root, title, prompt, initial, validate)
        self.root.wait_window(dlg)
        return dlg.result

    def _decks_changed(self):
        self.deck_box.configure(values=list_decks())
        self.deck_var.set(self.deck)
        self.root.title(f"{APP_NAME} - {self.deck}")

    def _open_deck(self, name):
        self.save_cards()
        self.deck = name
        self.cards = load_cards(deck_path(name))
        self.settings["deck"] = name
        save_json(SETTINGS_FILE, self.settings)
        self._decks_changed()
        self.refresh_table()
        self.set_status(f"Deck: {name}  ({sum(c['qty'] for c in self.cards)} cards)")

    def switch_deck(self, name):
        if self.busy or name == self.deck:
            self.deck_var.set(self.deck)
            return
        if name not in list_decks():
            self.deck_var.set(self.deck)
            self.deck_box.configure(values=list_decks())
            return
        self._open_deck(name)
        self.canvas.focus_set()

    def next_deck(self):
        names = list_decks()
        if len(names) > 1 and self.deck in names:
            self.switch_deck(names[(names.index(self.deck) + 1) % len(names)])

    def new_deck(self):
        if self.busy:
            return
        self.busy = True
        try:
            name = self._ask_deck_name("New deck", "What should the new deck be called?", "",
                                       lambda n: deck_name_problem(n, list_decks()))
        finally:
            self.busy = False
        if not name:
            self.canvas.focus_set()
            return
        save_json(deck_path(name), [])
        self._open_deck(name)
        self.canvas.focus_set()

    def rename_deck(self):
        if self.busy:
            return
        old = self.deck
        self.busy = True
        try:
            name = self._ask_deck_name("Rename deck", f"New name for {old}:", old,
                                       lambda n: deck_name_problem(n, list_decks(), current=old))
        finally:
            self.busy = False
        if not name or name == old:
            self.canvas.focus_set()
            return
        self.save_cards()
        try:
            os.replace(deck_path(old), deck_path(name))
        except OSError as e:
            messagebox.showerror(APP_NAME, f"Couldn't rename the deck:\n{e}")
            return
        self.deck = name
        self.settings["deck"] = name
        save_json(SETTINGS_FILE, self.settings)
        self._decks_changed()
        self.set_status(f"Renamed to {name}")
        self.canvas.focus_set()

    def delete_deck(self):
        if self.busy:
            return
        names = list_decks()
        if len(names) <= 1:
            messagebox.showinfo(APP_NAME, "This is your only deck, so it can't be deleted. "
                                "Start a new deck first.")
            return
        count = sum(c["qty"] for c in self.cards)
        if not messagebox.askyesno(APP_NAME, f"Delete the deck \"{self.deck}\" ({count} cards)?\n\n"
                                   "It is moved to the Deleted folder inside Decks, so you can get it back."):
            return
        self.save_cards()
        gone = self.deck
        trash = DECKS_DIR / "Deleted"
        try:
            trash.mkdir(exist_ok=True)
            os.replace(deck_path(gone), trash / f"{gone} {datetime.datetime.now():%Y-%m-%d_%H-%M-%S}.json")
        except OSError as e:
            messagebox.showerror(APP_NAME, f"Couldn't delete the deck:\n{e}")
            return
        rest = list_decks()
        self.deck = rest[0]
        self.cards = load_cards(deck_path(self.deck))
        self.settings["deck"] = self.deck
        save_json(SETTINGS_FILE, self.settings)
        self._decks_changed()
        self.refresh_table()
        self.set_status(f"Deleted {gone}. Now showing {self.deck}.")
        self.canvas.focus_set()

    # ---------------------------------------------------------- adding cards
    def snap(self):
        if self.busy:
            return
        if self.camera_paused:
            messagebox.showinfo(APP_NAME, "The webcam is off while the phone link is open, so scan "
                                "with your phone. Close the phone window to use the webcam again "
                                "(or change this in Settings > General).")
            return
        if self.last_frame is None or not self.frame_buffer:
            messagebox.showinfo(APP_NAME, "The camera isn't working yet, so there's nothing "
                                "to snap. You can use Phone..., Photo file... or Add by name / "
                                "number... instead.")
            return
        if self.mode_var.get() == "batch":
            frame = max(list(self.frame_buffer)[-6:], key=lambda t: sharpness_score(t[1]))[1]
            self.run_batch(frame)
            return
        best = sorted(self.frame_buffer, key=lambda t: -t[0])[:3]   # sharpest frames first
        # sharpest last, so the diagnostics keep the photo of the card that is read first
        cards = [extract_card(frame, quad) for _, frame, quad in reversed(best)][::-1]
        self.run_add_dialog(cards)

    def scan_file(self):
        if self.busy:
            return
        path = filedialog.askopenfilename(
            parent=self.root, title="Choose a photo of a card",
            filetypes=[("Pictures", "*.jpg *.jpeg *.png *.bmp *.webp"), ("All files", "*.*")])
        if not path:
            return
        try:
            img = cv2.imdecode(np.fromfile(path, dtype=np.uint8), cv2.IMREAD_COLOR)
        except Exception:
            img = None
        if img is None:
            messagebox.showerror(APP_NAME, "Couldn't open that picture.")
            return
        if self.mode_var.get() == "batch":
            self.run_batch(img)
            return
        self.run_add_dialog([extract_card(img, None, frac=1.0)])

    def add_by_name(self):
        if not self.busy:
            self.run_add_dialog([])

    def run_add_dialog(self, cards, replay=None, position="", allow_aside=False, purpose=None):
        """Open the confirm window. What happens next depends on 'When scanned': add the card
        (returned as stored), or look it up. None if cancelled; ASIDE if put at the back."""
        purpose = purpose or self.scan_action.get()
        self.busy = True
        try:
            dlg = AddCardDialog(self.root, cards, self.catalog, self.finish.get(),
                                DEBUG_DIR if self.debug_var.get() else None,
                                mode=self.card_mode.get(), sets=self.sets,
                                read_number=self.read_number,
                                purpose=purpose, replay=replay, position=position,
                                allow_aside=allow_aside, show_prices=self.prices_on)
            self.root.wait_window(dlg)
            card = dlg.result
            aside = bool(getattr(dlg, "aside", False))
        finally:
            self.busy = False
            self.auto_armed = False        # auto mode waits until the card is taken away
            self.auto_t0 = None
        try:
            self.canvas.focus_set()
        except tk.TclError:
            pass
        if aside:
            return ASIDE
        if not card:
            self.set_status("Cancelled - nothing added.")
            return None
        if purpose == "find":
            self.show_find(card)
            return None

        card["id"] = f"c{time.time_ns()}"
        card["scanned_at"] = time.time()
        card["price_added"] = card["price"]
        card["image"] = ""
        if cards:
            try:  # keep a photo of the scan
                safe = "".join(ch for ch in card["name"] if ch.isalnum())[:30] or "card"
                fname = f"{datetime.datetime.now():%Y%m%d_%H%M%S}_{safe}.jpg"
                write_image(SCANS_DIR / fname, cards[0])
                card["image"] = fname
            except OSError:
                pass
        stored = self.add_to_collection(card)
        self.save_cards()
        self.log_add(stored, card)
        self.refresh_table()
        self.flash_tiles()
        if self.look["sound"]:
            play_scan_sound()
        self.set_status(
            f"Added {card['qty']}x {card['name']} ({finish_text(card)})"
            + (f" - {money(card['price'])} each (last-known)" if self.prices_on and card["price"] else "")
            + (f".  You now have {stored['qty']}." if stored is not card else "."))
        return stored

    # -------------------------------------------------------- batch mode
    def run_batch(self, frame):
        """Several cards in one picture: cut them out, read them all, then confirm one by one.
        Cards that can't be told go to the back of the line. Returns how many were added."""
        if self.scan_action.get() != "add":
            messagebox.showinfo(APP_NAME, "Batch mode adds cards to a deck. Set 'When scanned' to "
                                "'Add to deck' first.")
            return 0
        quads = find_cards(frame)
        LAST_SOURCE.update(frame=frame, quad=None, quads=list(quads))
        if not quads:
            messagebox.showinfo(APP_NAME, "I couldn't find any cards in that picture. Spread the cards "
                                "out on a plain table whose colour is different from the card edges (a dark "
                                "table for yellow or silver borders) so they don't touch, keep them all in view "
                                "and in good light, then try again.")
            return 0
        cards = [warp_card(frame, q) for q in quads]
        # read these now: the background thread must not touch the screen's variables
        opts = dict(mode=self.card_mode.get(), sets=self.sets, read_num=self.read_number)
        debug = DEBUG_DIR if self.debug_var.get() else None
        items = []

        def worker(progress, cancelled):
            for i, card in enumerate(cards):
                if cancelled():
                    break
                progress(i, f"Reading card {i + 1} of {len(cards)}...")
                events = []
                try:
                    res = recognize([card], self.catalog, debug, True,
                                    lambda kind, val, ev=events: ev.append((kind, val)), **opts)
                except Exception:  # noqa: BLE001 - this card is simply set aside
                    res = None
                items.append({"index": i, "card": card, "events": events, "res": res,
                              "ok": batch_confident(res)})
            progress(len(cards), "Done reading.")

        self.busy = True
        try:
            win = BatchWindow(self.root, len(cards), worker)
            self.root.wait_window(win)
        finally:
            self.busy = False
        if not items:
            self.set_status("Batch stopped before any card was read.")
            return 0
        return self.review_batch(items)

    def review_batch(self, items):
        """Confirm the cards one by one: the ones it could tell first, the rest at the back."""
        queue_ = [i for i in items if i["ok"]] + [i for i in items if not i["ok"]]
        total, added, skipped, aside_n = len(items), 0, 0, 0
        while queue_:
            it = queue_.pop(0)
            pos = f"Card {it['index'] + 1} of {total}" + ("   (couldn't tell at first)" if not it["ok"] else "")
            out = self.run_add_dialog([it["card"]], replay=it["events"] if it["res"] else None,
                                      position=pos, allow_aside=not it.get("aside"), purpose="add")
            if out == ASIDE:
                it["aside"] = True
                aside_n += 1
                queue_.append(it)
            elif out:
                added += 1
            else:
                skipped += 1
        self.set_status(f"Batch finished: {added} added, {skipped} skipped"
                        + (f", {aside_n} set aside and handled last." if aside_n else "."))
        return added

    # ------------------------------------------------------ find a card
    def _all_decks(self):
        return {n: (self.cards if n == self.deck else load_cards(deck_path(n))) for n in list_decks()}

    def goto_card(self, deck, card_id):
        if deck != self.deck:
            self.switch_deck(deck)
        if self.deck == deck and card_id and self.tree.exists(card_id):
            self.tree.selection_set(card_id)
            self.tree.see(card_id)

    def show_find(self, card):
        """Scan a card, see which decks it is in and how many you have."""
        hits = locate_card(card["name"], self._all_decks())
        each = (lambda v: money(v) if v else "n/a") if self.prices_on else (lambda v: "")   # noqa: E731
        info = [card["name"],
                "  -  ".join(x for x in (card.get("type_line", ""), str(card.get("rarity", ""))) if x),
                f"The card you scanned: {card.get('set', '?')} #{number_text(card)}   {finish_text(card)}"
                + (f"   {each(card.get('price'))} (last-known)" if self.prices_on else "")]
        if not hits:
            messagebox.showinfo(APP_NAME, f"{card['name']} isn't in any of your decks.\n\n" + "\n".join(info[1:]))
            self.set_status(f"{card['name']}: not in any deck.")
            return
        owned = sum(c["qty"] for _, c in hits)
        decks_n = len({d for d, _ in hits})
        info.append(f"You have {owned} cop{'y' if owned == 1 else 'ies'} in {decks_n} deck{'s' if decks_n != 1 else ''}"
                    " (an exact match is marked *).")
        rows = []
        for d, c in hits:
            exact = bool(c.get("sid")) and c.get("sid") == card.get("sid")
            rows.append((d, c["id"], c["qty"], finish_text(c), c["set"] + (" *" if exact else ""),
                         number_text(c), each(c.get("price"))))
        self.set_status(f"{card['name']}: {owned} in {decks_n} deck{'s' if decks_n != 1 else ''}.")
        DeckResultsWindow(self.root, "Where is this card?", info, rows, self.goto_card)

    def add_to_collection(self, card):
        """Scanning the same printing again adds to its quantity instead of a new row."""
        for c in self.cards:
            if same_card(c, card):
                c["qty"] += card["qty"]
                c["prices"] = dict(card.get("prices") or {})
                c["price_date"] = card.get("price_date", c.get("price_date", ""))
                apply_finish(c, c["finish"])           # refresh the price
                return c
        self.cards.append(card)
        return card

    # ------------------------------------------------------- list actions
    def change_qty(self, delta):
        sel = self.selected_cards()
        if not sel:
            messagebox.showinfo(APP_NAME, "Click a card in the list first "
                                "(hold Ctrl to pick several).")
            return
        ids = [c["id"] for c in sel]
        gone = [c for c in sel if c["qty"] + delta < 1]
        if gone and not messagebox.askyesno(
                APP_NAME, f"{len(gone)} card(s) would drop to zero. Remove them from your list?"):
            sel = [c for c in sel if c not in gone]
            gone = []
        for c in sel:
            if c in gone:
                continue
            c["qty"] += delta
        if gone:
            drop = {c["id"] for c in gone}
            self.cards = [c for c in self.cards if c["id"] not in drop]
        self.save_cards()
        self.refresh_table(keep_selection=ids)

    def flip_selected(self):
        sel = self.selected_cards()
        if not sel:
            messagebox.showinfo(APP_NAME, "Click a card in the list first "
                                "(hold Ctrl to pick several).")
            return
        ids = [c["id"] for c in sel]
        for c in sel:                                     # next finish this printing comes in
            fins = card_finishes(c)
            cur = c.get("finish", "normal")
            apply_finish(c, fins[(fins.index(cur) + 1) % len(fins)] if cur in fins else fins[0])
            c["price_added"] = c["price"]                 # the change is measured per finish
        self.save_cards()
        self.refresh_table(keep_selection=ids)
        self.set_status(f"Changed the finish of {len(sel)} card(s): "
                        + ", ".join(f"{c['name']} is now {finish_text(c)}" for c in sel[:3])
                        + (" ..." if len(sel) > 3 else "") + ".")

    def remove_selected(self):
        sel = self.selected_cards()
        if not sel:
            messagebox.showinfo(APP_NAME, "Click a card in the list first "
                                "(hold Ctrl to pick several).")
            return
        if not messagebox.askyesno(APP_NAME, f"Remove {len(sel)} card(s) from your list?"):
            return
        ids = {c["id"] for c in sel}
        for c in sel:
            if c.get("image"):
                try:
                    (SCANS_DIR / c["image"]).unlink()
                except OSError:
                    pass
        self.cards = [c for c in self.cards if c["id"] not in ids]
        self.save_cards()
        self.refresh_table()
        self.set_status(f"Removed {len(sel)} card(s).")

    # ------------------------------------------------------------- phone
    def open_phone(self):
        if self.phone_window is not None:
            try:
                self.phone_window.lift()
                return
            except tk.TclError:
                self.phone_window = None
        link = PhoneLink()
        try:
            link.start()
        except OSError as e:
            messagebox.showerror(APP_NAME, f"Couldn't start the phone link:\n{e}")
            return
        self.phone = link
        self.phone_window = PhoneWindow(self.root, link, self.close_phone)
        if self.settings.get("phone_camera_off", True):
            self.pause_camera()
        self.root.after(400, self.process_phone)

    def close_phone(self):
        if self.phone is not None:
            self.phone.stop()
        self.phone = None
        self.phone_window = None
        self.resume_camera()

    def process_phone(self):
        link = self.phone
        if link is None:
            return
        try:
            if self.phone_window is not None:
                self.phone_window.set_count(link.received)
            if not self.busy and not link.incoming.empty():
                job, img, live = link.incoming.get_nowait()
                self.bring_to_front()
                self.handle_phone_photo(link, job, img, live)
        finally:
            if self.phone is not None:
                self.root.after(400, self.process_phone)

    def handle_phone_photo(self, link, job, img, live=False):
        # live frames are framed by the phone's card-shaped guide; photos are the whole picture.
        # Batch mode wants the whole picture either way (the phone sends the full frame).
        if self.mode_var.get() == "batch" and self.scan_action.get() == "add":
            n = self.run_batch(img)
            link.set_status(job, "added" if n else "skipped", f"{n} cards" if n else "")
            return
        card = self.run_add_dialog([extract_card(img, None, frac=BOX_HEIGHT_FRACTION if live else 1.0)])
        if card:
            link.set_status(job, "added", f"{card['name']} ({finish_text(card)})")
        else:
            link.set_status(job, "skipped")

    def bring_to_front(self):
        try:
            self.root.deiconify()
            self.root.lift()
            self.root.attributes("-topmost", True)
            self.root.after(400, lambda: self.root.attributes("-topmost", False))
        except tk.TclError:
            pass

    # ------------------------------------------------------------ export
    def _export(self, rows, header_lines, label):
        if not rows:
            messagebox.showinfo(APP_NAME, "There are no cards to export.")
            return
        header_lines = [f"Deck: {self.deck}"] + list(header_lines)
        default = f"{self.deck}_{label}_{datetime.datetime.now():%Y-%m-%d_%H-%M}.txt"
        path = filedialog.asksaveasfilename(
            parent=self.root, title="Save text file", initialdir=str(EXPORT_DIR),
            initialfile=default, defaultextension=".txt",
            filetypes=[("Text file", "*.txt")])
        if not path:
            return
        try:
            write_export(path, rows, header_lines, show_prices=self.prices_on)
        except OSError as e:
            messagebox.showerror(APP_NAME, f"Couldn't save the file:\n{e}")
            return
        self.set_status(f"Saved {len(rows)} lines to {path}")

    def export_sites(self):
        """A Pokémon TCG Live style list or a CSV file for other sites and spreadsheets."""
        if self.busy:
            return
        if not self.cards:
            messagebox.showinfo(APP_NAME, "There are no cards to export.")
            return
        dlg = SiteExportDialog(self.root, self.deck)
        self.root.wait_window(dlg)
        if not dlg.result:
            return
        fmt, scope = dlg.result
        rows = self.current_view() if scope == "view" else sorted(self.cards, key=SORT_FUNCS[self.sort_var.get()])
        if not rows:
            messagebox.showinfo(APP_NAME, "There are no cards to export.")
            return
        ext = ".csv" if fmt == "csv" else ".txt"
        path = filedialog.asksaveasfilename(
            parent=self.root, title="Save for websites", initialdir=str(EXPORT_DIR),
            initialfile=f"{self.deck}_for-websites_{datetime.datetime.now():%Y-%m-%d_%H-%M}{ext}",
            defaultextension=ext,
            filetypes=[("CSV file", "*.csv")] if fmt == "csv" else [("Text file", "*.txt")])
        if not path:
            return
        try:
            missing = (write_site_csv if fmt == "csv" else write_site_text)(path, rows)
        except OSError as e:
            messagebox.showerror(APP_NAME, f"Couldn't save the file:\n{e}")
            return
        self.set_status(f"Saved {len(rows)} lines for websites to {path}")
        if missing:
            messagebox.showinfo(APP_NAME, f"{missing} of {len(rows)} lines have no set code and number "
                                "(cards added by name only, or older sets the database has no code for). "
                                "Those lines have only the name, so a site will pick a printing for you.")

    def export_view(self):
        self._export(self.current_view(), [
            f"Exported: {datetime.datetime.now():%Y-%m-%d %H:%M}",
            f"Filters: type = {self.type_var.get()}, energy = {self.color_var.get()}",
            f"Sorted by: {self.sort_var.get()}"], "view")

    def export_all(self):
        rows = sorted(self.cards, key=SORT_FUNCS[self.sort_var.get()])
        self._export(rows, [
            f"Exported: {datetime.datetime.now():%Y-%m-%d %H:%M}",
            "Filters: none (all cards)",
            f"Sorted by: {self.sort_var.get()}"], "all")

    # -------------------------------------------------------------- close
    def on_close(self):
        try:
            self.save_cards()
            if self.auto_backup_on:
                auto_backup()
        except Exception:  # noqa: BLE001 - closing must never fail because of a backup
            log_error("backup on close")
        if self.stream is not None:
            self.stream.stop()
        self.close_phone()
        self.root.destroy()


def log_error(where, exc_info=None):
    """Write a problem to 'error log.txt' in the data folder (never raises)."""
    try:
        ensure_dirs()
        text = "".join(traceback.format_exception(*(exc_info or sys.exc_info())))
        with open(DATA_DIR / "error log.txt", "a", encoding="utf-8") as f:
            f.write(f"--- {datetime.datetime.now():%Y-%m-%d %H:%M:%S}  {APP_VERSION}  {where}\n{text}\n")
    except Exception:  # noqa: BLE001
        pass


def main():
    root = tk.Tk()
    root.report_callback_exception = lambda *exc: log_error("screen", exc)
    sys.excepthook = lambda *exc: log_error("program", exc)
    try:
        ScannerApp(root)
        root.mainloop()
    except Exception:  # noqa: BLE001
        log_error("main")
        raise


if __name__ == "__main__":
    main()
