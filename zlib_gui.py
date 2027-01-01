#!/usr/bin/env python3
"""Z-Library Browser — a GUI for Z-Library: search, covers, recommendations,
downloads, and Kindle/Kobo management over USB.

Searches Z-Library without an account (uses zlib_anon.py from the same
folder), shows results as poster cards in a sidebar navigation shell, opens
a detail view with the book description, a download button for every format,
and Z-Library's own "You may also be interested in" recommendations. The
Library view lists downloaded books and detects a connected Kindle or Kobo
over USB, lists the books on it, and copies books to it.

Requires: Python 3.9+ with tkinter and Pillow  (pip install pillow)
Run:      python zlib_gui.py     (Windows: double-click "Z-Library GUI.bat")
Build:    build_windows.bat / build_mac.sh  (PyInstaller, see README)
"""
from collections import OrderedDict
import concurrent.futures
import datetime
import email.utils
import http.client
import hashlib
import html
import io
import json
import os
import queue
import re
import shutil
import ssl
import string
import struct
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
import zipfile

if getattr(sys, "frozen", False):
    if sys.platform == "darwin":
        # macOS .app bundle: keep user data outside the bundle so updates
        # don't wipe downloads/prefs and writes don't break code signing.
        APP_DIR = os.path.expanduser(
            "~/Library/Application Support/Z-Library Browser")
        try:
            os.makedirs(APP_DIR, exist_ok=True)
        except OSError:
            pass
    else:
        # Windows packaged build: keep downloads/cover cache next to the exe
        APP_DIR = os.path.dirname(sys.executable)
else:
    APP_DIR = os.path.dirname(os.path.abspath(__file__))
    if APP_DIR not in sys.path:
        sys.path.insert(0, APP_DIR)


def _configure_ssl_certs():
    """Ensure HTTPS works in packaged macOS builds where OpenSSL does not find
    system root certificates automatically."""
    if sys.platform == "win32":
        return
    vp = ssl.get_default_verify_paths()
    has_ca = ((vp.cafile and os.path.isfile(vp.cafile))
              or (vp.capath and os.path.isdir(vp.capath)))
    if sys.platform != "darwin" and has_ca:
        return
    ca = None
    try:
        import certifi
        cand = certifi.where()
        if cand and os.path.isfile(cand):
            ca = cand
    except Exception:
        pass
    if not ca:
        for cand in ("/etc/ssl/cert.pem",
                     "/etc/ssl/certs/ca-certificates.crt"):
            if os.path.isfile(cand):
                ca = cand
                break
    if not ca:
        return
    os.environ.setdefault("SSL_CERT_FILE", ca)
    os.environ.setdefault("REQUESTS_CA_BUNDLE", ca)
    def _https_ssl_context():
        ca = os.environ.get("SSL_CERT_FILE")
        if ca and os.path.isfile(ca):
            return ssl.create_default_context(cafile=ca)
        return ssl.create_default_context()

    try:
        ctx = _https_ssl_context()
        urllib.request.install_opener(
            urllib.request.build_opener(
                urllib.request.HTTPSHandler(context=ctx)))
    except Exception:
        pass


_configure_ssl_certs()

try:
    import zlib_anon
except ImportError:
    zlib_anon = None

try:
    import boko
except ImportError:
    boko = None

try:
    from PIL import Image, ImageChops, ImageColor, ImageDraw, ImageFilter, ImageTk
except ImportError:
    Image = ImageChops = ImageColor = ImageDraw = ImageFilter = ImageTk = None

import tkinter as tk
import tkinter.font as tkfont
from tkinter import filedialog, messagebox, simpledialog, ttk

UA = zlib_anon.UA if zlib_anon else (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36")
DEFAULT_UPDATE_REPO = "brandonrjguth/zlib-browser"
DEFAULT_UPDATE_API = (
    f"https://api.github.com/repos/{DEFAULT_UPDATE_REPO}/releases/latest")
_HEX40_RE = re.compile(r"\b([0-9a-f]{40})\b", re.I)
_GH_REPO_URL_RE = re.compile(
    r"^/([^/]+)/([^/]+?)(?:\.git)?(?:/releases(?:/(latest)|/tag/([^/]+))?)?/?$",
    re.I)


def _load_build_info():
    """Return baked-in build metadata (commit, short_commit, built_at, repo)."""
    cands = []
    meipass = getattr(sys, "_MEIPASS", None)
    if meipass:
        cands.append(os.path.join(meipass, "build_info.json"))
    cands.append(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                              "build_info.json"))
    for p in cands:
        try:
            with open(p, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict):
                return data
        except Exception:
            pass
    if not getattr(sys, "frozen", False):
        try:
            base = os.path.dirname(os.path.abspath(__file__))
            sha = subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=base,
                stderr=subprocess.DEVNULL, text=True, timeout=3).strip()
            if _HEX40_RE.fullmatch(sha):
                return {
                    "commit": sha.lower(),
                    "short_commit": sha[:7].lower(),
                    "built_at": "",
                    "repo": DEFAULT_UPDATE_REPO,
                    "source": True,
                }
        except Exception:
            pass
    return {"commit": "", "short_commit": "", "built_at": "",
            "repo": DEFAULT_UPDATE_REPO}


def _current_mac_app_bundle():
    """Return the enclosing .app bundle path when running frozen on macOS."""
    if sys.platform != "darwin" or not getattr(sys, "frozen", False):
        return None
    cur = os.path.abspath(sys.executable)
    for _ in range(8):
        parent = os.path.dirname(cur)
        if cur.endswith(".app") and os.path.isdir(
                os.path.join(cur, "Contents", "MacOS")):
            return cur
        if parent == cur:
            break
        cur = parent
    return None


def _parse_iso_utc(s):
    if not s or not isinstance(s, str):
        return None
    try:
        dt = datetime.datetime.fromisoformat(s.strip().replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=datetime.timezone.utc)
        return dt.astimezone(datetime.timezone.utc)
    except ValueError:
        return None


def _fmt_short_date(dt):
    if not dt:
        return ""
    return dt.strftime("%Y-%m-%d")


def _resolve_update_source(custom_url=""):
    """Normalize blank/custom update URL into ('github_api'|'direct_zip', url)."""
    raw = (custom_url or "").strip()
    if not raw:
        return "github_api", DEFAULT_UPDATE_API
    parsed = urllib.parse.urlparse(raw)
    if parsed.scheme.lower() != "https" or not parsed.netloc:
        raise ValueError("Update URL must be a valid https:// URL.")
    host = parsed.netloc.lower()
    if host == "api.github.com" and "/releases" in parsed.path.lower():
        return "github_api", raw
    if host in ("github.com", "www.github.com"):
        m = _GH_REPO_URL_RE.match(parsed.path)
        if m:
            owner, repo, _latest, tag = m.groups()
            if tag:
                return (
                    "github_api",
                    f"https://api.github.com/repos/{owner}/{repo}/releases/tags/"
                    f"{urllib.parse.quote(tag, safe='')}",
                )
            return (
                "github_api",
                f"https://api.github.com/repos/{owner}/{repo}/releases/latest",
            )
    return "direct_zip", raw


def _pick_macos_zip_asset(assets):
    zips = [
        a for a in (assets or [])
        if isinstance(a, dict)
        and str(a.get("name") or "").lower().endswith(".zip")
        and str(a.get("browser_download_url") or "").startswith("https://")
    ]
    if not zips:
        return None
    for a in zips:
        if a.get("name", "").lower() == "z-library-browser-macos.zip":
            return a
    for a in zips:
        nm = a.get("name", "").lower()
        if any(tok in nm for tok in ("mac", "darwin", "osx")):
            return a
    return zips[0]


def _check_for_app_update(custom_url="", build_info=None,
                          last_installed_sig=""):
    """Query GitHub Releases API or a direct HTTPS .zip URL and return status."""
    binfo = build_info if isinstance(build_info, dict) else _load_build_info()
    local_commit = (binfo.get("commit") or "").strip().lower()
    local_dt = _parse_iso_utc(binfo.get("built_at"))
    kind, url = _resolve_update_source(custom_url)
    hdrs = {"User-Agent": "Z-Library-Browser-Updater"}

    if kind == "github_api":
        req = urllib.request.Request(
            url, headers={**hdrs, "Accept": "application/vnd.github+json"})
        with urllib.request.urlopen(req, timeout=15) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        if not isinstance(data, dict):
            raise RuntimeError("Unexpected GitHub release response.")
        asset = _pick_macos_zip_asset(data.get("assets"))
        if not asset:
            raise RuntimeError("No macOS .zip asset found in that release.")
        dl_url = asset["browser_download_url"]
        body = data.get("body") or ""
        m = _HEX40_RE.search(body)
        remote_commit = m.group(1).lower() if m else ""
        if not remote_commit:
            tc = str(data.get("target_commitish") or "").strip().lower()
            if _HEX40_RE.fullmatch(tc):
                remote_commit = tc
        remote_dt = (
            _parse_iso_utc(asset.get("updated_at"))
            or _parse_iso_utc(data.get("published_at"))
            or _parse_iso_utc(data.get("created_at"))
        )
        raw_digest = str(asset.get("digest") or "").strip().lower()
        sha256 = raw_digest.split(":", 1)[1] if raw_digest.startswith("sha256:") else ""
        tag = str(data.get("tag_name") or "latest")
        sig = (
            f"gh|{dl_url}|{remote_commit}|{sha256}|"
            f"{asset.get('updated_at') or data.get('published_at') or ''}"
        )
        if remote_commit:
            label = f"{tag} ({remote_commit[:7]})"
        else:
            label = tag
        if remote_dt:
            label = f"{label} · {_fmt_short_date(remote_dt)}"

        if local_commit and remote_commit:
            if remote_commit == local_commit:
                available = False
            elif (remote_dt and local_dt and remote_dt <= local_dt
                  and tag.lower() == "latest"):
                available = False
            else:
                available = True
        elif last_installed_sig and sig == last_installed_sig:
            available = False
        elif remote_dt and local_dt:
            available = remote_dt > local_dt
        else:
            available = (sig != last_installed_sig)

        return {
            "available": available,
            "source_kind": kind,
            "download_url": dl_url,
            "asset_name": asset.get("name") or "Z-Library-Browser-macOS.zip",
            "size": int(asset.get("size") or 0),
            "sha256": sha256,
            "commit": remote_commit,
            "label": label,
            "signature": sig,
            "detail": (f"Update available: {label}" if available
                       else f"Up to date — {label}"),
        }

    # Direct HTTPS .zip URL: inspect ETag / Last-Modified / Content-Length
    req = urllib.request.Request(url, headers=hdrs, method="HEAD")
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            resp_hdrs = resp.headers
    except urllib.error.HTTPError as e:
        if e.code not in (403, 405):
            raise
        req = urllib.request.Request(
            url, headers={**hdrs, "Range": "bytes=0-0"}, method="GET")
        with urllib.request.urlopen(req, timeout=15) as resp:
            resp_hdrs = resp.headers
    etag = (resp_hdrs.get("ETag") or "").strip()
    last_mod = (resp_hdrs.get("Last-Modified") or "").strip()
    clen = (resp_hdrs.get("Content-Length") or "").strip()
    remote_dt = None
    if last_mod:
        try:
            remote_dt = email.utils.parsedate_to_datetime(last_mod)
            if remote_dt.tzinfo is None:
                remote_dt = remote_dt.replace(tzinfo=datetime.timezone.utc)
            remote_dt = remote_dt.astimezone(datetime.timezone.utc)
        except (TypeError, ValueError):
            remote_dt = None
    size = int(clen) if clen.isdigit() else 0
    sig = f"url|{url}|{etag}|{last_mod}|{clen}"
    date_txt = _fmt_short_date(remote_dt)
    label = f"custom build · {date_txt}" if date_txt else "custom build"
    if last_installed_sig and sig == last_installed_sig:
        available = False
    elif remote_dt and local_dt:
        available = remote_dt > local_dt
    else:
        available = bool(etag or last_mod or size) and (sig != last_installed_sig)
    return {
        "available": available,
        "source_kind": kind,
        "download_url": url,
        "asset_name": os.path.basename(urllib.parse.urlparse(url).path)
                      or "Z-Library-Browser-macOS.zip",
        "size": size,
        "sha256": "",
        "commit": "",
        "label": label,
        "signature": sig,
        "detail": (f"Update available: {label}" if available
                   else f"Up to date — {label}"),
    }


def _find_extracted_app(extract_dir):
    for root_dir, dirs, _files in os.walk(extract_dir):
        for d in sorted(dirs):
            if d.lower() == "z-library browser.app":
                cand = os.path.join(root_dir, d)
                if os.path.isdir(os.path.join(cand, "Contents", "MacOS")):
                    return cand
        for d in sorted(dirs):
            if d.endswith(".app"):
                cand = os.path.join(root_dir, d)
                if os.path.isdir(os.path.join(cand, "Contents", "MacOS")):
                    return cand
    return None


def _spawn_macos_app_updater(info, progress_cb=None):
    """Download, verify, extract (no quarantine), and launch a detached helper
    that swaps the running .app bundle and reopens it."""
    target_app = _current_mac_app_bundle()
    if not target_app:
        raise RuntimeError(
            "In-app install only works when running the packaged macOS .app.")
    dl_url = str(info.get("download_url") or "")
    if not dl_url.startswith("https://"):
        raise ValueError("Update download URL must use https://.")
    parent_dir = os.path.dirname(target_app)
    if not os.access(parent_dir, os.W_OK):
        raise PermissionError(
            f"No write permission in {parent_dir}. Move the app to a writable "
            "folder like ~/Applications to auto-update.")

    tmp_dir = tempfile.mkdtemp(prefix=".zlib_update_", dir=parent_dir)
    try:
        zip_path = os.path.join(tmp_dir, "update.zip")
        extract_dir = os.path.join(tmp_dir, "extracted")
        os.makedirs(extract_dir, exist_ok=True)
        expected_sha = (info.get("sha256") or "").strip().lower()
        hasher = hashlib.sha256()
        total = int(info.get("size") or 0)
        done = 0
        req = urllib.request.Request(
            dl_url, headers={"User-Agent": "Z-Library-Browser-Updater"})
        with urllib.request.urlopen(req, timeout=60) as resp, \
                open(zip_path, "wb") as out:
            if not total:
                cl = resp.headers.get("Content-Length") or ""
                if cl.isdigit():
                    total = int(cl)
            while True:
                chunk = resp.read(65536)
                if not chunk:
                    break
                out.write(chunk)
                hasher.update(chunk)
                done += len(chunk)
                if progress_cb:
                    progress_cb(done, total)

        if expected_sha and hasher.hexdigest().lower() != expected_sha:
            raise RuntimeError(
                "Downloaded update failed SHA-256 verification.")

        res = subprocess.run(
            ["/usr/bin/ditto", "-x", "-k", zip_path, extract_dir],
            capture_output=True, text=True, timeout=120)
        if res.returncode != 0:
            raise RuntimeError(
                f"Failed to extract update: {(res.stderr or res.stdout).strip()}")

        new_app = _find_extracted_app(extract_dir)
        if not new_app:
            raise RuntimeError(
                "Downloaded archive does not contain a valid .app bundle.")

        # Clear any quarantine attribute if present so Gatekeeper won't prompt.
        subprocess.run(
            ["/usr/bin/xattr", "-dr", "com.apple.quarantine", new_app],
            capture_output=True, timeout=30)

        # Ensure the extracted bundle's signature structure is intact.
        vfy = subprocess.run(
            ["/usr/bin/codesign", "--verify", "--deep", "--strict", new_app],
            capture_output=True, text=True, timeout=60)
        if vfy.returncode != 0:
            raise RuntimeError(
                "Downloaded app bundle failed signature check.")

        script_path = os.path.join(tmp_dir, "apply_update.sh")
        script = (
            "#!/bin/sh\n"
            "PID=\"$1\"\n"
            "NEW_APP=\"$2\"\n"
            "TARGET_APP=\"$3\"\n"
            "BACKUP_APP=\"${TARGET_APP}.bak\"\n"
            "TMP_DIR=\"$4\"\n"
            "while kill -0 \"$PID\" 2>/dev/null; do\n"
            "  sleep 0.2\n"
            "done\n"
            "rm -rf \"$BACKUP_APP\"\n"
            "if [ -d \"$TARGET_APP\" ]; then\n"
            "  mv \"$TARGET_APP\" \"$BACKUP_APP\" || { rm -rf \"$TMP_DIR\"; exit 1; }\n"
            "fi\n"
            "if mv \"$NEW_APP\" \"$TARGET_APP\"; then\n"
            "  rm -rf \"$BACKUP_APP\"\n"
            "  /usr/bin/xattr -dr com.apple.quarantine \"$TARGET_APP\" 2>/dev/null || true\n"
            "  /usr/bin/open -n \"$TARGET_APP\"\n"
            "else\n"
            "  if [ -d \"$BACKUP_APP\" ]; then\n"
            "    mv \"$BACKUP_APP\" \"$TARGET_APP\"\n"
            "  fi\n"
            "fi\n"
            "rm -rf \"$TMP_DIR\"\n"
        )
        with open(script_path, "w", encoding="utf-8", newline="\n") as sf:
            sf.write(script)
        os.chmod(script_path, 0o700)
        subprocess.Popen(
            ["/bin/sh", script_path, str(os.getpid()),
             new_app, target_app, tmp_dir],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            start_new_session=True,
        )
    except Exception:
        shutil.rmtree(tmp_dir, ignore_errors=True)
        raise
DOMAIN = os.environ.get("ZLIB_DOMAIN",
                        zlib_anon.DEFAULT_DOMAIN if zlib_anon else "z-lib.gl")
# Verified working Z-Library mirrors (tested against /popular markup)
MIRRORS = list(dict.fromkeys([
    DOMAIN, "z-lib.gl", "z-lib.by", "z-lib.gd",
    "z-library.ec", "z-library.qa", "z-library.website", "articles.sk",
]))
LIBGEN_MIRRORS = ["libgen.li", "libgen.vg", "libgen.la"]

if getattr(sys, "frozen", False) and sys.platform == "darwin":
    DOWNLOADS_DIR = os.path.expanduser("~/Downloads/Z-Library Browser")
else:
    DOWNLOADS_DIR = os.path.join(APP_DIR, "downloads")
COVER_CACHE_DIR = os.path.join(APP_DIR, ".covers")
PAGE_CACHE_DIR = os.path.join(APP_DIR, ".pages")
PREFS_PATH = os.path.join(APP_DIR, ".prefs.json")
CALIBRE_SYNC_PATH = os.path.join(APP_DIR, ".calibre_synced.json")
BOOK_OVERRIDES_PATH = os.path.join(APP_DIR, ".book_overrides.json")
GLM_CONFIG_PATH = os.path.join(APP_DIR, ".glm_config.json")
GLM_PRESETS = {
    "zai": ("Z.ai Global", "https://api.z.ai/api/coding/paas/v4", "glm-5.1", True),
    "opencode": ("OpenCode Free", "https://opencode.ai/zen/v1", "big-pickle", False),
    "openrouter": ("OpenRouter", "https://openrouter.ai/api/v1", "openrouter/free", True),
}
GLM_DEFAULT_BASE_URL = GLM_PRESETS["zai"][1]
GLM_DEFAULT_MODEL = GLM_PRESETS["zai"][2]


def _ai_provider_label(base_url):
    b = (base_url or GLM_DEFAULT_BASE_URL).rstrip("/").lower()
    if "api.z.ai" in b:
        return "Z.ai Global"
    if "opencode.ai" in b:
        return "OpenCode Free"
    if "openrouter.ai" in b:
        return "OpenRouter"
    return urllib.parse.urlparse(b).netloc or base_url


def _ai_needs_api_key(base_url):
    return "opencode.ai" not in (base_url or "").lower()


def _ai_is_configured(cfg):
    base = (cfg or {}).get("base_url") or GLM_DEFAULT_BASE_URL
    if not _ai_needs_api_key(base):
        return True
    return bool(((cfg or {}).get("api_key") or "").strip())
ZLIB_ACCOUNT_PATH = os.path.join(
    os.path.expanduser("~"), ".config", "zlib-anon", "zlib_account.json")
PAGE_TTL = 24 * 3600      # re-fetch a page after a day; before that, instant

BOOK_EXTS = {".epub", ".mobi", ".azw", ".azw2", ".azw3", ".kfx",
             ".pdf", ".txt", ".djvu", ".fb2", ".cbz", ".cbr"}
# E-readers (Kindle/Kobo) store actual books in ebook formats; .txt files on
# devices are almost always clippings, licenses, readmes, notes, or debug dumps.
DEVICE_BOOK_EXTS = BOOK_EXTS - {".txt"}
SYS_DIRS = {".kobo", "system", "android", "lost+found", ".trashes",
            "$recycle.bin", "system volume information", ".ds_store",
            ".calibre", "dictionaries", "fonts", "audible", "voice",
            "screenshots", "active_content_sandbox"}
_JUNK_FILE_RE = re.compile(
    r"(?:^|\b)(?:my\s+clippings|kindle\s+user'?s?\s+guide)(?:\b|_|-|\.)",
    re.I)

# Themes:
# - "library" (default): warm, soft archival parchment & muted forest-slate
#   neutrals inspired by modern editorial reading rooms.
# - "plain" (also accepts legacy "light"): crisp monochrome warm-paper light.
# - "dark": true neutral obsidian/charcoal palette (no blue tint).
# apply_theme() rebinds every module-level colour constant to the chosen
# palette; the app rebuilds its widgets when the user switches themes.
_LIBRARY = {
    "BG": "#f4f1ea",                # soft warm archival linen canvas
    "SIDE": "#ebe6dc",              # gentle oat-sand tonal sidebar
    "BORDER": "#ddd6c8",            # soft warm taupe hairline dividers
    "CARD": "#fdfcf9",              # warm ivory paper elevated cards
    "CARD_BORDER": "#e2dcd0",
    "CARD_HOVER": "#f8f6f0",        # subtle warm lift on hover
    "CARD_HOVER_BORDER": "#4f7265", # crisp muted library-sage highlight ring
    "CARD_HOVER_TITLE": "#26443c",  # deep library pine title focus
    "CHIP": "#faf8f3",              # crisp warm paper chips
    "CHIP_BORDER": "#d6cfc1",
    "CHIP_HOVER": "#e6efe9",        # soft sage-tinted wash on hover
    "CHIP_HOVER_BORDER": "#5c7e71", # defined sage border on hover
    "CHIP_HOVER_FG": "#1f3a33",     # rich forest ink on hovered chip
    "INPUT": "#fdfcf9",
    "INPUT_BORDER": "#d6cfc1",
    "FG": "#1f1d1a",                # warm espresso-charcoal ink
    "FG2": "#57524a",               # warm stone secondary text
    "FG3": "#888277",               # soft pewter muted metadata
    "ACCENT": "#2f4f46",            # calm deep library forest-slate
    "ACCENT_HOVER": "#3c6358",      # refined hover lift on primary pills
    "ACCENT_DARK": "#223a33",
    "ACCENT_FG": "#faf9f5",         # crisp ivory text on accent pills
    "ACCENT_LINK": "#2e594d",
    "RED": "#b83b36",               # muted editorial terracotta-crimson
    "DANGER_BG": "#f9e8e7",         # soft blush hover for destructive actions
    "PLACEHOLDER": "#e8e3d8",
    "BADGE": "#2f4f46",
    "BADGE_FG": "#faf9f5",
    "NAV_ACTIVE": "#e1dbd0",
    "NAV_INDICATOR": "#2f4f46",
    "SCROLL": "#c5beb0",
    "HOVER": "#e3ddd1",
    "SHADOW": "#2a2620",
    "SHADOW_ALPHA": 26,
    "IS_DARK": False,
}
_PLAIN = {
    "BG": "#f5f5f4",                # neutral off-white paper canvas
    "SIDE": "#ededeb",              # subtle tonal sidebar / title bar
    "BORDER": "#dfdeda",            # crisp hairline dividers
    "CARD": "#ffffff",              # elevated crisp white card / panel
    "CARD_BORDER": "#e2e1dd",
    "CARD_HOVER": "#fafafa",
    "CARD_HOVER_BORDER": "#52524f", # clear high-contrast slate border on hover
    "CARD_HOVER_TITLE": "#111111",
    "CHIP": "#ffffff",              # crisp white chips pop cleanly off #f5f5f4
    "CHIP_BORDER": "#d6d5d0",
    "CHIP_HOVER": "#ecebe7",        # clean soft highlight (not muddy)
    "CHIP_HOVER_BORDER": "#6e6e69", # crisp defined hover outline
    "CHIP_HOVER_FG": "#141414",
    "INPUT": "#ffffff",
    "INPUT_BORDER": "#dad9d4",
    "FG": "#181818",
    "FG2": "#4f4f4d",
    "FG3": "#848480",
    "ACCENT": "#1c1c1c",            # editorial ink-black accent
    "ACCENT_HOVER": "#363636",
    "ACCENT_DARK": "#404040",
    "ACCENT_FG": "#ffffff",         # crisp white text on ink-black pills
    "ACCENT_LINK": "#2c2c2c",
    "RED": "#c93630",
    "DANGER_BG": "#fbeaea",
    "PLACEHOLDER": "#e6e5e1",
    "BADGE": "#1c1c1c",
    "BADGE_FG": "#ffffff",
    "NAV_ACTIVE": "#e2e1dd",
    "NAV_INDICATOR": "#1c1c1c",
    "SCROLL": "#c4c3be",
    "HOVER": "#e4e3de",
    "SHADOW": "#181818",
    "SHADOW_ALPHA": 24,
    "IS_DARK": False,
}
_DARK = {
    "BG": "#121212",                # content background (neutral charcoal)
    "SIDE": "#0b0b0b",              # sidebar / title bar (near black)
    "BORDER": "#262626",            # subtle hairline dividers
    "CARD": "#191919",              # card / panel background
    "CARD_BORDER": "#2a2a2a",
    "CARD_HOVER": "#222222",
    "CARD_HOVER_BORDER": "#787878", # unmistakable hover rim in dark mode
    "CARD_HOVER_TITLE": "#ffffff",
    "CHIP": "#1d1d1d",
    "CHIP_BORDER": "#333333",
    "CHIP_HOVER": "#2a2a2a",
    "CHIP_HOVER_BORDER": "#6a6a6a",
    "CHIP_HOVER_FG": "#ffffff",
    "INPUT": "#191919",
    "INPUT_BORDER": "#303030",
    "FG": "#f2f2f2",
    "FG2": "#b0b0b0",
    "FG3": "#787878",
    "ACCENT": "#ededed",            # monochrome crisp off-white accent
    "ACCENT_HOVER": "#d6d6d6",
    "ACCENT_DARK": "#333333",
    "ACCENT_FG": "#121212",         # high-contrast dark text on accent pills
    "ACCENT_LINK": "#d8d8d8",
    "RED": "#e5534b",
    "DANGER_BG": "#361e1e",
    "PLACEHOLDER": "#232323",
    "BADGE": "#0d0d0d",
    "BADGE_FG": "#f2f2f2",
    "NAV_ACTIVE": "#212121",
    "NAV_INDICATOR": "#ededed",
    "SCROLL": "#3a3a3a",
    "HOVER": "#282828",
    "SHADOW": "#000000",
    "SHADOW_ALPHA": 95,
    "IS_DARK": True,
}

_THEMES = {"library": _LIBRARY, "plain": _PLAIN, "dark": _DARK}
THEME = "library"


def _normalize_theme(name):
    if name == "light":
        return "plain"
    return name if name in _THEMES else "library"


def apply_theme(name):
    """Point every colour constant at the chosen palette."""
    global THEME, BG, SIDE, BORDER, CARD, CARD_BORDER, CARD_HOVER
    global CARD_HOVER_BORDER, CARD_HOVER_TITLE, CHIP, CHIP_BORDER
    global CHIP_HOVER, CHIP_HOVER_BORDER, CHIP_HOVER_FG, INPUT
    global INPUT_BORDER, FG, FG2, FG3, ACCENT, ACCENT_HOVER, ACCENT_DARK
    global ACCENT_FG, ACCENT_LINK, RED, DANGER_BG, PLACEHOLDER, BADGE
    global BADGE_FG, NAV_ACTIVE, NAV_INDICATOR, SCROLL, HOVER
    global SHADOW, SHADOW_ALPHA, IS_DARK
    THEME = _normalize_theme(name)
    for key, value in _THEMES[THEME].items():
        globals()[key] = value


apply_theme(THEME)

FONT_NAME = "Segoe UI" if sys.platform == "win32" else "Helvetica"
FONT_SEMI = None
FONT_DISPLAY_SANS = None
FONT_DISPLAY_SERIF = None
POSTER_W = 200          # default poster width (slider-adjustable)
POSTER_RATIO = 1.45     # height = width * ratio
SIDE_W = 212            # sidebar width
NAV_W, NAV_H = 192, 38  # sidebar nav pill size

GENRES = [
    "All", "Fiction", "Fantasy", "Sci-Fi", "Drama", "Romance", "Classics",
]

# Pinned exact Z-Library category paths (verified against z-lib.gl /categories)
# so Fiction hits the top-level /category/14/Fiction shelf rather than an
# obscure subcategory.
GENRE_HREFS = {
    "Fiction": "/category/14/Fiction",
    "Fantasy": "/category/794/Fantasy",
    "Sci-Fi": "/category/34/Science-Fiction",
    "Drama": "/category/768/Drama",
    "Romance": "/category/32/Romance",
    "Classics": "/category/265/Classics",
}

CRASH_LOG_PATH = os.path.join(APP_DIR, "crash.log")


def log_crash(kind, exc_type, exc_value, exc_tb):
    """Append unhandled tracebacks to crash.log next to the exe."""
    import traceback
    try:
        ts = time.strftime("%Y-%m-%d %H:%M:%S")
        with open(CRASH_LOG_PATH, "a", encoding="utf-8") as f:
            f.write(f"\n=== {ts} [{kind}] ===\n")
            traceback.print_exception(exc_type, exc_value, exc_tb, file=f)
    except OSError:
        pass

# display scale factor (physical px per logical px); set in main() from the
# real monitor DPI so widgets and covers stay crisp on high-DPI screens
SCALE = 1.0


def px(v):
    return max(1, int(round(v * SCALE)))


# UI fonts are Tk named fonts so the Settings font-size slider can resize
# every widget in one shot. Roles: "body" (regular UI), "semi" (crisp
# semibold without faux-bold heaviness), "display" (hero page titles —
# editorial Georgia serif in Library theme, clean variable display sans in
# Plain/Dark).
_FONT_SPECS = {
    "zf8s":  (8.5, "semi"),
    "zf9":   (9,   "body"),
    "zf9b":  (9,   "semi"),
    "zf10":  (10,  "body"),
    "zf10b": (10,  "semi"),
    "zf11":  (10.5, "body"),
    "zf11b": (10.5, "semi"),
    "zf12":  (12,  "body"),
    "zf12b": (11.5, "semi"),
    "zf13b": (13,  "semi"),
    "zf14b": (14,  "semi"),
    "zf17b": (17,  "display"),
    "zf18b": (20,  "display"),
}

# live pill buttons; resized when the font scale changes
LIVE_PILLS = []


def _resolve_font_families(root):
    """Pick the sharpest installed UI, semibold, and display font families."""
    global FONT_NAME, FONT_SEMI, FONT_DISPLAY_SANS, FONT_DISPLAY_SERIF
    avail = set(tkfont.families(root))

    def pick(*candidates, fallback=None):
        for c in candidates:
            if c in avail:
                return c
        return fallback

    if sys.platform == "win32":
        FONT_NAME = pick("Segoe UI Variable Text", "Segoe UI",
                         fallback="Segoe UI")
        FONT_SEMI = pick("Segoe UI Variable Text Semibold",
                         "Segoe UI Semibold", fallback=None)
        FONT_DISPLAY_SANS = pick("Segoe UI Variable Display Semib",
                                 "Segoe UI Semibold", fallback=None)
        FONT_DISPLAY_SERIF = pick("Georgia", "Cambria", fallback=None)
    elif sys.platform == "darwin":
        # Tk's families() omits hidden dot-prefixed system fonts like
        # ".AppleSystemUIFont" (native San Francisco), so query TkDefaultFont
        # directly instead of checking membership in tkfont.families().
        sys_fam = ""
        try:
            sys_fam = tkfont.nametofont("TkDefaultFont").actual("family") or ""
        except Exception:
            pass
        FONT_NAME = sys_fam or ".AppleSystemUIFont"
        FONT_SEMI = None
        FONT_DISPLAY_SANS = None  # uses FONT_NAME with -weight bold
        FONT_DISPLAY_SERIF = pick("Georgia", "New York", "Baskerville",
                                  fallback=None)
    else:
        FONT_NAME = pick("Inter", "Cantarell", "Noto Sans", "DejaVu Sans",
                         fallback="Helvetica")
        FONT_SEMI = None
        FONT_DISPLAY_SANS = FONT_NAME
        FONT_DISPLAY_SERIF = pick("Georgia", "Noto Serif", "DejaVu Serif",
                                  fallback=None)


def _font_opts(pt, role, scale=1.0):
    size = -font_px(pt, scale)
    if role == "display":
        if THEME == "library" and FONT_DISPLAY_SERIF:
            # Classic editorial book-serif for Library headings
            return ["-family", FONT_DISPLAY_SERIF, "-size", size,
                    "-weight", "bold"]
        if FONT_DISPLAY_SANS:
            return ["-family", FONT_DISPLAY_SANS, "-size", size,
                    "-weight", "normal"]
        return ["-family", FONT_NAME, "-size", size, "-weight", "bold"]
    if role == "semi":
        if FONT_SEMI:
            return ["-family", FONT_SEMI, "-size", size, "-weight", "normal"]
        return ["-family", FONT_NAME, "-size", size, "-weight", "bold"]
    return ["-family", FONT_NAME, "-size", size, "-weight", "normal"]


def make_fonts(root, scale=1.0):
    _resolve_font_families(root)
    existing = set(tkfont.names(root))
    for name, (pt, role) in _FONT_SPECS.items():
        opts = _font_opts(pt, role, scale)
        if name in existing:
            root.tk.call("font", "configure", name, *opts)
        else:
            root.tk.call("font", "create", name, *opts)


def refresh_theme_fonts(root, scale=1.0):
    """Update named font families/weights when switching themes."""
    for name, (pt, role) in _FONT_SPECS.items():
        root.tk.call("font", "configure", name, *_font_opts(pt, role, scale))


def font_px(pt, scale=1.0):
    """Points -> physical pixels, DPI-scaled; Tk named fonts need integers."""
    return max(1, int(round(pt * 4 / 3 * SCALE * scale)))


def parse_size(s):
    m = re.match(r"([\d.,]+)\s*(B|KB|MB|GB)", str(s or ""), re.I)
    if not m:
        return None
    n = float(m.group(1).replace(",", "."))
    mult = {"B": 1, "KB": 1024, "MB": 1024 ** 2, "GB": 1024 ** 3}[m.group(2).upper()]
    return int(n * mult)


def fmt_size(n):
    if not n:
        return ""
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024:
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024.0
    return f"{n:.1f} TB"


def sanitize_filename(name):
    name = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", name).strip(" .")
    return name or "book"


def open_in_file_manager(path):
    try:
        if sys.platform == "win32":
            os.startfile(path)
        elif sys.platform == "darwin":
            subprocess.Popen(["open", path])
        else:
            subprocess.Popen(["xdg-open", path])
    except OSError as e:
        print(f"cannot open folder: {e}", file=sys.stderr)


def find_calibredb():
    """Locate Calibre's calibredb CLI across Windows, macOS, and Linux."""
    found = shutil.which("calibredb")
    if found:
        return found
    cands = []
    if sys.platform == "win32":
        cands = [
            r"C:\Program Files\Calibre2\calibredb.exe",
            r"C:\Program Files (x86)\Calibre2\calibredb.exe",
            os.path.join(os.environ.get("LOCALAPPDATA", ""),
                         "Calibre2", "calibredb.exe"),
        ]
    elif sys.platform == "darwin":
        cands = [
            "/Applications/calibre.app/Contents/MacOS/calibredb",
            os.path.expanduser(
                "~/Applications/calibre.app/Contents/MacOS/calibredb"),
        ]
    else:
        cands = ["/usr/bin/calibredb", "/usr/local/bin/calibredb"]
    for c in cands:
        if c and os.path.isfile(c):
            return c
    return None


def find_ebook_convert():
    """Locate Calibre's ebook-convert CLI (next to calibredb or on PATH)."""
    found = shutil.which("ebook-convert")
    if found:
        return found
    cdb = find_calibredb()
    if cdb:
        exe = "ebook-convert.exe" if sys.platform == "win32" else "ebook-convert"
        cand = os.path.join(os.path.dirname(cdb), exe)
        if os.path.isfile(cand):
            return cand
    return None


def default_calibre_library():
    cand = os.path.join(os.path.expanduser("~"), "Calibre Library")
    if os.path.isfile(os.path.join(cand, "metadata.db")):
        return cand
    return ""


def is_calibre_library(path):
    return bool(path and os.path.isfile(os.path.join(path, "metadata.db")))


def calibre_file_sig(path):
    try:
        st = os.stat(path)
        return f"{os.path.basename(path)}|{st.st_size}|{int(st.st_mtime)}"
    except OSError:
        return os.path.basename(path)


def _prepare_cover_jpg(cover_url="", book_path="", title="", author=""):
    """Find a cover image (disk cache from Z-Library/OpenLibrary or embedded
    EPUB cover) and write a temporary .jpg file for calibredb set_metadata.
    Caller must remove the returned path."""
    data = None
    if cover_url:
        cpath = os.path.join(
            COVER_CACHE_DIR,
            hashlib.sha1(cover_url.encode("utf-8")).hexdigest() + ".img")
        if os.path.isfile(cpath):
            try:
                with open(cpath, "rb") as f:
                    data = f.read()
            except OSError:
                data = None
    if not data and book_path and book_path.lower().endswith(".epub"):
        data = epub_cover(book_path)
    if not data and title:
        ck = f"ol:{title.strip().lower()}|{(author or '').strip().lower()}"
        cpath = os.path.join(
            COVER_CACHE_DIR,
            hashlib.sha1(ck.encode("utf-8")).hexdigest() + ".img")
        if os.path.isfile(cpath):
            try:
                with open(cpath, "rb") as f:
                    data = f.read()
            except OSError:
                data = None
    if not data or len(data) < 512:
        return None
    try:
        img = Image.open(io.BytesIO(data)).convert("RGB")
        fd, tmp_jpg = tempfile.mkstemp(prefix="zlib_cov_", suffix=".jpg")
        os.close(fd)
        img.save(tmp_jpg, format="JPEG", quality=90)
        return tmp_jpg
    except Exception:
        return None


def _apply_calibre_metadata(cdb, target_dir, book_id, meta, kwargs):
    """Apply rich metadata & cover poster to a newly added Calibre book ID."""
    if not meta or not book_id:
        return
    tmp_jpg = _prepare_cover_jpg(
        cover_url=meta.get("cover", ""),
        book_path=meta.get("path", ""),
        title=meta.get("title", ""),
        author=meta.get("author", ""))
    try:
        cmd = [cdb, "set_metadata", "--with-library", target_dir, str(book_id)]
        added_field = False
        if meta.get("title"):
            cmd += ["--field", f"title:{meta['title']}"]
            added_field = True
        if meta.get("author"):
            cmd += ["--field", f"authors:{meta['author']}"]
            added_field = True
        if meta.get("publisher"):
            cmd += ["--field", f"publisher:{meta['publisher']}"]
            added_field = True
        if meta.get("description"):
            cmd += ["--field", f"comments:{meta['description'][:4000]}"]
            added_field = True
        yr = re.search(r"\b(\d{4})\b", str(meta.get("year") or ""))
        if yr:
            cmd += ["--field", f"pubdate:{yr.group(1)}-01-01"]
            added_field = True
        if tmp_jpg:
            cmd += ["--field", f"cover:{tmp_jpg}"]
            added_field = True
        if added_field:
            subprocess.run(cmd, **kwargs)
    except Exception:
        pass
    finally:
        if tmp_jpg:
            try:
                os.remove(tmp_jpg)
            except OSError:
                pass


def add_books_to_calibre(book_paths, target_dir, meta_map=None):
    """Import one or more books into Calibre.
    - If target_dir contains metadata.db, calls `calibredb add --with-library
      --automerge ignore` and applies metadata/cover when available.
    - Otherwise treats target_dir as a Calibre Auto-add folder and copies each
      file there (which works even while the Calibre desktop app is open).
    Returns (ok, message, synced_paths)."""
    paths = [p for p in (book_paths or []) if p and os.path.isfile(p)]
    if not paths:
        return True, "nothing to sync", []
    if not target_dir:
        return False, "No Calibre folder configured", []
    meta_map = meta_map or {}
    if is_calibre_library(target_dir):
        cdb = find_calibredb()
        if not cdb:
            return False, ("calibredb not found — install Calibre or choose "
                           "a Calibre Auto-add folder"), []
        kwargs = {"capture_output": True, "text": True, "timeout": 180}
        if sys.platform == "win32":
            kwargs["creationflags"] = getattr(
                subprocess, "CREATE_NO_WINDOW", 0x08000000)
        # If we have per-book metadata (single download), pass --title/--authors
        # directly on add and then apply cover/publisher/description via set_metadata.
        if len(paths) == 1 and paths[0] in meta_map:
            m = meta_map[paths[0]] or {}
            cmd = [cdb, "add", "--with-library", target_dir,
                   "--automerge", "ignore"]
            if m.get("title"):
                cmd += ["--title", m["title"]]
            if m.get("author"):
                cmd += ["--authors", m["author"]]
            if m.get("isbn"):
                cmd += ["--isbn", m["isbn"]]
            cmd.append(paths[0])
        else:
            cmd = [cdb, "add", "--with-library", target_dir,
                   "--automerge", "ignore", *paths]
        try:
            res = subprocess.run(cmd, **kwargs)
        except Exception as e:
            return False, f"Calibre error: {e}", []
        if res.returncode == 0:
            ids = re.findall(r"Added book ids:\s*([\d,\s]+)",
                             (res.stdout or "") + "\n" + (res.stderr or ""))
            if ids:
                added_ids = [x.strip() for x in ids[-1].split(",")
                             if x.strip().isdigit()]
                if len(added_ids) == 1 and len(paths) == 1 and paths[0] in meta_map:
                    _apply_calibre_metadata(
                        cdb, target_dir, added_ids[0], meta_map[paths[0]],
                        kwargs)
                elif len(added_ids) == len(paths):
                    for bid, p in zip(added_ids, paths):
                        if p in meta_map:
                            _apply_calibre_metadata(
                                cdb, target_dir, bid, meta_map[p], kwargs)
            # If the user downloaded directly into their Calibre Library root,
            # remove the loose file so it doesn't appear as a duplicate next to
            # Calibre's managed Author/Title (id)/ copy.
            lib_abs = os.path.normcase(os.path.abspath(target_dir))
            for p in paths:
                if os.path.normcase(os.path.dirname(os.path.abspath(p))) == lib_abs:
                    try:
                        os.remove(p)
                    except OSError:
                        pass
            n = len(paths)
            return True, (
                "added to Calibre library" if n == 1
                else f"synced {n} books to Calibre library"), paths
        err = (res.stderr or res.stdout or "").strip()
        low = err.lower()
        if "another calibre" in low or "running" in low or "locked" in low:
            return False, ("Calibre is open — close Calibre or use a "
                           "Calibre Auto-add folder"), []
        first = next((ln.strip() for ln in err.splitlines() if ln.strip()),
                     "Calibre import failed")
        return False, first[:110], []
    synced = []
    try:
        os.makedirs(target_dir, exist_ok=True)
        for p in paths:
            dest = os.path.join(target_dir, os.path.basename(p))
            if os.path.abspath(p) != os.path.abspath(dest):
                shutil.copyfile(p, dest)
            synced.append(p)
        n = len(synced)
        return True, (
            "copied to Calibre auto-add folder" if n == 1
            else f"copied {n} books to Calibre auto-add folder"), synced
    except OSError as e:
        return False, f"Calibre copy failed: {e}", synced


def add_book_to_calibre(book_path, target_dir):
    ok, msg, _ = add_books_to_calibre([book_path], target_dir)
    return ok, msg



# ---------------------------------------------------------------- parsing

CARD_RE = re.compile(r"<z-bookcard\b([^>]*)>(.*?)</z-bookcard>", re.S)
ATTR_RE = re.compile(r'([A-Za-z_][\w-]*)\s*=\s*"([^"]*)"')
COVER_SRC_RE = re.compile(r'<img[^>]+(?:data-)?src="([^"]+)"')
MASONRY_RE = re.compile(r'<z-masonry source="recommend"[^>]*>(.*?)</z-masonry>', re.S)
REC_ANCHOR_RE = re.compile(r'<a href="(/book/[^"]+)"[^>]*>(.*?)</a>', re.S)
DL_BUTTON_RE = zlib_anon.DL_BUTTON_RE if zlib_anon else re.compile(
    r'<a[^>]*class="[^"]*dlButton[^"]*"[^>]*href="(/dl/[^"]+)"[^>]*>.*?'
    r'book-property__extension">([^<]+)</span>\s*,\s*([^<]*?MB|[^<]*?KB|[^<]*?GB)',
    re.S)


_CJK_RE = re.compile(r"[\u3000-\u303f\u3040-\u30ff\u3400-\u4dbf"
                     r"\u4e00-\u9fff\uf900-\ufaff\uac00-\ud7af]")


def _is_cjk(s):
    return bool(_CJK_RE.search(s or ""))


def is_english(b):
    """Keep only English books: trust the card's language attribute when
    present, else reject CJK titles (Chinese/Japanese/Korean)."""
    lang = (b.get("language") or "").lower()
    if lang:
        return lang.startswith("english")
    return not _is_cjk(b.get("title")) and not _is_cjk(b.get("author"))


def parse_search_cards(page, ext_filter=None, english_only=True):
    books = []
    for raw, inner in CARD_RE.findall(page):
        attrs = dict(ATTR_RE.findall(raw))
        if not attrs.get("href"):
            continue
        title_m = re.search(r'<div slot="title">(.*?)</div>', inner, re.S)
        author_m = re.search(r'<div slot="author">(.*?)</div>', inner, re.S)
        cover_m = COVER_SRC_RE.search(inner)
        books.append({
            "id": attrs.get("id", ""),
            "href": attrs.get("href", ""),
            "title": html.unescape(title_m.group(1)).strip() if title_m else "",
            "author": html.unescape(author_m.group(1)).strip() if author_m else "",
            "language": attrs.get("language", ""),
            "year": attrs.get("year", ""),
            "extension": attrs.get("extension", ""),
            "filesize": attrs.get("filesize", ""),
            "rating": attrs.get("rating", ""),
            "cover": cover_m.group(1) if cover_m else "",
            "deleted": attrs.get("deleted", "0") == "1",
        })
    want_ext = (ext_filter or "").strip().lower()
    if want_ext in ("", "all"):
        want_ext = ""
    return [
        b for b in books
        if not b["deleted"]
        and (not english_only or is_english(b))
        and (not want_ext or not b.get("extension")
             or b["extension"].lower() == want_ext)
    ]


def parse_masonry_books(block):
    """Parse <a href><z-cover author title><img src> blocks (used by the
    'most popular' and 'recommend' sections)."""
    out = []
    for href, inner in REC_ANCHOR_RE.findall(block):
        au = re.search(r'author="([^"]*)"', inner)
        ti = re.search(r'title="([^"]*)"', inner)
        co = re.search(r'<img[^>]+src="([^"]+)"', inner)
        out.append({
            "href": href,
            "title": html.unescape(ti.group(1)) if ti else "",
            "author": html.unescape(au.group(1)) if au else "",
            "cover": co.group(1) if co else "",
            "language": "", "year": "", "extension": "", "filesize": "",
            "rating": "",
        })
    return out


def _strip_braces(s):
    return (s or "").strip().strip("{}").strip()


def clean_description(raw):
    """Clean Z-Library descriptions: unescape double-encoded HTML entities
    (&lt;p&gt;, &#039;, &amp;), convert block/break tags to newlines, strip
    remaining tags, and normalize whitespace."""
    if not raw:
        return ""
    s = str(raw)
    for _ in range(2):
        unesc = html.unescape(s)
        if unesc == s:
            break
        s = unesc
    s = re.sub(r"<\s*br\s*/?\s*>", "\n", s, flags=re.I)
    s = re.sub(r"<\s*li[^>]*>", "\n• ", s, flags=re.I)
    s = re.sub(r"</\s*(p|div|h[1-6]|li|ul|ol|blockquote)\s*>", "\n\n",
               s, flags=re.I)
    s = re.sub(r"<[^>]+>", "", s)
    s = html.unescape(s)
    s = s.replace("\r\n", "\n").replace("\r", "\n").replace("\xa0", " ")
    s = re.sub(r"(?<=\w)--(?=\w)", " — ", s)
    s = re.sub(r"[ \t]+\n", "\n", s)
    s = re.sub(r"\n{3,}", "\n\n", s)
    return s.strip()


def _is_english_lang(lang):
    l = (lang or "").strip().lower()
    return not l or l.startswith("english") or l == "en"


def parse_book_page(page, fallback=None):
    """Parse a Z-Library book page: metadata (JSON-LD), download formats,
    and the "You may be interested in" recommendations."""
    fallback = fallback or {}
    info = {
        "title": fallback.get("title", ""),
        "author": fallback.get("author", ""),
        "description": "",
        "publisher": "",
        "isbn": "",
        "year": fallback.get("year", ""),
        "language": fallback.get("language", ""),
        "pages": "",
        "cover": "",
        "formats": [],
        "related": [],
    }
    i = page.find('"@type":"Book"')
    if i >= 0:
        j = page.rfind("<script", 0, i)
        k = page.find("</script>", i)
        if j >= 0 and k > i:
            block = page[j:k]
            b, e = block.find("{"), block.rfind("}")
            if 0 <= b < e:
                try:
                    d = json.loads(block[b:e + 1])
                    info["title"] = html.unescape(str(d.get("name") or info["title"])).strip()
                    info["description"] = clean_description(d.get("description") or "")
                    pub = d.get("publisher")
                    if isinstance(pub, dict):
                        info["publisher"] = html.unescape(str(pub.get("name", ""))).strip()
                    elif isinstance(pub, str):
                        info["publisher"] = html.unescape(pub).strip()
                    authors = d.get("author") or []
                    if isinstance(authors, dict):
                        authors = [authors]
                    names = [html.unescape(_strip_braces(a.get("name", "")))
                             for a in authors if isinstance(a, dict)]
                    if any(names):
                        info["author"] = ", ".join(n for n in names if n)
                    info["isbn"] = str(d.get("isbn") or "")
                    info["year"] = str(d.get("datePublished") or info["year"])
                    lang = d.get("inLanguage")
                    if isinstance(lang, dict):
                        lang = lang.get("name", "")
                    if lang:
                        info["language"] = str(lang)
                    pages = d.get("numberOfPages")
                    if pages:
                        info["pages"] = str(pages)
                    info["cover"] = d.get("image") or ""
                except (json.JSONDecodeError, AttributeError, TypeError):
                    pass
    for href, ext, size in DL_BUTTON_RE.findall(page):
        info["formats"].append({"dl": href, "extension": ext.strip(),
                                "size": size.strip()})
    m = MASONRY_RE.search(page)
    if m:
        info["related"] = parse_masonry_books(m.group(1))
    if not info["cover"]:
        m = re.search(r'<img src="(https://[^"]*covers300[^"]*)"', page)
        if m:
            info["cover"] = m.group(1)
    return info


def _fmt_rating_count(n):
    try:
        n = int(n or 0)
    except (ValueError, TypeError):
        return ""
    if n >= 1_000_000:
        return f"{n / 1_000_000:.1f}M"
    if n >= 1_000:
        return f"{n / 1_000:.0f}K" if n >= 10_000 else f"{n / 1_000:.1f}K"
    return str(n) if n > 0 else ""


def fetch_goodreads_rating(title, author=""):
    """Fetch (avg_rating_str, ratings_count) from Goodreads public autocomplete
    JSON, filtering out book summaries and picking the real edition."""
    raw_t = (title or "").strip()
    if not raw_t:
        return "", 0
    short_t = re.sub(r"\s*[\(\[].*?[\)\]]", "", raw_t)
    short_t = re.split(r"\s*[:—–]\s*", short_t, maxsplit=1)[0].strip() or raw_t
    prim_a = re.split(r"[;,]", (author or "").strip())[0].strip()
    t_low = short_t.lower()
    a_low = prim_a.lower()
    want_summary = "summary" in t_low or "study guide" in t_low

    queries = []
    if prim_a:
        queries.append(f"{short_t} {prim_a}")
    queries.append(short_t)

    for q in queries:
        url = ("https://www.goodreads.com/book/auto_complete?format=json&q="
               + urllib.parse.quote(q))
        try:
            req = urllib.request.Request(
                url, headers={"User-Agent": UA,
                              "Accept-Language": "en-US,en;q=0.9"})
            with urllib.request.urlopen(req, timeout=8) as resp:
                arr = json.loads(resp.read().decode("utf-8", "replace"))
        except Exception:
            continue
        if not isinstance(arr, list) or not arr:
            continue
        scored = []
        for item in arr:
            if not isinstance(item, dict):
                continue
            it_title = str(item.get("title") or "").strip()
            it_low = it_title.lower()
            if not want_summary and (
                it_low.startswith("summary") or "study guide" in it_low
                or "workbook for" in it_low
            ):
                continue
            avg = str(item.get("avgRating") or "").strip()
            try:
                avg_f = float(avg)
            except ValueError:
                continue
            if avg_f <= 0:
                continue
            cnt = int(item.get("ratingsCount") or 0)
            it_auth = str((item.get("author") or {}).get("name") or "").lower()
            score = 0
            if t_low in it_low:
                score += 4
            if a_low and a_low in it_auth:
                score += 4
            scored.append((score, cnt, f"{avg_f:.2f}", cnt))
        if scored:
            scored.sort(key=lambda x: (x[0], x[1]), reverse=True)
            _, _, avg_str, cnt = scored[0]
            return avg_str, cnt
    return "", 0


def fetch_openlibrary_meta(info, title, author="", need_cover=False):
    """Populate missing description, year, publisher, isbn, pages (and
    optionally cover) from the free Open Library API. Tries cleaned title
    first and keeps checking queries/candidates until a description is found."""
    raw_title = (title or "").strip()
    if not raw_title:
        return info
    short_title = re.sub(r"\s*[\(\[].*?[\)\]]", "", raw_title)
    short_title = re.split(r"\s*[:—–]\s*", short_title, maxsplit=1)[0].strip() or raw_title
    primary_author = re.split(r"[;,]", (author or "").strip())[0].strip()
    t_low = short_title.lower()
    a_low = primary_author.lower()

    def ol_lookup(params):
        qurl = "https://openlibrary.org/search.json?" + \
            urllib.parse.urlencode(params)
        raw_obj = _https_get_keepalive(qurl, timeout=12)
        obj = json.loads(raw_obj.decode("utf-8", "replace"))
        return obj.get("docs") or []

    # Try cleaned short_title first so series tags like "(Harry Potter #1)"
    # don't match an obscure stub edition and short-circuit the loop.
    queries = []
    if primary_author:
        queries.append({"title": short_title, "author": primary_author, "limit": 5})
    queries.append({"q": f"{short_title} {primary_author}".strip(), "limit": 5})
    if short_title != raw_title and primary_author:
        queries.append({"title": raw_title, "author": primary_author, "limit": 5})

    seen_wkeys = set()
    for qp in queries:
        try:
            docs = ol_lookup(qp)
        except Exception:
            continue
        if not docs:
            continue
        # Rank docs so exact title+author matches are checked first
        def _doc_score(d):
            dt = str(d.get("title") or "").lower()
            da = " ".join(str(x) for x in (d.get("author_name") or [])).lower()
            return (
                (5 if dt == t_low else (3 if t_low in dt else 0))
                + (4 if a_low and a_low in da else 0)
                + (1 if d.get("cover_i") else 0)
            )
        docs = sorted(docs, key=_doc_score, reverse=True)
        for d in docs[:5]:
            if not info.get("author") and d.get("author_name"):
                info["author"] = ", ".join(str(a) for a in d["author_name"][:2])
            if not info.get("year") and d.get("first_publish_year"):
                info["year"] = str(d["first_publish_year"])
            if not info.get("publisher") and d.get("publisher"):
                info["publisher"] = str(d["publisher"][0])
            if not info.get("isbn") and d.get("isbn"):
                info["isbn"] = str(d["isbn"][0])
            if not info.get("pages") and d.get("number_of_pages_median"):
                info["pages"] = str(d["number_of_pages_median"])
            if need_cover and not info.get("cover") and d.get("cover_i"):
                info["cover"] = f"https://covers.openlibrary.org/b/id/{d['cover_i']}-M.jpg"
            wkey = d.get("key")
            if not info.get("description") and wkey and wkey not in seen_wkeys:
                seen_wkeys.add(wkey)
                try:
                    wurl = f"https://openlibrary.org{wkey}.json"
                    raw_w = _https_get_keepalive(wurl, timeout=10)
                    wobj = json.loads(raw_w.decode("utf-8", "replace"))
                    desc = wobj.get("description")
                    if isinstance(desc, dict):
                        desc = desc.get("value", "")
                    if isinstance(desc, str) and desc.strip():
                        info["description"] = clean_description(desc)
                except Exception:
                    continue
            if info.get("description"):
                return info
    return info


def fetch_google_books_meta(info, title, author=""):
    """Fallback to the free keyless Google Books API when Open Library lacks
    a book description."""
    raw_title = (title or "").strip()
    if not raw_title or info.get("description"):
        return info
    short_title = re.sub(r"\s*[\(\[].*?[\)\]]", "", raw_title)
    short_title = re.split(r"\s*[:—–]\s*", short_title, maxsplit=1)[0].strip() or raw_title
    primary_author = re.split(r"[;,]", (author or "").strip())[0].strip()
    t_low = short_title.lower()
    a_low = primary_author.lower()
    q = f"intitle:{short_title}"
    if primary_author:
        q += f" inauthor:{primary_author}"
    try:
        url = ("https://www.googleapis.com/books/v1/volumes?"
               + urllib.parse.urlencode({"q": q, "maxResults": 5, "langRestrict": "en"}))
        raw = _https_get_keepalive(url, timeout=10)
        obj = json.loads(raw.decode("utf-8", "replace"))
        items = obj.get("items") or []
        best = []
        for it in items:
            vi = (it or {}).get("volumeInfo") or {}
            desc = (vi.get("description") or "").strip()
            if not desc:
                continue
            vt = str(vi.get("title") or "").lower()
            va = " ".join(str(x) for x in (vi.get("authors") or [])).lower()
            sc = (
                (5 if vt == t_low else (3 if t_low in vt else 0))
                + (4 if a_low and a_low in va else 0)
                + (1 if len(desc) >= 80 else 0)
            )
            best.append((sc, vi))
        if best:
            best.sort(key=lambda x: x[0], reverse=True)
            vi = best[0][1]
            info["description"] = clean_description(vi["description"])
            if not info.get("publisher") and vi.get("publisher"):
                info["publisher"] = str(vi["publisher"])
            if not info.get("pages") and vi.get("pageCount"):
                info["pages"] = str(vi["pageCount"])
            if not info.get("year") and vi.get("publishedDate"):
                m = re.match(r"(\d{4})", str(vi["publishedDate"]))
                if m:
                    info["year"] = m.group(1)
            if not info.get("isbn"):
                for ident in (vi.get("industryIdentifiers") or []):
                    if ident.get("identifier"):
                        info["isbn"] = str(ident["identifier"])
                        break
    except Exception:
        pass
    return info


# ------------------------------------------------- e-book file metadata

def epub_full_meta(path):
    """Extract extended OPF metadata (title, author, description, publisher,
    isbn, year, language) from an EPUB archive."""
    info = {
        "title": "", "author": "", "description": "", "publisher": "",
        "isbn": "", "year": "", "language": "", "pages": "",
        "cover": "", "formats": [], "related": [],
    }
    try:
        with zipfile.ZipFile(path) as zf:
            names = zf.namelist()
            cont = next((n for n in names if n.lower().endswith("container.xml")), None)
            if not cont:
                return info
            xml = zf.read(cont).decode("utf-8", "replace")
            m = re.search(r'full-path="([^"]+)"', xml)
            if not m or m.group(1) not in names:
                return info
            opf = zf.read(m.group(1)).decode("utf-8", "replace")

            def grab(tag):
                mm = re.search(rf"<dc:{tag}[^>]*>(.*?)</dc:{tag}>", opf, re.S | re.I)
                return clean_description(mm.group(1)) if mm else ""

            info["title"] = grab("title")
            info["author"] = grab("creator")
            info["description"] = grab("description")
            info["publisher"] = grab("publisher")
            info["language"] = grab("language")
            dt = grab("date")
            ym = re.search(r"(\d{4})", dt)
            info["year"] = ym.group(1) if ym else dt
            im = re.search(r"(97[89][\d-]{10,16}|\b\d{9}[\dXx]\b)",
                           re.sub(r"<[^>]+>", " ",
                                  " ".join(re.findall(
                                      r"<dc:identifier[^>]*>(.*?)</dc:identifier>",
                                      opf, re.S | re.I))))
            if im:
                info["isbn"] = im.group(1)
    except Exception:
        pass
    return info


def epub_cover(path):
    """Extract embedded cover image bytes from an EPUB archive, if present."""
    try:
        with zipfile.ZipFile(path) as zf:
            names = zf.namelist()
            name_map = {n.lower(): n for n in names}
            cont = next((n for n in names if n.lower().endswith("container.xml")), None)
            opf_path = None
            cover_href = None
            if cont:
                xml = zf.read(cont).decode("utf-8", "replace")
                m = re.search(r'full-path="([^"]+)"', xml)
                if m:
                    opf_path = m.group(1)
            if opf_path and opf_path in names:
                opf_dir = os.path.dirname(opf_path).replace("\\", "/")
                opf = zf.read(opf_path).decode("utf-8", "replace")
                # EPUB 3: <item properties="cover-image" href="...">
                m = re.search(
                    r'<item[^>]*properties="[^"]*cover-image[^"]*"[^>]*href="([^"]+)"',
                    opf, re.I)
                if not m:
                    m = re.search(
                        r'<item[^>]*href="([^"]+)"[^>]*properties="[^"]*cover-image[^"]*"',
                        opf, re.I)
                # EPUB 2: <meta name="cover" content="id"> -> <item id="id" href="...">
                if not m:
                    mc = re.search(r'<meta[^>]*name="cover"[^>]*content="([^"]+)"', opf, re.I)
                    if not mc:
                        mc = re.search(r'<meta[^>]*content="([^"]+)"[^>]*name="cover"', opf, re.I)
                    if mc:
                        cid = re.escape(mc.group(1))
                        m = re.search(rf'<item[^>]*id="{cid}"[^>]*href="([^"]+)"', opf, re.I)
                        if not m:
                            m = re.search(rf'<item[^>]*href="([^"]+)"[^>]*id="{cid}"', opf, re.I)
                if m:
                    raw_href = urllib.parse.unquote(html.unescape(m.group(1)))
                    cover_href = f"{opf_dir}/{raw_href}".lstrip("/") if opf_dir else raw_href
                    cover_href = cover_href.replace("\\", "/")
            if cover_href:
                # Normalize simple ../ segments
                parts = []
                for p in cover_href.split("/"):
                    if p == "..":
                        if parts:
                            parts.pop()
                    elif p and p != ".":
                        parts.append(p)
                norm = "/".join(parts)
                cand = norm if norm in names else name_map.get(norm.lower())
                if cand:
                    return zf.read(cand)
            # Fallback: look for any image named cover.* inside the archive
            for n in names:
                base = os.path.basename(n).lower()
                if base.startswith("cover") and base.endswith((".jpg", ".jpeg", ".png", ".webp")):
                    return zf.read(n)
    except Exception:
        pass
    return None


def epub_with_cover(epub_path, cover_bytes):
    """Return bytes of epub_path with its cover image replaced (or injected)
    using cover_bytes (normalized to RGB JPEG). Falls back to original file
    bytes on any error so sending never breaks."""
    try:
        with Image.open(io.BytesIO(cover_bytes)) as im:
            rgb = im.convert("RGB")
            if rgb.height > 1200:
                rgb.thumbnail((900, 1200), Image.LANCZOS)
            jbuf = io.BytesIO()
            rgb.save(jbuf, format="JPEG", quality=90, optimize=True)
            jpg_bytes = jbuf.getvalue()
    except Exception:
        jpg_bytes = cover_bytes

    try:
        with zipfile.ZipFile(epub_path, "r") as zin:
            names = zin.namelist()
            opf_path = None
            cont = next((n for n in names if n.endswith("container.xml")), None)
            if cont:
                cm = re.search(r'full-path="([^"]+)"',
                               zin.read(cont).decode("utf-8", "replace"))
                if cm:
                    opf_path = cm.group(1)
            if not opf_path or opf_path not in names:
                opf_path = next((n for n in names if n.endswith(".opf")), None)

            cover_entry = None
            cover_item_id = None
            opf_text = None
            opf_dir = os.path.dirname(opf_path) if opf_path else ""

            if opf_path and opf_path in names:
                opf_text = zin.read(opf_path).decode("utf-8", "replace")
                items_xml = re.findall(r"<item\b[^>]+>", opf_text, re.I)
                # 1. EPUB 3 properties="cover-image"
                for it in items_xml:
                    if re.search(r'properties="[^"]*cover-image[^"]*"', it, re.I):
                        hm = re.search(r'href="([^"]+)"', it, re.I)
                        idm = re.search(r'id="([^"]+)"', it, re.I)
                        if hm:
                            href = urllib.parse.unquote(hm.group(1))
                            cover_entry = (f"{opf_dir}/{href}" if opf_dir else href).lstrip("/")
                            cover_item_id = idm.group(1) if idm else None
                            break
                # 2. EPUB 2 <meta name="cover" content="id">
                if not cover_entry:
                    mc = re.search(r'<meta[^>]*name="cover"[^>]*content="([^"]+)"', opf_text, re.I)
                    if not mc:
                        mc = re.search(r'<meta[^>]*content="([^"]+)"[^>]*name="cover"', opf_text, re.I)
                    if mc:
                        cid = mc.group(1)
                        for it in items_xml:
                            if re.search(rf'id="{re.escape(cid)}"', it, re.I):
                                hm = re.search(r'href="([^"]+)"', it, re.I)
                                if hm:
                                    href = urllib.parse.unquote(hm.group(1))
                                    cover_entry = (f"{opf_dir}/{href}" if opf_dir else href).lstrip("/")
                                    cover_item_id = cid
                                    break
                # Normalize cover_entry against actual archive names
                if cover_entry and cover_entry not in names:
                    cover_entry = next(
                        (n for n in names if n.lower() == cover_entry.lower()
                         or n.lower().endswith("/" + os.path.basename(cover_entry).lower())),
                        None)
            # 3. Fallback: cover.* image file inside archive
            if not cover_entry:
                for n in names:
                    base = os.path.basename(n).lower()
                    if base.startswith("cover") and base.endswith((".jpg", ".jpeg", ".png", ".webp")):
                        cover_entry = n
                        break

            # Prepare updated OPF: ensure media-type="image/jpeg", EPUB 3
            # properties="cover-image", and matching EPUB 2 <meta name="cover">
            # so both Kobo and Amazon Send-to-Kindle always pick up the cover
            # (even if the publisher's OPF had mismatched cover IDs).
            inject_entry = None
            new_opf = opf_text
            if cover_entry and new_opf:
                # Find the manifest item matching cover_entry if we fell back to Step 3
                if not cover_item_id:
                    rel_cov = (cover_entry[len(opf_dir) + 1:]
                               if opf_dir and cover_entry.lower().startswith(opf_dir.lower() + "/")
                               else cover_entry)
                    for it in re.findall(r"<item\b[^>]+>", new_opf, re.I):
                        hm = re.search(r'href="([^"]+)"', it, re.I)
                        idm = re.search(r'id="([^"]+)"', it, re.I)
                        if hm and idm and urllib.parse.unquote(hm.group(1)).lower() == rel_cov.lower():
                            cover_item_id = idm.group(1)
                            break
                if cover_item_id:
                    def _fix_item(m):
                        tag = m.group(0)
                        if re.search(rf'id="{re.escape(cover_item_id)}"', tag, re.I):
                            tag = re.sub(r'media-type="[^"]+"',
                                         'media-type="image/jpeg"', tag, flags=re.I)
                            if not re.search(r'properties="[^"]*cover-image', tag, re.I):
                                if re.search(r'properties="([^"]*)"', tag, re.I):
                                    tag = re.sub(r'properties="([^"]*)"',
                                                 r'properties="\1 cover-image"', tag, flags=re.I)
                                else:
                                    if tag.rstrip().endswith("/>"):
                                        tag = re.sub(
                                            r"\s*/>\s*$",
                                            ' properties="cover-image"/>', tag)
                                    else:
                                        tag = re.sub(
                                            r"\s*>\s*$",
                                            ' properties="cover-image">', tag)
                        return tag
                    new_opf = re.sub(r"<item\b[^>]+>", _fix_item, new_opf, flags=re.I)
                    # Fix or add EPUB 2 <meta name="cover" content="..."/>
                    if re.search(r'<meta[^>]*name="cover"[^>]*>', new_opf, re.I):
                        new_opf = re.sub(
                            r'<meta[^>]*name="cover"[^>]*>',
                            f'<meta name="cover" content="{cover_item_id}"/>',
                            new_opf, count=1, flags=re.I)
                    else:
                        new_opf = re.sub(
                            r"</metadata>",
                            f'  <meta name="cover" content="{cover_item_id}"/>\n</metadata>',
                            new_opf, count=1, flags=re.I)
            elif not cover_entry and new_opf and opf_path:
                inject_entry = (f"{opf_dir}/custom_cover.jpg" if opf_dir else "custom_cover.jpg").lstrip("/")
                new_opf = re.sub(
                    r"</metadata>",
                    '  <meta name="cover" content="custom-cover-img"/>\n</metadata>',
                    new_opf, count=1, flags=re.I)
                new_opf = re.sub(
                    r"</manifest>",
                    '  <item id="custom-cover-img" href="custom_cover.jpg" media-type="image/jpeg" properties="cover-image"/>\n</manifest>',
                    new_opf, count=1, flags=re.I)

            out = io.BytesIO()
            with zipfile.ZipFile(out, "w", compression=zipfile.ZIP_DEFLATED) as zout:
                # EPUB spec requires mimetype first and uncompressed
                if "mimetype" in names:
                    zout.writestr("mimetype", zin.read("mimetype"),
                                  compress_type=zipfile.ZIP_STORED)
                for info in zin.infolist():
                    if info.filename == "mimetype":
                        continue
                    if cover_entry and info.filename == cover_entry:
                        zout.writestr(info.filename, jpg_bytes,
                                      compress_type=zipfile.ZIP_DEFLATED)
                    elif opf_path and info.filename == opf_path and new_opf is not None:
                        zout.writestr(info.filename, new_opf.encode("utf-8"),
                                      compress_type=zipfile.ZIP_DEFLATED)
                    else:
                        zout.writestr(info, zin.read(info.filename))
                if inject_entry:
                    zout.writestr(inject_entry, jpg_bytes,
                                  compress_type=zipfile.ZIP_DEFLATED)
            return out.getvalue()
    except Exception:
        with open(epub_path, "rb") as f:
            return f.read()


def epub_meta(path):
    try:
        with zipfile.ZipFile(path) as zf:
            names = zf.namelist()
            cont = next((n for n in names if n.endswith("container.xml")), None)
            if not cont:
                return None, None
            xml = zf.read(cont).decode("utf-8", "replace")
            m = re.search(r'full-path="([^"]+)"', xml)
            if not m:
                return None, None
            opf = zf.read(m.group(1)).decode("utf-8", "replace")
            t = re.search(r"<dc:title[^>]*>(.*?)</dc:title>", opf, re.S)
            a = re.search(r"<dc:creator[^>]*>(.*?)</dc:creator>", opf, re.S)

            def clean(s):
                return html.unescape(re.sub(r"<[^>]+>", "", s)).strip() if s else None
            return clean(t.group(1)) if t else None, clean(a.group(1)) if a else None
    except (OSError, zipfile.BadZipFile, KeyError, UnicodeDecodeError):
        return None, None


_EXTH_TEXT_TYPES = {100, 101, 103, 105, 113, 500, 501, 503, 504, 524}


def _mobi_is_dictionary(r0, exth=None):
    """Detect Kindle/MOBI dictionaries structurally from Record 0:
    EXTH 501 == DICT or MOBI dictionary input/output language fields."""
    if exth and (exth.get(501) or "").strip().upper() == "DICT":
        return True
    mi = r0.find(b"MOBI")
    if mi >= 16 and mi + 88 <= len(r0):
        in_lang, out_lang = struct.unpack(">II", r0[mi + 80:mi + 88])
        if in_lang != 0 and out_lang != 0:
            return True
    return False


def _mobi_read_exth(data):
    """Parse EXTH text + cover-offset records from a MOBI/AZW/AZW3 header."""
    i = data.find(b"EXTH")
    if i < 0 or i + 12 > len(data):
        return {}, None
    length, count = struct.unpack(">II", data[i + 4:i + 12])
    if not (0 < count < 300 and 12 <= length <= len(data) - i):
        return {}, None
    p, end = i + 12, i + length
    out = {}
    cover_off = None
    for _ in range(count):
        if p + 8 > end:
            break
        rtype, rlen = struct.unpack(">II", data[p:p + 8])
        if rlen < 8 or p + rlen > end:
            break
        payload = data[p + 8:p + rlen]
        if rtype in _EXTH_TEXT_TYPES and rtype not in out:
            val = payload.rstrip(b"\x00").decode("utf-8", "replace").strip()
            if val:
                out[rtype] = val
        elif rtype == 201 and rlen == 12 and cover_off is None:
            cover_off = struct.unpack(">I", payload)[0]
        p += rlen
    return out, cover_off


def mobi_meta(path):
    """Fast title/author extraction from MOBI/AZW/AZW3: seeks directly to
    Record 0 using the PalmDB header (works even for huge files whose Record 0
    starts past 64 KB). Returns ('__SKIP__', None) for Kindle dictionaries."""
    try:
        with open(path, "rb") as f:
            hdr = f.read(86)
            if len(hdr) < 82:
                return None, None
            rec0_off = struct.unpack(">I", hdr[78:82])[0]
            if rec0_off < 78:
                return None, None
            f.seek(rec0_off)
            r0 = f.read(32 * 1024)
        out, _ = _mobi_read_exth(r0)
        if _mobi_is_dictionary(r0, out):
            return "__SKIP__", None
        title = out.get(503) or out.get(500)
        author = out.get(100)
        # Fallback: MOBI header full_name inside Record 0
        if not title:
            mi = r0.find(b"MOBI")
            if mi >= 16 and mi + 92 <= len(r0):
                rec0 = mi - 16
                fn_off, fn_len = struct.unpack(">II", r0[mi + 68:mi + 76])
                if 0 < fn_len < 512 and rec0 + fn_off + fn_len <= len(r0):
                    cand = r0[rec0 + fn_off:rec0 + fn_off + fn_len] \
                        .rstrip(b"\x00").decode("utf-8", "replace").strip()
                    if cand:
                        title = cand
        # Fallback: 32-byte PalmDB database name at byte 0
        if not title and len(hdr) >= 32:
            pdb_name = hdr[:32].split(b"\x00", 1)[0] \
                .decode("utf-8", "replace").replace("_", " ").strip()
            if pdb_name and not re.fullmatch(r"[0-9A-Fa-f_-]{6,}", pdb_name):
                title = pdb_name
        return title, author
    except (OSError, struct.error, UnicodeDecodeError):
        return None, None


def mobi_cover(path):
    """Extract embedded cover image bytes directly from a MOBI/AZW/AZW3 file."""
    try:
        with open(path, "rb") as f:
            head = f.read(64 * 1024)
            if len(head) < 86:
                return None
            num_recs = struct.unpack(">H", head[76:78])[0]
            if not (2 <= num_recs < 60000):
                return None
            tbl_end = 78 + num_recs * 8
            if tbl_end > len(head):
                f.seek(0)
                head = f.read(tbl_end + 8192)
            offsets = [
                struct.unpack(">I", head[78 + k * 8:82 + k * 8])[0]
                for k in range(num_recs)
            ]
            r0_start = offsets[0]
            r0_end = offsets[1] if num_recs > 1 else len(head)
            if r0_end > len(head):
                f.seek(r0_start)
                rec0 = f.read(min(65536, r0_end - r0_start))
            else:
                rec0 = head[r0_start:r0_end]
            mi = rec0.find(b"MOBI")
            if mi < 0 or mi + 96 > len(rec0):
                return None
            first_img = struct.unpack(">I", rec0[mi + 92:mi + 96])[0]
            _, cover_off = _mobi_read_exth(rec0)
            if first_img >= num_recs:
                return None
            idx = first_img + (cover_off if cover_off is not None else 0)
            if not (0 <= idx < num_recs):
                return None
            f.seek(offsets[idx])
            end_pos = offsets[idx + 1] if idx + 1 < num_recs else (
                offsets[idx] + 2 * 1024 * 1024)
            raw = f.read(min(4 * 1024 * 1024, max(0, end_pos - offsets[idx])))
            # Validate JPEG / PNG / GIF / WebP magic bytes
            if (raw.startswith(b"\xff\xd8\xff")
                    or raw.startswith(b"\x89PNG\r\n\x1a\n")
                    or raw.startswith(b"GIF8")
                    or (raw[:4] == b"RIFF" and raw[8:12] == b"WEBP")):
                return raw
    except Exception:
        pass
    return None


def _kindle_root_for(path):
    """Return the Kindle mount root if path sits on a Kindle USB drive."""
    if not path:
        return None
    if sys.platform == "win32":
        drv = os.path.splitdrive(path)[0]
        root = drv + os.sep if drv else ""
    elif sys.platform == "darwin" and path.startswith("/Volumes/"):
        parts = path.split("/")
        root = "/".join(parts[:3]) if len(parts) >= 3 else ""
    else:
        return None
    if root and os.path.isdir(os.path.join(root, "system", "thumbnails")):
        return root
    return None


_KINDLE_THUMB_INDEX = {}


_KINDLE_THUMB_RE = re.compile(
    r"^thumbnail_([^_]+)_(?:EBOK|PDOC)_portrait\.(?:jpg|jpeg|png)$", re.I)


def _kindle_thumb_map(root):
    """Build and cache {key_upper: filepath} for <kindle>/system/thumbnails/."""
    cached = _KINDLE_THUMB_INDEX.get(root)
    if cached is not None:
        return cached
    mapping = {}
    tdir = os.path.join(root, "system", "thumbnails")
    try:
        for fn in os.listdir(tdir):
            # thumbnail_<KEY>_EBOK_portrait.jpg / thumbnail_<KEY>_PDOC_portrait.jpg
            m = _KINDLE_THUMB_RE.match(fn)
            if m:
                mapping[m.group(1).upper()] = os.path.join(tdir, fn)
    except OSError:
        pass
    _KINDLE_THUMB_INDEX[root] = mapping
    return mapping


def _kindle_thumb_keys(path, tmap):
    """Return deduplicated uppercase thumbnail keys matching path in tmap."""
    if not path or not tmap:
        return []
    keys = []
    base = os.path.basename(path)
    stem_no_ext = os.path.splitext(base)[0]
    for tok in re.split(r"[_\-\s\.]+", stem_no_ext):
        u = tok.upper()
        if len(u) >= 6 and u in tmap:
            keys.append(u)
    ext = os.path.splitext(base)[1].lower()
    if ext in (".mobi", ".azw", ".azw2", ".azw3"):
        try:
            with open(path, "rb") as f:
                hdr = f.read(86)
                if len(hdr) >= 82:
                    rec0_off = struct.unpack(">I", hdr[78:82])[0]
                    if rec0_off >= 78:
                        f.seek(rec0_off)
                        out, _ = _mobi_read_exth(f.read(32 * 1024))
                        for k in (113, 504):
                            if out.get(k):
                                keys.append(out[k].strip().upper())
        except OSError:
            pass
    elif ext == ".kfx":
        scan_files = [path]
        sdr = os.path.splitext(path)[0] + ".sdr"
        if os.path.isdir(sdr):
            try:
                for fn in os.listdir(sdr):
                    if fn.lower().endswith(
                            (".yjr", ".yjf", ".kfx", ".apnx", ".phl", ".mbp1", ".mbp")):
                        scan_files.append(os.path.join(sdr, fn))
            except OSError:
                pass
        for sp in scan_files:
            try:
                with open(sp, "rb") as f:
                    head = f.read(64 * 1024)
                for m in re.findall(rb"[A-Za-z0-9]{8,40}", head):
                    k = m.decode("ascii", "ignore").upper()
                    if k in tmap:
                        keys.append(k)
            except OSError:
                pass
    return list(dict.fromkeys(keys))


def _remove_kindle_thumbnails_by_keys(kindle_root, keys):
    """Delete all EBOK/PDOC portrait thumbnails in <kindle>/system/thumbnails/
    matching any uppercase key in keys."""
    if not kindle_root or not keys:
        return
    tdir = os.path.join(kindle_root, "system", "thumbnails")
    if not os.path.isdir(tdir):
        return
    key_set = {k.upper() for k in keys if k}
    if not key_set:
        return
    removed = False
    try:
        for fn in os.listdir(tdir):
            m = _KINDLE_THUMB_RE.match(fn)
            if m and m.group(1).upper() in key_set:
                try:
                    os.remove(os.path.join(tdir, fn))
                    removed = True
                except OSError:
                    pass
    except OSError:
        pass
    if removed:
        _KINDLE_THUMB_INDEX.pop(kindle_root, None)


def _remove_kindle_thumbnails(path, keep_keys=None, kindle_root=None):
    """Delete all EBOK/PDOC thumbnails on the Kindle matching path, excluding
    any uppercase keys in keep_keys."""
    root = kindle_root or _kindle_root_for(path)
    if not root:
        return
    tmap = _kindle_thumb_map(root)
    if not tmap:
        return
    keys = set(_kindle_thumb_keys(path, tmap))
    if keep_keys:
        keys -= {k.upper() for k in keep_keys if k}
    _remove_kindle_thumbnails_by_keys(root, keys)


def kindle_thumbnail_path(path):
    """Return the path to Kindle's pre-rendered local cover thumbnail in
    <kindle>/system/thumbnails/ for path, or None if not found."""
    root = _kindle_root_for(path)
    if not root:
        return None
    tmap = _kindle_thumb_map(root)
    if not tmap:
        return None
    for k in _kindle_thumb_keys(path, tmap):
        cand = tmap.get(k)
        if cand:
            return cand
    return None


def kindle_thumbnail(path):
    """Look up Kindle's pre-rendered local cover thumbnail in
    <kindle>/system/thumbnails/ using ASIN / CDEContentKey (instant, offline)."""
    cand = kindle_thumbnail_path(path)
    if cand:
        try:
            with open(cand, "rb") as f:
                data = f.read()
            if data and len(data) > 512:
                return data
        except OSError:
            pass
    return None


def update_kindle_thumbnail(path, img_bytes):
    """Overwrite a Kindle book's pre-rendered thumbnail in
    <kindle>/system/thumbnails/ with img_bytes so the Kindle itself displays
    the chosen cover over USB. Returns True if updated."""
    tpath = kindle_thumbnail_path(path)
    if not tpath or not img_bytes:
        return False
    try:
        with Image.open(io.BytesIO(img_bytes)) as im:
            rgb = im.convert("RGB")
            rgb.thumbnail((330, 500), Image.LANCZOS)
            buf = io.BytesIO()
            rgb.save(buf, format="JPEG", quality=90, optimize=True)
            with open(tpath, "wb") as f:
                f.write(buf.getvalue())
        return True
    except Exception:
        return False


def _is_greyscale_image(data):
    """Return True if raw image bytes decode to a greyscale/monochrome image
    (such as e-ink Kindle thumbnails)."""
    try:
        with Image.open(io.BytesIO(data)) as im:
            if im.mode in ("1", "L", "LA"):
                return True
            rgb = im.convert("RGB").resize((24, 24))
            colored = 0
            for r, g, b in rgb.getdata():
                if max(r, g, b) - min(r, g, b) > 14:
                    colored += 1
            return colored < 12
    except Exception:
        return False


def kfx_cover(path):
    """Extract an embedded JPEG/PNG cover from an unencrypted .kfx file
    (uses native boko reader first, then raw JPEG scan fallback)."""
    if boko is not None:
        try:
            with boko.Book.open(path) as bk:
                cov = bk.cover()
            if cov and len(cov) > 512:
                return cov
        except Exception:
            pass
    cands = [path]
    sdr = os.path.splitext(path)[0] + ".sdr"
    if os.path.isdir(sdr):
        try:
            for fn in os.listdir(sdr):
                if fn.lower().endswith((".res", ".kfx", ".jpg", ".jpeg", ".png")):
                    cands.append(os.path.join(sdr, fn))
        except OSError:
            pass
    for cp in cands:
        try:
            if cp.lower().endswith((".jpg", ".jpeg", ".png")):
                with open(cp, "rb") as f:
                    data = f.read(2 * 1024 * 1024)
                if len(data) > 1024:
                    return data
            with open(cp, "rb") as f:
                buf = f.read(512 * 1024)
            # Find first embedded JPEG (SOI \xff\xd8\xff .. EOI \xff\xd9)
            st = buf.find(b"\xff\xd8\xff")
            if st >= 0:
                en = buf.find(b"\xff\xd9", st + 1024)
                if en > st:
                    jpg = buf[st:en + 2]
                    if 2048 <= len(jpg) <= 2 * 1024 * 1024:
                        return jpg
        except OSError:
            continue
    return None


def _ion_varuint(buf, pos):
    val = 0
    while pos < len(buf):
        b = buf[pos]
        pos += 1
        val = (val << 7) | (b & 0x7f)
        if b & 0x80:
            return val, pos
    return val, pos


def _ion_read_val(buf, pos, end):
    if pos >= end:
        return None, end
    td = buf[pos]
    pos += 1
    t = td >> 4
    l = td & 0x0f
    if l == 15:  # null
        return None, pos
    if t == 0:  # NOP pad
        if l == 14:
            n, pos = _ion_varuint(buf, pos)
            return None, pos + n
        return None, pos + l
    if t == 1:  # bool
        return (l == 1), pos
    if l == 14:
        length, pos = _ion_varuint(buf, pos)
    else:
        length = l
    val_end = min(end, pos + length)
    if t == 8:  # UTF-8 string
        return buf[pos:val_end].decode("utf-8", "replace"), val_end
    if t == 10:  # blob
        return buf[pos:val_end], val_end
    if t == 11:  # list
        out = []
        p = pos
        while p < val_end:
            v, p = _ion_read_val(buf, p, val_end)
            if v is not None:
                out.append(v)
        return out, val_end
    if t == 13:  # struct
        out = {}
        p = pos
        while p < val_end:
            fid, p = _ion_varuint(buf, p)
            v, p = _ion_read_val(buf, p, val_end)
            if v is not None:
                out.setdefault(fid, []).append(v)
        return out, val_end
    if t == 14:  # annotation wrapper
        ann_len, p = _ion_varuint(buf, pos)
        p += ann_len
        v, _ = _ion_read_val(buf, p, val_end)
        return v, val_end
    return None, val_end


def kfx_to_epub(kfx_path, out_epub_path, title="", author="", cover_bytes=None):
    """Standalone converter for unencrypted .kfx -> valid EPUB 2/3.
    Uses native Rust boko when available (preserving full formatting, CSS,
    TOC, and images), falling back to our pure-Python Ion decoder."""
    with open(kfx_path, "rb") as f:
        head = f.read(65536)
    if not head.startswith(b"CONT"):
        raise ValueError("Not a KFX container file")
    if b"DRMION" in head:
        raise ValueError("This KFX file is DRM-protected by Amazon and cannot be converted.")

    if boko is not None:
        try:
            boko.convert_file(kfx_path, out_epub_path)
            if os.path.isfile(out_epub_path) and os.path.getsize(out_epub_path) > 1024:
                if cover_bytes:
                    updated = epub_with_cover(out_epub_path, cover_bytes)
                    with open(out_epub_path, "wb") as f:
                        f.write(updated)
                return out_epub_path
        except Exception:
            pass

    with open(kfx_path, "rb") as f:
        data = f.read()

    offs = [m.start() for m in re.finditer(b"ENTY", data)]
    offs.append(len(data))
    chapters_146 = []
    chapters_any = []
    emb_cover = None
    _ctrl_re = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]")
    for i in range(len(offs) - 1):
        st, en = offs[i], offs[i + 1]
        if en - st < 12:
            continue
        eh_len = struct.unpack("<I", data[st + 6:st + 10])[0]
        p = st + eh_len
        if p >= en:
            continue
        payload = data[p:en]
        if emb_cover is None and (
                payload.startswith(b"\xff\xd8\xff")
                or payload.startswith(b"\x89PNG\r\n\x1a\n")):
            emb_cover = payload
            continue
        if not payload.startswith(b"\xe0\x01\x00\xea"):
            continue
        val, _ = _ion_read_val(payload, 4, len(payload))
        if isinstance(val, dict):
            for k, vlist in val.items():
                if k == 7:  # skip $ion_symbol_table symbols list
                    continue
                for v in vlist:
                    if isinstance(v, list) and v and all(isinstance(x, str) for x in v):
                        paras = [_ctrl_re.sub("", x).strip() for x in v]
                        paras = [x for x in paras if x]
                        if not paras:
                            continue
                        # Skip internal KFX metadata/symbol lists
                        if any(x.startswith(("com.amazon.", "kfxgen_", "$ion_")) for x in paras[:5]):
                            continue
                        if k == 146:  # official KFX content_list field ID
                            chapters_146.append(paras)
                        elif sum(len(x) for x in paras) >= 40:
                            chapters_any.append(paras)

    chapters = chapters_146 or chapters_any
    if not chapters:
        raise ValueError("No readable text found in KFX file.")

    cov_raw = cover_bytes or emb_cover
    cov_jpg = None
    if cov_raw:
        try:
            with Image.open(io.BytesIO(cov_raw)) as im:
                rgb = im.convert("RGB")
                if rgb.height > 1200:
                    rgb.thumbnail((900, 1200), Image.LANCZOS)
                jb = io.BytesIO()
                rgb.save(jb, format="JPEG", quality=90, optimize=True)
                cov_jpg = jb.getvalue()
        except Exception:
            cov_jpg = cov_raw

    t_esc = html.escape(title or os.path.splitext(os.path.basename(kfx_path))[0])
    a_esc = html.escape(author or "Unknown")
    uid = "urn:uuid:" + hashlib.md5(
        f"{title}|{author}|{len(data)}".encode("utf-8", "replace")).hexdigest()

    manifest = [
        '<item id="ncx" href="toc.ncx" media-type="application/x-dtbncx+xml"/>',
        '<item id="nav" href="nav.xhtml" media-type="application/xhtml+xml" properties="nav"/>',
    ]
    spine = []
    nav_links = []
    ncx_points = []

    if cov_jpg:
        manifest.append(
            '<item id="cover-img" href="cover.jpg" media-type="image/jpeg" properties="cover-image"/>')
        manifest.append(
            '<item id="cover-page" href="cover.xhtml" media-type="application/xhtml+xml"/>')
        spine.append('<itemref idref="cover-page"/>')

    with zipfile.ZipFile(out_epub_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("mimetype", b"application/epub+zip",
                    compress_type=zipfile.ZIP_STORED)
        zf.writestr(
            "META-INF/container.xml",
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container">\n'
            '  <rootfiles>\n'
            '    <rootfile full-path="OEBPS/package.opf" media-type="application/oebps-package+xml"/>\n'
            '  </rootfiles>\n'
            '</container>\n')
        if cov_jpg:
            zf.writestr("OEBPS/cover.jpg", cov_jpg)
            zf.writestr(
                "OEBPS/cover.xhtml",
                '<?xml version="1.0" encoding="utf-8"?>\n'
                '<!DOCTYPE html>\n'
                '<html xmlns="http://www.w3.org/1999/xhtml"><head><title>Cover</title></head>'
                '<body style="margin:0;padding:0;text-align:center;">'
                '<img src="cover.jpg" alt="Cover" style="max-width:100%;max-height:100%;"/>'
                '</body></html>\n')

        for idx, paras in enumerate(chapters, 1):
            cid = f"ch{idx:03d}"
            fname = f"{cid}.xhtml"
            ch_title = paras[0][:60] if len(paras[0]) <= 80 else f"Section {idx}"
            ch_t_esc = html.escape(ch_title, quote=False)
            p_tags = []
            for pi, p in enumerate(paras):
                pe = html.escape(p, quote=False)
                if pi == 0 and len(p) <= 70 and (
                        p.isupper() or re.match(
                            r"^(?:chapter|part|book|prologue|epilogue|\d+\b)", p, re.I)):
                    p_tags.append(f"<h2>{pe}</h2>")
                else:
                    p_tags.append(f"<p>{pe}</p>")
            body = "\n".join(p_tags)
            zf.writestr(
                f"OEBPS/{fname}",
                f'<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n'
                f'<html xmlns="http://www.w3.org/1999/xhtml">\n'
                f'<head><title>{ch_t_esc}</title></head>\n'
                f'<body>\n{body}\n</body>\n</html>\n')
            manifest.append(
                f'<item id="{cid}" href="{fname}" media-type="application/xhtml+xml"/>')
            spine.append(f'<itemref idref="{cid}"/>')
            nav_links.append(f'<li><a href="{fname}">{ch_t_esc}</a></li>')
            ncx_points.append(
                f'<navPoint id="np{idx}" playOrder="{idx}">'
                f'<navLabel><text>{ch_t_esc}</text></navLabel>'
                f'<content src="{fname}"/></navPoint>')

        zf.writestr(
            "OEBPS/nav.xhtml",
            f'<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n'
            f'<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops">\n'
            f'<head><title>{t_esc}</title></head><body>\n'
            f'<nav epub:type="toc"><h1>Contents</h1><ol>\n'
            + "\n".join(nav_links) + "\n</ol></nav></body></html>\n")
        zf.writestr(
            "OEBPS/toc.ncx",
            f'<?xml version="1.0" encoding="UTF-8"?>\n'
            f'<ncx xmlns="http://www.daisy.org/z3986/2005/ncx/" version="2005-1">\n'
            f'<head><meta name="dtb:uid" content="{uid}"/></head>\n'
            f'<docTitle><text>{t_esc}</text></docTitle>\n'
            f'<navMap>\n' + "\n".join(ncx_points) + "\n</navMap></ncx>\n")
        cov_meta = '<meta name="cover" content="cover-img"/>' if cov_jpg else ""
        zf.writestr(
            "OEBPS/package.opf",
            f'<?xml version="1.0" encoding="UTF-8"?>\n'
            f'<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="uid">\n'
            f'  <metadata xmlns:dc="http://purl.org/dc/elements/1.1/">\n'
            f'    <dc:identifier id="uid">{uid}</dc:identifier>\n'
            f'    <dc:title>{t_esc}</dc:title>\n'
            f'    <dc:creator>{a_esc}</dc:creator>\n'
            f'    <dc:language>en</dc:language>\n'
            f'    {cov_meta}\n'
            f'  </metadata>\n'
            f'  <manifest>\n    ' + "\n    ".join(manifest) + '\n  </manifest>\n'
            f'  <spine toc="ncx">\n    ' + "\n    ".join(spine) + '\n  </spine>\n'
            f'</package>\n')
    return out_epub_path


def _clean_html_for_mobi(body):
    """Normalize EPUB XHTML into clean MOBI6 HTML 3.2 with direct UTF-8 text
    (no hex entities like &#x27;, no HTML5 tags, no broken .xhtml links)."""
    body = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]", "", body)
    body = re.sub(r"<(script|style|svg)[^>]*>.*?</\1>", "",
                  body, flags=re.I | re.S)
    body = re.sub(r"<img\b[^>]*>", "", body, flags=re.I)
    # Convert HTML5 sectioning tags to MOBI6-safe div/p
    body = re.sub(r"<(/?)(?:section|article|header|footer|main|aside|figure|figcaption|nav)\b[^>]*>",
                  r"<\1div>", body, flags=re.I)
    # Unwrap internal .xhtml/.html links that don't resolve inside flat MOBI
    body = re.sub(r"<a\b[^>]*>(.*?)</a>", r"\1", body, flags=re.I | re.S)
    # Strip class/style/epub:* attributes that confuse legacy MOBI6 layout
    body = re.sub(r'\s+(?:class|style|id|role|epub:[a-z0-9_-]+)="[^"]*"', "",
                  body, flags=re.I)
    # Convert numeric/named HTML entities (except &amp; &lt; &gt;) to clean UTF-8
    def _dec_ent(m):
        ent = m.group(0)
        low = ent.lower()
        if low in ("&amp;", "&lt;", "&gt;"):
            return ent
        ch = html.unescape(ent)
        if ch in ("&", "<", ">"):
            return ent
        return " " if ch == "\xa0" else ch
    body = re.sub(r"&(?:#x[0-9a-fA-F]+|#\d+|[a-zA-Z][a-zA-Z0-9]+);", _dec_ent, body)
    return body.strip()


def _extract_epub_body(epub_path):
    """Extract (title, author, cover_bytes, [chapter_html_list]) from an EPUB."""
    title, author = "", ""
    chapters = []
    with zipfile.ZipFile(epub_path, "r") as zf:
        names = zf.namelist()
        opf_path = None
        cont = next((n for n in names if n.endswith("container.xml")), None)
        if cont:
            cm = re.search(r'full-path="([^"]+)"',
                           zf.read(cont).decode("utf-8", "replace"))
            if cm:
                opf_path = cm.group(1)
        if not opf_path or opf_path not in names:
            opf_path = next((n for n in names if n.endswith(".opf")), None)
        opf_dir = os.path.dirname(opf_path) if opf_path else ""
        spine_files = []
        if opf_path and opf_path in names:
            opf = zf.read(opf_path).decode("utf-8", "replace")
            tm = re.search(r"<dc:title[^>]*>(.*?)</dc:title>", opf, re.I | re.S)
            am = re.search(r"<dc:creator[^>]*>(.*?)</dc:creator>", opf, re.I | re.S)
            if tm:
                title = html.unescape(re.sub(r"<[^>]+>", "", tm.group(1))).strip()
            if am:
                author = html.unescape(re.sub(r"<[^>]+>", "", am.group(1))).strip()
            id_to_href = {}
            for it in re.findall(r"<item\b[^>]+>", opf, re.I):
                idm = re.search(r'id="([^"]+)"', it, re.I)
                hm = re.search(r'href="([^"]+)"', it, re.I)
                if idm and hm:
                    id_to_href[idm.group(1)] = urllib.parse.unquote(hm.group(1))
            for sr in re.findall(r'<itemref\b[^>]*idref="([^"]+)"', opf, re.I):
                href = id_to_href.get(sr)
                if href:
                    full = (f"{opf_dir}/{href}" if opf_dir else href).lstrip("/")
                    if full in names:
                        spine_files.append(full)
        if not spine_files:
            spine_files = sorted(
                n for n in names
                if n.lower().endswith((".xhtml", ".html", ".htm")))
        for sf in spine_files:
            raw = zf.read(sf).decode("utf-8", "replace")
            bm = re.search(r"<body[^>]*>(.*?)</body>", raw, re.I | re.S)
            body = _clean_html_for_mobi(bm.group(1) if bm else raw)
            if body:
                chapters.append(body)
    return title, author, epub_cover(epub_path), chapters


def _build_exth(records):
    body = b""
    for rtype, payload in records:
        body += struct.pack(">II", rtype, 8 + len(payload)) + payload
    total = 12 + len(body)
    pad = (4 - (total % 4)) % 4
    return b"EXTH" + struct.pack(">II", total + pad, len(records)) + body + (b"\x00" * pad)


def _palmdoc_compress(data):
    """Pure-Python PalmDOC LZ77 compressor (compression=2, standard MOBI6)."""
    out = bytearray()
    i, n = 0, len(data)
    while i < n:
        # Look for back-reference (distance 1..2047, length 3..10)
        best_len, best_dist = 0, 0
        if i + 3 <= n:
            wstart = max(0, i - 2047)
            pat = data[i:i + 3]
            pos = data.find(pat, wstart, i)
            while pos >= 0:
                mlen = 3
                lim = min(10, n - i)
                while mlen < lim and data[pos + mlen] == data[i + mlen]:
                    mlen += 1
                if mlen > best_len:
                    best_len = mlen
                    best_dist = i - pos
                    if best_len == 10:
                        break
                pos = data.find(pat, pos + 1, i)
        if best_len >= 3:
            code = 0x8000 | (best_dist << 3) | (best_len - 3)
            out.append((code >> 8) & 0xff)
            out.append(code & 0xff)
            i += best_len
            continue
        b = data[i]
        # Space + printable ASCII pair (0x20 + 0x40..0x7e) -> single byte 0xc0..0xfe
        if b == 0x20 and i + 1 < n and 0x40 <= data[i + 1] <= 0x7e:
            out.append(data[i + 1] ^ 0x80)
            i += 2
            continue
        if b == 0 or (9 <= b <= 0x7f):
            out.append(b)
            i += 1
            continue
        # Literal run of 1..8 non-ASCII / control bytes
        run = bytearray()
        while i < n and len(run) < 8:
            c = data[i]
            if c == 0 or (9 <= c <= 0x7f):
                break
            run.append(c)
            i += 1
        out.append(len(run))
        out.extend(run)
    return bytes(out)


def _split_utf8_chunks(data, max_bytes=4096):
    """Split UTF-8 bytes into chunks <= max_bytes without breaking multi-byte
    UTF-8 characters across MOBI record boundaries."""
    chunks = []
    i, n = 0, len(data)
    while i < n:
        end = min(n, i + max_bytes)
        if end < n:
            # Back up if landing on a UTF-8 continuation byte (10xxxxxx)
            while end > i and (data[end] & 0xC0) == 0x80:
                end -= 1
            if end == i:
                end = min(n, i + max_bytes)
        chunks.append(data[i:end])
        i = end
    return chunks or [b" "]


def epub_to_mobi(epub_path, out_mobi_path, title=None, author=None, cover_bytes=None):
    """Pure-Python standalone EPUB -> MOBI6 converter (zero Calibre).
    Uses PalmDOC LZ77 compression (compression=2) and UUID CDEKey so modern
    Kindles open the book natively over USB with its cover.
    Returns (out_mobi_path, cde_key, cover_jpg_bytes)."""
    et, ea, ecov, chapters = _extract_epub_body(epub_path)
    title = (title or et or os.path.splitext(os.path.basename(epub_path))[0]).strip()
    author = (author or ea or "Unknown").strip()
    if not chapters:
        raise ValueError("No readable text found in EPUB.")
    html_doc = (
        '<html><head>'
        '<meta http-equiv="Content-Type" content="text/html; charset=utf-8"/>'
        f'<title>{html.escape(title, quote=False)}</title>'
        '<style type="text/css">'
        'p{margin:0;text-indent:1.2em;} '
        'h1,h2,h3{text-indent:0;margin:1.2em 0 0.6em 0;font-weight:bold;}'
        '</style></head><body>'
        + "<mbp:pagebreak/>".join(chapters)
        + "</body></html>"
    ).encode("utf-8")

    cov_raw = cover_bytes or ecov
    cov_jpg = None
    if cov_raw:
        try:
            with Image.open(io.BytesIO(cov_raw)) as im:
                rgb = im.convert("RGB")
                rgb.thumbnail((600, 900), Image.LANCZOS)
                jb = io.BytesIO()
                rgb.save(jb, format="JPEG", quality=88, optimize=True)
                cov_jpg = jb.getvalue()
        except Exception:
            cov_jpg = cov_raw

    rec_size = 4096
    raw_chunks = _split_utf8_chunks(html_doc, rec_size)
    text_recs = [_palmdoc_compress(c) for c in raw_chunks]
    text_rec_count = len(text_recs)
    first_img_idx = 1 + text_rec_count

    # Use a proper UUID (not a fake B0... Kindle Store ASIN, which modern
    # Kindles reject as an unlicensed store purchase!)
    cov_sig = hashlib.md5(cov_jpg[:512]).hexdigest()[:8] if cov_jpg else "0"
    h = hashlib.sha1(
        f"{title}|{author}|{len(html_doc)}|{cov_sig}".encode("utf-8", "replace")
    ).hexdigest()
    asin = f"{h[:8]}-{h[8:12]}-4{h[13:16]}-8{h[17:20]}-{h[20:32]}"

    exth_recs = [
        (100, author.encode("utf-8")),
        (113, asin.encode("ascii")),
        (501, b"EBOK"),
        (503, title.encode("utf-8")),
        (524, b"en"),
    ]
    if cov_jpg:
        exth_recs.append((201, struct.pack(">I", 0)))
        exth_recs.append((202, struct.pack(">I", 0)))
        exth_recs.append((203, struct.pack(">I", 0)))
    exth = _build_exth(exth_recs)

    palmdoc = struct.pack(">HHIHHHH", 2, 0, len(html_doc),
                          text_rec_count, rec_size, 0, 0)
    mobi_hdr_len = 232
    title_bytes = title.encode("utf-8")
    full_name_off = 16 + mobi_hdr_len + len(exth)
    flis_idx = first_img_idx + (1 if cov_jpg else 0)
    fcis_idx = flis_idx + 1
    mobi_hdr = bytearray(mobi_hdr_len)
    mobi_hdr[0:4] = b"MOBI"
    struct.pack_into(">I", mobi_hdr, 4, mobi_hdr_len)
    struct.pack_into(">I", mobi_hdr, 8, 2)            # mobi_type = 2 (book)
    struct.pack_into(">I", mobi_hdr, 12, 65001)       # encoding = UTF-8
    struct.pack_into(">I", mobi_hdr, 16,
                     int(hashlib.md5(asin.encode()).hexdigest()[:8], 16))
    struct.pack_into(">I", mobi_hdr, 20, 6)           # file_version = 6
    for off in range(24, 64, 4):
        struct.pack_into(">I", mobi_hdr, off, 0xFFFFFFFF)
    struct.pack_into(">I", mobi_hdr, 64, first_img_idx)
    struct.pack_into(">I", mobi_hdr, 68, full_name_off)
    struct.pack_into(">I", mobi_hdr, 72, len(title_bytes))
    struct.pack_into(">I", mobi_hdr, 76, 9)           # locale = English
    struct.pack_into(">I", mobi_hdr, 80, 0)           # input_lang = 0
    struct.pack_into(">I", mobi_hdr, 84, 0)           # output_lang = 0
    struct.pack_into(">I", mobi_hdr, 88, 6)           # min_version = 6
    struct.pack_into(">I", mobi_hdr, 92, first_img_idx)
    struct.pack_into(">I", mobi_hdr, 112, 0x50)       # exth_flags = has EXTH
    # DRM fields at r0[164..180] = mobi_hdr[148..164]: offset=0xFFFFFFFF, count=0xFFFFFFFF (NO DRM!)
    struct.pack_into(">IIII", mobi_hdr, 148, 0xFFFFFFFF, 0xFFFFFFFF, 0, 0)
    # Content record range at r0[192..200] = mobi_hdr[176..184] (includes images)
    struct.pack_into(">HHI", mobi_hdr, 176, 1, flis_idx - 1, 1)
    # FCIS at r0[200..208] = mobi_hdr[184..192], FLIS at r0[208..216] = mobi_hdr[192..200]
    struct.pack_into(">IIII", mobi_hdr, 184, fcis_idx, 1, flis_idx, 1)
    # Trailing MOBI6 fields at r0[224..248] = mobi_hdr[208..232]
    struct.pack_into(">IIIIII", mobi_hdr, 208,
                     0xFFFFFFFF, 0, 0xFFFFFFFF, 0xFFFFFFFF, 0, 0xFFFFFFFF)

    rec0 = palmdoc + bytes(mobi_hdr) + exth + title_bytes + b"\x00\x00"
    pad0 = (4 - (len(rec0) % 4)) % 4
    rec0 += b"\x00" * pad0
    flis_rec = (
        b"FLIS"
        + struct.pack(">IHHIIHHIII", 8, 65, 0, 0, 0xFFFFFFFF, 1, 3, 3, 1, 0xFFFFFFFF)
    )
    fcis_rec = (
        b"FCIS"
        + struct.pack(">IIIIIIIIHHI", 20, 16, 1, 0, len(html_doc), 0, 32, 8, 1, 1, 0)
    )
    records = [rec0] + text_recs
    if cov_jpg:
        records.append(cov_jpg)
    records.extend([flis_rec, fcis_rec, b"\xe9\x8e\r\n"])

    pdb_name = re.sub(r"[^A-Za-z0-9 _-]", "", title)[:31].encode("ascii", "ignore")
    pdb_name = pdb_name.ljust(32, b"\x00")
    palm_now = int(time.time()) + 2082844800
    pdb_hdr = pdb_name + struct.pack(
        ">HHIIIIII4s4sIIH",
        0, 0, palm_now, palm_now, 0, 0, 0, 0,
        b"BOOK", b"MOBI",
        2 * len(records) - 1, 0, len(records),
    )
    offset = 78 + 8 * len(records) + 2
    rec_tbl = b""
    for idx, rec in enumerate(records):
        rec_tbl += struct.pack(">II", offset, idx * 2)
        offset += len(rec)

    with open(out_mobi_path, "wb") as f:
        f.write(pdb_hdr)
        f.write(rec_tbl)
        f.write(b"\x00\x00")
        for rec in records:
            f.write(rec)
    return out_mobi_path, asin, cov_jpg


def _vlq_enc(n):
    """Forward-encoded MOBI/KF8 variable-width integer (MSB=1 on last byte)."""
    out = [(n & 0x7f) | 0x80]
    n >>= 7
    while n:
        out.append(n & 0x7f)
        n >>= 7
    out.reverse()
    return bytes(out)


def _build_indx_pair(entries, tagx_bytes, has_cncx=False):
    """Build (header_indx_record, data_indx_record) for KF8 SKEL or FRAG."""
    rec = bytearray(192)
    rec[0:4] = b"INDX"
    struct.pack_into(">I", rec, 4, 192)
    struct.pack_into(">I", rec, 12, 1)  # data record
    struct.pack_into(">I", rec, 24, len(entries))
    struct.pack_into(">II", rec, 28, 0xFFFFFFFF, 0xFFFFFFFF)
    idxt_offs = []
    for key, payload in entries:
        idxt_offs.append(len(rec))
        rec.append(len(key))
        rec.extend(key)
        rec.extend(payload)
    while len(rec) % 4:
        rec.append(0)
    struct.pack_into(">I", rec, 20, len(rec))
    rec.extend(b"IDXT")
    for off in idxt_offs:
        rec.extend(struct.pack(">H", off))
    while len(rec) % 4:
        rec.append(0)
    data_rec = bytes(rec)

    last_key = entries[-1][0]
    hrec = bytearray(192)
    hrec[0:4] = b"INDX"
    struct.pack_into(">I", hrec, 4, 192)
    struct.pack_into(">I", hrec, 12, 0)         # header record
    struct.pack_into(">I", hrec, 16, 2)         # tagx/inflection type
    struct.pack_into(">I", hrec, 24, 1)         # 1 data record
    struct.pack_into(">I", hrec, 28, 65001)     # UTF-8
    struct.pack_into(">I", hrec, 32, 0xFFFFFFFF)
    struct.pack_into(">I", hrec, 36, len(entries))
    struct.pack_into(">I", hrec, 52, 1 if has_cncx else 0)
    hrec.extend(tagx_bytes)
    entry_off = len(hrec)
    hrec.append(len(last_key))
    hrec.extend(last_key)
    hrec.extend(struct.pack(">H", len(entries)))
    while len(hrec) % 4:
        hrec.append(0)
    struct.pack_into(">I", hrec, 20, len(hrec))
    hrec.extend(b"IDXT")
    hrec.extend(struct.pack(">H", entry_off))
    while len(hrec) % 4:
        hrec.append(0)
    return bytes(hrec), data_rec


def epub_to_azw3(epub_path, out_azw3_path, title=None, author=None, cover_bytes=None):
    """Pure-Python standalone EPUB -> AZW3 (KF8) converter (zero Calibre).
    Preserves EPUB CSS + modern Kindle typography (fonts, bold slider, alignment)
    and embeds custom cover + UUID CDEKey for permanent Kindle thumbnails.
    Returns (out_azw3_path, cde_key, cover_jpg_bytes)."""
    et, ea, ecov, chapters = _extract_epub_body(epub_path)
    title = (title or et or os.path.splitext(os.path.basename(epub_path))[0]).strip()
    author = (author or ea or "Unknown").strip()
    if not chapters:
        raise ValueError("No readable text found in EPUB.")

    css_parts = [
        "body { margin: 0; padding: 0; }",
        "p { margin: 0; text-indent: 1.2em; }",
        "h1, h2, h3 { text-indent: 0; margin: 1.2em 0 0.6em 0; font-weight: bold; }",
    ]
    try:
        with zipfile.ZipFile(epub_path, "r") as zf:
            for n in zf.namelist():
                if n.lower().endswith(".css"):
                    raw_css = zf.read(n).decode("utf-8", "replace")
                    raw_css = re.sub(r"@font-face\s*\{[^}]*\}", "",
                                     raw_css, flags=re.I | re.S)
                    css_parts.append(raw_css)
    except Exception:
        pass
    css_bytes = ("\n".join(css_parts)).encode("utf-8")

    skel_prefix = (
        f'<html><head><title>{html.escape(title, quote=False)}</title>'
        '<link rel="stylesheet" type="text/css" href="kindle:flow:0001?mime=text/css"/>'
        '</head><body>'
    ).encode("utf-8")
    skel_suffix = b"</body></html>"

    flow0 = bytearray()
    skel_entries = []
    frag_entries = []
    cncx = bytearray()
    for i, ch_html in enumerate(chapters):
        skel_start = len(flow0)
        flow0.extend(skel_prefix)
        insert_pos = len(flow0)
        flow0.extend(skel_suffix)
        skel_len = len(flow0) - skel_start

        frag_bytes = ch_html.encode("utf-8")
        flow0.extend(frag_bytes)
        frag_len = len(frag_bytes)

        aid = f"{i:04d}".encode("ascii")
        cncx_off = len(cncx)
        cncx.extend(_vlq_enc(len(aid)))
        cncx.extend(aid)

        s_key = f"SKEL{i:010d}".encode("ascii")
        s_pay = bytes([0x05]) + _vlq_enc(1) + _vlq_enc(skel_start) + _vlq_enc(skel_len)
        skel_entries.append((s_key, s_pay))

        f_key = f"{insert_pos:010d}".encode("ascii")
        f_pay = (bytes([0x0f]) + _vlq_enc(cncx_off) + _vlq_enc(i)
                 + _vlq_enc(0) + _vlq_enc(0) + _vlq_enc(frag_len))
        frag_entries.append((f_key, f_pay))

    flow0_len = len(flow0)
    full_text = bytes(flow0) + css_bytes

    cov_raw = cover_bytes or ecov
    cov_jpg = None
    if cov_raw:
        try:
            with Image.open(io.BytesIO(cov_raw)) as im:
                rgb = im.convert("RGB")
                rgb.thumbnail((600, 900), Image.LANCZOS)
                jb = io.BytesIO()
                rgb.save(jb, format="JPEG", quality=88, optimize=True)
                cov_jpg = jb.getvalue()
        except Exception:
            cov_jpg = cov_raw

    rec_size = 4096
    raw_chunks = _split_utf8_chunks(full_text, rec_size)
    text_recs = [_palmdoc_compress(c) for c in raw_chunks]
    text_rec_count = len(text_recs)

    frag_tagx = b"TAGX" + struct.pack(">II", 32, 1) + bytes([
        2, 1, 1, 0,
        3, 1, 2, 0,
        4, 1, 4, 0,
        6, 2, 8, 0,
        0, 0, 0, 1,
    ])
    skel_tagx = b"TAGX" + struct.pack(">II", 24, 1) + bytes([
        1, 1, 3, 0,
        6, 2, 12, 0,
        0, 0, 0, 1,
    ])
    frag_hdr, frag_data = _build_indx_pair(frag_entries, frag_tagx, has_cncx=True)
    skel_hdr, skel_data = _build_indx_pair(skel_entries, skel_tagx, has_cncx=False)
    cncx_rec = bytes(cncx)

    frag_idx = 1 + text_rec_count
    skel_idx = frag_idx + 3
    first_img_idx = skel_idx + 2
    fdst_idx = first_img_idx + (1 if cov_jpg else 0)
    flis_idx = fdst_idx + 1
    fcis_idx = flis_idx + 1

    cov_sig = hashlib.md5(cov_jpg[:512]).hexdigest()[:8] if cov_jpg else "0"
    h = hashlib.sha1(
        f"{title}|{author}|{len(full_text)}|{cov_sig}".encode("utf-8", "replace")
    ).hexdigest()
    asin = f"{h[:8]}-{h[8:12]}-4{h[13:16]}-8{h[17:20]}-{h[20:32]}"

    exth_recs = [
        (100, author.encode("utf-8")),
        (113, asin.encode("ascii")),
        (501, b"EBOK"),
        (503, title.encode("utf-8")),
        (524, b"en"),
    ]
    if cov_jpg:
        exth_recs.append((201, struct.pack(">I", 0)))
        exth_recs.append((202, struct.pack(">I", 0)))
        exth_recs.append((203, struct.pack(">I", 0)))
    exth = _build_exth(exth_recs)

    palmdoc = struct.pack(">HHIHHHH", 2, 0, len(full_text),
                          text_rec_count, rec_size, 0, 0)
    mobi_hdr_len = 264  # 0x108 for KF8 (file_version = 8)
    title_bytes = title.encode("utf-8")
    full_name_off = 16 + mobi_hdr_len + len(exth)
    mobi_hdr = bytearray(mobi_hdr_len)
    mobi_hdr[0:4] = b"MOBI"
    struct.pack_into(">I", mobi_hdr, 4, mobi_hdr_len)
    struct.pack_into(">I", mobi_hdr, 8, 2)
    struct.pack_into(">I", mobi_hdr, 12, 65001)
    struct.pack_into(">I", mobi_hdr, 16,
                     int(hashlib.md5(asin.encode()).hexdigest()[:8], 16))
    struct.pack_into(">I", mobi_hdr, 20, 8)            # KF8 version 8
    for off in range(24, 64, 4):
        struct.pack_into(">I", mobi_hdr, off, 0xFFFFFFFF)
    struct.pack_into(">I", mobi_hdr, 64, frag_idx)
    struct.pack_into(">I", mobi_hdr, 68, full_name_off)
    struct.pack_into(">I", mobi_hdr, 72, len(title_bytes))
    struct.pack_into(">I", mobi_hdr, 76, 9)
    struct.pack_into(">I", mobi_hdr, 88, 8)            # min_version = 8
    struct.pack_into(">I", mobi_hdr, 92, first_img_idx)
    struct.pack_into(">I", mobi_hdr, 112, 0x1050)
    struct.pack_into(">IIII", mobi_hdr, 148, 0xFFFFFFFF, 0xFFFFFFFF, 0, 0)
    struct.pack_into(">II", mobi_hdr, 176, fdst_idx, 2)
    struct.pack_into(">IIII", mobi_hdr, 184, fcis_idx, 1, flis_idx, 1)
    struct.pack_into(">IIIIIIIIIIIIII", mobi_hdr, 208,
                     0xFFFFFFFF, 0, 0xFFFFFFFF, 0xFFFFFFFF,
                     0, 0xFFFFFFFF, frag_idx, skel_idx,
                     0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0, 0xFFFFFFFF, 0)

    rec0 = palmdoc + bytes(mobi_hdr) + exth + title_bytes + b"\x00\x00"
    rec0 += b"\x00" * ((4 - (len(rec0) % 4)) % 4)

    fdst_rec = b"FDST" + struct.pack(">IIIIII", 12, 2, 0, flow0_len,
                                     flow0_len, len(full_text))
    flis_rec = b"FLIS" + struct.pack(">IHHIIHHIII", 8, 65, 0, 0, 0xFFFFFFFF,
                                     1, 3, 3, 1, 0xFFFFFFFF)
    fcis_rec = b"FCIS" + struct.pack(">IIIIIIIIHHI", 20, 16, 1, 0,
                                     len(full_text), 0, 32, 8, 1, 1, 0)

    records = ([rec0] + text_recs
               + [frag_hdr, frag_data, cncx_rec, skel_hdr, skel_data])
    if cov_jpg:
        records.append(cov_jpg)
    records.extend([fdst_rec, flis_rec, fcis_rec, b"\xe9\x8e\r\n"])

    pdb_name = re.sub(r"[^A-Za-z0-9 _-]", "", title)[:31].encode("ascii", "ignore")
    pdb_name = pdb_name.ljust(32, b"\x00")
    palm_now = int(time.time()) + 2082844800
    pdb_hdr = pdb_name + struct.pack(
        ">HHIIIIII4s4sIIH", 0, 0, palm_now, palm_now, 0, 0, 0, 0,
        b"BOOK", b"MOBI", 2 * len(records) - 1, 0, len(records))
    offset = 78 + 8 * len(records) + 2
    rec_tbl = b""
    for idx, rec in enumerate(records):
        rec_tbl += struct.pack(">II", offset, idx * 2)
        offset += len(rec)

    with open(out_azw3_path, "wb") as f:
        f.write(pdb_hdr)
        f.write(rec_tbl)
        f.write(b"\x00\x00")
        for rec in records:
            f.write(rec)
    return out_azw3_path, asin, cov_jpg


def _palmdoc_decompress(data):
    out = bytearray()
    i, n = 0, len(data)
    while i < n:
        c = data[i]
        i += 1
        if c == 0 or (9 <= c <= 0x7f):
            out.append(c)
        elif 1 <= c <= 8:
            out.extend(data[i:i + c])
            i += c
        elif c >= 0xc0:
            out.append(0x20)
            out.append(c ^ 0x80)
        else:
            if i >= n:
                break
            pair = (c << 8) | data[i]
            i += 1
            dist = (pair >> 3) & 0x7ff
            length = (pair & 7) + 3
            if dist == 0 or dist > len(out):
                continue
            for _ in range(length):
                out.append(out[-dist])
    return bytes(out)


def epub_to_azw3_boko(epub_path, out_azw3_path, cover_bytes=None):
    """Convert an EPUB to native Kindle .azw3 (KF8) using Boko (Rust) with
    normalize=True (handles complex/illustrated EPUBs like 50+ JPEG books
    without crashing Kindle) and patches EXTH 113 to a unique 10-char BK...
    ID so every book gets its own permanent Kindle thumbnail.
    Returns (out_azw3_path, bk_id, cover_bytes)."""
    if boko is None:
        raise RuntimeError("Boko converter is not available.")
    if not zipfile.is_zipfile(epub_path):
        raise ValueError(
            "This EPUB file is corrupted or incomplete (truncated download). "
            "Try deleting and re-downloading it.")
    cov_raw = cover_bytes or epub_cover(epub_path)
    if cov_raw:
        ep_bytes = epub_with_cover(epub_path, cov_raw)
    else:
        with open(epub_path, "rb") as f:
            ep_bytes = f.read()
    with boko.Book.from_bytes(ep_bytes, "epub") as bk:
        azw_bytes = bk.export("azw3", normalize=True)
    cov_sig = hashlib.md5(cov_raw[:512]).hexdigest()[:8] if cov_raw else "0"
    uid = "BK" + hashlib.sha1(
        f"{os.path.basename(epub_path)}|{len(azw_bytes)}|{cov_sig}".encode("utf-8", "replace")
    ).hexdigest()[:8].upper()
    if b"EBOK000000" in azw_bytes:
        azw_bytes = azw_bytes.replace(b"EBOK000000", uid.encode("ascii"), 1)
    with open(out_azw3_path, "wb") as f:
        f.write(azw_bytes)
    return out_azw3_path, uid, cov_raw


def _sanitize_css_for_kfx(css_text):
    """Strip CSS constructs that trigger layout-engine crashes/infinite
    pagination loops in Kindle's KFX YJ renderer (float + negative margins,
    inline-block percentage boxes, negative padding)."""
    css_text = re.sub(r"\bfloat\s*:\s*[^;}\n]+;?", "", css_text, flags=re.I)
    css_text = re.sub(
        r"\b(margin(?:-(?:top|bottom|left|right))?)\s*:\s*-[^;}\n]+",
        r"\1: 0", css_text, flags=re.I)
    css_text = re.sub(
        r"\b(padding(?:-(?:top|bottom|left|right))?)\s*:\s*-[^;}\n]+",
        r"\1: 0", css_text, flags=re.I)
    css_text = re.sub(
        r"\bdisplay\s*:\s*inline-block\b", "display: block",
        css_text, flags=re.I)
    return css_text


def _sanitize_epub_for_kfx(ep_bytes):
    """Clean KFX-hostile CSS (float + negative margins, inline-block) and
    Calibre SVG cover wrappers inside an EPUB ZIP before passing to Boko."""
    try:
        out = io.BytesIO()
        with zipfile.ZipFile(io.BytesIO(ep_bytes), "r") as zin, \
             zipfile.ZipFile(out, "w", compression=zipfile.ZIP_DEFLATED) as zout:
            names = zin.namelist()
            if "mimetype" in names:
                zout.writestr("mimetype", zin.read("mimetype"),
                              compress_type=zipfile.ZIP_STORED)
            for info in zin.infolist():
                if info.filename == "mimetype":
                    continue
                low = info.filename.lower()
                raw = zin.read(info.filename)
                if low.endswith(".css"):
                    txt = _sanitize_css_for_kfx(raw.decode("utf-8", "replace"))
                    zout.writestr(info.filename, txt.encode("utf-8"),
                                  compress_type=zipfile.ZIP_DEFLATED)
                elif low.endswith((".xhtml", ".html", ".htm")):
                    txt = raw.decode("utf-8", "replace")
                    # Unwrap Calibre <svg><image xlink:href="..."/></svg> covers
                    txt = re.sub(
                        r"<svg\b[^>]*>.*?<image\b[^>]*(?:xlink:)?href=\"([^\"]+)\"[^>]*>.*?</svg>",
                        r'<img src="\1" alt="Cover"/>',
                        txt, flags=re.I | re.S)
                    # Clean inline <style> blocks
                    txt = re.sub(
                        r"(<style\b[^>]*>)(.*?)(</style>)",
                        lambda m: m.group(1) + _sanitize_css_for_kfx(m.group(2)) + m.group(3),
                        txt, flags=re.I | re.S)
                    # Clean inline style="..." float / negative margins
                    txt = re.sub(
                        r'(style=")([^"]*)(")',
                        lambda m: m.group(1) + _sanitize_css_for_kfx(m.group(2)) + m.group(3),
                        txt, flags=re.I)
                    zout.writestr(info.filename, txt.encode("utf-8"),
                                  compress_type=zipfile.ZIP_DEFLATED)
                else:
                    zout.writestr(info, raw)
        return out.getvalue()
    except Exception:
        return ep_bytes


def epub_to_kfx(epub_path, out_kfx_path, cover_bytes=None):
    """Convert an EPUB directly to native Kindle .kfx using Boko (Rust).
    Sanitizes KFX-hostile CSS (float + negative margins, inline-block, SVG
    cover wrappers) and runs Boko's optimize() + EPUB normalize=True pass
    before KFX generation so complex EPUBs render cleanly on Kindle.
    Returns (out_kfx_path, kfx_asin, cover_bytes)."""
    if boko is None:
        raise RuntimeError("Boko converter is not available.")
    if not zipfile.is_zipfile(epub_path):
        raise ValueError(
            "This EPUB file is corrupted or incomplete (truncated download). "
            "Try deleting and re-downloading it.")
    cov_raw = cover_bytes or epub_cover(epub_path)
    if cov_raw:
        ep_bytes = epub_with_cover(epub_path, cov_raw)
    else:
        with open(epub_path, "rb") as f:
            ep_bytes = f.read()
    ep_bytes = _sanitize_epub_for_kfx(ep_bytes)
    # Optimize images/assets + normalize XHTML/CSS before KFX export
    try:
        with boko.Book.from_bytes(ep_bytes, "epub") as bk:
            try:
                bk.optimize()
            except Exception:
                pass
            ep_clean = bk.export("epub", normalize=True)
    except Exception:
        ep_clean = ep_bytes
    kfx_bytes = boko.convert(ep_clean, "epub", "kfx")
    with open(out_kfx_path, "wb") as f:
        f.write(kfx_bytes)
    # Kindle matches thumbnails in /system/thumbnails/ by the KFX `ASIN`
    # (32-char hex / ASIN), NOT `book_id`!
    kfx_asin = ""
    m = re.search(rb"ASIN[^0-9A-Za-z]{1,8}([0-9A-Za-z]{10,40})",
                  kfx_bytes[:65536])
    if m:
        kfx_asin = m.group(1).decode("ascii", "ignore").strip()
    if not kfx_asin:
        try:
            with boko.Book.from_bytes(kfx_bytes, "kfx") as bk:
                kfx_asin = (bk.metadata.get("identifier") or "").strip()
        except Exception:
            pass
    return out_kfx_path, kfx_asin, cov_raw


def mobi_to_epub(mobi_path, out_epub_path, title=None, author=None, cover_bytes=None):
    """Standalone MOBI/AZW/AZW3 -> EPUB converter (uses native Rust boko first
    for lossless formatting, falling back to pure-Python PalmDOC extractor)."""
    if boko is not None:
        try:
            boko.convert_file(mobi_path, out_epub_path)
            if os.path.isfile(out_epub_path) and os.path.getsize(out_epub_path) > 1024:
                if cover_bytes:
                    updated = epub_with_cover(out_epub_path, cover_bytes)
                    with open(out_epub_path, "wb") as f:
                        f.write(updated)
                return out_epub_path
        except Exception:
            pass
    mt, ma = mobi_meta(mobi_path)
    title = (title or (mt if mt and mt != "__SKIP__" else "") or
             os.path.splitext(os.path.basename(mobi_path))[0]).strip()
    author = (author or ma or "Unknown").strip()
    emb_cov = cover_bytes or mobi_cover(mobi_path)

    with open(mobi_path, "rb") as f:
        raw = f.read()
    num_recs = struct.unpack(">H", raw[76:78])[0]
    offsets = [struct.unpack(">I", raw[78 + k * 8:82 + k * 8])[0]
               for k in range(num_recs)]
    r0_end = offsets[1] if num_recs > 1 else len(raw)
    r0 = raw[offsets[0]:r0_end]
    comp, _unused, _text_len, text_recs = struct.unpack(">HHIH", r0[:10])
    enc_type = struct.unpack(">H", r0[12:14])[0]
    if enc_type != 0:
        raise ValueError("This MOBI/AZW file is DRM-protected and cannot be converted.")
    if comp not in (1, 2):
        raise ValueError("Unsupported MOBI compression (Huff/CDIC).")
    parts = []
    for k in range(1, min(1 + text_recs, num_recs)):
        st = offsets[k]
        en = offsets[k + 1] if k + 1 < num_recs else len(raw)
        chunk = raw[st:en]
        parts.append(_palmdoc_decompress(chunk) if comp == 2 else chunk)
    text_html = b"".join(parts).decode("utf-8", "replace")
    # Split into sections on pagebreaks or keep as single clean body
    bm = re.search(r"<body[^>]*>(.*?)</body>", text_html, re.I | re.S)
    body = bm.group(1) if bm else text_html
    raw_secs = re.split(r"<mbp:pagebreak\s*/?>", body, flags=re.I)
    chapters = []
    for sec in raw_secs:
        plain = re.sub(r"<[^>]+>", "\n", sec)
        paras = [html.unescape(p).strip() for p in plain.splitlines() if p.strip()]
        if paras:
            chapters.append(paras)
    if not chapters:
        raise ValueError("No readable text found in MOBI file.")

    # Reuse the clean EPUB builder via a small helper
    cov_jpg = None
    if emb_cov:
        try:
            with Image.open(io.BytesIO(emb_cov)) as im:
                rgb = im.convert("RGB")
                if rgb.height > 1200:
                    rgb.thumbnail((900, 1200), Image.LANCZOS)
                jb = io.BytesIO()
                rgb.save(jb, format="JPEG", quality=90, optimize=True)
                cov_jpg = jb.getvalue()
        except Exception:
            cov_jpg = emb_cov
    t_esc = html.escape(title)
    a_esc = html.escape(author)
    uid = "urn:uuid:" + hashlib.md5(f"{title}|{author}|{len(raw)}".encode()).hexdigest()
    manifest = [
        '<item id="ncx" href="toc.ncx" media-type="application/x-dtbncx+xml"/>',
        '<item id="nav" href="nav.xhtml" media-type="application/xhtml+xml" properties="nav"/>',
    ]
    spine, nav_links, ncx_points = [], [], []
    if cov_jpg:
        manifest.append('<item id="cover-img" href="cover.jpg" media-type="image/jpeg" properties="cover-image"/>')
        manifest.append('<item id="cover-page" href="cover.xhtml" media-type="application/xhtml+xml"/>')
        spine.append('<itemref idref="cover-page"/>')
    with zipfile.ZipFile(out_epub_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("mimetype", b"application/epub+zip", compress_type=zipfile.ZIP_STORED)
        zf.writestr(
            "META-INF/container.xml",
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container">\n'
            '  <rootfiles><rootfile full-path="OEBPS/package.opf" media-type="application/oebps-package+xml"/></rootfiles>\n'
            '</container>\n')
        if cov_jpg:
            zf.writestr("OEBPS/cover.jpg", cov_jpg)
            zf.writestr(
                "OEBPS/cover.xhtml",
                '<?xml version="1.0" encoding="utf-8"?><!DOCTYPE html>'
                '<html xmlns="http://www.w3.org/1999/xhtml"><head><title>Cover</title></head>'
                '<body style="margin:0;padding:0;text-align:center;">'
                '<img src="cover.jpg" alt="Cover" style="max-width:100%;max-height:100%;"/>'
                '</body></html>')
        for idx, paras in enumerate(chapters, 1):
            cid = f"ch{idx:03d}"
            fname = f"{cid}.xhtml"
            ch_t = html.escape(paras[0][:60] if len(paras[0]) <= 80 else f"Section {idx}")
            b_html = "\n".join(f"<p>{html.escape(p)}</p>" for p in paras)
            zf.writestr(
                f"OEBPS/{fname}",
                f'<?xml version="1.0" encoding="utf-8"?><!DOCTYPE html>'
                f'<html xmlns="http://www.w3.org/1999/xhtml"><head><title>{ch_t}</title></head>'
                f'<body>\n{b_html}\n</body></html>')
            manifest.append(f'<item id="{cid}" href="{fname}" media-type="application/xhtml+xml"/>')
            spine.append(f'<itemref idref="{cid}"/>')
            nav_links.append(f'<li><a href="{fname}">{ch_t}</a></li>')
            ncx_points.append(
                f'<navPoint id="np{idx}" playOrder="{idx}"><navLabel><text>{ch_t}</text></navLabel>'
                f'<content src="{fname}"/></navPoint>')
        zf.writestr(
            "OEBPS/nav.xhtml",
            f'<?xml version="1.0" encoding="utf-8"?><!DOCTYPE html>'
            f'<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops">'
            f'<head><title>{t_esc}</title></head><body><nav epub:type="toc"><h1>Contents</h1><ol>'
            + "".join(nav_links) + '</ol></nav></body></html>')
        zf.writestr(
            "OEBPS/toc.ncx",
            f'<?xml version="1.0" encoding="UTF-8"?>'
            f'<ncx xmlns="http://www.daisy.org/z3986/2005/ncx/" version="2005-1">'
            f'<head><meta name="dtb:uid" content="{uid}"/></head>'
            f'<docTitle><text>{t_esc}</text></docTitle><navMap>'
            + "".join(ncx_points) + '</navMap></ncx>')
        cov_meta = '<meta name="cover" content="cover-img"/>' if cov_jpg else ""
        zf.writestr(
            "OEBPS/package.opf",
            f'<?xml version="1.0" encoding="UTF-8"?>\n'
            f'<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="uid">\n'
            f'  <metadata xmlns:dc="http://purl.org/dc/elements/1.1/">\n'
            f'    <dc:identifier id="uid">{uid}</dc:identifier>\n'
            f'    <dc:title>{t_esc}</dc:title><dc:creator>{a_esc}</dc:creator>\n'
            f'    <dc:language>en</dc:language>{cov_meta}\n'
            f'  </metadata>\n  <manifest>\n    ' + "\n    ".join(manifest)
            + '\n  </manifest>\n  <spine toc="ncx">\n    ' + "\n    ".join(spine)
            + '\n  </spine>\n</package>\n')
    return out_epub_path


def _is_kepub_path(path):
    return (path or "").lower().endswith(".kepub.epub")


def _kepub_stem(filename):
    base = os.path.basename(filename or "")
    low = base.lower()
    if low.endswith(".kepub.epub"):
        return base[:-len(".kepub.epub")]
    return os.path.splitext(base)[0]


_KEPUB_TOK_RE = re.compile(
    r"<\?.*?\?>|<!--.*?-->|<!\[CDATA\[.*?\]\]>|<!DOCTYPE[^>]*>"
    r"|</[A-Za-z0-9_:\-]+\s*>"
    r'|<[A-Za-z0-9_:\-]+(?:"[^"]*"|\'[^\']*\'|[^>"\'])*>'
    r"|[^<]+",
    re.S,
)
_KEPUB_SKIP_TAGS = frozenset({
    "script", "style", "svg", "math", "pre", "code",
    "textarea", "select", "option", "title", "head",
    "rt", "rp", "ruby",
})
_KEPUB_BLOCK_TAGS = frozenset({
    "p", "div", "h1", "h2", "h3", "h4", "h5", "h6",
    "li", "blockquote", "td", "th", "dt", "dd",
    "figcaption", "address", "section", "article",
})


def _tag_local_name(tok):
    m = re.match(r"^</?\s*(?:[A-Za-z0-9_\-]+:)?([A-Za-z0-9_\-]+)", tok)
    return m.group(1).lower() if m else ""


def _xhtml_to_kepub(text):
    """Add Kobo KEPUB wrappers (#book-columns/#book-inner + koboSpan) to an
    XHTML content document without altering CSS, entities, or namespaces."""
    if 'id="book-columns"' in text or "koboSpan" in text:
        return text
    out = []
    in_body = False
    skip_depth = 0
    para_idx = 1
    seg_idx = 0
    for tok in _KEPUB_TOK_RE.findall(text):
        if tok.startswith("<?") or tok.startswith("<!"):
            out.append(tok)
            continue
        if tok.startswith("</"):
            name = _tag_local_name(tok)
            if name == "body" and in_body:
                out.append("</div></div>")
                in_body = False
            elif name in _KEPUB_SKIP_TAGS and skip_depth > 0:
                skip_depth -= 1
            out.append(tok)
            continue
        if tok.startswith("<"):
            name = _tag_local_name(tok)
            self_closing = tok.rstrip().endswith("/>")
            out.append(tok)
            if name == "body" and not self_closing:
                in_body = True
                out.append('<div id="book-columns"><div id="book-inner">')
            elif not self_closing:
                if name in _KEPUB_SKIP_TAGS:
                    skip_depth += 1
                if in_body and name in _KEPUB_BLOCK_TAGS:
                    para_idx += 1
                    seg_idx = 0
            continue
        # Text node
        if in_body and skip_depth == 0 and tok.strip():
            # Preserve exact leading/trailing whitespace outside koboSpan
            lead_len = len(tok) - len(tok.lstrip())
            trail_len = len(tok) - len(tok.rstrip())
            lead = tok[:lead_len]
            trail = tok[len(tok) - trail_len:] if trail_len else ""
            core = tok[lead_len:len(tok) - trail_len if trail_len else len(tok)]
            if lead:
                out.append(lead)
            parts = re.split(r"((?<=[.!?])\s+)", core)
            for p in parts:
                if not p:
                    continue
                if p.strip():
                    seg_idx += 1
                    out.append(
                        f'<span class="koboSpan" id="kobo.{para_idx}.{seg_idx}">'
                        f"{p}</span>")
                else:
                    out.append(p)
            if trail:
                out.append(trail)
        else:
            out.append(tok)
    return "".join(out)


def _kepub_xhtml_to_epub(text):
    """Strip Kobo KEPUB wrappers (#book-columns/#book-inner + koboSpan) back
    to standard EPUB XHTML without altering CSS, entities, or namespaces."""
    if "koboSpan" not in text and "book-columns" not in text and "book-inner" not in text:
        return text
    out = []
    span_stack = []
    div_stack = []
    for tok in _KEPUB_TOK_RE.findall(text):
        if tok.startswith("<?") or tok.startswith("<!"):
            out.append(tok)
            continue
        if tok.startswith("</"):
            name = _tag_local_name(tok)
            if name == "span" and span_stack:
                if span_stack.pop():
                    continue
            elif name == "div" and div_stack:
                if div_stack.pop():
                    continue
            out.append(tok)
            continue
        if tok.startswith("<"):
            name = _tag_local_name(tok)
            self_closing = tok.rstrip().endswith("/>")
            if not self_closing and name == "span":
                is_kobo = bool(re.search(
                    r'\bclass\s*=\s*["\'][^"\']*\bkoboSpan\b[^"\']*["\']', tok, re.I))
                span_stack.append(is_kobo)
                if is_kobo:
                    continue
            elif not self_closing and name == "div":
                is_wrapper = bool(re.search(
                    r'\bid\s*=\s*["\'](?:book-columns|book-inner)["\']', tok, re.I))
                div_stack.append(is_wrapper)
                if is_wrapper:
                    continue
            out.append(tok)
            continue
        out.append(tok)
    return "".join(out)


def _epub_spine_xhtml_entries(zf):
    """Return archive entry names for spine XHTML content documents."""
    names = set(zf.namelist())
    opf_path = None
    cont = next((n for n in names if n.endswith("container.xml")), None)
    if cont:
        cm = re.search(r'full-path="([^"]+)"',
                       zf.read(cont).decode("utf-8", "replace"))
        if cm:
            opf_path = cm.group(1)
    if not opf_path or opf_path not in names:
        opf_path = next((n for n in names if n.endswith(".opf")), None)
    if not opf_path or opf_path not in names:
        return {n for n in names if n.lower().endswith((".xhtml", ".html", ".htm"))}
    opf_dir = os.path.dirname(opf_path)
    opf_text = zf.read(opf_path).decode("utf-8", "replace")
    id_to_href = {}
    nav_ids = set()
    for it in re.findall(r"<item\b[^>]+>", opf_text, re.I):
        idm = re.search(r'id="([^"]+)"', it, re.I)
        hm = re.search(r'href="([^"]+)"', it, re.I)
        mtm = re.search(r'media-type="([^"]+)"', it, re.I)
        if not idm or not hm:
            continue
        iid = idm.group(1)
        mt = (mtm.group(1) if mtm else "").lower()
        if mt != "application/xhtml+xml" and not hm.group(1).lower().endswith((".xhtml", ".html", ".htm")):
            continue
        if re.search(r'properties="[^"]*\bnav\b[^"]*"', it, re.I):
            nav_ids.add(iid)
        href = urllib.parse.unquote(hm.group(1))
        full = (f"{opf_dir}/{href}" if opf_dir else href).lstrip("/")
        parts = []
        for p in full.split("/"):
            if p == "..":
                if parts:
                    parts.pop()
            elif p and p != ".":
                parts.append(p)
        id_to_href[iid] = "/".join(parts)
    entries = set()
    for ir in re.findall(r"<itemref\b[^>]+>", opf_text, re.I):
        rm = re.search(r'idref="([^"]+)"', ir, re.I)
        if rm and rm.group(1) in id_to_href and rm.group(1) not in nav_ids:
            cand = id_to_href[rm.group(1)]
            if cand in names:
                entries.add(cand)
    return entries or {n for n in names if n.lower().endswith((".xhtml", ".html", ".htm"))}


def epub_to_kepub(epub_path, out_kepub_path, cover_bytes=None):
    """Convert an EPUB to Kobo KEPUB (.kepub.epub) using pure Python so Kobo
    opens it in its modern ACCESS/WebKit engine instead of legacy RMSDK."""
    if cover_bytes:
        src_bytes = epub_with_cover(epub_path, cover_bytes)
        src_ctx = io.BytesIO(src_bytes)
    else:
        src_ctx = epub_path
    with zipfile.ZipFile(src_ctx, "r") as zin:
        names = zin.namelist()
        spine_set = _epub_spine_xhtml_entries(zin)
        with zipfile.ZipFile(out_kepub_path, "w",
                             compression=zipfile.ZIP_DEFLATED) as zout:
            if "mimetype" in names:
                zout.writestr("mimetype", zin.read("mimetype"),
                              compress_type=zipfile.ZIP_STORED)
            for info in zin.infolist():
                if info.filename == "mimetype":
                    continue
                raw = zin.read(info.filename)
                if info.filename in spine_set:
                    txt = raw.decode("utf-8", "replace")
                    txt = _xhtml_to_kepub(txt)
                    zout.writestr(info.filename, txt.encode("utf-8"),
                                  compress_type=zipfile.ZIP_DEFLATED)
                else:
                    zout.writestr(info, raw)
    return out_kepub_path


def kepub_to_epub(kepub_path, out_epub_path, cover_bytes=None):
    """Convert a Kobo KEPUB (.kepub.epub) back to a clean standard .epub."""
    if cover_bytes:
        src_bytes = epub_with_cover(kepub_path, cover_bytes)
        src_ctx = io.BytesIO(src_bytes)
    else:
        src_ctx = kepub_path
    with zipfile.ZipFile(src_ctx, "r") as zin:
        names = zin.namelist()
        with zipfile.ZipFile(out_epub_path, "w",
                             compression=zipfile.ZIP_DEFLATED) as zout:
            if "mimetype" in names:
                zout.writestr("mimetype", zin.read("mimetype"),
                              compress_type=zipfile.ZIP_STORED)
            for info in zin.infolist():
                if info.filename == "mimetype":
                    continue
                raw = zin.read(info.filename)
                if info.filename.lower().endswith((".xhtml", ".html", ".htm")):
                    txt = raw.decode("utf-8", "replace")
                    txt = _kepub_xhtml_to_epub(txt)
                    zout.writestr(info.filename, txt.encode("utf-8"),
                                  compress_type=zipfile.ZIP_DEFLATED)
                else:
                    zout.writestr(info, raw)
    return out_epub_path


def _prune_empty_dirs(start_dir, stop_root):
    """Remove empty directories walking upward from start_dir, stopping before
    stop_root (never removes stop_root or any SYS_DIRS directory)."""
    if not start_dir or not stop_root:
        return
    try:
        stop_norm = os.path.normcase(os.path.abspath(stop_root))
        cur = os.path.abspath(start_dir)
    except OSError:
        return
    while True:
        cur_norm = os.path.normcase(cur)
        if cur_norm == stop_norm:
            break
        try:
            if os.path.commonpath([cur_norm, stop_norm]) != stop_norm:
                break
        except ValueError:
            break
        if os.path.basename(cur).lower() in SYS_DIRS:
            break
        try:
            os.rmdir(cur)
        except OSError:
            break
        parent = os.path.dirname(cur)
        if parent == cur:
            break
        cur = parent


def _sql_like_escape(s):
    return s.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")


def clear_kobo_cover_cache(kobo_root, book_path):
    """Remove cached Kobo cover thumbnails in <Kobo>/.kobo-images/ for
    book_path so Kobo immediately regenerates the new cover from the updated
    EPUB on unplug. Queries KoboReader.sqlite read-only to find ImageId."""
    if not kobo_root or not book_path:
        return
    img_root = os.path.join(kobo_root, ".kobo-images")
    if not os.path.isdir(img_root):
        return
    image_ids = set()
    rel = os.path.relpath(book_path, kobo_root).replace("\\", "/")
    base = os.path.basename(book_path)
    # 1. Read-only lookup of exact ImageId in .kobo/KoboReader.sqlite
    db_path = os.path.join(kobo_root, ".kobo", "KoboReader.sqlite")
    if os.path.isfile(db_path):
        try:
            import sqlite3
            uri = "file:" + urllib.parse.quote(db_path.replace("\\", "/")) + "?mode=ro"
            con = sqlite3.connect(uri, uri=True, timeout=3)
            try:
                cur = con.cursor()
                exact_id = f"file:///mnt/onboard/{rel}"
                for row in cur.execute(
                        "SELECT ImageId FROM content WHERE ContentID = ? AND ImageId IS NOT NULL",
                        (exact_id,)):
                    if row[0]:
                        image_ids.add(str(row[0]))
                if not image_ids:
                    for row in cur.execute(
                            "SELECT ImageId FROM content WHERE ContentID LIKE ? ESCAPE '\\' AND ImageId IS NOT NULL",
                            (f"%{_sql_like_escape(rel)}",)):
                        if row[0]:
                            image_ids.add(str(row[0]))
                if not image_ids:
                    for row in cur.execute(
                            "SELECT ImageId FROM content WHERE ContentID LIKE ? ESCAPE '\\' AND ImageId IS NOT NULL",
                            (f"%{_sql_like_escape(base)}",)):
                        if row[0]:
                            image_ids.add(str(row[0]))
            finally:
                con.close()
        except Exception:
            pass
    # 2. Fallback: Kobo's default ImageId format replaces punctuation with '_'
    if not image_ids:
        san = re.sub(r"[^A-Za-z0-9]", "_", base)
        if len(san) >= 6:
            image_ids.add(san)
    if not image_ids:
        return
    try:
        for r, _ds, fs in os.walk(img_root, topdown=False):
            removed_any = False
            for fn in fs:
                if any(iid in fn for iid in image_ids):
                    try:
                        os.remove(os.path.join(r, fn))
                        removed_any = True
                    except OSError:
                        pass
            if removed_any:
                _prune_empty_dirs(r, img_root)
    except OSError:
        pass


def write_kindle_asin_thumbnail(kindle_root, asin, img_bytes):
    """Write <kindle>/system/thumbnails/thumbnail_<ID>_(EBOK|PDOC)_portrait.jpg
    so Kindle displays the book's cover immediately over USB."""
    if not kindle_root or not asin or not img_bytes:
        return
    tdir = os.path.join(kindle_root, "system", "thumbnails")
    if not os.path.isdir(tdir):
        return
    try:
        with Image.open(io.BytesIO(img_bytes)) as im:
            rgb = im.convert("RGB")
            rgb.thumbnail((330, 500), Image.LANCZOS)
            buf = io.BytesIO()
            rgb.save(buf, format="JPEG", quality=90, optimize=True)
            jpg = buf.getvalue()
        for kind_tag in ("EBOK", "PDOC"):
            tpath = os.path.join(tdir, f"thumbnail_{asin}_{kind_tag}_portrait.jpg")
            with open(tpath, "wb") as f:
                f.write(jpg)
        _KINDLE_THUMB_INDEX.pop(kindle_root, None)
    except Exception:
        pass


def _clean_author(a):
    if not a:
        return None
    # Strip redundant bracketed sort-name like "Stephen King [King, Stephen]"
    a = re.sub(r"\s*\[[^\]]+\]\s*", " ", a).strip(" ;,")
    return re.sub(r"\s+", " ", a).strip() or None


def _clean_book_stem(stem):
    """Normalize noisy Kindle/Z-Library filenames: strip Send-to-Kindle IDs,
    Z-Library/ASIN tags, and extract (title, author)."""
    s = stem.strip()
    if s.endswith(" - Unknown"):
        s = s[:-10].strip()
    # Strip trailing Kindle ASIN / Send-to-Kindle alphanumeric IDs (e.g.
    # _RLUU2A..., _FSM..., _L23VQM..., _B08FHBV4ZX, _EBOK, _PDOC)
    s = re.sub(r"(?:_+(?:EBOK|PDOC))+$", "", s, flags=re.I)
    s = re.sub(r"_+[A-Z0-9]{8,40}$", "", s)
    s = re.sub(r"[_\-\s]+B0[0-9A-Z]{8}$", "", s, flags=re.I)
    # Strip site tags like (Z-Library), (z-lib.org), (1lib.us)
    s = re.sub(r"\s*\([^)]*(?:z-lib|1lib|anna'?s\s*archive|libgen)[^)]*\)",
               "", s, flags=re.I).strip()
    # Convert Kindle's filename-safe colon replacement ("Title_ Subtitle")
    s = re.sub(r"_\s+", ": ", s)
    if "_" in s and " " not in s:
        s = s.replace("_", " ")
    s = re.sub(r"\s+", " ", s).strip()
    # Parse "Title -- Author"
    if " -- " in s:
        parts = [p.strip() for p in s.split(" -- ") if p.strip()]
        if len(parts) >= 2:
            return parts[0], _clean_author(parts[1])
    # Parse "Title (Author Name)" (common Z-Library / Calibre naming)
    m = re.match(r"^(.+?)\s*\(([^()]{3,60})\)\s*$", s)
    if m:
        t_part, a_part = m.group(1).strip(), m.group(2).strip()
        if not re.search(r"\b(?:edition|vol\.?|book\s+\d+|series|novel|\d{4})\b",
                         a_part, re.I):
            return t_part, _clean_author(a_part)
    # Parse "Author - Title" or "Title - Author"
    if " - " in s:
        left, right = s.split(" - ", 1)
        if len(right) > len(left):
            return right.strip(), _clean_author(left.strip())
        return left.strip(), _clean_author(right.strip())
    return s, None


def book_meta(path, ext):
    ext = (ext or "").lower()
    if ext == ".epub":
        t, a = epub_meta(path)
        if t or a:
            return t, a
    if ext in (".mobi", ".azw", ".azw2", ".azw3"):
        t, a = mobi_meta(path)
        if t or a:
            return t, a
    if ext == ".kfx" and boko is not None:
        try:
            with boko.Book.open(path) as bk:
                m = bk.metadata
                t = (m.get("title") or "").strip()
                authors = [x.strip() for x in (m.get("authors") or []) if x and x.strip()]
                a = ", ".join(authors)
            if t or a:
                return t or None, _clean_author(a)
        except Exception:
            pass
    stem = os.path.splitext(os.path.basename(path))[0]
    return _clean_book_stem(stem)


# ---------------------------------------------------------------- devices

def classify_device(path, label=""):
    L = (label or "").upper()
    if L.startswith("KINDLE") or L.startswith("FIRE"):
        return "kindle"
    if L.startswith("KOBO"):
        return "kobo"
    if os.path.isdir(os.path.join(path, ".kobo")):
        return "kobo"
    # A Kindle's internal storage has documents/ + system/ at its root.
    if (os.path.isdir(os.path.join(path, "documents"))
            and os.path.isdir(os.path.join(path, "system"))):
        return "kindle"
    return None


def detect_devices():
    devices = []
    if sys.platform == "win32":
        import ctypes
        for letter in string.ascii_uppercase:
            root = letter + ":\\"
            if not os.path.isdir(root):
                continue
            buf = ctypes.create_unicode_buffer(260)
            try:
                ctypes.windll.kernel32.GetVolumeInformationW(
                    root, buf, 260, None, None, None, None, 0)
                label = buf.value
            except OSError:
                label = ""
            kind = classify_device(root, label)
            if kind:
                devices.append({"kind": kind, "label": label or letter,
                                "path": root, "name": f"{label or letter} ({kind})"})
    elif sys.platform == "darwin":
        try:
            names = os.listdir("/Volumes")
        except OSError:
            names = []
        for name in names:
            path = os.path.join("/Volumes", name)
            try:
                if not os.path.isdir(path) or os.path.realpath(path) == "/":
                    continue
            except OSError:
                continue
            kind = classify_device(path, name)
            if kind:
                devices.append({"kind": kind, "label": name,
                                "path": path, "name": f"{name} ({kind})"})
    return devices


def load_zlib_account():
    """Load saved Z-Library account cookies (decrypting remix_userkey on Windows)."""
    if not os.path.isfile(ZLIB_ACCOUNT_PATH):
        return {}
    try:
        with open(ZLIB_ACCOUNT_PATH, encoding="utf-8") as f:
            acct = json.load(f) or {}
        if acct.get("remix_userkey") and zlib_anon:
            acct["remix_userkey"] = zlib_anon._decrypt_password(
                acct["remix_userkey"])
        return acct
    except Exception:
        return {}


def save_zlib_account(acct):
    os.makedirs(os.path.dirname(ZLIB_ACCOUNT_PATH), exist_ok=True)
    stored = dict(acct)
    if stored.get("remix_userkey") and zlib_anon:
        stored["remix_userkey"] = zlib_anon._encrypt_password(
            stored["remix_userkey"])
    with open(ZLIB_ACCOUNT_PATH, "w", encoding="utf-8") as f:
        json.dump(stored, f, indent=2)
    if sys.platform != "win32":
        try:
            os.chmod(ZLIB_ACCOUNT_PATH, 0o600)
        except OSError:
            pass


def clear_zlib_account():
    try:
        if os.path.isfile(ZLIB_ACCOUNT_PATH):
            os.remove(ZLIB_ACCOUNT_PATH)
    except OSError:
        pass


def load_glm_config():
    """Load saved Z.ai/BigModel GLM Coding Plan configuration."""
    cfg = {
        "api_key": "",
        "base_url": GLM_DEFAULT_BASE_URL,
        "model": GLM_DEFAULT_MODEL,
        "include_library": True,
    }
    if not os.path.isfile(GLM_CONFIG_PATH):
        return cfg
    try:
        with open(GLM_CONFIG_PATH, encoding="utf-8") as f:
            raw = json.load(f) or {}
        if isinstance(raw, dict):
            if raw.get("base_url"):
                cfg["base_url"] = str(raw["base_url"]).strip().rstrip("/")
            if raw.get("model"):
                cfg["model"] = str(raw["model"]).strip()
            if "include_library" in raw:
                cfg["include_library"] = bool(raw["include_library"])
            key = raw.get("api_key") or ""
            if key and zlib_anon:
                try:
                    key = zlib_anon._decrypt_password(key)
                except Exception:
                    key = ""
            cfg["api_key"] = str(key).strip()
    except Exception:
        pass
    return cfg


def save_glm_config(cfg):
    os.makedirs(os.path.dirname(GLM_CONFIG_PATH) or ".", exist_ok=True)
    stored = {
        "base_url": (cfg.get("base_url") or GLM_DEFAULT_BASE_URL).strip().rstrip("/"),
        "model": (cfg.get("model") or GLM_DEFAULT_MODEL).strip(),
        "include_library": bool(cfg.get("include_library", True)),
        "api_key": "",
    }
    api_key = (cfg.get("api_key") or "").strip()
    if api_key:
        stored["api_key"] = (zlib_anon._encrypt_password(api_key)
                             if zlib_anon else api_key)
    with open(GLM_CONFIG_PATH, "w", encoding="utf-8") as f:
        json.dump(stored, f, indent=2)
    if sys.platform != "win32":
        try:
            os.chmod(GLM_CONFIG_PATH, 0o600)
        except OSError:
            pass


def clear_glm_config_key():
    cfg = load_glm_config()
    cfg["api_key"] = ""
    save_glm_config(cfg)


_GLM_TOOLS = [
    {
        "type": "function",
        "function": {
            "name": "get_user_library",
            "description": (
                "Return the list of books already in the user's local Library "
                "and connected Kindle/Kobo so you can match their taste and "
                "avoid recommending books they already own."
            ),
            "parameters": {"type": "object", "properties": {}},
        },
    },
    {
        "type": "function",
        "function": {
            "name": "search_catalog",
            "description": (
                "Search the Z-Library catalog for real downloadable English "
                "books matching a title, author, topic, or keyword query."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "query": {"type": "string", "description": "Search query"},
                    "limit": {
                        "type": "integer",
                        "description": "Max books to return (1-10)",
                    },
                },
                "required": ["query"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "show_recommendations",
            "description": (
                "Display your final curated book recommendations inside the "
                "app for the user to browse, open, and download."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "summary": {
                        "type": "string",
                        "description": "Short friendly overview of these picks (1-2 sentences).",
                    },
                    "books": {
                        "type": "array",
                        "items": {
                            "type": "object",
                            "properties": {
                                "title": {"type": "string"},
                                "author": {"type": "string"},
                                "reason": {
                                    "type": "string",
                                    "description": "One concise sentence on why this book fits.",
                                },
                            },
                            "required": ["title", "author", "reason"],
                        },
                    },
                },
                "required": ["summary", "books"],
            },
        },
    },
]


def _glm_chat_completion(cfg, messages, tools=None, timeout=60,
                         response_format=None, max_tokens=2048):
    """Call an OpenAI-compatible chat completions endpoint (Z.ai,
    OpenCode Zen Free, OpenRouter, or custom) strictly over HTTPS."""
    base_url = (cfg.get("base_url") or GLM_DEFAULT_BASE_URL).strip().rstrip("/")
    _require_https_url(base_url)
    api_key = (cfg.get("api_key") or "").strip()
    if not api_key:
        if not _ai_needs_api_key(base_url):
            api_key = "public"
        else:
            raise ValueError("No API key configured. Add one in Settings.")
    endpoint = (base_url if base_url.endswith("/chat/completions")
                else f"{base_url}/chat/completions")
    payload = {
        "model": (cfg.get("model") or GLM_DEFAULT_MODEL).strip(),
        "messages": messages,
        "temperature": 0.7,
    }
    if max_tokens:
        payload["max_tokens"] = int(max_tokens)
    if response_format is not None:
        payload["response_format"] = response_format
    if tools:
        payload["tools"] = tools
        payload["tool_choice"] = "auto"
    body = json.dumps(payload).encode("utf-8")
    hdrs = {
        "Content-Type": "application/json",
        "Authorization": f"Bearer {api_key}",
        "User-Agent": UA,
    }
    if "openrouter.ai" in base_url.lower():
        hdrs["X-Title"] = "Z-Library Browser"
    req = urllib.request.Request(
        endpoint,
        data=body,
        method="POST",
        headers=hdrs,
    )
    try:
        with _https_urlopen(req, timeout=timeout) as resp:
            raw = resp.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        err_body = ""
        try:
            err_body = e.read().decode("utf-8", "replace")[:400]
        except Exception:
            pass
        detail = err_body
        try:
            parsed = json.loads(err_body)
            em = parsed.get("error") or parsed
            if isinstance(em, dict) and em.get("message"):
                detail = em["message"]
        except Exception:
            pass
        raise RuntimeError(f"AI API error (HTTP {e.code}): {detail or e.reason}")
    data = json.loads(raw)
    if isinstance(data, dict) and data.get("error"):
        em = data["error"]
        msg = em.get("message") if isinstance(em, dict) else str(em)
        raise RuntimeError(f"AI API error: {msg}")
    return data


def _extract_glm_json_recs(text):
    """Parse recommendations JSON from model text (handles fenced blocks,
    raw JSON objects, bare JSON arrays, and trailing commas)."""
    if not text:
        return None
    cands = re.findall(r"```(?:json)?\s*([\[{].*?[\]}])\s*```", text, re.S | re.I)
    cands.append(text)
    for blob in cands:
        # 1. Try JSON object {"summary": ..., "books": [...]}
        st = blob.find("{")
        en = blob.rfind("}")
        if st >= 0 and en > st:
            piece = blob[st:en + 1]
            for attempt in (piece, re.sub(r",\s*([}\]])", r"\1", piece)):
                try:
                    obj = json.loads(attempt)
                    if isinstance(obj, dict) and isinstance(
                            obj.get("books") or obj.get("recommendations"), (list, str)):
                        if "books" not in obj and "recommendations" in obj:
                            obj["books"] = obj["recommendations"]
                        return obj
                except Exception:
                    pass
        # 2. Try bare JSON array [{"title": ..., "author": ..., "reason": ...}]
        sa = blob.find("[")
        ea = blob.rfind("]")
        if sa >= 0 and ea > sa:
            piece = blob[sa:ea + 1]
            for attempt in (piece, re.sub(r",\s*([}\]])", r"\1", piece)):
                try:
                    arr = json.loads(attempt)
                    if isinstance(arr, list) and arr:
                        return {"summary": "", "books": arr}
                except Exception:
                    pass
    return None


def _parse_text_bullet_recs(text):
    """Last-resort parser for numbered/bulleted book lists if a model ignores
    JSON instructions (e.g. '1. **Joyland** by Stephen King — blurb')."""
    if not text:
        return []
    books = []
    for raw_line in text.splitlines():
        line = raw_line.strip()
        m = re.match(r"^(?:\d+[.)]\s*|[-*•]\s+)(.+)$", line)
        if not m:
            continue
        body = re.sub(r"\*\*|\*", "", m.group(1)).strip()
        if len(body) < 4:
            continue
        reason = ""
        for sep in (": ", " — ", " – "):
            if sep in body:
                head, tail = body.split(sep, 1)
                # Treat tail as reason only if head looks like "Title by Author"
                # or "Title — Author"
                if " by " in head.lower() or sep == ": ":
                    body, reason = head.strip(), tail.strip()
                    break
        title, author = body, ""
        if " by " in body.lower():
            idx = body.lower().rfind(" by ")
            title, author = body[:idx].strip(), body[idx + 4:].strip()
        elif " — " in body:
            title, author = [p.strip() for p in body.split(" — ", 1)]
        elif " - " in body:
            title, author = [p.strip() for p in body.split(" - ", 1)]
        title = title.strip().strip('"“”')
        if title and len(title) <= 120:
            books.append({"title": title, "author": author, "reason": reason})
    return books


def _normalize_rec_books(raw_books):
    if isinstance(raw_books, str):
        try:
            raw_books = json.loads(raw_books)
        except Exception:
            fb = _extract_glm_json_recs(raw_books)
            raw_books = fb.get("books") if fb else None
    clean = []
    if not isinstance(raw_books, list):
        return clean
    for item in raw_books:
        if isinstance(item, str):
            s = item.strip()
            if not s:
                continue
            if " — " in s:
                t, a = s.split(" — ", 1)
            elif " - " in s:
                t, a = s.split(" - ", 1)
            elif " by " in s.lower():
                idx_by = s.lower().rfind(" by ")
                t, a = s[:idx_by], s[idx_by + 4:]
            else:
                t, a = s, ""
            t = t.strip().strip('"“”')
            a = a.strip()
            if t:
                clean.append({"title": t, "author": a, "reason": ""})
            continue
        if not isinstance(item, dict):
            continue
        t = str(item.get("title") or item.get("name")
                or item.get("book") or "").strip()
        if not t:
            continue
        a = str(item.get("author") or item.get("writer") or "").strip()
        r = str(item.get("reason") or item.get("why")
                or item.get("description") or item.get("blurb") or "").strip()
        clean.append({"title": t, "author": a, "reason": r})
    return clean


def glm_recommend_books(cfg, prompt, get_library_fn, search_catalog_fn,
                        on_status=None, max_turns=2, history=None):
    """Ask the configured AI model for structured JSON book recommendations.
    Pre-attaches the user's library inline and uses direct JSON output
    (much faster and far more reliable across GLM-5.3-Flash, GLM-5.1,
    OpenCode Free, and OpenRouter than nested tool_calls)."""
    include_lib = bool(cfg.get("include_library", True))
    sys_parts = [
        "You are an expert book recommender built into Z-Library Browser.",
        "Always recommend real, well-known, widely available English books.",
    ]
    if include_lib and get_library_fn is not None:
        owned = get_library_fn() or []
        if owned:
            owned_lines = []
            for b in owned[:250]:
                if isinstance(b, dict):
                    t = (b.get("title") or "").strip()
                    a = (b.get("author") or "").strip()
                    if t:
                        owned_lines.append(f"{t} — {a}" if a else t)
                elif isinstance(b, str) and b.strip():
                    owned_lines.append(b.strip())
            if owned_lines:
                sys_parts.append(
                    "Books already in the user's library/device (use for taste "
                    "and DO NOT recommend these unless asked):\n"
                    + "\n".join(owned_lines))
    sys_parts.append(
        "If earlier conversation turns are provided, treat the new user "
        "message as a follow-up — respect preferences/exclusions from prior "
        "turns, handle references like '#2' or 'more like the first one', and "
        "do not repeat previously recommended books unless asked.\n"
        "Respond ONLY with a valid JSON object matching this exact schema "
        "(no markdown fences, no commentary outside JSON):\n"
        '{"summary": "1-2 sentence overview", '
        '"books": [{"title": "Exact Book Title", "author": "Author Name", '
        '"reason": "One crisp sentence on why this fits."}]}\n'
        "Include 4 to 8 books in the books array."
    )
    messages = [{"role": "system", "content": "\n\n".join(sys_parts)}]
    for h in (history or [])[-12:]:
        role = h.get("role")
        content = h.get("content")
        if role in ("user", "assistant") and content:
            messages.append({"role": role, "content": content})
    messages.append({"role": "user", "content": prompt.strip()})

    resp = None
    try:
        resp = _glm_chat_completion(
            cfg, messages,
            response_format={"type": "json_object"},
            max_tokens=2048)
    except RuntimeError as ex:
        low = str(ex).lower()
        if any(w in low for w in ("response_format", "json_object", "unsupported", "invalid parameter")):
            resp = _glm_chat_completion(cfg, messages, max_tokens=2048)
        else:
            raise

    choices = (resp or {}).get("choices") or []
    msg = (choices[0].get("message") or {}) if choices else {}
    content = (msg.get("content") or "").strip()
    if not content:
        content = (msg.get("reasoning_content") or "").strip()

    parsed = _extract_glm_json_recs(content)
    summary = str((parsed or {}).get("summary") or "").strip()
    clean_books = _normalize_rec_books((parsed or {}).get("books"))

    # Fallback: if a model returned a numbered/bulleted list instead of JSON
    if not clean_books and content:
        clean_books = _parse_text_bullet_recs(content)

    # Also handle models that still spontaneously emit tool_calls
    if not clean_books and msg.get("tool_calls"):
        for tc in msg.get("tool_calls") or []:
            raw_args = (tc.get("function") or {}).get("arguments") or "{}"
            try:
                args = json.loads(raw_args) if isinstance(raw_args, str) else raw_args
            except Exception:
                args = _extract_glm_json_recs(str(raw_args)) or {}
            if isinstance(args, dict):
                if not summary and args.get("summary"):
                    summary = str(args["summary"]).strip()
                clean_books.extend(_normalize_rec_books(
                    args.get("books") or args.get("recommendations")))

    if not clean_books:
        snippet = re.sub(r"\s+", " ", content)[:200]
        raise RuntimeError(
            f"Could not parse a book list from the AI reply"
            + (f" (got: {snippet})" if snippet else " (empty response)."))

    return {
        "summary": summary,
        "books": clean_books,
        "catalog_cache": {},
    }


def zlib_login(domain, email, password):
    """Sign in to a Z-Library mirror via /eapi/user/login (falling back to
    /rpc.php) and return {'email', 'remix_userid', 'remix_userkey', 'limit'}."""
    sess = zlib_anon.Session(domain, timeout=20)
    # Solve browser check first so POST succeeds cleanly
    sess.get_html("/login")
    ck = "; ".join(f"{k}={v}" for k, v in sess.cookies.items())
    hdrs = {
        "User-Agent": UA,
        "Accept-Language": "en-US,en;q=0.9",
        "X-Requested-With": "XMLHttpRequest",
        "Referer": f"https://{domain}/login",
        "Content-Type": "application/x-www-form-urlencoded",
    }
    if ck:
        hdrs["Cookie"] = ck

    # 1. Official /eapi/user/login endpoint
    data = urllib.parse.urlencode(
        {"email": email, "password": password}).encode("utf-8")
    req = urllib.request.Request(
        f"https://{domain}/eapi/user/login", data=data, headers=hdrs)
    try:
        resp = urllib.request.urlopen(req, timeout=20)
        raw = resp.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        raw = e.read().decode("utf-8", "replace")
        resp = e
    try:
        obj = json.loads(raw)
    except json.JSONDecodeError:
        obj = {}
    if obj.get("success") == 1 and isinstance(obj.get("user"), dict):
        u = obj["user"]
        uid = str(u.get("id") or "")
        ukey = str(u.get("remix_userkey") or "")
        if uid and ukey:
            return {
                "email": u.get("email") or email,
                "remix_userid": uid,
                "remix_userkey": ukey,
                "limit": u.get("downloads_limit") or "",
            }
    if obj.get("error"):
        raise RuntimeError(str(obj["error"]))

    # 2. Fallback: web /rpc.php login
    data2 = urllib.parse.urlencode({
        "isModal": "true", "email": email, "password": password,
        "site_mode": "books", "action": "login",
        "redirectUrl": "", "gg_json_mode": "1",
    }).encode("utf-8")
    req2 = urllib.request.Request(
        f"https://{domain}/rpc.php", data=data2, headers=hdrs)
    try:
        resp2 = urllib.request.urlopen(req2, timeout=20)
        raw2 = resp2.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        raw2 = e.read().decode("utf-8", "replace")
        resp2 = e
    try:
        obj2 = json.loads(raw2)
    except json.JSONDecodeError:
        obj2 = {}
    r2 = obj2.get("response") or {}
    if r2.get("validationError"):
        raise RuntimeError(r2.get("message") or "Incorrect email or password")
    uid = str(r2.get("user_id") or "")
    ukey = str(r2.get("user_key") or "")
    for sc in resp2.headers.get_all("Set-Cookie") or []:
        parts = sc.split(";")[0].split("=", 1)
        if len(parts) == 2:
            if parts[0].strip() == "remix_userid":
                uid = uid or parts[1].strip()
            elif parts[0].strip() == "remix_userkey":
                ukey = ukey or parts[1].strip()
    if uid and ukey:
        return {"email": email, "remix_userid": uid, "remix_userkey": ukey,
                "limit": ""}
    raise RuntimeError(
        r2.get("message") or "Sign-in failed — check your email and password.")


_BOOK_OVERRIDES = None


def _book_override_key(path, size=None):
    base = os.path.basename(path or "").lower()
    if not base:
        return ""
    if size is None and path:
        try:
            size = os.path.getsize(path)
        except OSError:
            size = 0
    return f"{base}|{int(size or 0)}"


def load_book_overrides():
    global _BOOK_OVERRIDES
    if _BOOK_OVERRIDES is not None:
        return _BOOK_OVERRIDES
    try:
        with open(BOOK_OVERRIDES_PATH, encoding="utf-8") as f:
            data = json.load(f)
        _BOOK_OVERRIDES = data if isinstance(data, dict) else {}
    except Exception:
        _BOOK_OVERRIDES = {}
    return _BOOK_OVERRIDES


def _save_book_overrides(data):
    global _BOOK_OVERRIDES
    _BOOK_OVERRIDES = data
    try:
        with open(BOOK_OVERRIDES_PATH, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2, ensure_ascii=False)
    except OSError:
        pass


def get_book_override(path, size=None):
    k = _book_override_key(path, size)
    if not k:
        return None
    return load_book_overrides().get(k)


def set_book_override(path, size, title, author):
    k = _book_override_key(path, size)
    if not k:
        return
    data = dict(load_book_overrides())
    cur = dict(data.get(k) or {})
    cur["title"] = (title or "").strip()
    cur["author"] = (author or "").strip()
    data[k] = cur
    _save_book_overrides(data)


def clear_book_override(path, size=None):
    k = _book_override_key(path, size)
    if not k:
        return
    data = dict(load_book_overrides())
    cur = dict(data.get(k) or {})
    cur.pop("title", None)
    cur.pop("author", None)
    if cur:
        data[k] = cur
    else:
        data.pop(k, None)
    _save_book_overrides(data)


def get_custom_cover(path, size=None):
    """Return raw image bytes for a user-selected custom cover, or None."""
    ovr = get_book_override(path, size)
    cf = (ovr or {}).get("cover_file")
    if not cf:
        return None
    full = os.path.join(COVER_CACHE_DIR, cf)
    try:
        with open(full, "rb") as f:
            data = f.read()
        return data if data and len(data) > 512 else None
    except OSError:
        return None


def set_custom_cover(path, size, img_bytes):
    k = _book_override_key(path, size)
    if not k or not img_bytes or len(img_bytes) <= 512:
        return
    os.makedirs(COVER_CACHE_DIR, exist_ok=True)
    cf = "custom_" + hashlib.sha1(k.encode("utf-8")).hexdigest() + ".img"
    full = os.path.join(COVER_CACHE_DIR, cf)
    try:
        with open(full, "wb") as f:
            f.write(img_bytes)
    except OSError:
        return
    data = dict(load_book_overrides())
    cur = dict(data.get(k) or {})
    cur["cover_file"] = cf
    data[k] = cur
    _save_book_overrides(data)
    with _COVER_CACHE_LOCK:
        for ck in [k_ for k_ in _COVER_IMG_CACHE if isinstance(k_[0], str) and path in k_[0]]:
            _COVER_IMG_CACHE.pop(ck, None)


def clear_custom_cover(path, size=None):
    k = _book_override_key(path, size)
    if not k:
        return
    data = dict(load_book_overrides())
    cur = dict(data.get(k) or {})
    cf = cur.pop("cover_file", None)
    if cf:
        try:
            full = os.path.join(COVER_CACHE_DIR, cf)
            if os.path.isfile(full):
                os.remove(full)
        except OSError:
            pass
    with _COVER_CACHE_LOCK:
        for ck in [k_ for k_ in _COVER_IMG_CACHE if isinstance(k_[0], str) and path in k_[0]]:
            _COVER_IMG_CACHE.pop(ck, None)
    if cur:
        data[k] = cur
    else:
        data.pop(k, None)
    _save_book_overrides(data)


def _remove_ol_cover_cache(title, author, exclude_path="", other_books=None):
    """Remove the cached Open Library fallback cover for (title, author) from
    COVER_CACHE_DIR if no other book in other_books still uses it."""
    t = (title or "").strip().lower()
    if not t:
        return
    a = (author or "").strip().lower()
    ex_norm = os.path.normcase(os.path.abspath(exclude_path)) if exclude_path else ""
    for b in (other_books or ()):
        bp = b.get("path") or ""
        if ex_norm and bp and os.path.normcase(os.path.abspath(bp)) == ex_norm:
            continue
        bt = (b.get("title") or "").strip().lower()
        ba = (b.get("author") or "").strip().lower()
        if bt == t and ba == a:
            return
    cache_key = f"ol:{t}|{a}"
    cpath = os.path.join(
        COVER_CACHE_DIR,
        hashlib.sha1(cache_key.encode("utf-8")).hexdigest() + ".img")
    try:
        if os.path.isfile(cpath):
            os.remove(cpath)
    except OSError:
        pass


def _openlibrary_search_covers_stream(query, on_ids, max_covers=24):
    """Stream deduplicated Open Library cover IDs for query via on_ids(new_ids).
    Yields search.json hits immediately, then pulls extra edition covers from
    the top matching work so the UI never stalls waiting for editions.json."""
    q = (query or "").strip()
    if not q:
        return 0
    seen = set()
    total = 0

    def emit(raw_ids):
        nonlocal total
        batch = []
        for cid in raw_ids:
            if total >= max_covers:
                break
            try:
                n = int(cid)
            except (TypeError, ValueError):
                continue
            if n > 0 and n not in seen:
                seen.add(n)
                batch.append(n)
                total += 1
        if batch:
            on_ids(batch)

    works = []
    # Try full query first; if no hits and query has > 3 words, also try
    # shorter title-only query
    tried = [q]
    short = re.split(r"\s*[:—–(\[]\s*", q, maxsplit=1)[0].strip()
    if short and short != q:
        tried.append(short)

    for attempt in tried:
        try:
            params = urllib.parse.urlencode({
                "q": attempt, "limit": 12,
                "fields": "key,cover_i",
            })
            req = urllib.request.Request(
                f"https://openlibrary.org/search.json?{params}",
                headers={"User-Agent": UA})
            with urllib.request.urlopen(req, timeout=8) as resp:
                obj = json.loads(resp.read().decode("utf-8", "replace"))
            docs = obj.get("docs") or []
            emit([d.get("cover_i") for d in docs if d.get("cover_i")])
            for d in docs:
                wk = d.get("key")
                if wk and wk.startswith("/works/") and wk not in works:
                    works.append(wk)
            if total > 0 or works:
                break
        except Exception:
            continue

    # Pull extra edition posters from the top matching work (short timeout so
    # slow works never stall the dialog)
    for wk in works[:1]:
        if total >= max_covers:
            break
        try:
            req = urllib.request.Request(
                f"https://openlibrary.org{wk}/editions.json?limit=24",
                headers={"User-Agent": UA})
            with urllib.request.urlopen(req, timeout=6) as resp:
                eobj = json.loads(resp.read().decode("utf-8", "replace"))
            ed_ids = []
            for ent in (eobj.get("entries") or []):
                ed_ids.extend(ent.get("covers") or [])
            emit(ed_ids)
        except Exception:
            pass

    return total


_BOOK_META_CACHE = {}
_BOOK_META_CACHE_LOCK = threading.Lock()


def list_books(root, limit=5000, device_kind=None):
    """Collect book files under root, extracting titles/authors where possible.
    Caches (title, author) by (path, size, mtime) so revisiting Library/Device
    or refreshing after deleting one book does not re-parse every file over USB.
    For Kindle devices, scans only <root>/documents/ (where Kindle stores user
    books) and excludes .txt / dictionary files structurally."""
    scan_root = root
    if device_kind == "kindle":
        docs_dir = os.path.join(root, "documents")
        if os.path.isdir(docs_dir):
            scan_root = docs_dir
    allowed_exts = DEVICE_BOOK_EXTS if device_kind else BOOK_EXTS
    books, dirs = [], {}
    for dirpath, dirnames, filenames in os.walk(scan_root):
        dirnames[:] = [
            d for d in dirnames
            if d.lower() not in SYS_DIRS and not d.lower().endswith(".sdr")
        ]
        for fn in filenames:
            if fn.startswith(".") or _JUNK_FILE_RE.search(fn):
                continue
            ext = os.path.splitext(fn)[1].lower()
            if ext not in allowed_exts:
                continue
            path = os.path.join(dirpath, fn)
            try:
                st = os.stat(path)
                size = st.st_size
                mtime = st.st_mtime
            except OSError:
                continue
            mkey = (os.path.normcase(path), size, int(mtime))
            with _BOOK_META_CACHE_LOCK:
                cached_meta = _BOOK_META_CACHE.get(mkey)
            if cached_meta is not None:
                title, author = cached_meta
            else:
                title, author = book_meta(path, ext)
                with _BOOK_META_CACHE_LOCK:
                    if len(_BOOK_META_CACHE) > 8000:
                        _BOOK_META_CACHE.clear()
                    _BOOK_META_CACHE[mkey] = (title, author)
            if title == "__SKIP__" or (title and _JUNK_FILE_RE.search(title)):
                continue
            ovr = get_book_override(path, size)
            if ovr:
                if ovr.get("title"):
                    title = ovr["title"]
                if "author" in ovr:
                    author = ovr["author"]
            books.append({"path": path,
                          "title": title or os.path.splitext(fn)[0],
                          "author": author or "", "ext": ext.lstrip("."),
                          "size": size, "mtime": mtime})
            dirs[dirpath] = dirs.get(dirpath, 0) + 1
            if len(books) >= limit:
                return books, dirs
    return books, dirs


class _HttpsOnlyRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Block any HTTP redirect that downgrades from HTTPS to a non-HTTPS URL."""
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if urllib.parse.urlparse(newurl).scheme.lower() != "https":
            raise ValueError(f"Skipped non-HTTPS redirect: {newurl}")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def _require_https_url(url):
    if urllib.parse.urlparse(url or "").scheme.lower() != "https":
        raise ValueError(f"Skipped non-HTTPS download URL: {url}")
    return url


def _https_urlopen(req, timeout=300):
    url = req.full_url if hasattr(req, "full_url") else str(req)
    _require_https_url(url)
    ca = os.environ.get("SSL_CERT_FILE")
    ctx = (ssl.create_default_context(cafile=ca)
           if ca and os.path.isfile(ca)
           else ssl.create_default_context())
    opener = urllib.request.build_opener(
        urllib.request.HTTPSHandler(context=ctx),
        _HttpsOnlyRedirectHandler())
    return opener.open(req, timeout=timeout)


def stream_fetch(sess, url, fh, on_progress):
    """GET url into file handle fh, solving the browser check (which often
    arrives as HTTP 503) if needed. Returns (bytes_written, final_url)."""
    _require_https_url(url)

    def headers():
        h = {"User-Agent": UA, "Accept-Language": "en-US,en;q=0.9"}
        if sess.cookies:
            h["Cookie"] = "; ".join(f"{k}={v}" for k, v in sess.cookies.items())
        return h

    def open_url():
        try:
            return _https_urlopen(
                urllib.request.Request(url, headers=headers()), timeout=300)
        except urllib.error.HTTPError as e:
            if e.code in (503, 403):
                return e
            raise

    resp = open_url()
    head = resp.read(4096)
    if b"Checking your browser" in head:
        text = (head + resp.read()).decode("utf-8", "replace")
        sess._solve_challenge(text)
        resp = open_url()
        head = resp.read(4096)
    if isinstance(resp, urllib.error.HTTPError):
        raise resp
    total = int(resp.headers.get("Content-Length") or 0)
    n = len(head)
    fh.write(head)
    on_progress(n, total)
    while True:
        chunk = resp.read(65536)
        if not chunk:
            break
        fh.write(chunk)
        n += len(chunk)
        on_progress(n, total)
    return n, resp.geturl()


def libgen_find_epubs(title, author="", isbn=""):
    """Search LibGen mirrors over HTTPS for English EPUB matches.
    Returns list of (mirror, md5, size_str) candidates in priority order."""
    raw_t = (title or "").strip()
    short_t = re.sub(r"\s*[\(\[].*?[\)\]]", "", raw_t)
    short_t = re.split(r"\s*[:—–]\s*", short_t, maxsplit=1)[0].strip() or raw_t
    prim_a = re.split(r"[;,]", (author or "").strip())[0].strip()
    queries = []
    clean_isbn = re.sub(r"[^0-9Xx]", "", str(isbn or ""))
    if len(clean_isbn) in (10, 13):
        queries.append(clean_isbn)
    if prim_a:
        queries.append(f"{short_t} {prim_a}")
    if short_t:
        queries.append(short_t)
    t_low = short_t.lower()
    a_low = prim_a.lower()
    results = []
    seen = set()

    for mirror in LIBGEN_MIRRORS:
        for q in queries:
            url = (f"https://{mirror}/index.php?req={urllib.parse.quote(q)}"
                   "&columns%5B%5D=t&columns%5B%5D=a&columns%5B%5D=i"
                   "&objects%5B%5D=f&objects%5B%5D=e"
                   "&topics%5B%5D=l&topics%5B%5D=f&res=25")
            try:
                req = urllib.request.Request(
                    url, headers={"User-Agent": UA,
                                  "Accept-Language": "en-US,en;q=0.9"})
                with _https_urlopen(req, timeout=15) as resp:
                    page = resp.read().decode("utf-8", "replace")
            except Exception:
                break  # mirror unreachable or non-HTTPS, try next mirror
            candidates = []
            for row in re.findall(r"<tr[^>]*>(.*?)</tr>", page, re.S | re.I):
                if "ads.php?md5=" not in row:
                    continue
                md5_m = re.search(r"ads\.php\?md5=([0-9a-fA-F]{32})", row)
                tds = re.findall(r"<td[^>]*>(.*?)</td>", row, re.S | re.I)
                if not md5_m or len(tds) < 8:
                    continue
                clean = [re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", td)).strip()
                         for td in tds]
                ext = clean[7].lower()
                if ext != "epub":
                    continue
                lang = clean[4].lower()
                if lang and "english" not in lang and lang != "en":
                    continue
                sz = parse_size(clean[6]) or 0
                if sz and sz < 30 * 1024:
                    continue
                row_t = clean[0].lower()
                row_a = clean[1].lower()
                score = 0
                if t_low and t_low in row_t:
                    score += 4
                if a_low and (a_low in row_a or a_low in row_t):
                    score += 3
                if "english" in lang:
                    score += 2
                if 200 * 1024 <= sz <= 25 * 1024 * 1024:
                    score += 1
                candidates.append((score, sz, md5_m.group(1), clean[6]))
            if candidates:
                candidates.sort(key=lambda x: (x[0], x[1]), reverse=True)
                _, _, md5, size_str = candidates[0]
                key = (mirror, md5.lower())
                if key not in seen:
                    seen.add(key)
                    results.append((mirror, md5, size_str))
                break
    return results


def libgen_find_epub(title, author="", isbn=""):
    """Search LibGen mirrors over HTTPS for an English EPUB matching
    title/author/isbn. Returns (mirror, md5, size_str) or None."""
    hits = libgen_find_epubs(title, author, isbn)
    return hits[0] if hits else None


def libgen_stream_download(mirror, md5, fh, on_progress):
    """Resolve ads.php?md5=... -> get.php?md5=...&key=... over HTTPS only
    and stream into fh. Raises ValueError if any download link is non-HTTPS."""
    ads_url = f"https://{mirror}/ads.php?md5={md5}"
    req = urllib.request.Request(
        ads_url, headers={"User-Agent": UA, "Accept-Language": "en-US,en;q=0.9"})
    with _https_urlopen(req, timeout=20) as resp:
        ads_html = resp.read().decode("utf-8", "replace")
    gm = re.search(r'href="([^"]*get\.php\?md5=[^"]+)"', ads_html, re.I)
    if not gm:
        raise RuntimeError("Could not find LibGen download link")
    raw_href = html.unescape(gm.group(1)).strip()
    dl_url = urllib.parse.urljoin(ads_url, raw_href)
    _require_https_url(dl_url)
    req2 = urllib.request.Request(
        dl_url, headers={"User-Agent": UA, "Referer": ads_url})
    resp2 = _https_urlopen(req2, timeout=300)
    total = int(resp2.headers.get("Content-Length") or 0)
    n = 0
    while True:
        chunk = resp2.read(65536)
        if not chunk:
            break
        fh.write(chunk)
        n += len(chunk)
        on_progress(n, total)
    return n, resp2.geturl()


# ---------------------------------------------------------------- covers

def placeholder_photo(w, h, radius=None, book_style=False):
    radius = px(8) if radius is None else radius
    img = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    bg_rgb = ImageColor.getrgb(PLACEHOLDER)
    border_rgb = ImageColor.getrgb(CARD_BORDER)
    d.rounded_rectangle([0, 0, w - 1, h - 1], radius=radius, fill=bg_rgb,
                        outline=border_rgb if book_style else None,
                        width=max(1, px(1)) if book_style else 0)
    if book_style:
        # Subtle editorial spine & inner rule so local books look crafted
        spine_x = max(px(14), w // 9)
        d.line([(spine_x, px(12)), (spine_x, h - px(12))],
               fill=border_rgb, width=max(1, px(1)))
        d.rounded_rectangle(
            [spine_x + px(10), px(20), w - px(16), h - px(20)],
            radius=px(4), outline=border_rgb, width=max(1, px(1)))
    return ImageTk.PhotoImage(img)


_TLS_LOCAL = threading.local()
_COVER_MASK_CACHE = {}
_COVER_EDGE_CACHE = {}
_COVER_IMG_CACHE = OrderedDict()
_COVER_CACHE_LOCK = threading.Lock()


def _https_get_keepalive(url, headers=None, timeout=20, max_redirects=4):
    """Fetch HTTPS URL bytes using a per-thread keep-alive HTTPSConnection
    pool to avoid repeating TCP+TLS handshakes on every cover image."""
    hdrs = dict(headers or {})
    hdrs.setdefault("User-Agent", UA)
    hdrs.setdefault("Connection", "keep-alive")
    conns = getattr(_TLS_LOCAL, "https_conns", None)
    if conns is None:
        conns = {}
        _TLS_LOCAL.https_conns = conns
    cur = url
    for _ in range(max_redirects + 1):
        _require_https_url(cur)
        pu = urllib.parse.urlparse(cur)
        host = pu.hostname
        port = pu.port or 443
        target = (pu.path or "/") + (f"?{pu.query}" if pu.query else "")
        ckey = (host, port)
        last_err = None
        for attempt in range(2):
            conn = conns.get(ckey)
            if conn is None:
                ca = os.environ.get("SSL_CERT_FILE")
                ctx = (ssl.create_default_context(cafile=ca)
                       if ca and os.path.isfile(ca)
                       else ssl.create_default_context())
                conn = http.client.HTTPSConnection(
                    host, port, timeout=timeout, context=ctx)
                conns[ckey] = conn
            try:
                conn.request("GET", target, headers=hdrs)
                resp = conn.getresponse()
                body = resp.read()
                status = resp.status
                loc = resp.getheader("Location")
                if status in (301, 302, 303, 307, 308) and loc:
                    cur = urllib.parse.urljoin(cur, loc)
                    last_err = None
                    break
                if status >= 400:
                    raise urllib.error.HTTPError(
                        cur, status, resp.reason, resp.headers, None)
                return body
            except (http.client.HTTPException, OSError, ssl.SSLError) as e:
                last_err = e
                try:
                    conn.close()
                except Exception:
                    pass
                conns.pop(ckey, None)
                if attempt == 0:
                    continue
                raise
        if last_err is not None:
            raise last_err
    raise RuntimeError(f"Too many redirects fetching {url}")


def _prepare_cover_canvas(data, w, h, rad, is_dark):
    """Decode, thumbnail, round-mask, and composite a cover image off the UI
    thread so Tkinter only runs PhotoImage() + configure()."""
    img = Image.open(io.BytesIO(data)).convert("RGBA")
    img.thumbnail((w, h), Image.LANCZOS)
    iw, ih = img.width, img.height
    ox, oy = (w - iw) // 2, (h - ih) // 2
    canvas = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    canvas.paste(img, (ox, oy), img)
    mkey = (w, h, ox, oy, iw, ih, rad, bool(is_dark))
    with _COVER_CACHE_LOCK:
        mask = _COVER_MASK_CACHE.get(mkey)
        edge = _COVER_EDGE_CACHE.get(mkey)
    if mask is None or edge is None:
        s = 2
        m_hi = Image.new("L", (w * s, h * s), 0)
        ImageDraw.Draw(m_hi).rounded_rectangle(
            [ox * s, oy * s, (ox + iw) * s - 1, (oy + ih) * s - 1],
            radius=rad * s, fill=255)
        mask = m_hi.resize((w, h), Image.LANCZOS)
        edge_hi = Image.new("RGBA", (w * s, h * s), (0, 0, 0, 0))
        ec = (255, 255, 255, 26) if is_dark else (0, 0, 0, 22)
        ImageDraw.Draw(edge_hi).rounded_rectangle(
            [ox * s, oy * s, (ox + iw) * s - 1, (oy + ih) * s - 1],
            radius=rad * s, outline=ec, width=max(1, s))
        edge = edge_hi.resize((w, h), Image.LANCZOS)
        with _COVER_CACHE_LOCK:
            if len(_COVER_MASK_CACHE) > 256:
                _COVER_MASK_CACHE.clear()
                _COVER_EDGE_CACHE.clear()
            _COVER_MASK_CACHE[mkey] = mask
            _COVER_EDGE_CACHE[mkey] = edge
    alpha = ImageChops.darker(canvas.getchannel("A"), mask)
    canvas.putalpha(alpha)
    return Image.alpha_composite(canvas, edge)


class CoverLoader:
    """Fetches and pre-renders cover images on a thread pool; delivers ready
    PIL RGBA canvases to the UI thread through the app's event queue."""

    def __init__(self, post):
        self._post = post
        self._pool = concurrent.futures.ThreadPoolExecutor(max_workers=8)
        self._net_sem = threading.Semaphore(4)
        self._lib_index = []  # [(norm_title, norm_author, path, size)]
        try:
            os.makedirs(COVER_CACHE_DIR, exist_ok=True)
        except OSError:
            pass

    def _emit_cover(self, key, data, cache_id=None):
        if not data:
            return
        try:
            w, h = key[-2], key[-1]
            rad = px(8)
            is_dark = bool(IS_DARK)
            ckey = (cache_id or hashlib.sha1(data[:2048]).hexdigest(),
                    w, h, rad, is_dark)
            with _COVER_CACHE_LOCK:
                canvas = _COVER_IMG_CACHE.get(ckey)
                if canvas is not None:
                    _COVER_IMG_CACHE.move_to_end(ckey)
            if canvas is None:
                canvas = _prepare_cover_canvas(data, w, h, rad, is_dark)
                with _COVER_CACHE_LOCK:
                    _COVER_IMG_CACHE[ckey] = canvas
                    _COVER_IMG_CACHE.move_to_end(ckey)
                    while len(_COVER_IMG_CACHE) > 240:
                        _COVER_IMG_CACHE.popitem(last=False)
            self._post({"t": "cover", "key": key, "img": canvas})
        except Exception:
            self._post({"t": "cover", "key": key, "data": data})

    @staticmethod
    def _norm_key(s):
        s = re.sub(r"\s*[\(\[].*?[\)\]]", "", (s or "").strip().lower())
        s = re.split(r"\s*[:—–]\s*", s, maxsplit=1)[0]
        return re.sub(r"[^a-z0-9]+", " ", s).strip()

    def set_library_books(self, books):
        idx = []
        for b in (books or []):
            nt = self._norm_key(b.get("title"))
            if nt:
                idx.append((nt, self._norm_key(b.get("author")),
                            b.get("path") or "", b.get("size")))
        self._lib_index = idx

    def _find_library_colour_cover(self, title, author, exclude_path=""):
        """Cross-reference a device book against the user's Library & custom
        cover overrides to return the exact full-colour cover they already
        downloaded or sent to the Kindle."""
        nt = self._norm_key(title)
        if not nt:
            return None
        na = self._norm_key(author)
        ex_abs = os.path.abspath(exclude_path) if exclude_path else ""
        # 1. Check matching books in the user's Library (custom cover first,
        #    then full-colour embedded EPUB/MOBI cover)
        best = None
        for lt, la, lpath, lsize in self._lib_index:
            if not lpath or (ex_abs and os.path.abspath(lpath) == ex_abs):
                continue
            if lt != nt:
                continue
            score = 2 if (na and la and (na in la or la in na)) else 1
            if best is None or score > best[0]:
                best = (score, lpath, lsize)
        if best:
            _, lpath, lsize = best
            cov = get_custom_cover(lpath, lsize)
            if cov and not _is_greyscale_image(cov):
                return cov
            lp = lpath.lower()
            emb = None
            if lp.endswith(".epub"):
                emb = epub_cover(lpath)
            elif lp.endswith((".mobi", ".azw", ".azw2", ".azw3")):
                emb = mobi_cover(lpath)
            if emb and len(emb) > 512 and not _is_greyscale_image(emb):
                return emb
        # 2. Check custom cover overrides by normalized filename stem
        ovrs = load_book_overrides()
        for k, v in ovrs.items():
            cf = (v or {}).get("cover_file")
            if not cf:
                continue
            ov_title = self._norm_key(v.get("title") or k.split("|", 1)[0].rsplit(".", 1)[0])
            if ov_title == nt or (len(nt) >= 5 and ov_title.startswith(nt + " ")):
                full = os.path.join(COVER_CACHE_DIR, cf)
                try:
                    with open(full, "rb") as f:
                        data = f.read()
                    if data and len(data) > 512 and not _is_greyscale_image(data):
                        return data
                except OSError:
                    pass
        return None

    def request(self, url, key):
        if url:
            self._pool.submit(self._fetch, url, key)

    def request_local(self, path, title, author, key):
        """Resolve cover for a local/device book (embedded colour covers first,
        then Open Library cache/API, falling back to Kindle thumbnails)."""
        self._pool.submit(self._fetch_local, path, title, author, key)

    def _fetch_local(self, path, title, author, key):
        # 0a. User-chosen custom cover override (highest priority)
        if path:
            custom = get_custom_cover(path)
            if custom:
                self._emit_cover(key, custom, cache_id=f"cust:{path}")
                return
        # 0b. Calibre sidecar cover.jpg in the same directory
        if path:
            sidecar = os.path.join(os.path.dirname(path), "cover.jpg")
            if os.path.isfile(sidecar):
                try:
                    with open(sidecar, "rb") as f:
                        data = f.read()
                    if data and len(data) > 512:
                        self._emit_cover(key, data, cache_id=f"sc:{sidecar}")
                        return
                except OSError:
                    pass
        # 1. Embedded book cover
        low_p = (path or "").lower()
        emb = None
        if low_p.endswith(".epub"):
            emb = epub_cover(path)
        elif low_p.endswith((".mobi", ".azw", ".azw2", ".azw3")):
            emb = mobi_cover(path)
        elif low_p.endswith(".kfx"):
            emb = kfx_cover(path)
        if emb and len(emb) > 512:
            if not _is_greyscale_image(emb):
                self._emit_cover(key, emb, cache_id=f"emb:{path}")
                return
            # Greyscale embedded cover (e.g. Kindle KFX): cross-reference
            # the user's Library / custom covers before falling back to greyscale
            lib_cov = self._find_library_colour_cover(title, author, exclude_path=path)
            self._emit_cover(key, lib_cov or emb, cache_id=f"libemb:{path}")
            return
        # 2. Kindle pre-rendered thumbnail: cross-reference Library colour cover
        #    if thumbnail is greyscale; otherwise show Kindle thumbnail as-is.
        if path:
            kt = kindle_thumbnail(path)
            if kt and len(kt) > 512:
                if _is_greyscale_image(kt):
                    lib_cov = self._find_library_colour_cover(
                        title, author, exclude_path=path)
                    if lib_cov:
                        self._emit_cover(key, lib_cov, cache_id=f"libkt:{path}")
                        return
                self._emit_cover(key, kt, cache_id=f"kt:{path}")
                return
        # 3. Cross-reference Library / custom covers before online fallback
        lib_cov = self._find_library_colour_cover(title, author, exclude_path=path)
        if lib_cov:
            self._emit_cover(key, lib_cov, cache_id=f"lib:{title}|{author}")
            return
        # 3. Only when NO local cover exists at all: check Open Library cache/API
        t = (title or "").strip()
        if not t:
            return
        a = (author or "").strip()
        cache_key = f"ol:{t.lower()}|{a.lower()}"
        cpath = os.path.join(
            COVER_CACHE_DIR,
            hashlib.sha1(cache_key.encode("utf-8")).hexdigest() + ".img")
        if os.path.exists(cpath):
            try:
                with open(cpath, "rb") as f:
                    data = f.read()
                if data and len(data) > 512:
                    self._emit_cover(key, data, cache_id=cache_key)
                    return
            except OSError:
                pass
        # 4. Open Library free API fallback for books with no embedded/device cover
        short_t = re.sub(r"\s*[\(\[].*?[\)\]]", "", t)
        short_t = re.split(r"\s*[:—–]\s*", short_t, maxsplit=1)[0].strip() or t
        prim_a = re.split(r"[;,]", a)[0].strip()
        with self._net_sem:
            try:
                cover_id = None
                ol_queries = []
                p1 = {"title": short_t, "limit": 5}
                if prim_a:
                    p1["author"] = prim_a
                ol_queries.append(p1)
                ol_queries.append({"q": f"{short_t} {prim_a}".strip(), "limit": 5})
                for params in ol_queries:
                    qurl = "https://openlibrary.org/search.json?" + \
                        urllib.parse.urlencode(params)
                    raw_obj = _https_get_keepalive(qurl, timeout=12)
                    obj = json.loads(raw_obj.decode("utf-8", "replace"))
                    for doc in (obj.get("docs") or []):
                        if doc.get("cover_i"):
                            cover_id = doc["cover_i"]
                            break
                    if cover_id:
                        break
                if not cover_id:
                    return
                img_url = f"https://covers.openlibrary.org/b/id/{cover_id}-M.jpg"
                data = _https_get_keepalive(img_url, timeout=15)
                if data and len(data) > 512:
                    if cpath:
                        try:
                            with open(cpath, "wb") as f:
                                f.write(data)
                        except OSError:
                            pass
                    self._emit_cover(key, data, cache_id=cache_key)
            except Exception:
                pass

    def _fetch(self, url, key):
        path = os.path.join(COVER_CACHE_DIR,
                            hashlib.sha1(url.encode("utf-8")).hexdigest()
                            + ".img")
        data = None
        if os.path.exists(path):
            try:
                with open(path, "rb") as f:
                    data = f.read()
            except OSError:
                data = None
        if data is None:
            for cand in self._cover_variants(url):
                try:
                    data = _https_get_keepalive(cand, timeout=20)
                    break
                except Exception:
                    continue
        if data is None:
            return
        try:
            with open(path, "wb") as f:
                f.write(data)
        except OSError:
            pass
        self._emit_cover(key, data, cache_id=url)

    @staticmethod
    def _cover_variants(url):
        """Category pages serve covers100; prefer the 300px render."""
        m = re.search(r"/covers(\d+)/", url)
        if m and int(m.group(1)) < 300:
            return [url[:m.start()] + "/covers300/" + url[m.end():], url]
        return [url]



# ---------------------------------------------------------------- widgets

_ROUNDED_CACHE = OrderedDict()


def _supersample(draw_fn, w, h, s=2):
    """Draw at s* resolution, downscale with Lanczos — crisp anti-aliased
    edges for Tk identically on Windows and macOS."""
    img = Image.new("RGBA", (max(1, w * s), max(1, h * s)), (0, 0, 0, 0))
    draw_fn(ImageDraw.Draw(img), s)
    return img.resize((max(1, w), max(1, h)), Image.LANCZOS)


def rounded_photo(w, h, fill, outline=None, radius=None, line=1):
    """Cached anti-aliased rounded rectangle as a PhotoImage (LRU)."""
    radius = h / 2 if radius is None else radius
    lw = max(1, float(line))
    key = (int(w), int(h), fill, outline, round(float(radius), 1), round(lw, 2))
    cached = _ROUNDED_CACHE.get(key)
    if cached is not None:
        _ROUNDED_CACHE.move_to_end(key)
        return cached
    fc = ImageColor.getrgb(fill)
    oc = ImageColor.getrgb(outline) if outline else None

    def draw(d, s):
        # Slight half-pixel inset keeps outer borders crisp and unclipped
        ins = max(1, s // 2) if oc else 0
        box = [ins, ins, w * s - 1 - ins, h * s - 1 - ins]
        rad = max(0, radius * s - ins)
        d.rounded_rectangle(box, radius=rad, fill=fc, outline=oc,
                            width=max(1, int(round(lw * s))) if oc else 0)
    photo = ImageTk.PhotoImage(_supersample(draw, w, h))
    _ROUNDED_CACHE[key] = photo
    _ROUNDED_CACHE.move_to_end(key)
    while len(_ROUNDED_CACHE) > 512:
        _ROUNDED_CACHE.popitem(last=False)
    return photo


def card_photo(w, h, fill, outline, radius, line=1.0, shadow_y=1,
               shadow_blur=3, shadow_alpha=18, pad=4, lift=0):
    """Cached rounded card surface with soft blurred elevation shadow,
    composited onto BG so it renders identically on Windows and macOS."""
    key = ("card", int(w), int(h), fill, outline, BG, SHADOW,
           round(float(radius), 1), round(float(line), 2),
           int(shadow_y), int(shadow_blur), int(shadow_alpha),
           int(pad), int(lift))
    cached = _ROUNDED_CACHE.get(key)
    if cached is not None:
        _ROUNDED_CACHE.move_to_end(key)
        return cached
    s = 2
    cw, ch = max(1, int(w)), max(1, int(h))
    bg_rgb = ImageColor.getrgb(BG) + (255,)
    base = Image.new("RGBA", (cw, ch), bg_rgb)

    # Card bounds inside canvas (leaving room for soft drop shadow + lift)
    x0 = pad
    y0 = max(1, pad - lift)
    x1 = cw - 1 - pad
    y1 = ch - 1 - pad - lift

    # Soft blurred drop shadow
    if shadow_alpha > 0 and shadow_blur > 0:
        sh = Image.new("RGBA", (cw, ch), (0, 0, 0, 0))
        sd = ImageDraw.Draw(sh)
        sr, sg, sb = ImageColor.getrgb(SHADOW)
        sd.rounded_rectangle(
            [x0 + 1, y0 + shadow_y, x1 - 1, min(ch - 1, y1 + shadow_y)],
            radius=radius, fill=(sr, sg, sb, int(shadow_alpha)))
        sh = sh.filter(ImageFilter.GaussianBlur(radius=shadow_blur))
        base = Image.alpha_composite(base, sh)

    # Crisp 2x supersampled card body + border
    fc = ImageColor.getrgb(fill) + (255,)
    oc = ImageColor.getrgb(outline) + (255,) if outline else None
    fg = Image.new("RGBA", (cw * s, ch * s), (0, 0, 0, 0))
    fd = ImageDraw.Draw(fg)
    fd.rounded_rectangle(
        [x0 * s, y0 * s, x1 * s, y1 * s],
        radius=radius * s, fill=fc, outline=oc,
        width=max(1, int(round(line * s))) if oc else 0)
    fg = fg.resize((cw, ch), Image.LANCZOS)
    base = Image.alpha_composite(base, fg)

    photo = ImageTk.PhotoImage(base)
    _ROUNDED_CACHE[key] = photo
    _ROUNDED_CACHE.move_to_end(key)
    while len(_ROUNDED_CACHE) > 512:
        _ROUNDED_CACHE.popitem(last=False)
    return photo


def magnifier_photo(color):
    def draw(d, s):
        c = ImageColor.getrgb(color)
        lw = max(1, int(1.8 * s))
        # centered lens with crisp diagonal handle
        d.ellipse([3 * s, 3 * s, 13 * s, 13 * s], outline=c, width=lw)
        d.line([(12 * s, 12 * s), (16 * s, 16 * s)], fill=c, width=lw)
    return ImageTk.PhotoImage(_supersample(draw, px(18), px(18)))


def refresh_icon_photo(color):
    """Crisp circular refresh arrow drawn at 4x supersampling."""
    import math
    w = px(16)
    c = ImageColor.getrgb(color)

    def draw(d, s):
        k = w * s / 16.0
        lw = max(1, int(round(1.6 * k)))
        d.arc([2.6 * k, 2.6 * k, 13.4 * k, 13.4 * k],
              start=35, end=325, fill=c, width=lw)
        # Arrowhead at top-right (~325 deg)
        ax, ay = 12.6 * k, 5.2 * k
        d.polygon([
            (ax + 1.0 * k, ay + 0.6 * k),
            (ax - 2.6 * k, ay + 0.3 * k),
            (ax + 0.4 * k, ay - 2.8 * k),
        ], fill=c)
    return ImageTk.PhotoImage(_supersample(draw, w, w))


class IconButton:
    """Compact rounded icon-only action button matching Pill styling."""

    def __init__(self, parent, icon_fn, command, size=30, bg=None):
        self.icon_fn = icon_fn
        self.command = command
        self.sz = px(size)
        self._bg = bg if bg is not None else BG
        self._hover = False
        self.cv = tk.Canvas(parent, width=self.sz, height=self.sz,
                            bg=self._bg, highlightthickness=0, bd=0,
                            cursor="hand2")
        self._draw()
        self.cv.bind("<Button-1>", lambda _e: self.command and self.command())
        self.cv.bind("<Enter>", lambda _e: self._set_hover(True))
        self.cv.bind("<Leave>", lambda _e: self._set_hover(False))

    def _set_hover(self, on):
        if self._hover != on:
            self._hover = on
            self._draw()

    def _draw(self):
        cv = self.cv
        cv.delete("all")
        fill = CHIP_HOVER if self._hover else CHIP
        outline = CHIP_HOVER_BORDER if self._hover else CHIP_BORDER
        fg = CHIP_HOVER_FG if self._hover else FG2
        line = 1.2 if self._hover else 1
        self._bg_img = rounded_photo(self.sz, self.sz, fill, outline,
                                     radius=self.sz / 2, line=line)
        self._ic_img = self.icon_fn(fg)
        cv.create_image(0, 0, image=self._bg_img, anchor="nw")
        cv.create_image(self.sz / 2, self.sz / 2, image=self._ic_img,
                        anchor="center")


class Pill:
    """Rounded pill button / chip drawn on a canvas."""

    def __init__(self, parent, text, command=None, kind="chip", height=30,
                 bg=None, enabled=True):
        self.command = command
        self.kind = kind
        self.active = False
        self.enabled = bool(enabled)
        self._hover = False
        self.text = text
        self.h = px(height)
        self._bg = bg if bg is not None else BG
        self._fname = "zf10b" if kind == "primary" else "zf10"
        self._font = tkfont.nametofont(self._fname)
        self._pad = px(34 if kind != "chip" else 28)
        self.w = max(px(50), self._font.measure(text) + self._pad)
        self.cv = tk.Canvas(
            parent, width=self.w, height=self.h, bg=self._bg,
            highlightthickness=0, bd=0,
            cursor="hand2" if self.enabled else "")
        self._draw()
        self.cv.bind("<Button-1>", self._on_click)
        self.cv.bind("<Enter>", lambda e: self._set_hover(True))
        self.cv.bind("<Leave>", lambda e: self._set_hover(False))
        LIVE_PILLS.append(self)

    def _on_click(self, _e=None):
        if self.enabled and self.command:
            self.command()

    def _set_hover(self, on):
        if not self.enabled:
            on = False
        if self._hover != on:
            self._hover = on
            self._draw()

    def resize(self):
        self.w = max(px(50), self._font.measure(self.text) + self._pad)
        self.cv.configure(width=self.w, height=self.h)
        self._draw()

    def _draw(self):
        cv = self.cv
        cv.delete("all")
        w, h = self.w, self.h
        if not self.enabled:
            fill = CHIP
            outline = BORDER
            text_fg = FG3
            fname = self._fname
            line = 1
        elif self.active or self.kind == "primary":
            fill = ACCENT_HOVER if self._hover else ACCENT
            outline = None
            text_fg = ACCENT_FG
            fname = "zf10b"
            line = 1
        else:
            fill = CHIP_HOVER if self._hover else CHIP
            outline = CHIP_HOVER_BORDER if self._hover else CHIP_BORDER
            text_fg = CHIP_HOVER_FG if self._hover else FG2
            fname = "zf10b" if self._hover else self._fname
            line = 1.2 if self._hover else 1
        self._img = rounded_photo(w, h, fill, outline, line=line)
        cv.create_image(0, 0, image=self._img, anchor="nw")
        cv.create_text(w / 2, h / 2, text=self.text,
                       fill=text_fg, font=fname)

    def set_active(self, active):
        self.active = active
        self._draw()

    def set_enabled(self, enabled):
        self.enabled = bool(enabled)
        if not self.enabled:
            self._hover = False
        try:
            self.cv.configure(cursor="hand2" if self.enabled else "")
        except tk.TclError:
            pass
        self._draw()


class SplitPill:
    """Two-zone rounded pill: left main action + crisp hairline + right
    chevron (▾) that opens a curved themed popover menu."""

    def __init__(self, parent, text, on_main, on_menu, height=34, bg=None):
        self.on_main = on_main
        self.on_menu = on_menu
        self.text = text
        self.h = px(height)
        self._bg = bg if bg is not None else BG
        self._fname = "zf10"
        self._font = tkfont.nametofont(self._fname)
        self._chev_w = px(32)
        self._pad = px(28)
        self._main_w = max(px(72), self._font.measure(text) + self._pad)
        self.w = self._main_w + self._chev_w
        self._zone = None  # None | "main" | "menu"
        self.cv = tk.Canvas(parent, width=self.w, height=self.h, bg=self._bg,
                            highlightthickness=0, bd=0, cursor="hand2")
        self._draw()
        self.cv.bind("<Motion>", self._on_motion)
        self.cv.bind("<Leave>", lambda _e: self._set_zone(None))
        self.cv.bind("<Button-1>", self._on_click)
        LIVE_PILLS.append(self)

    def _set_zone(self, z):
        if self._zone != z:
            self._zone = z
            self._draw()

    def _on_motion(self, e):
        self._set_zone("menu" if e.x >= self._main_w else "main")

    def _on_click(self, e):
        if e.x >= self._main_w:
            if self.on_menu:
                self.on_menu(self.cv)
        elif self.on_main:
            self.on_main()
        return "break"

    def resize(self):
        self._main_w = max(px(72), self._font.measure(self.text) + self._pad)
        self.w = self._main_w + self._chev_w
        self.cv.configure(width=self.w, height=self.h)
        self._draw()

    def _draw(self):
        cv = self.cv
        cv.delete("all")
        w, h, mw = self.w, self.h, self._main_w
        hov = self._zone is not None
        fill = CHIP_HOVER if hov else CHIP
        outline = CHIP_HOVER_BORDER if hov else CHIP_BORDER
        line = 1.2 if hov else 1
        self._img = rounded_photo(w, h, fill, outline, line=line)
        cv.create_image(0, 0, image=self._img, anchor="nw")
        # Subtle inner divider between main label and chevron
        div_col = CHIP_HOVER_BORDER if hov else CHIP_BORDER
        cv.create_line(mw, px(7), mw, h - px(7), fill=div_col, width=1)
        main_fg = CHIP_HOVER_FG if self._zone == "main" else (
            FG if hov else FG2)
        chev_fg = CHIP_HOVER_FG if self._zone == "menu" else (
            FG if hov else FG2)
        cv.create_text(mw / 2 + px(2), h / 2, text=self.text,
                       fill=main_fg,
                       font="zf10b" if self._zone == "main" else "zf10")
        cv.create_text(mw + self._chev_w / 2 - px(1), h / 2, text="▾",
                       fill=chev_fg, font="zf10b")


# Single active hovered book card/row so two titles can never be outlined at
# once, and closing a menu / navigating / scrolling always clears stale hover.
_ACTIVE_HOVER_CARD = None


def _clear_active_hover():
    global _ACTIVE_HOVER_CARD
    prev = _ACTIVE_HOVER_CARD
    _ACTIVE_HOVER_CARD = None
    if prev is not None:
        try:
            prev.reset_hover()
        except Exception:
            pass


def _claim_active_hover(card):
    global _ACTIVE_HOVER_CARD
    if _ACTIVE_HOVER_CARD is not None and _ACTIVE_HOVER_CARD is not card:
        try:
            _ACTIVE_HOVER_CARD.reset_hover()
        except Exception:
            pass
    _ACTIVE_HOVER_CARD = card


class PosterCard(tk.Canvas):
    """Book card: rounded poster, rating badge, title, author, meta row."""

    TEXT_H = 70

    def __init__(self, parent, w, poster_h, on_click, border=None,
                 placeholder=None, center_text=None, on_right_click=None):
        self._sh_pad = px(4)
        self._lift = px(2)
        inset = px(8)
        pad = self._sh_pad + inset
        pw = w - 2 * inset
        cw = w + 2 * self._sh_pad
        ph = placeholder or placeholder_photo(pw, poster_h, radius=px(8))
        total_h = poster_h + 2 * inset + px(self.TEXT_H) + 2 * self._sh_pad
        super().__init__(parent, width=cw, height=total_h,
                         bg=BG, highlightthickness=0, bd=0, cursor="hand2")
        self.w, self.h_total, self.poster_h = cw, total_h, poster_h
        self._pad_x, self._pad_y = pad, pad
        self._border_col = border or CARD_BORDER
        self._border_normal = card_photo(
            cw, total_h, CARD, self._border_col, radius=px(12), line=1.0,
            shadow_y=px(1), shadow_blur=px(2),
            shadow_alpha=max(10, SHADOW_ALPHA // 2),
            pad=self._sh_pad, lift=0)
        self._border_hover = card_photo(
            cw, total_h, CARD_HOVER, CARD_HOVER_BORDER, radius=px(12),
            line=1.6, shadow_y=px(4), shadow_blur=px(5),
            shadow_alpha=min(140, int(SHADOW_ALPHA * 2.1)),
            pad=self._sh_pad, lift=self._lift)
        self._bg_item = self.create_image(
            0, 0, image=self._border_normal, anchor="nw")
        inner = tk.Frame(self, bg=CARD)
        self._inner_item = self.create_window(
            pad, pad, window=inner, anchor="nw",
            width=pw, height=total_h - 2 * pad)
        self.poster = tk.Label(inner, image=ph, bd=0, bg=CARD)
        self.poster._ph = ph
        self.poster.pack()
        self._center_lbl = None
        if center_text:
            self._center_lbl = tk.Label(
                inner, text=center_text, bg=PLACEHOLDER, fg=FG2,
                font="zf11b")
            self._center_lbl.place(
                x=pw // 2 + max(px(7), pw // 18),
                y=poster_h // 2, anchor="center")
        self.poster._center_lbl = self._center_lbl
        self.badge = tk.Label(inner, bg=BADGE, fg=BADGE_FG,
                              font="zf9b", padx=px(6), pady=px(2))
        self.title_lbl = tk.Label(inner, bg=CARD, fg=FG,
                                  wraplength=pw - px(6),
                                  justify="left", anchor="nw",
                                  font="zf10b")
        self.title_lbl.pack(fill="x", padx=px(2), pady=(px(7), 0))
        self.author_lbl = tk.Label(inner, bg=CARD, fg=FG2,
                                   wraplength=pw - px(6),
                                   justify="left", anchor="nw",
                                   font="zf9")
        self.author_lbl.pack(fill="x", padx=px(2), pady=(px(2), 0))
        meta = tk.Frame(inner, bg=CARD)
        meta.pack(side="bottom", fill="x", padx=px(2), pady=(px(2), px(2)))
        self.left_lbl = tk.Label(meta, bg=CARD, fg=FG3, font="zf9",
                                 anchor="w")
        self.left_lbl.pack(side="left")
        self.tag_lbl = tk.Label(meta, bg=CHIP, fg=FG2, font="zf9b",
                                padx=px(6), pady=px(1))
        self.tag_lbl.pack(side="right")
        self.inner = inner
        self._hovered = False
        self._hover_widgets = (inner, self.poster, self.title_lbl,
                               self.author_lbl, meta, self.left_lbl)

        def reset_hover():
            global _ACTIVE_HOVER_CARD
            if _ACTIVE_HOVER_CARD is self:
                _ACTIVE_HOVER_CARD = None
            if not self._hovered:
                return
            self._hovered = False
            try:
                self.itemconfig(self._bg_item, image=self._border_normal)
                self.coords(self._inner_item, self._pad_x, self._pad_y)
                for hw in self._hover_widgets:
                    hw.configure(bg=CARD)
                self.title_lbl.configure(fg=FG)
            except tk.TclError:
                pass

        self.reset_hover = reset_hover

        def click(_e):
            reset_hover()
            on_click()

        def rclick(_e):
            if on_right_click:
                on_right_click()
                return "break"

        def enter(_e):
            _claim_active_hover(self)
            if self._hovered:
                return
            self._hovered = True
            try:
                self.itemconfig(self._bg_item, image=self._border_hover)
                self.coords(self._inner_item, self._pad_x,
                            self._pad_y - self._lift)
                for hw in self._hover_widgets:
                    hw.configure(bg=CARD_HOVER)
                self.title_lbl.configure(fg=CARD_HOVER_TITLE)
            except tk.TclError:
                pass

        def leave(_e):
            # Avoid flicker when moving between child widgets inside card
            try:
                px_cur, py_cur = self.winfo_pointerxy()
                rx = self.winfo_rootx()
                ry = self.winfo_rooty()
                if rx <= px_cur < rx + self.w and ry <= py_cur < ry + self.h_total:
                    return
                reset_hover()
            except tk.TclError:
                pass

        self.bind("<Button-1>", click)
        if on_right_click:
            self.bind("<Button-3>", rclick)
            if sys.platform == "darwin":
                self.bind("<Button-2>", rclick)
                self.bind("<Control-Button-1>", rclick)
        self.bind("<Enter>", enter)
        self.bind("<Leave>", leave)

        def walk(widget):
            widget.bind("<Button-1>", click)
            if on_right_click:
                widget.bind("<Button-3>", rclick)
                if sys.platform == "darwin":
                    widget.bind("<Button-2>", rclick)
                    widget.bind("<Control-Button-1>", rclick)
            widget.bind("<Enter>", enter)
            widget.bind("<Leave>", leave)
            for child in widget.winfo_children():
                walk(child)
        walk(inner)

    def set_meta(self, title, author, left, tag, badge=None):
        self.title_lbl.configure(text=title)
        self.author_lbl.configure(text=author)
        if left:
            self.left_lbl.configure(text=left)
            self.left_lbl.pack(side="left")
        else:
            self.left_lbl.pack_forget()
        if tag:
            self.tag_lbl.configure(text=tag)
            self.tag_lbl.pack(side="right")
        else:
            self.tag_lbl.pack_forget()
        if badge:
            self.badge.configure(text=badge)
            self.badge.place(x=px(6), y=self.poster_h - px(26))
        else:
            self.badge.place_forget()


class ListBookRow(tk.Canvas):
    """Single-column book row with a small rounded poster on the left (list
    mode) or title-only compact row (compact mode)."""

    def __init__(self, parent, on_click, compact=False, placeholder=None,
                 on_right_click=None):
        self._compact = compact
        self._h = px(42 if compact else 82)
        self._rad = px(8 if compact else 10)
        self._inset_x = px(10 if compact else 10)
        self._inset_y = px(4 if compact else 6)
        super().__init__(parent, height=self._h, bg=BG,
                         highlightthickness=0, bd=0, cursor="hand2")
        self._hovered = False
        self._w_cur = 0
        self.inner = tk.Frame(self, bg=CARD)
        self._win = self.create_window(
            self._inset_x, self._inset_y, window=self.inner, anchor="nw")
        self._hover_widgets = [self.inner]

        self.poster = None
        if not compact:
            tw, th = px(46), px(66)
            ph = placeholder or placeholder_photo(tw, th, radius=px(5))
            self.poster = tk.Label(self.inner, image=ph, bd=0, bg=CARD)
            self.poster._ph = ph
            self.poster.pack(side="left", padx=(px(2), px(12)))
            self._hover_widgets.append(self.poster)

            mid = tk.Frame(self.inner, bg=CARD)
            mid.pack(side="left", fill="both", expand=True, pady=px(4))
            self._hover_widgets.append(mid)
            self.title_lbl = tk.Label(mid, bg=CARD, fg=FG, font="zf11b",
                                      anchor="w")
            self.title_lbl.pack(fill="x")
            self.author_lbl = tk.Label(mid, bg=CARD, fg=FG2, font="zf9",
                                       anchor="w")
            self.author_lbl.pack(fill="x", pady=(px(2), 0))
            self.left_lbl = tk.Label(mid, bg=CARD, fg=FG3, font="zf9",
                                     anchor="w")
            self.left_lbl.pack(fill="x", pady=(px(2), 0))
            self._hover_widgets.extend(
                [self.title_lbl, self.author_lbl, self.left_lbl])

            right = tk.Frame(self.inner, bg=CARD)
            right.pack(side="right", padx=(px(8), px(4)))
            self._hover_widgets.append(right)
            self.tag_lbl = tk.Label(right, bg=CHIP, fg=FG2, font="zf9b",
                                    padx=px(7), pady=px(2))
            self.tag_lbl.pack(side="right")
            self.badge = tk.Label(right, bg=BADGE, fg=BADGE_FG, font="zf9b",
                                  padx=px(6), pady=px(2))
            self.badge.pack(side="right", padx=(0, px(6)))
        else:
            self.title_lbl = tk.Label(self.inner, bg=CARD, fg=FG, font="zf10b",
                                      anchor="w")
            self.title_lbl.pack(side="left", padx=(px(4), px(12)))
            self.author_lbl = tk.Label(self.inner, bg=CARD, fg=FG2, font="zf9",
                                       anchor="w")
            self.author_lbl.pack(side="left", fill="x", expand=True,
                                 padx=(0, px(12)))
            self.tag_lbl = tk.Label(self.inner, bg=CHIP, fg=FG2, font="zf9b",
                                    padx=px(6), pady=px(1))
            self.tag_lbl.pack(side="right", padx=(px(6), px(4)))
            self.badge = tk.Label(self.inner, bg=BADGE, fg=BADGE_FG,
                                  font="zf9b", padx=px(6), pady=px(1))
            self.badge.pack(side="right", padx=(px(6), 0))
            self.left_lbl = tk.Label(self.inner, bg=CARD, fg=FG3, font="zf9",
                                     anchor="e")
            self.left_lbl.pack(side="right", padx=(px(6), 0))
            self._hover_widgets.extend(
                [self.title_lbl, self.author_lbl, self.left_lbl])

        self._on_click = on_click
        self._on_right_click = on_right_click
        self.bind("<Configure>", self._redraw)
        self._bind_tree(self)

    def _bind_tree(self, widget):
        widget.bind("<Button-1>", lambda _e: (self.reset_hover(), self._on_click()))
        if self._on_right_click:
            widget.bind("<Button-3>", lambda _e: (self._on_right_click(), "break")[1])
            if sys.platform == "darwin":
                widget.bind("<Button-2>", lambda _e: (self._on_right_click(), "break")[1])
                widget.bind("<Control-Button-1>", lambda _e: (self._on_right_click(), "break")[1])
        widget.bind("<Enter>", self._enter)
        widget.bind("<Leave>", self._leave)
        for ch in widget.winfo_children():
            self._bind_tree(ch)

    def reset_hover(self):
        global _ACTIVE_HOVER_CARD
        if _ACTIVE_HOVER_CARD is self:
            _ACTIVE_HOVER_CARD = None
        if not self._hovered:
            return
        self._hovered = False
        try:
            for hw in self._hover_widgets:
                hw.configure(bg=CARD)
            self.title_lbl.configure(fg=FG)
            self._redraw()
        except tk.TclError:
            pass

    def _redraw(self, _e=None):
        w = self.winfo_width()
        h = self._h
        if w <= 2:
            return
        self._w_cur = w
        self.delete("bg")
        fill = CARD_HOVER if self._hovered else CARD
        border = CARD_HOVER_BORDER if self._hovered else CARD_BORDER
        lw = 1.4 if self._hovered else 1.0
        self._bg_img = rounded_photo(w, h, fill, border,
                                     radius=self._rad, line=lw)
        self.create_image(0, 0, image=self._bg_img, anchor="nw", tags="bg")
        self.itemconfig(
            self._win,
            width=max(1, w - 2 * self._inset_x),
            height=max(1, h - 2 * self._inset_y))
        self.tag_raise(self._win)

    def _enter(self, _e=None):
        _claim_active_hover(self)
        if self._hovered:
            return
        self._hovered = True
        for hw in self._hover_widgets:
            hw.configure(bg=CARD_HOVER)
        self.title_lbl.configure(fg=CARD_HOVER_TITLE)
        self._redraw()

    def _leave(self, _e=None):
        px_cur, py_cur = self.winfo_pointerxy()
        rx, ry = self.winfo_rootx(), self.winfo_rooty()
        if rx <= px_cur < rx + self.winfo_width() and ry <= py_cur < ry + self._h:
            return
        if not self._hovered:
            return
        self._hovered = False
        for hw in self._hover_widgets:
            hw.configure(bg=CARD)
        self.title_lbl.configure(fg=FG)
        self._redraw()

    def set_meta(self, title, author, left, tag, badge=None):
        self.title_lbl.configure(text=title)
        self.author_lbl.configure(text=author)
        if left:
            self.left_lbl.configure(text=left)
        else:
            self.left_lbl.pack_forget()
        if tag:
            self.tag_lbl.configure(text=tag)
        else:
            self.tag_lbl.pack_forget()
        if badge:
            self.badge.configure(text=badge)
        else:
            self.badge.pack_forget()


class Panel(tk.Canvas):
    """Rounded card container: canvas-drawn border with properly inset inner
    frame so the rounded corners are never clipped in any theme."""

    def __init__(self, parent, height):
        super().__init__(parent, height=height, bg=BG,
                         highlightthickness=0, bd=0)
        self._inset_x = px(12)
        self._inset_y = px(8)
        self.inner = tk.Frame(self, bg=CARD)
        self._win = self.create_window(
            self._inset_x, self._inset_y, window=self.inner, anchor="nw")
        self.bind("<Configure>", self._redraw)

    def _redraw(self, _e=None):
        self.delete("bd")
        w, h = self.winfo_width(), self.winfo_height()
        if w <= 1 or h <= 1:
            return
        self._img = rounded_photo(w, h, CARD, CARD_BORDER, radius=px(12))
        self.create_image(0, 0, image=self._img, anchor="nw", tags="bd")
        self.itemconfig(
            self._win,
            width=max(1, w - 2 * self._inset_x),
            height=max(1, h - 2 * self._inset_y))
        self.tag_raise(self._win)


class Slider:
    """Modern slider: rounded trough, accent fill, crisp round knob."""

    def __init__(self, parent, frm, to, length, command, value):
        self.frm, self.to = frm, to
        self.length = length
        self.command = command
        self.value = int(value)
        h = px(24)
        self._th = px(5)
        self._kr = px(8)
        self.cv = tk.Canvas(parent, width=length, height=h, bg=CARD,
                            highlightthickness=0, bd=0, cursor="hand2")
        self._trough = rounded_photo(length, self._th, CHIP,
                                     radius=self._th / 2)
        self._knob = rounded_photo(self._kr * 2, self._kr * 2, ACCENT,
                                   outline=CARD_BORDER, radius=self._kr,
                                   line=1)
        self.cv.bind("<Button-1>", self._drag)
        self.cv.bind("<B1-Motion>", self._drag)
        self._draw()

    def set(self, value):
        self.value = int(value)
        self._draw()
        self.command(str(self.value))

    def _draw(self):
        cv = self.cv
        cv.delete("all")
        span = max(1, self.length - self._kr * 2)
        t = (self.value - self.frm) / max(1, self.to - self.frm)
        x = int(t * span) + self._kr
        mid_y = px(12)
        cv.create_image(0, mid_y, image=self._trough, anchor="w")
        fill_w = max(self._th, x)
        self._fill = rounded_photo(fill_w, self._th, ACCENT,
                                   radius=self._th / 2)
        cv.create_image(0, mid_y, image=self._fill, anchor="w")
        cv.create_image(x, mid_y, image=self._knob, anchor="center")

    def _drag(self, e):
        span = max(1, self.length - self._kr * 2)
        t = min(1.0, max(0.0, (e.x - self._kr) / span))
        v = int(round(self.frm + t * (self.to - self.frm)))
        if v != self.value:
            self.value = v
            self._draw()
            self.command(str(v))


class MiniScroll:
    """Slim rounded scrollbar drawn on a canvas. The stock tk.Scrollbar is
    a gray 90s rectangle; this is a floating pill that only appears while
    the content actually scrolls."""

    def __init__(self, parent, canvas, width=12, color=None):
        self.canvas = canvas
        self.width = width
        self.color = color or SCROLL
        self.cv = tk.Canvas(parent, width=width, bg=BG,
                            highlightthickness=0, bd=0, cursor="hand2")
        self._first = self._last = 0.0
        self._thumb = None
        self._img = None
        self._th = 0
        canvas.configure(yscrollcommand=self.set)
        self.cv.bind("<Configure>", lambda e: self._reset())
        self.cv.bind("<Button-1>", self._press)
        self.cv.bind("<B1-Motion>", self._press)
        self.cv.bind("<Enter>", lambda e: self._set_hover(True))
        self.cv.bind("<Leave>", lambda e: self._set_hover(False))
        self._hover = False

    def _set_hover(self, on):
        if self._hover != on:
            self._hover = on
            self._reset()

    def _reset(self):
        self.cv.delete("all")
        self._thumb = None
        self._img = None
        self._th = 0
        self._apply()

    def _apply(self):
        h = self.cv.winfo_height()
        f, l = self._first, self._last
        if h <= 4 or l - f >= 0.999:
            if self._thumb is not None:
                self.cv.delete(self._thumb)
                self._thumb = self._img = None
            return
        content = max(1e-6, l - f)
        th = max(px(26), int(content * h))
        if self._thumb is None or th != self._th:
            self.cv.delete("all")
            self._th = th
            col = FG3 if self._hover else self.color
            self._img = rounded_photo(self.width - 4, th, col,
                                      radius=(self.width - 4) / 2)
            self._thumb = self.cv.create_image(2, 0, image=self._img,
                                               anchor="nw")
        # normalised position: f=0 -> top, f=1-content -> thumb flush bottom
        self.cv.coords(self._thumb, 2,
                       int((f / max(1e-6, 1.0 - content)) * (h - th)))

    def set(self, first, last):
        self._first, self._last = float(first), float(last)
        self._apply()

    def _press(self, e):
        h = self.cv.winfo_height()
        travel = h - self._th
        if travel <= 0:
            return
        content = max(1e-6, self._last - self._first)
        frac = min(1.0, max(0.0, (e.y - self._th / 2) / travel))
        self.canvas.yview_moveto(frac * (1.0 - content))


def chrome_icon(kind, color, bg=None):
    """Minimise / maximise / restore / close glyphs for the title bar."""
    w = px(12)
    c = ImageColor.getrgb(color)

    def draw(d, s):
        k = w * s / 16.0
        lw = max(1, s)
        if kind == "min":
            d.line([(3 * k, 8 * k), (13 * k, 8 * k)], fill=c, width=lw)
        elif kind == "max":
            d.rectangle([3 * k, 3 * k, 13 * k, 13 * k], outline=c, width=lw)
        elif kind == "restore":
            d.rectangle([5 * k, 3 * k, 13 * k, 11 * k], outline=c, width=lw)
            if bg:
                d.rectangle([3 * k, 5 * k, 11 * k, 13 * k],
                            fill=ImageColor.getrgb(bg), width=0)
            d.rectangle([3 * k, 5 * k, 11 * k, 13 * k], outline=c, width=lw)
        else:  # close
            d.line([(3 * k, 3 * k), (13 * k, 13 * k)], fill=c, width=lw)
            d.line([(13 * k, 3 * k), (3 * k, 13 * k)], fill=c, width=lw)
    return ImageTk.PhotoImage(_supersample(draw, w, w))


def icon_photo(kind, color):
    import math
    w = px(18)
    c = ImageColor.getrgb(color)

    def draw(d, s):
        k = w * s / 18.0
        if kind == "home":
            # Crisp filled house with notched doorway
            d.polygon([
                (9 * k, 2.2 * k), (16.2 * k, 8.4 * k), (14.2 * k, 8.4 * k),
                (14.2 * k, 15.6 * k), (10.6 * k, 15.6 * k),
                (10.6 * k, 11.2 * k), (7.4 * k, 11.2 * k),
                (7.4 * k, 15.6 * k), (3.8 * k, 15.6 * k),
                (3.8 * k, 8.4 * k), (1.8 * k, 8.4 * k),
            ], fill=c)
        elif kind == "browse":
            lw = max(1, int(1.6 * s))
            d.ellipse([2.5 * k, 2.5 * k, 12.2 * k, 12.2 * k],
                      outline=c, width=lw)
            d.line([(11.2 * k, 11.2 * k), (15.5 * k, 15.5 * k)],
                   fill=c, width=lw)
        elif kind == "ai":
            # Crisp 4-point sparkle star + tiny secondary spark
            cx, cy = 8.2 * k, 9.6 * k
            d.polygon([
                (cx, cy - 6.8 * k), (cx + 1.9 * k, cy - 1.9 * k),
                (cx + 6.8 * k, cy), (cx + 1.9 * k, cy + 1.9 * k),
                (cx, cy + 6.8 * k), (cx - 1.9 * k, cy + 1.9 * k),
                (cx - 6.8 * k, cy), (cx - 1.9 * k, cy - 1.9 * k),
            ], fill=c)
            sx, sy = 14.2 * k, 3.6 * k
            d.polygon([
                (sx, sy - 2.3 * k), (sx + 0.7 * k, sy - 0.7 * k),
                (sx + 2.3 * k, sy), (sx + 0.7 * k, sy + 0.7 * k),
                (sx, sy + 2.3 * k), (sx - 0.7 * k, sy + 0.7 * k),
                (sx - 2.3 * k, sy), (sx - 0.7 * k, sy - 0.7 * k),
            ], fill=c)
        elif kind == "gear":
            # Solid balanced 8-tooth gear matching home & library icon weight
            cx, cy = 9.0 * k, 9.0 * k
            pts = []
            for i in range(8):
                a = i * (math.pi / 4.0)
                for da, r in ((-0.28, 5.6), (-0.17, 7.6),
                              (0.17, 7.6), (0.28, 5.6)):
                    ang = a + da
                    pts.append((cx + r * k * math.cos(ang),
                                cy + r * k * math.sin(ang)))
            d.polygon(pts, fill=c)
            d.ellipse([cx - 2.6 * k, cy - 2.6 * k,
                       cx + 2.6 * k, cy + 2.6 * k],
                      fill=(0, 0, 0, 0))
        elif kind == "device":
            # Crisp e-reader silhouette with recessed screen & page bar
            d.rounded_rectangle([3.2 * k, 1.8 * k, 14.8 * k, 16.2 * k],
                                radius=1.8 * k, fill=c)
            d.rounded_rectangle([5.0 * k, 3.6 * k, 13.0 * k, 12.8 * k],
                                radius=0.6 * k, fill=(0, 0, 0, 0))
            d.ellipse([8.1 * k, 13.9 * k, 9.9 * k, 15.7 * k],
                      fill=(0, 0, 0, 0))
        else:  # library (balanced 3-book stack)
            d.rounded_rectangle([2.4 * k, 3.0 * k, 5.4 * k, 15.2 * k],
                                radius=0.8 * k, fill=c)
            d.rounded_rectangle([6.8 * k, 2.6 * k, 9.8 * k, 15.2 * k],
                                radius=0.8 * k, fill=c)
            d.polygon([(11.2 * k, 4.2 * k), (13.8 * k, 3.2 * k),
                       (16.2 * k, 14.4 * k), (13.6 * k, 15.2 * k)], fill=c)
    return ImageTk.PhotoImage(_supersample(draw, w, w))


def make_icon_photo(s=64):
    t = px(s)
    bg_col = ImageColor.getrgb(ACCENT)
    page_col = ImageColor.getrgb(ACCENT_FG)
    spine_col = ImageColor.getrgb(ACCENT_DARK)

    def draw(d, sc):
        k = t * sc / 64.0
        d.rounded_rectangle([0, 0, t * sc - 1, t * sc - 1],
                            radius=max(2, t // 4) * sc, fill=bg_col)
        # Open book flipped upright so the pages open upward from the spine
        d.polygon([(12 * k, 15 * k), (29 * k, 20 * k), (29 * k, 49 * k),
                   (12 * k, 44 * k)], fill=page_col)
        d.polygon([(35 * k, 20 * k), (52 * k, 15 * k), (52 * k, 44 * k),
                   (35 * k, 49 * k)], fill=page_col)
        d.rectangle([29 * k, 20 * k, 35 * k, 49 * k], fill=spine_col)
    return ImageTk.PhotoImage(_supersample(draw, t, t))



# ---------------------------------------------------------------- app

def trunc(s, n):
    s = s or ""
    return s if len(s) <= n else s[:n - 1] + "…"


class App:
    def __init__(self, root):
        self.root = root
        self.session = zlib_anon.Session(DOMAIN)
        self._session_lock = threading.Lock()
        self._q = queue.Queue()
        self._cover_widgets = {}
        self._cover_loader = CoverLoader(self.post)
        self._ph_cache = {}
        self._devices = []
        self._dev_sig = None
        self._dev_sel = 0
        self._usb_active = 0
        self._toast_frame = None
        self._toast_job = None
        self._device_dirs = {}
        self._local = []
        self._dev_books = []
        self._query = ""
        self._page = 1
        self._pages_total = 1
        self._genre = "All"
        self._search_format = "all"
        self._cat_map = {}
        self._cat_href = None
        self._view = ""
        self._view_nav = "home"
        self._detail_back = "home"
        self._home_books = []
        self._dev_pills = []
        prefs = self._load_prefs()
        self.custom_mirrors = [
            m.strip().lower() for m in (prefs.get("custom_mirrors") or [])
            if isinstance(m, str) and m.strip()
        ]
        saved_mirror = prefs.get("mirror")
        if saved_mirror and saved_mirror in self._all_mirrors():
            self.session.domain = saved_mirror
        apply_theme(prefs.get("theme", "library"))
        self.show_kindle_email = bool(prefs.get("show_kindle_email", False))
        self.update_url = str(prefs.get("update_url") or "").strip()
        self._update_installed_sig = str(
            prefs.get("update_installed_sig") or "").strip()
        self._build_info = _load_build_info()
        self._pending_update = None
        self._update_busy = False
        self._update_status_text = (
            "Click Check for updates"
            if _current_mac_app_bundle()
            else "Check works here; in-app install is macOS .app only")
        self._update_status_color = FG3
        self.glm_enabled = bool(prefs.get("glm_enabled", False))
        self._glm_busy = False
        self._glm_seq = 0
        self._glm_summary = ""
        self._glm_prompt_text = ""
        self._glm_books = []
        self._glm_reasons = []
        self._glm_history = []
        kf = (prefs.get("kindle_usb_format") or "kfx").lower()
        self.kindle_usb_format = kf if kf in ("kfx", "azw3") else "kfx"
        self.calibre_auto_add = bool(prefs.get("calibre_auto_add", False))
        self.calibre_auto_sync = bool(prefs.get("calibre_auto_sync", False))
        self.calibre_dir = (prefs.get("calibre_dir")
                            or default_calibre_library())
        self._calibre_synced = self._load_calibre_synced()
        self._calibre_syncing = False
        self._calibre_sync_job = None
        self.card_w = max(150, min(300,
                                   int(prefs.get("card_w", POSTER_W))))
        saved_vm = prefs.get("view_modes")
        legacy_vm = prefs.get("view_mode", "grid")
        if legacy_vm not in ("grid", "list", "compact"):
            legacy_vm = "grid"
        self.view_modes = {}
        for sc in ("home", "library", "device"):
            m = saved_vm.get(sc) if isinstance(saved_vm, dict) else legacy_vm
            self.view_modes[sc] = m if m in ("grid", "list", "compact") else "grid"
        ls = prefs.get("local_sort", "date")
        self.local_sort = ls if ls in ("date", "title", "author") else "date"
        self._view_mode_pills = {}
        self._sort_pills = []
        self._lib_filter = ""
        self._dev_filter = ""
        self._filter_job = None
        self._zlib_account = load_zlib_account()
        self._apply_account_cookies(self.session)
        self._font_scale = max(
            0.8, min(1.4, float(prefs.get("font_pct", 100)) / 100.0))
        self.downloads_dir = prefs.get("downloads_dir") or DOWNLOADS_DIR
        self._size_job = None
        self._font_job = None
        self._reflow_job = None
        self._grid_state = {}
        self._last_search_ev = None
        self._views = {}
        self._all_chips = []
        self._html_cache = {}
        self._detail_seq = 0
        self._spin_job = None
        self._home_spin_job = None
        self._spin_angle = 0
        self._active_transfers = {}
        self._xfer_seq = 0
        self._online_mirrors = []
        self._checking_mirrors = False
        make_fonts(root, self._font_scale)
        self._build_ui()
        self._build_views()
        self.show_view("home")
        self._render_home_loading("Loading popular books…")
        root.after(60, self._drain)
        root.after(150, self.show_popular)
        root.after(300, self.refresh_local)
        root.after(450, self.refresh_devices)
        root.after(3500, self._poll_devices)
        root.after(600, self.fetch_categories)
        root.after(700, self.check_mirrors)
        root.after(4000, self._schedule_calibre_sync)

    def post(self, event):
        self._q.put(event)

    def run(self, fn):
        def wrap():
            try:
                fn()
            except Exception as e:
                self.post({"t": "error", "text": str(e) or repr(e)})
        threading.Thread(target=wrap, daemon=True).start()

    def _all_mirrors(self):
        return list(dict.fromkeys(MIRRORS + self.custom_mirrors))

    def check_mirrors(self):
        """Probe all built-in + custom mirrors in parallel so the Settings
        dropdown only shows online, working mirrors."""
        if self._checking_mirrors:
            return
        self._checking_mirrors = True
        if hasattr(self, "_mirror_status_lbl"):
            self._mirror_status_lbl.configure(text="Checking mirrors…")
        candidates = self._all_mirrors()

        def probe(dom):
            try:
                s = zlib_anon.Session(dom)
                h = s.get_html(f"https://{dom}/popular")
                ok = ("z-cover" in h) or ("mostpopular" in h) or ("z-bookcard" in h)
                return dom if ok else None
            except Exception:
                return None

        def work():
            with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
                results = list(ex.map(probe, candidates))
            online = [d for d in results if d]
            self.post({"t": "mirrors_checked", "online": online})

        self.run(work)

    def _add_custom_mirror(self):
        raw = simpledialog.askstring(
            "Add trusted mirror",
            "Enter a trusted Z-Library mirror domain\n"
            "(for example: z-lib.gd or articles.sk):",
            parent=self.root)
        if not raw:
            return
        dom = raw.strip().lower()
        dom = re.sub(r"^https?://", "", dom)
        dom = dom.split("/")[0].strip()
        if not dom or "." not in dom or " " in dom:
            messagebox.showerror(
                "Invalid domain",
                f"'{raw.strip()}' does not look like a valid domain name.")
            return
        if dom not in MIRRORS and dom not in self.custom_mirrors:
            self.custom_mirrors.append(dom)
        self._set_mirror(dom)
        self._refresh_mirror_menu()

    def _refresh_mirror_menu(self):
        om = getattr(self, "_mirror_menu", None)
        if om is None or not om.winfo_exists():
            return
        opts = self._online_mirrors if self._online_mirrors else self._all_mirrors()
        if self.session.domain not in opts and self.session.domain:
            opts = [self.session.domain] + opts
        menu = om["menu"]
        menu.delete(0, "end")
        for m in opts:
            menu.add_command(
                label=m,
                command=lambda v=m: (self._mirror_var.set(v),
                                     self._set_mirror(v)))

    def _apply_account_cookies(self, sess):
        acct = getattr(self, "_zlib_account", None) or {}
        uid = acct.get("remix_userid")
        ukey = acct.get("remix_userkey")
        if uid and ukey:
            sess.cookies["remix_userid"] = str(uid)
            sess.cookies["remix_userkey"] = str(ukey)

    def _fetch_html_with_failover(self, url):
        """Fetch URL from the active mirror; if it fails, automatically try
        the other known/trusted mirrors and switch to the first working one."""
        with self._session_lock:
            sess = self.session
            self._apply_account_cookies(sess)
            try:
                return sess.get_html(url)
            except Exception as first_err:
                all_m = self._all_mirrors()
                parsed = urllib.parse.urlparse(url)
                if parsed.netloc not in all_m:
                    raise first_err
                for alt in all_m:
                    if alt == sess.domain:
                        continue
                    alt_url = urllib.parse.urlunparse(
                        parsed._replace(netloc=alt))
                    try:
                        fresh = zlib_anon.Session(alt)
                        self._apply_account_cookies(fresh)
                        text = fresh.get_html(alt_url)
                        self.session = fresh
                        self.post({"t": "mirror", "domain": alt})
                        return text
                    except Exception:
                        continue
                raise first_err

    def get_page(self, url, ttl=PAGE_TTL):
        """Fetch a page with in-memory + disk caching so revisiting a page
        renders instantaneously."""
        cached = self._html_cache.get(url)
        if cached and (time.time() - cached[0] < ttl):
            return cached[1]
        try:
            os.makedirs(PAGE_CACHE_DIR, exist_ok=True)
            path = os.path.join(
                PAGE_CACHE_DIR,
                hashlib.sha1(url.encode("utf-8")).hexdigest() + ".html")
            if os.path.exists(path) and \
                    time.time() - os.path.getmtime(path) < ttl:
                with open(path, "r", encoding="utf-8", newline="") as f:
                    text = f.read()
                if len(text) > 1000 and "Checking your browser" not in text:
                    self._html_cache[url] = (os.path.getmtime(path), text)
                    return text
            html_text = self._fetch_html_with_failover(url)
            if len(html_text) > 1000 and "Checking your browser" not in html_text:
                self._html_cache[url] = (time.time(), html_text)
                with open(path, "w", encoding="utf-8", newline="") as f:
                    f.write(html_text)
            return html_text
        except OSError:
            html_text = self._fetch_html_with_failover(url)
            if len(html_text) > 1000 and "Checking your browser" not in html_text:
                self._html_cache[url] = (time.time(), html_text)
            return html_text

    def set_status(self, text, color=FG2):
        self.status_lbl.configure(text=text, fg=color)

    def _placeholder(self, w, h):
        key = (w, h)
        if key not in self._ph_cache:
            self._ph_cache[key] = placeholder_photo(w, h)
        return self._ph_cache[key]

    # ------------------------------------------------------------ UI shell

    def _build_ui(self):
        root = self.root
        root.title("Z-Library Browser")
        if not getattr(self, "_ui_ready", False):
            root.geometry(f"{px(1360)}x{px(860)}")
            root.minsize(px(1020), px(640))
        root.configure(bg=BG)
        root.bind("<Configure>", self._on_root_configure)

        for name in ("TkDefaultFont", "TkTextFont"):
            tkfont.nametofont(name).configure(family=FONT_NAME, size=11)

        style = ttk.Style(root)
        style.theme_use("clam")
        style.configure("TNotebook", background=BG, borderwidth=0)
        style.configure("Horizontal.TScale", troughcolor=CARD,
                        background=ACCENT, borderwidth=0, sliderrelief="flat")
        self._configure_entry_styles(style)

        # Use native Windows 11 window chrome styled via DWM to match the
        # active theme (exact sidebar colour, text colour, dark/light mode).
        # This avoids overrideredirect(True) WS_POPUP bugs (disappearing on
        # Snipping Tool "New", broken minimize/restore/snap/resize).
        self._frameless = False
        self._dragging = False
        if not getattr(self, "_ui_ready", False):
            self._maxed = False
            self._saved_geom = ""
        self._tb_max_btn = None
        if sys.platform == "win32":
            self._apply_win_titlebar()
            root.after(50, self._apply_win_titlebar)
            root.after(200, self._apply_win_titlebar)
        tk.Frame(root, bg=BORDER, height=1).pack(side="top", fill="x")
        self._ui_ready = True

        body = tk.Frame(root, bg=BG)
        body.pack(side="top", fill="both", expand=True)

        # sidebar
        side = tk.Frame(body, bg=SIDE, width=px(SIDE_W))
        side.pack(side="left", fill="y")
        side.pack_propagate(False)
        tk.Label(side, text="NAVIGATION", bg=SIDE, fg=FG3,
                 font="zf8s", anchor="w").pack(
                     fill="x", padx=px(20), pady=(px(18), px(6)))

        self._nav = {}
        nav_items = [("home", "home", "Home"),
                     ("library", "library", "Library"),
                     ("device", "device", "Device")]
        if self.glm_enabled:
            nav_items.append(("ai", "ai", "AI Picks"))
        nav_items.append(("settings", "gear", "Settings"))
        for nid, kind, label in nav_items:
            row = tk.Canvas(side, width=px(NAV_W), height=px(NAV_H), bg=SIDE,
                            highlightthickness=0, bd=0, cursor="hand2")
            row.pack(fill="x", padx=px(10), pady=px(2))
            icons = {"off": icon_photo(kind, FG2),
                     "hover": icon_photo(kind, FG),
                     "on": icon_photo(kind, ACCENT)}
            self._nav[nid] = {"row": row, "name": label, "icons": icons,
                              "on": nid == "home", "hover": False}
            self._draw_nav(nid)
            row.bind("<Button-1>", lambda e, n=nid: self._nav_click(n))
            row.bind("<Enter>", lambda e, n=nid: self._nav_hover(n, True))
            row.bind("<Leave>", lambda e, n=nid: self._nav_hover(n, False))

        # subtle sidebar footer anchoring vertical rhythm
        sfoot = tk.Frame(side, bg=SIDE)
        sfoot.pack(side="bottom", fill="x", padx=px(16), pady=(0, px(14)))
        tk.Frame(sfoot, bg=BORDER, height=1).pack(fill="x", pady=(0, px(10)))
        self._domain_lbl = tk.Label(sfoot, text=self.session.domain, bg=SIDE,
                                    fg=FG3, font="zf9", anchor="w")
        self._domain_lbl.pack(fill="x")

        # Always-visible USB device safety status badge (bottom-left of sidebar)
        self._usb_badge = tk.Label(
            side, text="", bg=CHIP, fg=ACCENT, font="zf9b",
            padx=px(10), pady=px(6), anchor="w", justify="left",
            wraplength=px(SIDE_W - 40),
            highlightbackground=CARD_BORDER, highlightthickness=1)

        # Always-visible compact Downloads / Transfers indicator (above footer)
        self._xfer_box = tk.Frame(
            side, bg=CARD, highlightbackground=CARD_BORDER,
            highlightthickness=1)
        self._xfer_title = tk.Label(
            self._xfer_box, text="", bg=CARD, fg=FG, font="zf9b", anchor="w")
        self._xfer_title.pack(fill="x", padx=px(10), pady=(px(8), px(2)))
        self._xfer_sub = tk.Label(
            self._xfer_box, text="", bg=CARD, fg=FG2, font="zf9", anchor="w")
        self._xfer_sub.pack(fill="x", padx=px(10), pady=(0, px(6)))
        self._xfer_bar_w = px(SIDE_W - 44)
        self._xfer_bar_h = px(4)
        self._xfer_bar = tk.Canvas(
            self._xfer_box, width=self._xfer_bar_w, height=self._xfer_bar_h,
            bg=CARD, highlightthickness=0, bd=0)
        self._xfer_bar.pack(anchor="w", padx=px(10), pady=(0, px(9)))
        self._sfoot = sfoot
        self._update_xfer_ui()

        # crisp 1px hairline between sidebar and main content
        tk.Frame(body, bg=BORDER, width=1).pack(side="left", fill="y")

        # main column
        main = tk.Frame(body, bg=BG)
        main.pack(side="left", fill="both", expand=True)

        top = tk.Frame(main, bg=BG, height=px(64))
        top.pack(side="top", fill="x")
        top.grid_columnconfigure(0, weight=1)
        top.grid_columnconfigure(2, weight=1)
        pill_w = 560
        pill_h = 38
        self._search_cv = cv = tk.Canvas(
            top, width=px(pill_w), height=px(pill_h), bg=BG,
            highlightthickness=0)
        cv.grid(row=0, column=1, pady=(px(13), px(13)))
        self._search_img = rounded_photo(
            px(pill_w), px(pill_h), INPUT, INPUT_BORDER)
        self._search_img_focus = rounded_photo(
            px(pill_w), px(pill_h), INPUT, ACCENT, line=1.4)
        self._search_bg_item = cv.create_image(
            0, 0, image=self._search_img, anchor="nw")
        self.search_entry = self._make_entry(cv, font="zf11")
        cv.create_window(px(18), px(pill_h) / 2, window=self.search_entry,
                         anchor="w", width=px(pill_w) - px(64),
                         height=px(pill_h) - px(10))
        self._search_ph = "Search books, authors, ISBN…"
        self._search_has_ph = False
        self._search_ph_lbl = tk.Label(
            cv, text=self._search_ph, bg=INPUT, fg=FG3,
            font="zf11", anchor="w", cursor="xterm")
        self._search_ph_win = cv.create_window(
            px(18), px(pill_h) / 2, window=self._search_ph_lbl,
            anchor="w", width=px(pill_w) - px(64),
            height=px(pill_h) - px(12))
        self._mag = magnifier_photo(FG2)
        mag_item = cv.create_image(
            px(pill_w) - px(24), px(pill_h) / 2, image=self._mag,
            anchor="center")
        cv.tag_bind(mag_item, "<Button-1>", lambda e: self._on_search_submit())

        def _focus_from_click(_e=None):
            self._clear_search_placeholder()
            self.search_entry.focus_set()

        self._search_ph_lbl.bind("<Button-1>", _focus_from_click)
        cv.bind("<Button-1>", lambda e: (
            _focus_from_click() if e.x < px(pill_w) - px(44) else None
        ))
        self._set_search_placeholder()
        self.search_entry.bind("<FocusIn>", self._clear_search_placeholder)
        self.search_entry.bind("<Button-1>", self._clear_search_placeholder,
                               add="+")
        self.search_entry.bind("<KeyPress>", self._clear_search_placeholder,
                               add="+")
        self.search_entry.bind("<FocusOut>", self._set_search_placeholder)
        self.search_entry.bind("<Escape>", self._on_search_escape)
        self.search_entry.bind("<Return>", lambda e: self._on_search_submit())
        self.search_entry.bind("<KeyRelease>", self._on_search_key)
        root.bind_all("<Control-k>", self._focus_search)
        root.bind_all("<Control-K>", self._focus_search)
        root.bind_all("<Control-f>", self._focus_search)
        root.bind_all("<Control-F>", self._focus_search)
        if sys.platform == "darwin":
            root.bind_all("<Command-k>", self._focus_search)
            root.bind_all("<Command-K>", self._focus_search)
            root.bind_all("<Command-f>", self._focus_search)
            root.bind_all("<Command-F>", self._focus_search)

        def _widget_in_pop(w, pop):
            if w is None or pop is None:
                return False
            if w == pop:
                return True
            try:
                if isinstance(pop, tk.Toplevel) and w.winfo_toplevel() == pop:
                    return True
            except Exception:
                pass
            cur = w
            while cur is not None:
                if cur == pop:
                    return True
                cur = getattr(cur, "master", None)
            return False

        def _dismiss_menu_on_outside_click(e):
            p1 = getattr(self, "_card_pop", None)
            if p1 is None:
                return
            if time.monotonic() - getattr(self, "_card_pop_t", 0.0) < 0.08:
                return
            p2 = getattr(self, "_card_subpop", None)
            if not (_widget_in_pop(e.widget, p1)
                    or _widget_in_pop(e.widget, p2)):
                self._close_card_menu()
        root.bind_all("<Button-1>", _dismiss_menu_on_outside_click, add="+")
        root.bind_all("<Escape>", lambda _e: (
            self._close_card_menu() if getattr(self, "_card_pop", None) else None
        ), add="+")
        tk.Frame(main, bg=BORDER, height=1).pack(side="top", fill="x")

        body = tk.Frame(main, bg=BG)
        body.pack(side="top", fill="both", expand=True)
        self.canvas = tk.Canvas(body, bg=BG, highlightthickness=0)
        self._scroll = MiniScroll(body, self.canvas)
        self._scroll.cv.pack(side="right", fill="y", padx=(0, px(2)))
        self.canvas.pack(side="left", fill="both", expand=True)
        self._inner_win = self.canvas.create_window((0, 0), window=None,
                                                    anchor="nw")
        self.inner = tk.Frame(self.canvas, bg=BG)
        self.canvas.itemconfig(self._inner_win, window=self.inner)
        self.inner.bind("<Configure>",
                        lambda e: self.canvas.configure(
                            scrollregion=self.canvas.bbox("all")))
        self.canvas.bind("<Configure>", lambda e: self.canvas.itemconfig(
            self._inner_win, width=e.width))
        self.canvas.bind_all("<MouseWheel>", self._on_wheel)
        self.canvas.bind_all(
            "<Button-4>",
            lambda e: None if (e.widget is not None and e.widget.winfo_toplevel() != self.root)
            else self.canvas.yview_scroll(-1, "units"))
        self.canvas.bind_all(
            "<Button-5>",
            lambda e: None if (e.widget is not None and e.widget.winfo_toplevel() != self.root)
            else self.canvas.yview_scroll(1, "units"))
        root.bind_all("<Motion>", self._sync_hover_bounds, add="+")
        root.bind("<Leave>", lambda _e: _clear_active_hover(), add="+")

        tk.Frame(main, bg=BORDER, height=1).pack(side="bottom", fill="x")
        status = tk.Frame(main, bg=SIDE)
        status.pack(side="bottom", fill="x")
        self.status_lbl = tk.Label(status, text="Ready.", bg=SIDE, fg=FG2,
                                   anchor="w", padx=px(14), pady=px(6),
                                   font="zf9")
        self.status_lbl.pack(side="left", fill="x", expand=True)
        self.prog = ttk.Progressbar(status, length=px(180),
                                    mode="indeterminate")

        self._menu = tk.Menu(root, tearoff=0, bg=CARD, fg=FG,
                             activebackground=ACCENT,
                             activeforeground=ACCENT_FG, relief="flat", bd=0)

    def _configure_entry_styles(self, style):
        """Borderless clam-based Entry styles so macOS Aqua never draws a
        grey focus rectangle or breaks Canvas-embedded Entry focus."""
        layout = [
            ("Entry.field", {
                "sticky": "nswe", "border": "0", "children": [
                    ("Entry.padding", {
                        "sticky": "nswe", "children": [
                            ("Entry.textarea", {"sticky": "nswe"})
                        ]
                    })
                ]
            })
        ]
        for sname, fg_col in (("Flat.TEntry", FG), ("FlatPh.TEntry", FG3)):
            style.layout(sname, layout)
            style.configure(
                sname,
                fieldbackground=INPUT, background=INPUT,
                bordercolor=INPUT, lightcolor=INPUT, darkcolor=INPUT,
                focuscolor=INPUT, foreground=fg_col, insertcolor=FG,
                selectbackground=ACCENT, selectforeground=ACCENT_FG,
                borderwidth=0, relief="flat", padding=0)
            style.map(
                sname,
                fieldbackground=[("focus", INPUT), ("!focus", INPUT)],
                bordercolor=[("focus", INPUT), ("!focus", INPUT)],
                lightcolor=[("focus", INPUT), ("!focus", INPUT)],
                darkcolor=[("focus", INPUT), ("!focus", INPUT)])

    def _make_entry(self, parent, font="zf10", placeholder=False, **kw):
        sname = "FlatPh.TEntry" if placeholder else "Flat.TEntry"
        ent = ttk.Entry(parent, style=sname, font=font, **kw)
        ent.bind("<Button-1>", lambda _e, w=ent: w.focus_set(), add="+")
        return ent

    def _set_entry_ph_style(self, ent, is_ph):
        try:
            ent.configure(style="FlatPh.TEntry" if is_ph else "Flat.TEntry")
        except tk.TclError:
            pass

    def _focus_search(self, _e=None):
        self.search_entry.focus_set()
        self._clear_search_placeholder()
        self.search_entry.select_range(0, "end")
        return "break"

    def _set_search_placeholder(self, _e=None):
        if hasattr(self, "_search_cv"):
            self._search_cv.itemconfig(
                self._search_bg_item, image=self._search_img)
        self._search_has_ph = False
        self._set_entry_ph_style(self.search_entry, False)
        if hasattr(self, "_search_ph_win") and hasattr(self, "_search_cv"):
            if not self.search_entry.get():
                self._search_ph_lbl.configure(text=self._search_ph)
                self._search_cv.itemconfig(self._search_ph_win, state="normal")
            else:
                self._search_cv.itemconfig(self._search_ph_win, state="hidden")

    def _clear_search_placeholder(self, _e=None):
        if hasattr(self, "_search_cv"):
            self._search_cv.itemconfig(
                self._search_bg_item, image=self._search_img_focus)
        self._search_has_ph = False
        self._set_entry_ph_style(self.search_entry, False)
        if hasattr(self, "_search_ph_win") and hasattr(self, "_search_cv"):
            self._search_cv.itemconfig(self._search_ph_win, state="hidden")

    def _on_search_escape(self, _e=None):
        self.search_entry.delete(0, "end")
        if self._view == "library":
            self._lib_filter = ""
            self._render_local(self._local)
        elif self._view == "device":
            self._dev_filter = ""
            self._render_device_grid()
        self.root.focus_set()
        self._set_search_placeholder()

    def _search_raw_text(self):
        return "" if getattr(self, "_search_has_ph", False) \
            else self.search_entry.get().strip()

    def _on_search_submit(self):
        if self._view == "library":
            self._lib_filter = self._search_raw_text()
            self._render_local(self._local)
        elif self._view == "device":
            self._dev_filter = self._search_raw_text()
            self._render_device_grid()
        else:
            self.do_search(1)

    def _on_search_key(self, e):
        if e.keysym in ("Return", "Escape", "Tab", "Shift_L", "Shift_R",
                        "Control_L", "Control_R", "Alt_L", "Alt_R"):
            return
        if self._view not in ("library", "device"):
            return
        if self._filter_job:
            try:
                self.root.after_cancel(self._filter_job)
            except tk.TclError:
                pass
        self._filter_job = self.root.after(120, self._apply_local_filter)

    def _apply_local_filter(self):
        self._filter_job = None
        if self._view == "library":
            self._lib_filter = self._search_raw_text()
            self._render_local(self._local)
        elif self._view == "device":
            self._dev_filter = self._search_raw_text()
            self._render_device_grid()

    def _sync_search_bar_for_view(self, name):
        if not hasattr(self, "search_entry") or not self.search_entry.winfo_exists():
            return
        if name == "library":
            ph, val = "Search your library…", self._lib_filter
        elif name == "device":
            ph, val = "Search books on device…", self._dev_filter
        else:
            ph, val = "Search books, authors, ISBN…", self._query
        self._search_ph = ph
        self._search_has_ph = False
        if hasattr(self, "_search_ph_lbl"):
            self._search_ph_lbl.configure(text=ph)
        self.search_entry.delete(0, "end")
        self._set_entry_ph_style(self.search_entry, False)
        if val:
            self.search_entry.insert(0, val)
            if hasattr(self, "_search_ph_win") and hasattr(self, "_search_cv"):
                self._search_cv.itemconfig(self._search_ph_win, state="hidden")
        else:
            try:
                focused = (self.root.focus_get() == self.search_entry)
            except Exception:
                focused = False
            if focused:
                self._clear_search_placeholder()
            else:
                self._set_search_placeholder()

    def _tb_button(self, parent, kind, command):
        """One window-chrome button with hover state and themed glyph."""
        cv = tk.Canvas(parent, width=px(46), height=px(38), bg=SIDE,
                       highlightthickness=0, bd=0)
        cv.pack(side="left")
        state = {"bg": SIDE, "fg": FG2, "kind": kind, "img": None,
                 "item": None}

        def redraw():
            cv.configure(bg=state["bg"])
            state["img"] = chrome_icon(state["kind"], state["fg"],
                                       bg=state["bg"])
            if state["item"] is None:
                state["item"] = cv.create_image(
                    px(23), px(19), image=state["img"], anchor="center")
            else:
                cv.itemconfig(state["item"], image=state["img"])

        def enter(_e):
            if state["kind"] == "close":
                state.update(bg=RED, fg="#ffffff")
            else:
                state.update(bg=HOVER, fg=FG)
            redraw()

        def leave(_e):
            state.update(bg=SIDE, fg=FG2)
            redraw()

        state["redraw"] = redraw
        redraw()
        cv.bind("<Button-1>", lambda e: command())
        cv.bind("<Enter>", enter)
        cv.bind("<Leave>", leave)
        cv._state = state
        return cv

    def _tb_press(self, e):
        if self._frameless:
            self._dragging = True
            self._drag_dx = e.x_root - self.root.winfo_rootx()
            self._drag_dy = e.y_root - self.root.winfo_rooty()

    def _tb_motion(self, e):
        if self._dragging and not self._maxed:
            self.root.geometry(f"+{e.x_root - self._drag_dx}"
                               f"+{e.y_root - self._drag_dy}")

    def _apply_win_titlebar(self):
        """Style the native Windows 10/11 title bar to match the active theme
        using DwmSetWindowAttribute (0x00BBGGRR COLORREF)."""
        try:
            import ctypes
            u = ctypes.windll.user32
            dwm = ctypes.windll.dwmapi
            hwnd = u.GetParent(self.root.winfo_id()) or self.root.winfo_id()

            def colorref(hx):
                hx = hx.lstrip("#")
                r, g, b = int(hx[0:2], 16), int(hx[2:4], 16), int(hx[4:6], 16)
                return (b << 16) | (g << 8) | r

            def set_attr(attr, val):
                v = ctypes.c_int(val)
                dwm.DwmSetWindowAttribute(hwnd, attr, ctypes.byref(v),
                                          ctypes.sizeof(v))

            set_attr(20, 1 if IS_DARK else 0)           # IMMERSIVE_DARK_MODE
            set_attr(35, colorref(SIDE))                # CAPTION_COLOR
            set_attr(36, colorref(FG))                  # TEXT_COLOR
            set_attr(34, colorref(BORDER))              # BORDER_COLOR
            # Force immediate DWM caption repaint on Windows 11
            u.SetWindowPos(hwnd, 0, 0, 0, 0, 0, 0x0027)
            dwm.DwmFlush()
        except Exception:
            pass

    def _setup_win_taskbar(self):
        self._apply_win_titlebar()

    def _tb_min(self):
        # Never toggle overrideredirect(False) on Windows — it can leave the
        # window unmapped/hidden while the process keeps running.
        self._show_win(6)  # SW_MINIMIZE

    def _on_map(self, e):
        pass

    def _work_area(self):
        """Return (x, y, width, height) of the current monitor's usable work
        area (excluding taskbar) so frameless maximize/unmaximize always works
        reliably without Win32 ShowWindow desync."""
        try:
            import ctypes
            from ctypes import wintypes

            class RECT(ctypes.Structure):
                _fields_ = [("left", wintypes.LONG), ("top", wintypes.LONG),
                            ("right", wintypes.LONG),
                            ("bottom", wintypes.LONG)]

            class MONITORINFO(ctypes.Structure):
                _fields_ = [("cbSize", wintypes.DWORD),
                            ("rcMonitor", RECT),
                            ("rcWork", RECT),
                            ("dwFlags", wintypes.DWORD)]

            u = ctypes.windll.user32
            hwnd = u.GetParent(self.root.winfo_id()) or self.root.winfo_id()
            hmon = u.MonitorFromWindow(hwnd, 2)  # MONITOR_DEFAULTTONEAREST
            if hmon:
                mi = MONITORINFO()
                mi.cbSize = ctypes.sizeof(MONITORINFO)
                if u.GetMonitorInfoW(hmon, ctypes.byref(mi)):
                    r = mi.rcWork
                    return r.left, r.top, r.right - r.left, r.bottom - r.top
            r = RECT()
            if u.SystemParametersInfoW(48, 0, ctypes.byref(r), 0):
                return r.left, r.top, r.right - r.left, r.bottom - r.top
        except Exception:
            pass
        return (0, 0, self.root.winfo_screenwidth(),
                self.root.winfo_screenheight() - px(48))

    def _tb_max(self):
        if self._maxed:
            self._maxed = False
            if self._saved_geom:
                self.root.geometry(self._saved_geom)
        else:
            self._saved_geom = self.root.winfo_geometry()
            self._maxed = True
            wx, wy, ww, wh = self._work_area()
            self.root.geometry(f"{ww}x{wh}+{wx}+{wy}")
        btn = self._tb_max_btn
        if btn is not None and btn.winfo_exists():
            st = btn._state
            st["kind"] = "restore" if self._maxed else "max"
            st["redraw"]()
        self.root.after(80, self._reflow)

    def _show_win(self, cmd):
        """ShowWindow on the toplevel HWND; this Tk build lacks -zoomed."""
        try:
            import ctypes
            u = ctypes.windll.user32
            hwnd = u.GetParent(self.root.winfo_id()) or self.root.winfo_id()
            u.ShowWindow(hwnd, cmd)
        except Exception:
            pass

    def _tb_close(self):
        self.root.destroy()

    def _sync_hover_bounds(self, _e=None):
        """Ensure the currently outlined card still actually contains the
        pointer; clears stale hover after popups, scrolling, or fast moves."""
        card = _ACTIVE_HOVER_CARD
        if card is None:
            return
        try:
            if not card.winfo_exists() or not card.winfo_ismapped():
                _clear_active_hover()
                return
            px_cur, py_cur = card.winfo_pointerxy()
            rx, ry = card.winfo_rootx(), card.winfo_rooty()
            rw, rh = card.winfo_width(), card.winfo_height()
            if not (rx <= px_cur < rx + rw and ry <= py_cur < ry + rh):
                _clear_active_hover()
        except tk.TclError:
            _clear_active_hover()

    def _on_wheel(self, event):
        if getattr(self, "_card_pop", None) is not None:
            self._close_card_menu()
        if event.widget is not None:
            try:
                if event.widget.winfo_toplevel() != self.root:
                    return
            except Exception:
                pass
        if event.delta:
            if sys.platform == "darwin":
                step = -int(event.delta)
            else:
                step = int(-event.delta / 120)
            if step == 0:
                step = -1 if event.delta > 0 else 1
            self.canvas.yview_scroll(step, "units")
            self.root.after_idle(self._sync_hover_bounds)

    def _size_slide(self, value):
        self.card_w = int(float(value))
        self._poster_val.configure(text=f"{self.card_w} px")
        self._save_prefs()
        if self._size_job:
            self.root.after_cancel(self._size_job)
        self._size_job = self.root.after(250, self._rerender_current)

    def _font_slide(self, value):
        pct = int(float(value))
        self._font_scale = pct / 100.0
        self._font_pct.configure(text=f"{pct}%")
        self._save_prefs()
        if self._font_job:
            self.root.after_cancel(self._font_job)
        self._font_job = self.root.after(
            120, lambda: self.set_font_scale(pct / 100.0))

    def set_font_scale(self, scale):
        """Resize every named UI font; live for all existing widgets."""
        self._font_scale = scale
        for name, (pt, _) in _FONT_SPECS.items():
            self.root.tk.call("font", "configure", name, "-size",
                              -font_px(pt, scale))
        for pill in list(LIVE_PILLS):
            try:
                pill.resize()
            except tk.TclError:
                pass
        LIVE_PILLS[:] = [p for p in LIVE_PILLS if p.cv.winfo_exists()]
        self._rerender_current()

    def _choose_downloads_dir(self):
        chosen = filedialog.askdirectory(
            title="Choose Downloads Folder",
            initialdir=self.downloads_dir if os.path.isdir(self.downloads_dir)
            else APP_DIR)
        if chosen:
            self.downloads_dir = os.path.normpath(chosen)
            self._save_prefs()
            if hasattr(self, "_dl_dir_lbl"):
                self._dl_dir_lbl.configure(text=self.downloads_dir)
            if hasattr(self, "_lib_dir_lbl"):
                self._lib_dir_lbl.configure(text=self.downloads_dir)
            self.set_status(f"Downloads folder set to {self.downloads_dir}", FG)
            self.refresh_local()

    def _open_downloads_dir(self):
        os.makedirs(self.downloads_dir, exist_ok=True)
        open_in_file_manager(self.downloads_dir)

    def _set_kindle_usb_format(self, fmt):
        self.kindle_usb_format = fmt if fmt in ("kfx", "azw3") else "kfx"
        for val, pill in getattr(self, "_kindle_fmt_pills", {}).items():
            pill.set_active(val == self.kindle_usb_format)
        self._save_prefs()

    def _set_kindle_email(self, on):
        self.show_kindle_email = bool(on)
        for val, pill in getattr(self, "_kindle_pills", {}).items():
            try:
                pill.set_active(val == self.show_kindle_email)
            except tk.TclError:
                pass
        self._save_prefs()

    @staticmethod
    def _kindle_display_name(name):
        n = (name or "").strip()
        if not n or n.lower() == "my":
            return "My Kindle"
        if n.lower().endswith("kindle"):
            return n
        return f"{n}'s Kindle"

    @staticmethod
    def _kindle_recipients(cfg):
        """Return (recipients_list, default_email) from kindle.json,
        auto-migrating a legacy single kindle_email with nickname 'My'."""
        raw = cfg.get("kindle_recipients")
        recs = []
        if isinstance(raw, list):
            for item in raw:
                if isinstance(item, dict) and item.get("email"):
                    em = str(item["email"]).strip()
                    nm = str(item.get("name") or "").strip() or (
                        "My" if not recs else em.split("@")[0])
                    if em and not any(r["email"].lower() == em.lower() for r in recs):
                        recs.append({"name": nm, "email": em})
        legacy = (cfg.get("kindle_email") or "").strip()
        if legacy and not any(r["email"].lower() == legacy.lower() for r in recs):
            recs.insert(0, {"name": "My", "email": legacy})
        default_em = (cfg.get("default_kindle") or legacy or "").strip()
        if recs and not any(r["email"].lower() == default_em.lower() for r in recs):
            default_em = recs[0]["email"]
        return recs, default_em

    def _kindle_summary_text(self):
        try:
            cfg = zlib_anon.load_kindle_config() if zlib_anon else {}
        except Exception:
            cfg = {}
        sender = cfg.get("smtp_user") or ""
        recs, default_em = self._kindle_recipients(cfg)
        if sender and recs:
            def_rec = next(
                (r for r in recs if r["email"].lower() == default_em.lower()),
                recs[0])
            extra = f" (+{len(recs) - 1} more)" if len(recs) > 1 else ""
            return (f"{sender}  →  {def_rec['name']} "
                    f"({def_rec['email']}){extra}")
        if sender:
            return f"Sender: {sender} (no Kindle recipients added yet)"
        return "Not configured — click Configure account…"

    def _refresh_kindle_summary(self):
        lbl = getattr(self, "_kindle_acct_lbl", None)
        if lbl is not None and lbl.winfo_exists():
            lbl.configure(text=self._kindle_summary_text())

    def _open_kindle_config_dialog(self):
        """Themed cross-platform modal to configure the Gmail sender account
        and manage multiple named Kindle recipients with a default."""
        existing = getattr(self, "_kindle_dlg", None)
        if existing is not None and existing.winfo_exists():
            existing.lift()
            existing.focus_force()
            return
        try:
            cfg = zlib_anon.load_kindle_config() if zlib_anon else {}
        except Exception:
            cfg = {}

        recs, default_em = self._kindle_recipients(cfg)
        state = {"recs": list(recs), "default": default_em}

        dlg = tk.Toplevel(self.root)
        self._kindle_dlg = dlg
        dlg.title("Send to Kindle — Email Account")
        dlg.configure(bg=BG)
        dlg.transient(self.root)
        dlg.resizable(False, False)
        dlg.withdraw()

        wrap = tk.Frame(dlg, bg=BG)
        wrap.pack(fill="both", expand=True, padx=px(24), pady=px(18))

        tk.Label(wrap, text="Send to Kindle (Gmail)", bg=BG, fg=FG,
                 font="zf17b", anchor="w").pack(fill="x")
        tk.Label(wrap,
                 text="Configure your Gmail sender and one or more Kindle "
                      "recipients.",
                 bg=BG, fg=FG2, font="zf10", anchor="w").pack(
                     fill="x", pady=(px(3), px(12)))

        # Guided 2-step card
        guide = tk.Frame(wrap, bg=CARD, highlightbackground=CARD_BORDER,
                         highlightthickness=1)
        guide.pack(fill="x", pady=(0, px(12)))
        g_in = tk.Frame(guide, bg=CARD)
        g_in.pack(fill="x", padx=px(14), pady=px(10))
        tk.Label(g_in, text="Quick setup (2 steps)", bg=CARD, fg=FG,
                 font="zf10b", anchor="w").pack(fill="x", pady=(0, px(3)))
        tk.Label(
            g_in,
            text="1. Create a 16-character Google App Password (requires "
                 "2-Step Verification on that Google account).",
            bg=CARD, fg=FG2, font="zf9", anchor="w", justify="left",
            wraplength=px(490)).pack(fill="x", pady=(0, px(3)))
        tk.Label(
            g_in,
            text="2. Add your sender Gmail to each recipient's Amazon "
                 "Approved Personal Document E-mail List.",
            bg=CARD, fg=FG2, font="zf9", anchor="w", justify="left",
            wraplength=px(490)).pack(fill="x", pady=(0, px(8)))
        gbtns = tk.Frame(g_in, bg=CARD)
        gbtns.pack(fill="x")
        Pill(gbtns, "Google App Passwords ↗",
             lambda: webbrowser.open("https://myaccount.google.com/apppasswords"),
             kind="secondary", height=28, bg=CARD).cv.pack(side="left")
        Pill(gbtns, "Amazon Approved Senders ↗",
             lambda: webbrowser.open(
                 "https://www.amazon.com/hz/mycd/myx#/home/settings/payment"),
             kind="secondary", height=28, bg=CARD).cv.pack(
                 side="left", padx=(px(8), 0))

        def make_field(label_text, init_val, hint="", secret=False):
            tk.Label(wrap, text=label_text, bg=BG, fg=FG, font="zf10b",
                     anchor="w").pack(fill="x", pady=(px(4), px(3)))
            row = tk.Frame(wrap, bg=INPUT, highlightbackground=INPUT_BORDER,
                           highlightthickness=1)
            row.pack(fill="x")
            var = tk.StringVar(value=init_val)
            ent = self._make_entry(row, textvariable=var, font="zf10",
                                   show="•" if secret else "")
            ent.pack(side="left", fill="x", expand=True,
                     padx=px(10), pady=px(6))
            if secret:
                shown = [False]

                def toggle():
                    shown[0] = not shown[0]
                    ent.configure(show="" if shown[0] else "•")
                    tbtn.configure(text="Hide" if shown[0] else "Show")

                tbtn = tk.Label(row, text="Show", bg=INPUT, fg=ACCENT_LINK,
                                font="zf9b", cursor="hand2", padx=px(10))
                tbtn.pack(side="right")
                tbtn.bind("<Button-1>", lambda _e: toggle())
            if hint:
                tk.Label(wrap, text=hint, bg=BG, fg=FG3, font="zf9",
                         anchor="w").pack(fill="x", pady=(px(2), px(4)))
            return var

        v_sender = make_field(
            "Sender Gmail address", cfg.get("smtp_user", ""),
            hint="Example: you@gmail.com")
        has_pwd = bool(cfg.get("smtp_password"))
        v_pwd = make_field(
            "Google App Password (16 characters)", "",
            hint=("Leave blank to keep the saved password, or paste a new one"
                  if has_pwd else "Spaces are removed automatically"),
            secret=True)

        # Kindle recipients section
        tk.Label(wrap, text="Kindle recipients", bg=BG, fg=FG, font="zf10b",
                 anchor="w").pack(fill="x", pady=(px(8), px(4)))
        rec_box = tk.Frame(wrap, bg=CARD, highlightbackground=CARD_BORDER,
                           highlightthickness=1)
        rec_box.pack(fill="x")
        rec_list = tk.Frame(rec_box, bg=CARD)
        rec_list.pack(fill="x", padx=px(10), pady=(px(8), px(4)))

        def resize_dlg():
            dlg.update_idletasks()
            w_px = max(px(560), dlg.winfo_reqwidth() + px(8))
            h_px = dlg.winfo_reqheight() + px(10)
            dlg.geometry(f"{w_px}x{h_px}")

        def render_recs():
            for w in rec_list.winfo_children():
                w.destroy()
            if not state["recs"]:
                tk.Label(rec_list, text="No Kindle recipients added yet.",
                         bg=CARD, fg=FG3, font="zf9", anchor="w").pack(
                             fill="x", pady=px(4))
            else:
                for idx, rec in enumerate(state["recs"]):
                    is_def = (rec["email"].lower() ==
                              (state["default"] or "").lower())
                    rr = tk.Frame(rec_list, bg=CARD)
                    rr.pack(fill="x", pady=px(3))
                    tk.Label(rr, text=rec["name"], bg=CARD, fg=FG,
                             font="zf10b", anchor="w").pack(side="left")
                    tk.Label(rr, text=f"  {rec['email']}", bg=CARD, fg=FG2,
                             font="zf9", anchor="w").pack(side="left")
                    rm = tk.Label(rr, text="Remove", bg=CARD, fg=RED,
                                  font="zf9", cursor="hand2", padx=px(6))
                    rm.pack(side="right")

                    def _rm(_e, i=idx):
                        removed = state["recs"].pop(i)
                        if (removed["email"].lower() ==
                                (state["default"] or "").lower()):
                            state["default"] = (
                                state["recs"][0]["email"]
                                if state["recs"] else "")
                        render_recs()
                        resize_dlg()

                    rm.bind("<Button-1>", _rm)
                    if is_def:
                        tk.Label(rr, text="Default", bg=ACCENT, fg=ACCENT_FG,
                                 font="zf8s", padx=px(6), pady=px(1)).pack(
                                     side="right", padx=(0, px(6)))
                    else:
                        sd = tk.Label(rr, text="Set default", bg=CARD,
                                      fg=ACCENT_LINK, font="zf9",
                                      cursor="hand2", padx=px(6))
                        sd.pack(side="right", padx=(0, px(4)))

                        def _set_def(_e, em=rec["email"]):
                            state["default"] = em
                            render_recs()

                        sd.bind("<Button-1>", _set_def)

        render_recs()

        # Add recipient row
        add_row = tk.Frame(rec_box, bg=CARD)
        add_row.pack(fill="x", padx=px(10), pady=(px(4), px(10)))
        v_rname = tk.StringVar()
        v_remail = tk.StringVar()

        f_rn = tk.Frame(add_row, bg=INPUT, highlightbackground=INPUT_BORDER,
                        highlightthickness=1)
        f_rn.pack(side="left", padx=(0, px(6)))
        e_rn = self._make_entry(f_rn, textvariable=v_rname, width=13,
                                font="zf9", placeholder=True)
        e_rn.pack(padx=px(8), pady=px(5))
        e_rn.insert(0, "Nickname")
        rn_ph = [True]

        def _rn_in(_e):
            if rn_ph[0]:
                rn_ph[0] = False
                e_rn.delete(0, "end")
                self._set_entry_ph_style(e_rn, False)

        def _rn_out(_e):
            if not e_rn.get().strip():
                rn_ph[0] = True
                e_rn.delete(0, "end")
                e_rn.insert(0, "Nickname")
                self._set_entry_ph_style(e_rn, True)

        e_rn.bind("<FocusIn>", _rn_in)
        e_rn.bind("<FocusOut>", _rn_out)

        f_re = tk.Frame(add_row, bg=INPUT, highlightbackground=INPUT_BORDER,
                        highlightthickness=1)
        f_re.pack(side="left", fill="x", expand=True, padx=(0, px(8)))
        e_re = self._make_entry(f_re, textvariable=v_remail, font="zf9",
                                placeholder=True)
        e_re.pack(fill="x", expand=True, padx=px(8), pady=px(5))
        e_re.insert(0, "name@kindle.com")
        re_ph = [True]

        def _re_in(_e):
            if re_ph[0]:
                re_ph[0] = False
                e_re.delete(0, "end")
                self._set_entry_ph_style(e_re, False)

        def _re_out(_e):
            if not e_re.get().strip():
                re_ph[0] = True
                e_re.delete(0, "end")
                e_re.insert(0, "name@kindle.com")
                self._set_entry_ph_style(e_re, True)

        e_re.bind("<FocusIn>", _re_in)
        e_re.bind("<FocusOut>", _re_out)

        status_lbl = tk.Label(wrap, text="", bg=BG, fg=FG2, font="zf9",
                              anchor="w", wraplength=px(510), justify="left")

        def add_recipient():
            em = "" if re_ph[0] else e_re.get().strip()
            nm = "" if rn_ph[0] else e_rn.get().strip()
            if not em or "@" not in em:
                status_lbl.configure(
                    text="Enter a valid Kindle email (e.g. name@kindle.com).",
                    fg=RED)
                return
            nm = nm or ("My" if not state["recs"] else em.split("@")[0])
            # Update if email already exists, else append
            for r in state["recs"]:
                if r["email"].lower() == em.lower():
                    r["name"] = nm
                    break
            else:
                state["recs"].append({"name": nm, "email": em})
            if not state["default"]:
                state["default"] = em
            e_rn.delete(0, "end")
            _rn_out(None)
            e_re.delete(0, "end")
            _re_out(None)
            status_lbl.configure(text="", fg=FG2)
            render_recs()
            resize_dlg()

        Pill(add_row, "+ Add", add_recipient, kind="secondary",
             height=28, bg=CARD).cv.pack(side="right")
        e_re.bind("<Return>", lambda _e: add_recipient())

        status_lbl.pack(fill="x", pady=(px(8), px(6)))

        def resolved_values():
            sender = v_sender.get().strip()
            raw_pwd = re.sub(r"\s+", "", v_pwd.get().strip())
            pwd = raw_pwd or (cfg.get("smtp_password", "")
                              if sender == cfg.get("smtp_user", "") else "")
            return sender, pwd

        def test_login():
            sender, pwd = resolved_values()
            if not sender or not pwd:
                status_lbl.configure(
                    text="Enter both your Gmail address and 16-character "
                         "App Password first.", fg=RED)
                return
            status_lbl.configure(text="Testing Gmail login…", fg=FG2)

            def work():
                import smtplib
                try:
                    srv = smtplib.SMTP("smtp.gmail.com", 587, timeout=20)
                    srv.ehlo()
                    srv.starttls()
                    srv.ehlo()
                    try:
                        srv.login(sender, pwd)
                    finally:
                        srv.quit()
                    msg = (f"Login succeeded for {sender}.", ACCENT)
                except smtplib.SMTPAuthenticationError:
                    msg = ("Authentication failed — check that 2-Step "
                           "Verification is enabled and you used a 16-char "
                           "App Password.", RED)
                except Exception as e:
                    msg = (f"Connection error: {e}", RED)

                def apply_msg():
                    if dlg.winfo_exists():
                        status_lbl.configure(text=msg[0], fg=msg[1])
                self.root.after(0, apply_msg)

            threading.Thread(target=work, daemon=True).start()

        def save_cfg():
            # If user typed a recipient without clicking + Add, include it
            if not re_ph[0] and "@" in e_re.get().strip():
                add_recipient()
            sender, pwd = resolved_values()
            if not sender or "@" not in sender:
                status_lbl.configure(
                    text="Please enter a valid sender Gmail address.", fg=RED)
                return
            if not pwd:
                status_lbl.configure(
                    text="Please paste the 16-character Google App Password.",
                    fg=RED)
                return
            if not state["recs"]:
                status_lbl.configure(
                    text="Add at least one Kindle recipient email.", fg=RED)
                return
            def_em = state["default"] or state["recs"][0]["email"]
            new_cfg = dict(cfg)
            new_cfg.update({
                "transport": "smtp",
                "smtp_host": "smtp.gmail.com",
                "smtp_port": 587,
                "smtp_security": "starttls",
                "smtp_user": sender,
                "smtp_password": (zlib_anon._encrypt_password(pwd)
                                  if zlib_anon else pwd),
                "kindle_email": def_em,
                "default_kindle": def_em,
                "kindle_recipients": state["recs"],
            })
            cpath = (zlib_anon.CONFIG_PATH_OVERRIDE
                     or zlib_anon.KINDLE_CONFIG_PATH)
            try:
                os.makedirs(os.path.dirname(cpath), exist_ok=True)
                with open(cpath, "w", encoding="utf-8") as f:
                    json.dump(new_cfg, f, indent=2)
                if sys.platform != "win32":
                    try:
                        os.chmod(cpath, 0o600)
                    except OSError:
                        pass
            except OSError as e:
                status_lbl.configure(text=f"Could not save config: {e}",
                                     fg=RED)
                return
            self._refresh_kindle_summary()
            self.set_status(f"Kindle email settings saved ({sender})", FG)
            dlg.destroy()

        bbar = tk.Frame(wrap, bg=BG)
        bbar.pack(fill="x", pady=(px(6), 0))
        Pill(bbar, "Test login", test_login, kind="secondary",
             height=32, bg=BG).cv.pack(side="left")
        Pill(bbar, "Save", save_cfg, kind="primary",
             height=32, bg=BG).cv.pack(side="right")
        Pill(bbar, "Cancel", dlg.destroy, kind="secondary",
             height=32, bg=BG).cv.pack(side="right", padx=(0, px(8)))

        dlg.update_idletasks()
        w_px = max(px(560), dlg.winfo_reqwidth() + px(8))
        h_px = dlg.winfo_reqheight() + px(12)
        rx = self.root.winfo_rootx() + max(0, (self.root.winfo_width() - w_px) // 2)
        ry = self.root.winfo_rooty() + max(0, (self.root.winfo_height() - h_px) // 2)
        dlg.geometry(f"{w_px}x{h_px}+{rx}+{ry}")
        dlg.deiconify()
        dlg.bind("<Escape>", lambda _e: dlg.destroy())
        dlg.grab_set()
        dlg.focus_force()

    def _calibre_mode_text(self):
        if not self.calibre_dir:
            return "Not configured"
        if is_calibre_library(self.calibre_dir):
            return ("Library · calibredb" if find_calibredb()
                    else "Library (calibredb not found)")
        return "Auto-add folder"

    def _set_calibre_auto_add(self, on):
        self.calibre_auto_add = bool(on)
        for val, pill in getattr(self, "_calibre_pills", {}).items():
            try:
                pill.set_active(val == self.calibre_auto_add)
            except tk.TclError:
                pass
        self._save_prefs()

    def _choose_calibre_dir(self):
        chosen = filedialog.askdirectory(
            title="Choose Calibre Library or Auto-add Folder",
            initialdir=(self.calibre_dir if self.calibre_dir
                        and os.path.isdir(self.calibre_dir)
                        else os.path.expanduser("~")))
        if chosen:
            self.calibre_dir = os.path.normpath(chosen)
            self._save_prefs()
            if hasattr(self, "_calibre_dir_lbl"):
                self._calibre_dir_lbl.configure(text=self.calibre_dir)
            if hasattr(self, "_calibre_mode_lbl"):
                self._calibre_mode_lbl.configure(
                    text=self._calibre_mode_text())
            self.set_status(
                f"Calibre folder set ({self._calibre_mode_text()})", FG)

    def _open_calibre_dir(self):
        if self.calibre_dir and os.path.isdir(self.calibre_dir):
            open_in_file_manager(self.calibre_dir)

    def _load_calibre_synced(self):
        try:
            with open(CALIBRE_SYNC_PATH, encoding="utf-8") as f:
                data = json.load(f)
            return set(data) if isinstance(data, list) else set()
        except Exception:
            return set()

    def _save_calibre_synced(self):
        try:
            with open(CALIBRE_SYNC_PATH, "w", encoding="utf-8") as f:
                json.dump(sorted(self._calibre_synced), f)
        except OSError:
            pass

    def _mark_calibre_synced(self, paths):
        changed = False
        for p in paths:
            sig = calibre_file_sig(p)
            if sig not in self._calibre_synced:
                self._calibre_synced.add(sig)
                changed = True
        if changed:
            self._save_calibre_synced()

    def _set_calibre_auto_sync(self, on):
        self.calibre_auto_sync = bool(on)
        for val, pill in getattr(self, "_calibre_sync_pills", {}).items():
            try:
                pill.set_active(val == self.calibre_auto_sync)
            except tk.TclError:
                pass
        self._save_prefs()
        self._schedule_calibre_sync()

    def _schedule_calibre_sync(self):
        if getattr(self, "_calibre_sync_job", None) is not None:
            try:
                self.root.after_cancel(self._calibre_sync_job)
            except tk.TclError:
                pass
            self._calibre_sync_job = None
        if not self.calibre_auto_sync:
            return
        if self.calibre_dir:
            self.sync_library_to_calibre(silent=True)
        # Re-check every 2 minutes for any books downloaded while Calibre was open
        self._calibre_sync_job = self.root.after(
            120_000, self._schedule_calibre_sync)

    def sync_library_to_calibre(self, silent=False):
        if self._calibre_syncing:
            return
        if not self.calibre_dir:
            if not silent:
                self.set_status(
                    "Set a Calibre folder in Settings first.", FG2)
            return
        self._calibre_syncing = True
        target_dl = self.downloads_dir
        target_cal = self.calibre_dir
        synced_snapshot = set(self._calibre_synced)
        if not silent:
            self.set_status("Checking Library for unsynced books…")

        def work():
            try:
                os.makedirs(target_dl, exist_ok=True)
                books, _ = list_books(target_dl)
                pending = [
                    b["path"] for b in books
                    if calibre_file_sig(b["path"]) not in synced_snapshot
                ]
                if not pending:
                    if not silent:
                        self.post({
                            "t": "status", "color": FG,
                            "text": (f"All {len(books)} books are already "
                                     f"synced with Calibre.")
                        })
                    return
                if not silent:
                    self.post({
                        "t": "status", "color": FG2,
                        "text": f"Syncing {len(pending)} book(s) to Calibre…"
                    })
                meta_map = {
                    b["path"]: {
                        "path": b["path"],
                        "title": b.get("title") or "",
                        "author": b.get("author") or "",
                    }
                    for b in books if b["path"] in pending
                }
                ok, msg, synced_paths = add_books_to_calibre(
                    pending, target_cal, meta_map=meta_map)
                if synced_paths:
                    self._mark_calibre_synced(synced_paths)
                    self.refresh_local()
                if ok:
                    self.post({
                        "t": "status", "color": FG,
                        "text": f"Calibre sync complete — {msg}."
                    })
                elif not silent:
                    self.post({
                        "t": "status", "color": RED,
                        "text": f"Calibre sync: {msg}"
                    })
            finally:
                self._calibre_syncing = False

        self.run(work)

    def send_to_calibre(self, entry):
        if not self.calibre_dir:
            self.set_status("Set a Calibre folder in Settings first.", FG2)
            return
        title = entry.get("title") or "book"
        self.set_status(f"Adding '{title}' to Calibre…")

        def work():
            p = entry["path"]
            meta = {
                "path": p,
                "title": entry.get("title") or "",
                "author": entry.get("author") or "",
            }
            ok, msg, synced = add_books_to_calibre(
                [p], self.calibre_dir, meta_map={p: meta})
            if ok and synced:
                self._mark_calibre_synced(synced)
                self.refresh_local()
            self.post({"t": "status", "color": FG if ok else RED,
                       "text": f"'{title}': {msg}"})
        self.run(work)

    def _build_version_text(self):
        bi = getattr(self, "_build_info", None) or {}
        sc = (bi.get("short_commit") or "").strip()
        dt = _parse_iso_utc(bi.get("built_at"))
        if sc and dt:
            return f"Build {sc} · {_fmt_short_date(dt)}"
        if sc:
            return f"Source {sc}" if bi.get("source") else f"Build {sc}"
        return "Local build"

    def _refresh_update_controls(self):
        lbl = getattr(self, "_update_status_lbl", None)
        if lbl is not None:
            try:
                if lbl.winfo_exists():
                    lbl.configure(text=self._update_status_text,
                                  fg=self._update_status_color)
            except tk.TclError:
                pass
        chk_pill = getattr(self, "_update_check_pill", None)
        if chk_pill is not None:
            try:
                if chk_pill.cv.winfo_exists():
                    chk_pill.set_enabled(not self._update_busy)
            except tk.TclError:
                pass
        inst_pill = getattr(self, "_update_install_pill", None)
        if inst_pill is not None:
            try:
                if inst_pill.cv.winfo_exists():
                    can_install = (
                        not self._update_busy
                        and self._pending_update is not None
                        and bool(self._pending_update.get("available"))
                        and _current_mac_app_bundle() is not None
                    )
                    inst_pill.set_enabled(can_install)
            except tk.TclError:
                pass

    def _save_update_url(self, _e=None):
        var = getattr(self, "_update_url_var", None)
        raw = var.get().strip() if var is not None else self.update_url
        if raw:
            try:
                _resolve_update_source(raw)
            except ValueError as err:
                self._update_status_text = str(err)
                self._update_status_color = RED
                self._pending_update = None
                self._refresh_update_controls()
                return False
        changed = (raw != self.update_url)
        self.update_url = raw
        if changed:
            self._pending_update = None
            self._update_status_text = (
                "URL saved — click Check for updates"
                if raw else "Using default GitHub release — click Check for updates")
            self._update_status_color = FG2
        self._save_prefs()
        self._refresh_update_controls()
        return True

    def _clear_update_url(self):
        self.update_url = ""
        self._pending_update = None
        var = getattr(self, "_update_url_var", None)
        if var is not None:
            var.set("")
        self._update_status_text = "Using default GitHub release — click Check for updates"
        self._update_status_color = FG2
        self._save_prefs()
        self._refresh_update_controls()

    def _on_update_url_edited(self, *_args):
        var = getattr(self, "_update_url_var", None)
        if var is None:
            return
        if var.get().strip() != self.update_url and self._pending_update is not None:
            self._pending_update = None
            self._update_status_text = "URL changed — save & check again"
            self._update_status_color = FG3
            self._refresh_update_controls()

    def _check_updates(self):
        if self._update_busy:
            return
        if getattr(self, "_update_url_var", None) is not None:
            if not self._save_update_url():
                return
        self._update_busy = True
        self._pending_update = None
        self._update_status_text = "Checking for updates…"
        self._update_status_color = FG2
        self._refresh_update_controls()
        url = self.update_url
        binfo = dict(self._build_info)
        last_sig = self._update_installed_sig

        def work():
            try:
                res = _check_for_app_update(
                    url, build_info=binfo, last_installed_sig=last_sig)
                self.post({"t": "update_checked", "info": res})
            except Exception as e:
                self.post({"t": "update_error",
                           "text": f"Update check failed: {e}"})
        self.run(work)

    def _install_update(self):
        if self._update_busy:
            return
        info = self._pending_update
        if not info or not info.get("available"):
            self._update_status_text = "Already up to date — check first."
            self._update_status_color = FG3
            self._refresh_update_controls()
            return
        if not _current_mac_app_bundle():
            self._update_status_text = (
                "Update is available, but in-app install is macOS .app only.")
            self._update_status_color = FG2
            self._refresh_update_controls()
            return
        self._update_busy = True
        self._update_status_text = f"Downloading {info.get('label') or 'update'}…"
        self._update_status_color = FG2
        self._refresh_update_controls()
        self.set_status("Downloading update…", FG2)

        def work():
            try:
                last_pct = [-1]

                def on_prog(done, total):
                    pct = int(done * 100 / total) if total else -1
                    if pct != last_pct[0]:
                        last_pct[0] = pct
                        self.post({"t": "progress", "done": done, "total": total})

                _spawn_macos_app_updater(info, progress_cb=on_prog)
                self.post({"t": "update_ready_restart", "info": info})
            except Exception as e:
                self.post({"t": "progress_done"})
                self.post({"t": "update_error",
                           "text": f"Update failed: {e}"})
        self.run(work)

    def _reset_prefs(self):
        self.downloads_dir = DOWNLOADS_DIR
        self.show_kindle_email = False
        self.update_url = ""
        self._pending_update = None
        if getattr(self, "_update_url_var", None) is not None:
            self._update_url_var.set("")
        self._refresh_update_controls()
        self.glm_enabled = False
        self.kindle_usb_format = "kfx"
        self.calibre_auto_add = False
        self.calibre_auto_sync = False
        self.calibre_dir = default_calibre_library()
        if hasattr(self, "_dl_dir_lbl"):
            self._dl_dir_lbl.configure(text=self.downloads_dir)
        if hasattr(self, "_calibre_dir_lbl"):
            self._calibre_dir_lbl.configure(
                text=self.calibre_dir or "No folder selected")
        if hasattr(self, "_calibre_mode_lbl"):
            self._calibre_mode_lbl.configure(text=self._calibre_mode_text())
        for val, pill in getattr(self, "_calibre_pills", {}).items():
            try:
                pill.set_active(val is False)
            except tk.TclError:
                pass
        for val, pill in getattr(self, "_calibre_sync_pills", {}).items():
            try:
                pill.set_active(val is False)
            except tk.TclError:
                pass
        for val, pill in getattr(self, "_kindle_pills", {}).items():
            try:
                pill.set_active(val is False)
            except tk.TclError:
                pass
        self._font_slider.set(100)
        self._poster_slider.set(POSTER_W)
        self.set_font_scale(1.0)
        if THEME != "library":
            self.set_theme("library")
        self._save_prefs()
        self.refresh_local()

    def _load_prefs(self):
        try:
            with open(PREFS_PATH, encoding="utf-8") as f:
                return json.load(f) or {}
        except Exception:
            return {}

    def _set_mirror(self, domain):
        if domain and domain != self.session.domain:
            with self._session_lock:
                self.session = zlib_anon.Session(domain)
                self._apply_account_cookies(self.session)
            self._html_cache.clear()
            self._cat_map.clear()
            self._last_search_ev = None
            self._save_prefs()
            if hasattr(self, "_domain_lbl"):
                self._domain_lbl.configure(text=domain)
            if hasattr(self, "_mirror_var"):
                self._mirror_var.set(domain)
            self.set_status(f"Switched mirror to {domain} — refreshing…", FG)
            # Refresh popular feed & categories in the background so book links
            # and session cookies are immediately ready for the new mirror.
            self.fetch_categories()
            self.show_popular()

    def _zlib_account_summary(self):
        acct = getattr(self, "_zlib_account", None) or {}
        if acct.get("remix_userid") and acct.get("remix_userkey"):
            em = acct.get("email") or f"User #{acct['remix_userid']}"
            lim = acct.get("limit")
            extra = f" · {lim} downloads/day" if lim else ""
            return f"Signed in as {em}{extra}"
        return "Not signed in — anonymous (5 downloads/day per IP)"

    def _refresh_zlib_account_ui(self):
        lbl = getattr(self, "_zlib_acct_lbl", None)
        if lbl is not None and lbl.winfo_exists():
            lbl.configure(text=self._zlib_account_summary())

    def _zlib_sign_out(self):
        self._zlib_account = {}
        clear_zlib_account()
        with self._session_lock:
            self.session.cookies.pop("remix_userid", None)
            self.session.cookies.pop("remix_userkey", None)
        self._html_cache.clear()
        self._refresh_zlib_account_ui()
        self.set_status("Signed out of Z-Library account.", FG)

    def _open_zlib_account_dialog(self):
        """Themed cross-platform modal to sign in to a Z-Library account for
        higher daily download limits across all mirrors."""
        existing = getattr(self, "_zlib_dlg", None)
        if existing is not None and existing.winfo_exists():
            existing.lift()
            existing.focus_force()
            return
        acct = self._zlib_account or {}
        dlg = tk.Toplevel(self.root)
        self._zlib_dlg = dlg
        dlg.title("Z-Library Account")
        dlg.configure(bg=BG)
        dlg.transient(self.root)
        dlg.resizable(False, False)
        dlg.withdraw()

        wrap = tk.Frame(dlg, bg=BG)
        wrap.pack(fill="both", expand=True, padx=px(24), pady=px(18))
        tk.Label(wrap, text="Sign in to Z-Library", bg=BG, fg=FG,
                 font="zf17b", anchor="w").pack(fill="x")
        tk.Label(
            wrap,
            text="Signing in with your free or donor Z-Library account raises "
                 "the 5/day anonymous IP download limit across all mirrors.",
            bg=BG, fg=FG2, font="zf10", anchor="w", justify="left",
            wraplength=px(440)).pack(fill="x", pady=(px(4), px(14)))

        def make_field(label_text, init_val="", secret=False):
            tk.Label(wrap, text=label_text, bg=BG, fg=FG, font="zf10b",
                     anchor="w").pack(fill="x", pady=(px(4), px(3)))
            row = tk.Frame(wrap, bg=INPUT, highlightbackground=INPUT_BORDER,
                           highlightthickness=1)
            row.pack(fill="x", pady=(0, px(6)))
            var = tk.StringVar(value=init_val)
            ent = self._make_entry(row, textvariable=var, font="zf10",
                                   show="•" if secret else "")
            ent.pack(side="left", fill="x", expand=True,
                     padx=px(10), pady=px(7))
            if secret:
                shown = [False]

                def toggle():
                    shown[0] = not shown[0]
                    ent.configure(show="" if shown[0] else "•")
                    tbtn.configure(text="Hide" if shown[0] else "Show")

                tbtn = tk.Label(row, text="Show", bg=INPUT, fg=ACCENT_LINK,
                                font="zf9b", cursor="hand2", padx=px(10))
                tbtn.pack(side="right")
                tbtn.bind("<Button-1>", lambda _e: toggle())
            return var, ent

        v_email, e_email = make_field("Email address", acct.get("email", ""))
        v_pwd, e_pwd = make_field("Password", "", secret=True)

        status_lbl = tk.Label(wrap, text="", bg=BG, fg=FG2, font="zf9",
                              anchor="w", wraplength=px(440), justify="left")
        status_lbl.pack(fill="x", pady=(px(6), px(8)))

        def do_signin():
            em = v_email.get().strip()
            pw = v_pwd.get()
            if not em or not pw:
                status_lbl.configure(
                    text="Enter both your Z-Library email and password.",
                    fg=RED)
                return
            dom = self.session.domain
            status_lbl.configure(text=f"Signing in via {dom}…", fg=FG2)

            def work():
                try:
                    res = zlib_login(dom, em, pw)
                    save_zlib_account(res)
                    self._zlib_account = res
                    with self._session_lock:
                        self._apply_account_cookies(self.session)
                    self._html_cache.clear()

                    def ok_ui():
                        self._refresh_zlib_account_ui()
                        self.set_status(
                            f"Signed in to Z-Library as {res['email']}", FG)
                        if dlg.winfo_exists():
                            dlg.destroy()
                    self.root.after(0, ok_ui)
                except Exception as exc:
                    err_txt = str(exc) or "Sign-in failed."

                    def err_ui():
                        if dlg.winfo_exists():
                            status_lbl.configure(text=err_txt, fg=RED)
                    self.root.after(0, err_ui)

            threading.Thread(target=work, daemon=True).start()

        e_pwd.bind("<Return>", lambda _e: do_signin())

        bbar = tk.Frame(wrap, bg=BG)
        bbar.pack(fill="x", pady=(px(6), 0))
        if acct.get("remix_userid"):
            Pill(bbar, "Sign out",
                 lambda: (self._zlib_sign_out(), dlg.destroy()),
                 kind="secondary", height=32, bg=BG).cv.pack(side="left")
        Pill(bbar, "Sign in", do_signin, kind="primary",
             height=32, bg=BG).cv.pack(side="right")
        Pill(bbar, "Cancel", dlg.destroy, kind="secondary",
             height=32, bg=BG).cv.pack(side="right", padx=(0, px(8)))

        dlg.update_idletasks()
        w_px = max(px(480), dlg.winfo_reqwidth() + px(8))
        h_px = dlg.winfo_reqheight() + px(12)
        rx = self.root.winfo_rootx() + max(0, (self.root.winfo_width() - w_px) // 2)
        ry = self.root.winfo_rooty() + max(0, (self.root.winfo_height() - h_px) // 2)
        dlg.geometry(f"{w_px}x{h_px}+{rx}+{ry}")
        dlg.deiconify()
        dlg.bind("<Escape>", lambda _e: dlg.destroy())
        dlg.grab_set()
        e_email.focus_set()

    def _save_prefs(self):
        try:
            with open(PREFS_PATH, "w", encoding="utf-8") as f:
                json.dump({"theme": THEME, "card_w": self.card_w,
                           "font_pct": round(self._font_scale * 100),
                           "downloads_dir": self.downloads_dir,
                           "mirror": self.session.domain,
                           "custom_mirrors": self.custom_mirrors,
                           "show_kindle_email": self.show_kindle_email,
                           "update_url": self.update_url,
                           "update_installed_sig": self._update_installed_sig,
                           "glm_enabled": self.glm_enabled,
                           "kindle_usb_format": self.kindle_usb_format,
                           "calibre_auto_add": self.calibre_auto_add,
                           "calibre_auto_sync": self.calibre_auto_sync,
                           "calibre_dir": self.calibre_dir,
                           "view_modes": self.view_modes,
                           "local_sort": self.local_sort}, f)
        except OSError:
            pass

    def set_theme(self, name):
        name = _normalize_theme(name)
        if name == THEME:
            return
        apply_theme(name)
        refresh_theme_fonts(self.root, self._font_scale)
        for key, pill in getattr(self, "_theme_pills", {}).items():
            try:
                pill.set_active(key == name)
            except tk.TclError:
                pass
        self._save_prefs()
        # Defer rebuild out of the Pill <Button-1> callback so Tk never
        # destroys a widget inside its own event handler.
        self.root.after(0, self._rebuild_ui)

    def _rebuild_ui(self):
        """Tear down every widget and rebuild it with the new palette.
        Data, caches and downloads survive; covers reload from disk."""
        self._stop_spinner()
        self._stop_home_spinner()
        _ROUNDED_CACHE.clear()
        for attr in ("_size_job", "_font_job", "_reflow_job"):
            job = getattr(self, attr, None)
            if job is not None:
                try:
                    self.root.after_cancel(job)
                except tk.TclError:
                    pass
                setattr(self, attr, None)
        for fr in self._views.values():
            fr.destroy()
        self._views = {}
        self._grid_state = {}
        self._cover_widgets = {}
        self._ph_cache = {}
        self._all_chips = []
        self._dev_pills = []
        self._view_mode_pills = {}
        self._sort_pills = []
        LIVE_PILLS[:] = []
        for w in self.root.winfo_children():
            w.destroy()
        self._build_ui()
        self._build_views()
        self.root.update_idletasks()
        for key, pill in self._theme_pills.items():
            pill.set_active(key == THEME)
        nav = self._view_nav
        self._view_nav = nav if nav in ("home", "library", "device",
                                        "settings") else "home"
        self.show_view(self._view_nav)
        if self._view_nav == "library":
            self._render_local(self._local)
        elif self._view_nav == "device":
            self._set_devices(self._devices)
        elif self._last_search_ev:
            self._render_search_results(self._last_search_ev)
        else:
            self._render_grid(self._home_grid, self._home_books, "search")

    def _nav_click(self, name):
        if name == "home":
            self.show_home()
        elif name == "library":
            self._view_nav = "library"
            self.show_view("library")
            self.refresh_local()
        elif name == "device":
            self._view_nav = "device"
            self.show_view("device")
            self.refresh_devices()
        elif name == "ai" and self.glm_enabled:
            self._view_nav = "ai"
            self.show_view("ai")
        else:
            self._view_nav = "settings"
            self.show_view("settings")

    def _nav_hover(self, name, on):
        item = self._nav.get(name)
        if item and item["hover"] != on:
            item["hover"] = on
            self._draw_nav(name)

    def _draw_nav(self, name):
        item = self._nav[name]
        cv = item["row"]
        cv.delete("all")
        is_on = item["on"]
        is_hov = item.get("hover", False)
        if is_on or is_hov:
            fill = NAV_ACTIVE if is_on else HOVER
            item["img"] = rounded_photo(px(NAV_W), px(NAV_H), fill,
                                        radius=px(9))
            cv.create_image(0, 0, image=item["img"], anchor="nw")
        if is_on:
            bar_w = max(3, px(3))
            bar_h = px(18)
            item["ind"] = rounded_photo(bar_w, bar_h, NAV_INDICATOR,
                                        radius=bar_w / 2)
            cv.create_image(px(4), px(NAV_H) / 2, image=item["ind"],
                            anchor="w")
        ic_key = "on" if is_on else ("hover" if is_hov else "off")
        cv.create_image(px(16), px(NAV_H) / 2,
                        image=item["icons"][ic_key], anchor="w")
        fg_col = ACCENT if (is_on and THEME == "library") else (
            FG if (is_on or is_hov) else FG2)
        cv.create_text(px(44), px(NAV_H) / 2, text=item["name"], anchor="w",
                       fill=fg_col, font="zf11b" if is_on else "zf11")

    def _set_nav(self, name):
        for key, item in self._nav.items():
            on = key == name
            if item["on"] != on:
                item["on"] = on
                self._draw_nav(key)

    # ------------------------------------------------------------ views

    def _view_frame(self, name):
        fr = self._views.get(name)
        if fr is None:
            fr = tk.Frame(self.inner, bg=BG)
            self._views[name] = fr
        return fr

    def show_view(self, name):
        _clear_active_hover()
        if name != "detail":
            self._stop_spinner()
        for fr in self._views.values():
            fr.pack_forget()
        self._view = name
        self._view_frame(name).pack(fill="both", expand=True)
        self._set_nav(self._view_nav)
        self._sync_search_bar_for_view(name)
        self.canvas.yview_moveto(0)
        self._reflow()

    def _build_views(self):
        # home
        hv = self._view_frame("home")
        pad = tk.Frame(hv, bg=BG)
        pad.pack(fill="x", padx=px(28), pady=(px(20), 0))
        tk.Label(pad, text="Explore Z-Library", bg=BG, fg=FG,
                 font="zf18b", anchor="w").pack(fill="x")
        tk.Label(pad, text="Discover popular books and new arrivals", bg=BG,
                 fg=FG2, font="zf11", anchor="w").pack(fill="x",
                                                       pady=(px(3), px(16)))
        self._home_chips = self._add_chips(pad)
        hsec = tk.Frame(pad, bg=BG)
        hsec.pack(fill="x", pady=(px(8), px(8)))
        self._home_sec_bar = hsec
        self._home_section = tk.Label(hsec, text="Popular right now", bg=BG,
                                      fg=FG, font="zf13b", anchor="w")
        self._home_section.pack(side="left")
        self._add_view_switcher(hsec, "home").pack(side="right")
        pager = tk.Frame(pad, bg=BG)
        self._pager = pager
        self._prev_pill = Pill(pager, "← Prev", self.page_prev,
                               kind="secondary")
        self._prev_pill.cv.pack(side="left")
        self._page_lbl = tk.Label(pager, text="", bg=BG, fg=FG2,
                                  font="zf10")
        self._page_lbl.pack(side="left", padx=px(12))
        self._next_pill = Pill(pager, "Next →", self.page_next,
                               kind="secondary")
        self._next_pill.cv.pack(side="left")
        fmt_box = tk.Frame(pager, bg=BG)
        fmt_box.pack(side="right")
        tk.Label(fmt_box, text="Format:", bg=BG, fg=FG3,
                 font="zf9").pack(side="left", padx=(0, px(6)))
        self._fmt_pills = {}
        for fkey, flbl in (("all", "All"), ("epub", "EPUB"), ("pdf", "PDF")):
            fp = Pill(fmt_box, flbl,
                      lambda f=fkey: self._set_search_format(f),
                      kind="chip", height=26)
            fp.set_active(fkey == self._search_format)
            fp.cv.pack(side="left", padx=(0, px(4)))
            self._fmt_pills[fkey] = fp
        self._home_grid = tk.Frame(hv, bg=BG)
        self._home_grid.pack(fill="x", padx=px(21), pady=(0, px(16)))

        # library (downloads only — directory lives in Settings)
        lv = self._view_frame("library")
        lhead = tk.Frame(lv, bg=BG)
        lhead.pack(fill="x", padx=px(28), pady=(px(20), px(12)))
        ltop = tk.Frame(lhead, bg=BG)
        ltop.pack(fill="x")
        tk.Label(ltop, text="Your Library", bg=BG, fg=FG,
                 font="zf18b", anchor="w").pack(side="left")
        Pill(ltop, "Sync to Calibre", self.sync_library_to_calibre,
             kind="secondary", height=30).cv.pack(side="right")
        tk.Label(lhead, text="Your downloaded books", bg=BG,
                 fg=FG2, font="zf11", anchor="w").pack(fill="x",
                                                       pady=(px(3), px(10)))
        lbar = tk.Frame(lhead, bg=BG)
        lbar.pack(fill="x")
        self._add_sort_bar(lbar).pack(side="left")
        self._add_view_switcher(lbar, "library").pack(side="right")
        self._lib_grid = tk.Frame(lv, bg=BG)
        self._lib_grid.pack(fill="x", padx=px(21), pady=(0, px(20)))

        # device (dedicated e-reader tab)
        dv = self._view_frame("device")
        dhead = tk.Frame(dv, bg=BG)
        dhead.pack(fill="x", padx=px(28), pady=(px(20), px(8)))
        dtop = tk.Frame(dhead, bg=BG)
        dtop.pack(fill="x")
        tk.Label(dtop, text="Device", bg=BG, fg=FG,
                 font="zf18b", anchor="w").pack(side="left")
        self._refresh_pill = IconButton(
            dtop, refresh_icon_photo, self.refresh_devices, size=32)
        self._refresh_pill.cv.pack(side="right")
        self._dev_status_lbl = tk.Label(
            dhead,
            text="Connect a Kobo or Kindle over USB — it will appear automatically.",
            bg=BG, fg=FG2, font="zf11", anchor="w")
        self._dev_status_lbl.pack(fill="x", pady=(px(3), px(10)))
        self._dev_chip_frame = tk.Frame(dhead, bg=BG)
        self._dev_chip_frame.pack(fill="x", pady=(0, px(4)))
        dmeta = tk.Frame(dhead, bg=BG)
        dmeta.pack(fill="x", pady=(px(2), px(4)))
        self._dev_title = tk.Label(dmeta, text="On device", bg=BG, fg=FG2,
                                   font="zf10b", anchor="w")
        self._dev_title.pack(side="left")
        dctrl = tk.Frame(dmeta, bg=BG)
        dctrl.pack(side="right")
        self._add_sort_bar(dctrl).pack(side="left")
        tk.Frame(dctrl, bg=BORDER, width=1, height=px(18)).pack(
            side="left", padx=px(12))
        self._add_view_switcher(dctrl, "device").pack(side="left")
        self._dev_grid = tk.Frame(dv, bg=BG)
        self._dev_grid.pack(fill="x", padx=px(21), pady=(0, px(20)))

        # ai picks (only visible when glm_enabled is turned on in Settings)
        av = self._view_frame("ai")
        ahead = tk.Frame(av, bg=BG)
        ahead.pack(fill="x", padx=px(28), pady=(px(20), px(8)))
        atop = tk.Frame(ahead, bg=BG)
        atop.pack(fill="x")
        tk.Label(atop, text="AI Picks", bg=BG, fg=FG,
                 font="zf18b", anchor="w").pack(side="left")
        Pill(atop, "Clear", self._glm_clear,
             kind="secondary", height=28).cv.pack(side="right")
        self._ai_sub_lbl = tk.Label(
            ahead, text=self._ai_subtitle_text(),
            bg=BG, fg=FG2, font="zf11", anchor="w")
        self._ai_sub_lbl.pack(fill="x", pady=(px(3), px(12)))
        # Full-pill rounded prompt bar matching the top search bar aesthetic
        ap_h = px(46)
        ap_cv = tk.Canvas(ahead, height=ap_h, bg=BG,
                          highlightthickness=0, bd=0)
        ap_cv.pack(fill="x", pady=(0, px(10)))
        self._ai_prompt_cv = ap_cv
        self._ai_prompt_focused = False
        self._ai_prompt_ph = "Describe a mood, author, or book you loved…"
        self._ai_prompt_has_ph = False
        self._ai_prompt_var = tk.StringVar(value=self._glm_prompt_text)
        self._ai_prompt_ent = self._make_entry(
            ap_cv, textvariable=self._ai_prompt_var, font="zf11")
        self._ai_ask_pill = Pill(
            ap_cv, "Ask AI", self._glm_ask, kind="primary", height=32, bg=INPUT)
        ap_ent_win = ap_cv.create_window(
            px(20), ap_h / 2, window=self._ai_prompt_ent, anchor="w",
            height=ap_h - px(12))
        ap_btn_win = ap_cv.create_window(
            px(100), ap_h / 2, window=self._ai_ask_pill.cv, anchor="e")

        def _redraw_ai_prompt(_e=None):
            w = ap_cv.winfo_width()
            if w <= 2:
                return
            ap_cv.delete("apbg")
            img = (rounded_photo(w, ap_h, INPUT, ACCENT, line=1.4)
                   if self._ai_prompt_focused
                   else rounded_photo(w, ap_h, INPUT, INPUT_BORDER))
            ap_cv._bg_img = img
            ap_cv.create_image(0, 0, image=img, anchor="nw", tags="apbg")
            ap_cv.tag_lower("apbg")
            bw = self._ai_ask_pill.cv.winfo_reqwidth() or px(84)
            btn_x = w - px(7)
            ap_cv.coords(ap_btn_win, btn_x, ap_h / 2)
            ap_cv.itemconfig(
                ap_ent_win, width=max(px(80), btn_x - bw - px(32)))

        def _ai_ph_in(_e=None):
            self._ai_prompt_focused = True
            if self._ai_prompt_has_ph:
                self._ai_prompt_has_ph = False
                self._ai_prompt_var.set("")
                self._set_entry_ph_style(self._ai_prompt_ent, False)
            _redraw_ai_prompt()

        def _ai_ph_out(_e=None):
            self._ai_prompt_focused = False
            if not self._ai_prompt_var.get().strip():
                self._ai_prompt_has_ph = True
                self._set_entry_ph_style(self._ai_prompt_ent, True)
                self._ai_prompt_var.set(self._ai_prompt_ph)
            _redraw_ai_prompt()

        ap_cv.bind("<Configure>", _redraw_ai_prompt)
        ap_cv.bind("<Button-1>", lambda _e: self._ai_prompt_ent.focus_set())
        self._ai_prompt_ent.bind("<FocusIn>", _ai_ph_in)
        self._ai_prompt_ent.bind("<FocusOut>", _ai_ph_out)
        self._ai_prompt_ent.bind("<Return>", lambda _e: self._glm_ask())
        if not self._glm_prompt_text:
            _ai_ph_out()
        self._ai_chips_frame = tk.Frame(ahead, bg=BG)
        self._ai_chips_frame.pack(fill="x", pady=(0, px(8)))
        self._ai_thread_lbl = tk.Label(
            ahead, text="", bg=BG, fg=FG3, font="zf9", anchor="w")
        self._ai_thread_lbl.pack(fill="x", pady=(0, px(2)))
        self._render_glm_chips()
        self._ai_status_lbl = tk.Label(
            ahead, text="", bg=BG, fg=FG2, font="zf10", anchor="w")
        self._ai_status_lbl.pack(fill="x", pady=(px(4), px(4)))
        self._ai_summary_lbl = tk.Label(
            ahead, text="", bg=BG, fg=FG, font="zf10", anchor="w",
            justify="left", wraplength=px(760))
        self._ai_summary_lbl.pack(fill="x", pady=(0, px(6)))
        self._ai_grid = tk.Frame(av, bg=BG)
        self._ai_grid.pack(fill="x", padx=px(21), pady=(0, px(12)))
        self._ai_reasons = tk.Frame(av, bg=BG)
        self._ai_reasons.pack(fill="x", padx=px(28), pady=(0, px(24)))
        if self._glm_books or self._glm_summary or self._glm_reasons:
            self._render_glm_results()

        # settings (capped comfortable reading width for cleaner form layout)
        sv = self._view_frame("settings")
        sw = tk.Frame(sv, bg=BG, width=px(760))
        sw.pack(anchor="w", fill="y", padx=px(28), pady=(px(20), px(20)))
        tk.Label(sw, text="Settings", bg=BG, fg=FG,
                 font="zf18b", anchor="w").pack(fill="x")
        tk.Label(sw, text="Interface preferences", bg=BG, fg=FG2,
                 font="zf11", anchor="w").pack(fill="x", pady=(px(3), px(18)))

        ab = Panel(sw, px(108))
        ab.pack(fill="x", pady=(0, px(14)))
        ab.configure(width=px(720))
        ahead = tk.Frame(ab.inner, bg=CARD)
        ahead.pack(fill="x", padx=px(10), pady=(px(10), px(4)))
        tk.Label(ahead, text="Appearance", bg=CARD, fg=FG, font="zf12b",
                 anchor="w").pack(side="left")
        arow = tk.Frame(ab.inner, bg=CARD)
        arow.pack(fill="x", padx=px(10), pady=(px(4), px(10)))
        self._theme_pills = {}
        for i, (name, label) in enumerate((("library", "Library"),
                                           ("plain", "Plain"),
                                           ("dark", "Dark"))):
            pill = Pill(arow, label, lambda n=name: self.set_theme(n),
                        kind="secondary", height=30, bg=CARD)
            pill.cv.pack(side="left", padx=(0 if i == 0 else px(8), 0))
            pill.set_active(THEME == name)
            self._theme_pills[name] = pill
        tk.Label(arow, text="Warm library neutrals, crisp plain, or dark",
                 bg=CARD, fg=FG3, font="zf9").pack(side="left",
                                                   padx=(px(14), 0))

        fb = Panel(sw, px(108))
        fb.pack(fill="x", pady=(0, px(14)))
        head = tk.Frame(fb.inner, bg=CARD)
        head.pack(fill="x", padx=px(10), pady=(px(10), px(4)))
        tk.Label(head, text="Font size", bg=CARD, fg=FG, font="zf12b",
                 anchor="w").pack(side="left")
        self._font_pct = tk.Label(head,
                                  text=f"{round(self._font_scale * 100)}%",
                                  bg=CARD, fg=FG2, font="zf10b")
        self._font_pct.pack(side="right")
        srow = tk.Frame(fb.inner, bg=CARD)
        srow.pack(fill="x", padx=px(10), pady=(px(4), px(10)))
        self._font_slider = Slider(srow, 80, 140, px(260),
                                   self._font_slide,
                                   round(self._font_scale * 100))
        self._font_slider.cv.pack(side="left")
        tk.Label(srow, text="Scales all text in the app", bg=CARD, fg=FG3,
                 font="zf9").pack(side="left", padx=(px(14), 0))

        pb = Panel(sw, px(108))
        pb.pack(fill="x", pady=(0, px(14)))
        head = tk.Frame(pb.inner, bg=CARD)
        head.pack(fill="x", padx=px(10), pady=(px(10), px(4)))
        tk.Label(head, text="Poster size", bg=CARD, fg=FG, font="zf12b",
                 anchor="w").pack(side="left")
        self._poster_val = tk.Label(head, text=f"{self.card_w} px", bg=CARD,
                                    fg=FG2, font="zf10b")
        self._poster_val.pack(side="right")
        srow = tk.Frame(pb.inner, bg=CARD)
        srow.pack(fill="x", padx=px(10), pady=(px(4), px(10)))
        self._poster_slider = Slider(srow, 150, 300, px(260),
                                     self._size_slide, self.card_w)
        self._poster_slider.cv.pack(side="left")
        tk.Label(srow, text="Width of book covers", bg=CARD, fg=FG3,
                 font="zf9").pack(side="left", padx=(px(14), 0))

        db = Panel(sw, px(112))
        db.pack(fill="x", pady=(0, px(14)))
        dhead = tk.Frame(db.inner, bg=CARD)
        dhead.pack(fill="x", padx=px(10), pady=(px(10), px(4)))
        tk.Label(dhead, text="Downloads folder", bg=CARD, fg=FG, font="zf12b",
                 anchor="w").pack(side="left")
        drow = tk.Frame(db.inner, bg=CARD)
        drow.pack(fill="x", padx=px(10), pady=(px(4), px(10)))
        self._dl_dir_lbl = tk.Label(
            drow, text=self.downloads_dir, bg=CARD, fg=FG2, font="zf10",
            anchor="w")
        self._dl_dir_lbl.pack(side="left", fill="x", expand=True,
                              padx=(0, px(12)))
        Pill(drow, "Open", self._open_downloads_dir,
             kind="secondary", height=30, bg=CARD).cv.pack(side="right")
        Pill(drow, "Choose folder…", self._choose_downloads_dir,
             kind="secondary", height=30, bg=CARD).cv.pack(
                 side="right", padx=(0, px(8)))

        cb = Panel(sw, px(194))
        cb.pack(fill="x", pady=(0, px(14)))
        chead = tk.Frame(cb.inner, bg=CARD)
        chead.pack(fill="x", padx=px(10), pady=(px(10), px(4)))
        tk.Label(chead, text="Calibre integration", bg=CARD, fg=FG,
                 font="zf12b", anchor="w").pack(side="left")
        self._calibre_mode_lbl = tk.Label(
            chead, text=self._calibre_mode_text(), bg=CARD, fg=FG3,
            font="zf9b")
        self._calibre_mode_lbl.pack(side="right")
        ctog = tk.Frame(cb.inner, bg=CARD)
        ctog.pack(fill="x", padx=px(10), pady=(px(4), px(6)))
        self._calibre_pills = {}
        for i, (val, label) in enumerate(((False, "Off"), (True, "On"))):
            pill = Pill(ctog, label,
                        lambda v=val: self._set_calibre_auto_add(v),
                        kind="secondary", height=30, bg=CARD)
            pill.cv.pack(side="left", padx=(0 if i == 0 else px(8), 0))
            pill.set_active(self.calibre_auto_add == val)
            self._calibre_pills[val] = pill
        tk.Label(ctog,
                 text="Auto-add on download",
                 bg=CARD, fg=FG3, font="zf9").pack(side="left",
                                                   padx=(px(14), 0))
        csync = tk.Frame(cb.inner, bg=CARD)
        csync.pack(fill="x", padx=px(10), pady=(px(2), px(6)))
        self._calibre_sync_pills = {}
        for i, (val, label) in enumerate(((False, "Off"), (True, "On"))):
            pill = Pill(csync, label,
                        lambda v=val: self._set_calibre_auto_sync(v),
                        kind="secondary", height=30, bg=CARD)
            pill.cv.pack(side="left", padx=(0 if i == 0 else px(8), 0))
            pill.set_active(self.calibre_auto_sync == val)
            self._calibre_sync_pills[val] = pill
        tk.Label(csync,
                 text="Auto-sync every 2 min (catches books downloaded while Calibre was open)",
                 bg=CARD, fg=FG3, font="zf9").pack(side="left",
                                                   padx=(px(14), 0))
        crow = tk.Frame(cb.inner, bg=CARD)
        crow.pack(fill="x", padx=px(10), pady=(px(2), px(10)))
        self._calibre_dir_lbl = tk.Label(
            crow, text=self.calibre_dir or "No folder selected", bg=CARD,
            fg=FG2, font="zf10", anchor="w")
        self._calibre_dir_lbl.pack(side="left", fill="x", expand=True,
                                   padx=(0, px(12)))
        Pill(crow, "Open", self._open_calibre_dir,
             kind="secondary", height=30, bg=CARD).cv.pack(side="right")
        Pill(crow, "Choose folder…", self._choose_calibre_dir,
             kind="secondary", height=30, bg=CARD).cv.pack(
                 side="right", padx=(0, px(8)))

        mb = Panel(sw, px(112))
        mb.pack(fill="x", pady=(0, px(14)))
        mhead = tk.Frame(mb.inner, bg=CARD)
        mhead.pack(fill="x", padx=px(10), pady=(px(10), px(4)))
        tk.Label(mhead, text="Z-Library mirror", bg=CARD, fg=FG, font="zf12b",
                 anchor="w").pack(side="left")
        mrow = tk.Frame(mb.inner, bg=CARD)
        mrow.pack(fill="x", padx=px(10), pady=(px(4), px(10)))
        self._mirror_var = tk.StringVar(value=self.session.domain)
        init_opts = self._online_mirrors if self._online_mirrors else self._all_mirrors()
        self._mirror_menu = mmenu = tk.OptionMenu(
            mrow, self._mirror_var, *init_opts,
            command=self._set_mirror)
        mmenu.configure(
            bg=CHIP, fg=FG, activebackground=CHIP_HOVER, activeforeground=FG,
            highlightbackground=CHIP_BORDER, highlightthickness=1,
            relief="flat", bd=0, font="zf10", padx=px(10), pady=px(4),
            cursor="hand2")
        mmenu["menu"].configure(
            bg=CARD, fg=FG, activebackground=ACCENT,
            activeforeground=ACCENT_FG, relief="flat", bd=0, font="zf10")
        mmenu.pack(side="left")
        Pill(mrow, "+ Add mirror…", self._add_custom_mirror,
             kind="secondary", height=30, bg=CARD).cv.pack(
                 side="left", padx=(px(10), 0))
        st_txt = (f"{len(self._online_mirrors)} online"
                  if self._online_mirrors else
                  ("Checking mirrors…" if self._checking_mirrors else
                   "Auto-failover enabled"))
        self._mirror_status_lbl = tk.Label(
            mrow, text=st_txt, bg=CARD, fg=FG3, font="zf9")
        self._mirror_status_lbl.pack(side="left", padx=(px(12), 0))

        zb = Panel(sw, px(112))
        zb.pack(fill="x", pady=(0, px(14)))
        zhead = tk.Frame(zb.inner, bg=CARD)
        zhead.pack(fill="x", padx=px(10), pady=(px(10), px(4)))
        tk.Label(zhead, text="Z-Library account", bg=CARD, fg=FG,
                 font="zf12b", anchor="w").pack(side="left")
        zrow = tk.Frame(zb.inner, bg=CARD)
        zrow.pack(fill="x", padx=px(10), pady=(px(4), px(10)))
        self._zlib_acct_lbl = tk.Label(
            zrow, text=self._zlib_account_summary(), bg=CARD, fg=FG2,
            font="zf10", anchor="w")
        self._zlib_acct_lbl.pack(side="left", fill="x", expand=True,
                                 padx=(0, px(12)))
        Pill(zrow, "Sign out", self._zlib_sign_out,
             kind="secondary", height=30, bg=CARD).cv.pack(side="right")
        Pill(zrow, "Sign in…", self._open_zlib_account_dialog,
             kind="secondary", height=30, bg=CARD).cv.pack(
                 side="right", padx=(0, px(8)))

        kb = Panel(sw, px(204))
        kb.pack(fill="x", pady=(0, px(14)))
        khead = tk.Frame(kb.inner, bg=CARD)
        khead.pack(fill="x", padx=px(10), pady=(px(10), px(4)))
        tk.Label(khead, text="Email to Kindle", bg=CARD, fg=FG,
                 font="zf12b", anchor="w").pack(side="left")
        krow = tk.Frame(kb.inner, bg=CARD)
        krow.pack(fill="x", padx=px(10), pady=(px(4), px(6)))
        self._kindle_pills = {}
        for i, (val, label) in enumerate(((False, "Off"), (True, "On"))):
            pill = Pill(krow, label,
                        lambda v=val: self._set_kindle_email(v),
                        kind="secondary", height=30, bg=CARD)
            pill.cv.pack(side="left", padx=(0 if i == 0 else px(8), 0))
            pill.set_active(self.show_kindle_email == val)
            self._kindle_pills[val] = pill
        Pill(krow, "Configure account…", self._open_kindle_config_dialog,
             kind="secondary", height=30, bg=CARD).cv.pack(
                 side="left", padx=(px(12), 0))
        tk.Label(krow,
                 text="Show email delivery button on book pages",
                 bg=CARD, fg=FG3, font="zf9").pack(
                     side="left", padx=(px(12), 0))
        self._kindle_acct_lbl = tk.Label(
            kb.inner, text=self._kindle_summary_text(), bg=CARD, fg=FG2,
            font="zf9", anchor="w")
        self._kindle_acct_lbl.pack(fill="x", padx=px(10), pady=(px(2), px(8)))

        # Kindle USB format (KFX Enhanced Typesetting vs AZW3 fallback)
        tk.Frame(kb.inner, bg=BORDER, height=1).pack(
            fill="x", padx=px(10), pady=(px(4), px(8)))
        kfrow = tk.Frame(kb.inner, bg=CARD)
        kfrow.pack(fill="x", padx=px(10), pady=(0, px(10)))
        tk.Label(kfrow, text="Kindle USB format:", bg=CARD, fg=FG,
                 font="zf10b").pack(side="left", padx=(0, px(10)))
        self._kindle_fmt_pills = {}
        for i, (val, label) in enumerate((("kfx", "KFX"), ("azw3", "AZW3"))):
            pill = Pill(kfrow, label,
                        lambda v=val: self._set_kindle_usb_format(v),
                        kind="secondary", height=28, bg=CARD)
            pill.cv.pack(side="left", padx=(0 if i == 0 else px(8), 0))
            pill.set_active(self.kindle_usb_format == val)
            self._kindle_fmt_pills[val] = pill
        tk.Label(kfrow,
                 text="KFX adds hyphenation & kerning; use AZW3 if a book acts up",
                 bg=CARD, fg=FG3, font="zf9").pack(
                     side="left", padx=(px(12), 0))

        # AI Recommendations — strictly opt-in; hidden everywhere unless On
        gb = Panel(sw, px(136))
        gb.pack(fill="x", pady=(0, px(14)))
        ghead = tk.Frame(gb.inner, bg=CARD)
        ghead.pack(fill="x", padx=px(10), pady=(px(10), px(4)))
        tk.Label(ghead, text="AI Recommendations", bg=CARD, fg=FG,
                 font="zf12b", anchor="w").pack(side="left")
        grow = tk.Frame(gb.inner, bg=CARD)
        grow.pack(fill="x", padx=px(10), pady=(px(4), px(6)))
        self._glm_pills = {}
        for i, (val, label) in enumerate(((False, "Off"), (True, "On"))):
            pill = Pill(grow, label,
                        lambda v=val: self._set_glm_enabled(v),
                        kind="secondary", height=30, bg=CARD)
            pill.cv.pack(side="left", padx=(0 if i == 0 else px(8), 0))
            pill.set_active(self.glm_enabled == val)
            self._glm_pills[val] = pill
        Pill(grow, "Configure account…", self._open_glm_config_dialog,
             kind="secondary", height=30, bg=CARD).cv.pack(
                 side="left", padx=(px(12), 0))
        tk.Label(grow,
                 text="Hidden everywhere in the app when Off",
                 bg=CARD, fg=FG3, font="zf9").pack(
                     side="left", padx=(px(12), 0))
        self._glm_acct_lbl = tk.Label(
            gb.inner, text=self._glm_summary_text(), bg=CARD, fg=FG2,
            font="zf9", anchor="w")
        self._glm_acct_lbl.pack(fill="x", padx=px(10), pady=(px(2), px(10)))

        # Updates (macOS in-app updater pulling from GitHub latest release or custom URL)
        ub = Panel(sw, px(176))
        ub.pack(fill="x", pady=(0, px(14)))
        uhead = tk.Frame(ub.inner, bg=CARD)
        uhead.pack(fill="x", padx=px(10), pady=(px(10), px(4)))
        tk.Label(uhead, text="Updates", bg=CARD, fg=FG,
                 font="zf12b", anchor="w").pack(side="left")
        tk.Label(uhead, text=self._build_version_text(), bg=CARD, fg=FG3,
                 font="zf9", anchor="e").pack(side="right")

        urow = tk.Frame(ub.inner, bg=CARD)
        urow.pack(fill="x", padx=px(10), pady=(px(4), px(6)))
        self._update_check_pill = Pill(
            urow, "Check for updates", self._check_updates,
            kind="secondary", height=30, bg=CARD)
        self._update_check_pill.cv.pack(side="left")
        self._update_install_pill = Pill(
            urow, "Download & install", self._install_update,
            kind="primary", height=30, bg=CARD, enabled=False)
        self._update_install_pill.cv.pack(side="left", padx=(px(8), 0))
        self._update_status_lbl = tk.Label(
            urow, text=self._update_status_text, bg=CARD,
            fg=self._update_status_color, font="zf9", anchor="w")
        self._update_status_lbl.pack(side="left", padx=(px(12), 0))

        urlrow = tk.Frame(ub.inner, bg=CARD)
        urlrow.pack(fill="x", padx=px(10), pady=(px(4), px(4)))
        tk.Label(urlrow, text="Custom URL:", bg=CARD, fg=FG,
                 font="zf10b").pack(side="left", padx=(0, px(8)))
        self._update_url_var = tk.StringVar(value=self.update_url)
        self._update_url_var.trace_add("write", self._on_update_url_edited)
        u_h = px(30)
        u_cv = tk.Canvas(urlrow, height=u_h, bg=CARD,
                         highlightthickness=0, bd=0)
        u_cv.pack(side="left", fill="x", expand=True, padx=(0, px(8)))
        u_ent = self._make_entry(
            u_cv, textvariable=self._update_url_var, font="zf9")
        u_ent_win = u_cv.create_window(
            px(12), u_h / 2, window=u_ent, anchor="w", height=u_h - px(10))
        u_state = {"focused": False}

        def _redraw_update_url(_e=None):
            w = u_cv.winfo_width()
            if w <= 2:
                return
            u_cv.delete("ubg")
            img = (rounded_photo(w, u_h, INPUT, ACCENT, line=1.4)
                   if u_state["focused"]
                   else rounded_photo(w, u_h, INPUT, INPUT_BORDER))
            u_cv._bg_img = img
            u_cv.create_image(0, 0, image=img, anchor="nw", tags="ubg")
            u_cv.tag_lower("ubg")
            u_cv.itemconfig(u_ent_win, width=max(px(60), w - px(24)))

        def _u_focus(on):
            u_state["focused"] = on
            _redraw_update_url()

        u_cv.bind("<Configure>", _redraw_update_url)
        u_cv.bind("<Button-1>", lambda _e: u_ent.focus_set())
        u_ent.bind("<FocusIn>", lambda _e: _u_focus(True))
        u_ent.bind("<FocusOut>", lambda _e: _u_focus(False))
        u_ent.bind("<Return>", self._save_update_url)
        Pill(urlrow, "Save", self._save_update_url,
             kind="secondary", height=30, bg=CARD).cv.pack(
                 side="left", padx=(0, px(6)))
        Pill(urlrow, "Reset", self._clear_update_url,
             kind="secondary", height=30, bg=CARD).cv.pack(side="left")

        tk.Label(
            ub.inner,
            text=(f"Blank = GitHub latest ({DEFAULT_UPDATE_REPO}). "
                  "Accepts a GitHub repo/release URL or direct HTTPS .zip URL."),
            bg=CARD, fg=FG3, font="zf9", anchor="w").pack(
                fill="x", padx=px(10), pady=(px(2), px(10)))
        self._refresh_update_controls()

        rb = Pill(sw, "Reset to defaults", self._reset_prefs,
                  kind="secondary", height=32)
        rb.cv.pack(anchor="w", pady=(px(6), 0))

    def _add_chips(self, parent):
        row = tk.Frame(parent, bg=BG)
        row.pack(fill="x", pady=(0, px(10)))
        chips = {}
        for i, genre in enumerate(GENRES):
            pill = Pill(row, genre, lambda g=genre: self._pick_genre(g),
                        height=30)
            pill.set_active(genre == self._genre)
            pill.cv.pack(side="left", padx=(0 if i == 0 else px(6), 0))
            chips[genre] = pill
        self._all_chips.append(chips)
        return chips

    def _pick_genre(self, genre):
        self._genre = genre
        for chips in self._all_chips:
            for name, pill in chips.items():
                pill.set_active(name == genre)
        if genre == "All":
            self._cat_href = None
            self.show_home()
            self.show_popular()
        else:
            href = self._cat_match(genre)
            if href:
                self._cat_href = href
                self.do_category_page(1)
            else:
                self.do_search(1, q=genre)


    def _add_sort_bar(self, parent):
        bar = tk.Frame(parent, bg=BG)
        tk.Label(bar, text="Sort:", bg=BG, fg=FG3, font="zf9b").pack(
            side="left", padx=(0, px(6)))
        group = {}
        for i, (key, label) in enumerate((("date", "Date"),
                                          ("title", "Title"),
                                          ("author", "Author"))):
            pill = Pill(bar, label, lambda k=key: self.set_local_sort(k),
                        kind="chip", height=26)
            pill.set_active(self.local_sort == key)
            pill.cv.pack(side="left", padx=(0 if i == 0 else px(5), 0))
            group[key] = pill
        self._sort_pills.append(group)
        return bar

    def set_local_sort(self, key):
        if key not in ("date", "title", "author") or key == self.local_sort:
            return
        self.local_sort = key
        for group in self._sort_pills:
            for k, pill in group.items():
                try:
                    pill.set_active(k == key)
                except tk.TclError:
                    pass
        self._save_prefs()
        if self._view == "library":
            self._render_local(self._local)
        elif self._view == "device":
            self._render_device_grid()

    def _filtered_sorted(self, books, query=""):
        items = list(books or [])
        q = (query or "").strip().lower()
        if q:
            items = [
                b for b in items
                if q in (b.get("title") or "").lower()
                or q in (b.get("author") or "").lower()
                or q in (b.get("ext") or "").lower()
                or q in os.path.basename(b.get("path") or "").lower()
            ]
        if self.local_sort == "title":
            items.sort(key=lambda b: (b.get("title") or "").lower())
        elif self.local_sort == "author":
            items.sort(key=lambda b: (
                not (b.get("author") or "").strip(),
                (b.get("author") or "").lower(),
                (b.get("title") or "").lower(),
            ))
        else:  # date (newest first)
            items.sort(key=lambda b: (
                -(b.get("mtime") or 0),
                (b.get("title") or "").lower(),
            ))
        return items

    def _add_view_switcher(self, parent, scope):
        bar = tk.Frame(parent, bg=BG)
        tk.Label(bar, text="View:", bg=BG, fg=FG3, font="zf9b").pack(
            side="left", padx=(0, px(6)))
        group = {}
        cur = self.view_modes.get(scope, "grid")
        for i, (mode, label) in enumerate((("grid", "Grid"),
                                           ("list", "List"),
                                           ("compact", "Compact"))):
            pill = Pill(bar, label,
                        lambda s=scope, m=mode: self.set_view_mode(s, m),
                        kind="chip", height=26)
            pill.set_active(cur == mode)
            pill.cv.pack(side="left", padx=(0 if i == 0 else px(5), 0))
            group[mode] = pill
        self._view_mode_pills[scope] = group
        return bar

    def set_view_mode(self, scope, mode):
        if mode not in ("grid", "list", "compact") or self.view_modes.get(scope) == mode:
            return
        self.view_modes[scope] = mode
        for key, pill in (self._view_mode_pills.get(scope) or {}).items():
            try:
                pill.set_active(key == mode)
            except tk.TclError:
                pass
        self._save_prefs()
        if scope == "home":
            self._render_grid(self._home_grid, self._home_books, "search")
        elif scope == "library":
            self._render_local(self._local)
        elif scope == "device":
            self._render_device_grid()

    # ------------------------------------------------------------ rendering

    def _render_grid(self, frame, books, kind):
        for w in frame.winfo_children():
            w.destroy()
        self._prune_covers()
        scope = "home" if kind == "search" else (
            "library" if kind == "local" else "device")
        mode = self.view_modes.get(scope, "grid")
        if mode in ("list", "compact"):
            self._grid_state.pop(frame, None)
            compact = mode == "compact"
            tw, th = px(46), px(66)
            for i, b in enumerate(books):
                if kind == "search":
                    on_click = lambda b=b: self.open_detail(b)
                    on_rclick = lambda b=b: self._open_card_menu(b, "search")
                    title = trunc(b.get("title") or "Untitled",
                                  72 if compact else 88)
                    author = trunc(b.get("author") or "",
                                   42 if compact else 64)
                    left = b.get("year", "")
                    tag = (b.get("extension") or "").upper()
                    badge = None
                    row = ListBookRow(frame, on_click, compact=compact,
                                      on_right_click=on_rclick)
                    row.set_meta(title, author, left, tag, badge)
                    if not compact and row.poster is not None:
                        key = ("list", i, b.get("cover", ""), tw, th)
                        self._cover_widgets[key] = row.poster
                        self._cover_loader.request(b.get("cover", ""), key)
                else:
                    ext = (b.get("ext") or "").upper()
                    on_click = lambda b=b, k=kind: self.open_local_info(b, source=k)
                    on_rclick = lambda b=b, k=kind: self._open_card_menu(b, k)
                    title = trunc(b.get("title") or "Untitled",
                                  72 if compact else 88)
                    author = trunc(b.get("author") or "",
                                   42 if compact else 64)
                    left = fmt_size(b.get("size"))
                    bkey = (tw, th, "book_sm")
                    if not compact and bkey not in self._ph_cache:
                        self._ph_cache[bkey] = placeholder_photo(
                            tw, th, radius=px(5), book_style=True)
                    row = ListBookRow(
                        frame, on_click, compact=compact,
                        placeholder=None if compact else self._ph_cache[bkey],
                        on_right_click=on_rclick)
                    row.set_meta(title, author, left, ext)
                    if not compact and row.poster is not None:
                        key = ("local_list", kind, i, b.get("path", ""),
                               tw, th)
                        self._cover_widgets[key] = row.poster
                        self._cover_loader.request_local(
                            b.get("path", ""), b.get("title", ""),
                            b.get("author", ""), key)
                row.pack(fill="x", padx=px(7),
                         pady=px(2 if compact else 3))
            return

        cw = px(self.card_w)
        ph = int(cw * POSTER_RATIO)
        width = self.canvas.winfo_width() or px(1200)
        cols = max(2, (width - px(58)) // (cw + px(16)))
        pw = cw - 2 * px(8)
        cards = []
        for i, b in enumerate(books):
            r, c = divmod(i, cols)
            if kind == "search":
                card = PosterCard(
                    frame, cw, ph,
                    lambda b=b: self.open_detail(b),
                    on_right_click=lambda b=b: self._open_card_menu(b, "search"))
                card.set_meta(
                    trunc(b.get("title") or "Untitled",
                          int(self.card_w / 5.5)),
                    trunc(b.get("author") or "", int(self.card_w / 6.5)),
                    b.get("year", ""),
                    (b.get("extension") or "").upper(),
                    None)
                key = ("card", i, b.get("cover", ""), pw, ph)
            else:
                ext = (b.get("ext") or "").upper()
                bkey = (pw, ph, "book")
                if bkey not in self._ph_cache:
                    self._ph_cache[bkey] = placeholder_photo(
                        pw, ph, radius=px(8), book_style=True)
                card = PosterCard(
                    frame, cw, ph,
                    lambda b=b, k=kind: self.open_local_info(b, source=k),
                    placeholder=self._ph_cache[bkey],
                    center_text=ext,
                    on_right_click=lambda b=b, k=kind: self._open_card_menu(b, k))
                card.set_meta(
                    trunc(b.get("title") or "Untitled",
                          int(self.card_w / 5.5)),
                    trunc(b.get("author") or "", int(self.card_w / 6.5)),
                    fmt_size(b.get("size")), ext)
                key = ("local", kind, i, b.get("path", ""), pw, ph)
                self._cover_widgets[key] = card.poster
                self._cover_loader.request_local(
                    b.get("path", ""), b.get("title", ""),
                    b.get("author", ""), key)
                key = None
            if key:
                self._cover_widgets[key] = card.poster
                self._cover_loader.request(b.get("cover", ""), key)
            cards.append(card)
            card.grid(row=r, column=c, padx=px(3), pady=px(3))
        self._grid_state[frame] = {"cards": cards, "cols": cols,
                                   "width": width, "cw": cw,
                                   "gap": px(16), "pad": px(3)}

    def _on_root_configure(self, _e=None):
        if self._reflow_job:
            self.root.after_cancel(self._reflow_job)
        self._reflow_job = self.root.after(160, self._reflow)

    def _reflow(self):
        """Re-pack every card grid for the current window width, so the
        poster wall flex-wraps: widening adds columns, narrowing removes
        them instead of clipping the row off-screen."""
        self._reflow_job = None
        width = self.canvas.winfo_width()
        if width <= 1:
            return
        for frame, st in list(self._grid_state.items()):
            if not frame.winfo_exists():
                del self._grid_state[frame]
                continue
            cw = st.get("cw") or px(self.card_w)
            gap = st.get("gap") or px(16)
            pad = st.get("pad") or px(7)
            cols = max(2, (width - px(58)) // (cw + gap))
            if st["cols"] == cols and st["width"] == width:
                continue
            st["cols"], st["width"] = cols, width
            for i, card in enumerate(st["cards"]):
                if card.winfo_exists():
                    r, c = divmod(i, cols)
                    card.grid(row=r, column=c, padx=pad, pady=pad)

    def _render_search_results(self, ev):
        self._stop_home_spinner()
        books = ev["books"]
        self._home_books = books
        self._last_search_ev = ev
        self._render_grid(self._home_grid, books, "search")
        query = ev.get("query") or ""
        if query:
            self._page = ev["page"]
            self._pages_total = ev["pages_total"]
            self._home_section.configure(
                text=ev.get("title") or f"Results for “{query}”")
            self._page_lbl.configure(
                text=f"Page {self._page} of {self._pages_total} — "
                     f"{len(books)} books")
            if not self._pager.winfo_manager():
                self._pager.pack(after=self._home_sec_bar, fill="x",
                                 pady=(0, 8))
            self.set_status(f"{len(books)} results for '{query}'", FG)
        else:
            self._home_section.configure(text="Popular right now")
            if self._pager.winfo_manager():
                self._pager.pack_forget()
            self.set_status(f"{len(books)} popular books", FG)

    def _render_local(self, books):
        self._local = books
        self._cover_loader.set_library_books(books)
        if not books:
            for w in self._lib_grid.winfo_children():
                w.destroy()
            tk.Label(self._lib_grid,
                     text="No downloaded books yet — open any book and click "
                          "Download.",
                     bg=BG, fg=FG3, font="zf10", anchor="w").pack(
                         anchor="w", padx=px(7), pady=(px(6), px(8)))
            return
        shown = self._filtered_sorted(books, self._lib_filter)
        if not shown:
            for w in self._lib_grid.winfo_children():
                w.destroy()
            tk.Label(self._lib_grid,
                     text=f"No books in your library match “{self._lib_filter}”.",
                     bg=BG, fg=FG3, font="zf10", anchor="w").pack(
                         anchor="w", padx=px(7), pady=(px(6), px(8)))
            return
        self._render_grid(self._lib_grid, shown, "local")
        if self._lib_filter and self._view == "library":
            self.set_status(
                f"Showing {len(shown)} of {len(books)} books in Library", FG2)

    def _update_usb_badge(self):
        if not hasattr(self, "_usb_badge"):
            return
        if not self._devices:
            self._usb_badge.pack_forget()
            return
        dev = self._devices[self._dev_sel] if self._dev_sel < len(self._devices) else self._devices[0]
        dname = dev.get("kind", "Device").title()
        if self._usb_active > 0:
            self._usb_badge.configure(
                text=f"● {dname} busy\nDo not unplug",
                bg="#fdf3e7" if THEME != "dark" else "#3a2a1a",
                fg="#a84e14" if THEME != "dark" else "#f0a960",
                highlightbackground="#e2b483" if THEME != "dark" else "#6e4b28")
        else:
            self._usb_badge.configure(
                text=f"● {dname} connected\nSafe to unplug",
                bg=CHIP_HOVER if THEME != "dark" else "#1f302a",
                fg=ACCENT if THEME != "dark" else "#7bc4a4",
                highlightbackground=CARD_HOVER_BORDER if THEME != "dark" else "#355c4e")
        if not self._usb_badge.winfo_ismapped():
            self._usb_badge.pack(side="bottom", fill="x",
                                 padx=px(12), pady=(0, px(10)))

    def _usb_begin(self):
        self._usb_active += 1
        self.post({"t": "usb_state"})

    def _usb_end(self):
        self._usb_active = max(0, self._usb_active - 1)
        self.post({"t": "usb_state"})

    def _show_toast(self, text, is_error=False):
        """Floating confirmation banner at bottom-right (auto-dismisses)."""
        if self._toast_job:
            try:
                self.root.after_cancel(self._toast_job)
            except Exception:
                pass
            self._toast_job = None
        if self._toast_frame is not None:
            try:
                self._toast_frame.destroy()
            except Exception:
                pass
            self._toast_frame = None
        bg = RED if is_error else ACCENT
        fg = "#ffffff" if is_error else ACCENT_FG
        fr = tk.Frame(self.root, bg=bg, padx=px(16), pady=px(9),
                      highlightbackground=BORDER, highlightthickness=1)
        tk.Label(fr, text=text, bg=bg, fg=fg, font="zf10b").pack()
        fr.place(relx=1.0, rely=1.0, x=-px(20), y=-px(42), anchor="se")
        fr.lift()
        self._toast_frame = fr

        def _hide():
            self._toast_job = None
            if self._toast_frame is fr:
                try:
                    fr.destroy()
                except Exception:
                    pass
                self._toast_frame = None

        self._toast_job = self.root.after(4200, _hide)

    def _set_devices(self, devices):
        self._devices = devices
        self._dev_sig = [(d.get("kind"), d.get("path"), d.get("label"))
                         for d in devices]
        self._dev_pills = []
        for w in self._dev_chip_frame.winfo_children():
            w.destroy()
        self._update_usb_badge()
        if not devices:
            self._dev_status_lbl.configure(
                text="Connect a Kobo or Kindle over USB — it will appear automatically.",
                fg=FG2)
            self._dev_title.configure(text="No device connected")
            self._dev_books = []
            self._render_grid(self._dev_grid, [], "device")
            self.set_status("Ready.", FG2)
            if self._view == "ai" and self._glm_reasons:
                self._render_glm_results()
            return
        self._dev_sel = 0
        self._select_device(0)
        if self._view == "ai" and self._glm_reasons:
            self._render_glm_results()

    def _select_device(self, idx):
        self._dev_sel = idx
        if idx < len(self._devices):
            dev = self._devices[idx]
            kind = (dev.get("kind") or "").title() or "Device"
            self._dev_status_lbl.configure(text=f"{kind} connected", fg=FG)
            label = dev.get("label") or "Device"
            self._dev_title.configure(text=f"On {label}")
            self.refresh_device_books(idx)

    def _render_device_grid(self):
        label = (self._devices[self._dev_sel].get("label") or "Device"
                 if self._dev_sel < len(self._devices) else "Device")
        shown = self._filtered_sorted(self._dev_books, self._dev_filter)
        if self._dev_filter:
            self._dev_title.configure(
                text=f"On {label} - {len(shown)} of {len(self._dev_books)}")
        else:
            self._dev_title.configure(
                text=f"On {label} - {len(self._dev_books)}")
        if self._dev_books and not shown:
            for w in self._dev_grid.winfo_children():
                w.destroy()
            tk.Label(self._dev_grid,
                     text=f"No books on {label} match “{self._dev_filter}”.",
                     bg=BG, fg=FG3, font="zf10", anchor="w").pack(
                         anchor="w", padx=px(7), pady=(px(6), px(8)))
            return
        self._render_grid(self._dev_grid, shown, "device")

    def _render_device_books(self, ev):
        if ev["idx"] != self._dev_sel:
            return
        self._dev_books = ev["books"]
        self._device_dirs[ev["idx"]] = ev["dirs"]
        label = self._devices[ev["idx"]].get("label") or "Device"
        self._render_device_grid()
        self.set_status(f"{len(ev['books'])} books on {label}.", FG2)

    def _stop_home_spinner(self):
        if getattr(self, "_home_spin_job", None) is not None:
            try:
                self.root.after_cancel(self._home_spin_job)
            except tk.TclError:
                pass
            self._home_spin_job = None

    def _render_home_loading(self, text="Loading books…"):
        self._stop_home_spinner()
        for w in self._home_grid.winfo_children():
            w.destroy()
        wrap = tk.Frame(self._home_grid, bg=BG)
        wrap.pack(fill="x", pady=px(48))
        sp_sz = px(28)
        sp_cv = tk.Canvas(wrap, width=sp_sz, height=sp_sz, bg=BG,
                          highlightthickness=0, bd=0)
        sp_cv.pack()
        tk.Label(wrap, text=text, bg=BG, fg=FG2, font="zf10b").pack(
            pady=(px(12), 0))
        angle = [0]

        def tick():
            if not sp_cv.winfo_exists():
                self._home_spin_job = None
                return
            sp_cv.delete("all")
            pad = px(3)
            sp_cv.create_oval(pad, pad, sp_sz - pad, sp_sz - pad,
                              outline=CHIP_BORDER, width=max(2, px(2)))
            sp_cv.create_arc(pad, pad, sp_sz - pad, sp_sz - pad,
                             start=angle[0], extent=100, style="arc",
                             outline=ACCENT, width=max(2, px(2)))
            angle[0] = (angle[0] - 18) % 360
            self._home_spin_job = self.root.after(28, tick)

        tick()

    def _update_xfer_ui(self):
        box = getattr(self, "_xfer_box", None)
        if box is None or not box.winfo_exists():
            return
        if not self._active_transfers:
            if box.winfo_manager():
                box.pack_forget()
            return
        if not box.winfo_manager():
            box.pack(side="bottom", fill="x", padx=px(12), pady=(0, px(10)),
                     after=self._sfoot)
        items = list(self._active_transfers.values())
        cur = items[0]
        extra = len(items) - 1
        title_txt = trunc(cur.get("title") or "Transferring…", 20)
        if extra > 0:
            self._xfer_title.configure(text=f"{title_txt} (+{extra})")
        else:
            self._xfer_title.configure(text=title_txt)
        pct = cur.get("pct")
        label = cur.get("label") or ("Downloading…" if pct is None
                                     else f"{pct}%")
        self._xfer_sub.configure(text=label)
        cv = self._xfer_bar
        cv.delete("all")
        bw, bh = self._xfer_bar_w, self._xfer_bar_h
        cv.create_rectangle(0, 0, bw, bh, fill=CHIP_BORDER, outline="")
        if pct is not None:
            fw = max(2, int(bw * min(100, max(0, pct)) / 100.0))
            cv.create_rectangle(0, 0, fw, bh, fill=ACCENT, outline="")
        else:
            cv.create_rectangle(0, 0, int(bw * 0.4), bh, fill=ACCENT,
                                outline="")

    def _xfer_start(self, title, label="Starting…"):
        self._xfer_seq += 1
        jid = self._xfer_seq
        self.post({"t": "xfer", "id": jid, "state": "update",
                   "title": title, "label": label, "pct": 0})
        return jid

    def _xfer_update(self, jid, title, done, total, label=None):
        pct = int(min(100, (done * 100) // total)) if total else None
        lbl = label if label is not None else (
            f"{pct}% · {fmt_size(done)}" if pct is not None
            else f"Downloading… {fmt_size(done)}")
        self.post({"t": "xfer", "id": jid, "state": "update",
                   "title": title, "label": lbl, "pct": pct})

    def _xfer_done(self, jid):
        self.post({"t": "xfer", "id": jid, "state": "done"})

    def _stop_spinner(self):
        if self._spin_job is not None:
            try:
                self.root.after_cancel(self._spin_job)
            except tk.TclError:
                pass
            self._spin_job = None

    def _render_detail_loading(self, book):
        """Immediately replace any previous book with a clean skeleton and
        rotating spinner so navigating between books never flashes stale UI."""
        self._stop_spinner()
        fr = self._view_frame("detail")
        for w in fr.winfo_children():
            w.destroy()
        self._prune_covers()
        back = Pill(fr, "← Back", lambda: self.show_view(self._detail_back),
                    kind="secondary", height=30)
        back.cv.pack(anchor="w", padx=px(28), pady=(px(18), px(12)))
        row = tk.Frame(fr, bg=BG)
        row.pack(fill="x", padx=px(28))
        cover = tk.Label(row, image=self._placeholder(px(260), px(380)),
                         bg=BG, bd=0)
        cover.pack(side="left", anchor="n")
        if book.get("cover"):
            key = ("detail_load", book["cover"], px(260), px(380))
            self._cover_widgets[key] = cover
            self._cover_loader.request(book["cover"], key)
        right = tk.Frame(row, bg=BG)
        right.pack(side="left", fill="both", expand=True, padx=(px(26), 0),
                   pady=px(2))
        title = book.get("title") or "Loading book…"
        tk.Label(right, text=title, bg=BG, fg=FG, wraplength=px(660),
                 justify="left", font="zf18b", anchor="w").pack(
                     fill="x", pady=(0, px(5)))
        if book.get("author"):
            tk.Label(right, text=book["author"], bg=BG, fg=FG2,
                     font="zf12b", anchor="w").pack(fill="x", pady=(0, px(16)))
        # Animated spinner row
        srow = tk.Frame(right, bg=BG)
        srow.pack(anchor="w", pady=(px(6), px(18)))
        sp_sz = px(22)
        sp_cv = tk.Canvas(srow, width=sp_sz, height=sp_sz, bg=BG,
                          highlightthickness=0, bd=0)
        sp_cv.pack(side="left", padx=(0, px(10)))
        spin_lbl = tk.Label(srow, text="Loading book details…", bg=BG,
                            fg=FG2, font="zf10b")
        spin_lbl.pack(side="left")
        self._spin_lbl = spin_lbl

        def tick():
            if not sp_cv.winfo_exists():
                self._spin_job = None
                return
            sp_cv.delete("all")
            pad = px(3)
            sp_cv.create_oval(pad, pad, sp_sz - pad, sp_sz - pad,
                              outline=CHIP_BORDER, width=max(2, px(2)))
            sp_cv.create_arc(pad, pad, sp_sz - pad, sp_sz - pad,
                             start=self._spin_angle, extent=100,
                             style="arc", outline=ACCENT,
                             width=max(2, px(2)))
            self._spin_angle = (self._spin_angle - 18) % 360
            self._spin_job = self.root.after(28, tick)

        tick()
        # Subtle skeleton lines for metadata & description
        for bw, bh, py in ((px(340), px(20), px(14)),
                           (px(520), px(12), px(8)),
                           (px(490), px(12), px(8)),
                           (px(410), px(12), px(8)),
                           (px(300), px(12), px(18))):
            bar = tk.Canvas(right, width=bw, height=bh, bg=BG,
                            highlightthickness=0, bd=0)
            bar.pack(anchor="w", pady=(0, py))
            img = rounded_photo(bw, bh, PLACEHOLDER, radius=bh / 2)
            bar._skel_img = img
            bar.create_image(0, 0, image=img, anchor="nw")

    def render_detail(self, info, book):
        self._stop_spinner()
        fr = self._view_frame("detail")
        for w in fr.winfo_children():
            w.destroy()
        self._prune_covers()
        back = Pill(fr, "← Back", lambda: self.show_view(self._detail_back),
                    kind="secondary", height=30)
        back.cv.pack(anchor="w", padx=px(28), pady=(px(18), px(12)))
        row = tk.Frame(fr, bg=BG)
        row.pack(fill="x", padx=px(28))
        cover = tk.Label(row, image=self._placeholder(px(260), px(380)),
                         bg=BG, bd=0)
        cover.pack(side="left", anchor="n")
        key = ("detail", info.get("cover", ""), px(260), px(380))
        self._cover_widgets[key] = cover
        self._cover_loader.request(info.get("cover", ""), key)
        right = tk.Frame(row, bg=BG)
        right.pack(side="left", fill="both", expand=True, padx=(px(26), 0),
                   pady=px(2))
        tk.Label(right, text=info["title"] or book.get("title", ""), bg=BG,
                 fg=FG, wraplength=px(660), justify="left",
                 font="zf18b", anchor="w").pack(fill="x", pady=(0, px(5)))
        author = info.get("author") or book.get("author", "")
        al = tk.Label(right, text=author, bg=BG, fg=ACCENT_LINK,
                      font="zf12b", anchor="w")
        al.pack(fill="x", pady=(0, px(10)))
        if author:
            al.configure(cursor="hand2")
            al.bind("<Button-1>", lambda e, a=author: self._search_author(a))
            al.bind("<Enter>", lambda e: al.configure(fg=FG))
            al.bind("<Leave>", lambda e: al.configure(fg=ACCENT_LINK))
        meta = []
        if info.get("gr_rating"):
            cnt_s = _fmt_rating_count(info.get("gr_count"))
            rval = (f"★ {info['gr_rating']} ({cnt_s})"
                    if cnt_s else f"★ {info['gr_rating']}")
            meta.append(("Goodreads", rval))
        for k, label in (("publisher", "Publisher"), ("isbn", "ISBN"),
                         ("year", "Year"), ("language", "Language"),
                         ("pages", "Pages")):
            if info.get(k):
                meta.append((label, str(info[k])))
        if meta:
            mrow = tk.Frame(right, bg=BG)
            mrow.pack(fill="x", pady=(0, px(14)))
            for label, val in meta:
                chip = tk.Frame(mrow, bg=CHIP, highlightbackground=CARD_BORDER,
                                highlightthickness=1)
                chip.pack(side="left", padx=(0, px(6)), pady=(0, px(4)))
                tk.Label(chip, text=f"{label}: ", bg=CHIP, fg=FG3,
                         font="zf9").pack(side="left", padx=(px(8), 0),
                                          pady=px(3))
                tk.Label(chip, text=val, bg=CHIP, fg=FG,
                         font="zf9b").pack(side="left", padx=(0, px(8)),
                                           pady=px(3))
        desc = info.get("description") or ""
        if len(desc) > 4000:
            desc = desc[:4000] + "…"
        tk.Label(right, text=desc or "No description available.", bg=BG,
                 fg=FG2 if desc else FG3, wraplength=px(660),
                 justify="left", font="zf11",
                 anchor="nw").pack(fill="x", pady=(0, px(18)))
        btns = tk.Frame(right, bg=BG)
        btns.pack(fill="x")
        cur_row = tk.Frame(btns, bg=BG)
        cur_row.pack(fill="x", pady=(0, px(8)))
        row_items = 0
        if book.get("local_source") == "local":
            entry = book.get("_entry") or book
            if self._devices:
                dev = self._devices[self._dev_sel]
                dlabel = f"Send to {dev['kind'].title()}"
                Pill(cur_row, dlabel,
                     lambda e=entry: self.send_file(e),
                     kind="primary", height=34).cv.pack(
                         side="left", padx=(0, px(8)))
            if self.show_kindle_email and (entry.get("path") or "").lower().endswith(".epub"):
                self._add_kindle_send_controls(
                    cur_row,
                    lambda em, nm, e=entry: self.send_local_email(e, em, nm))
            Pill(cur_row, "Open folder",
                 lambda p=entry.get("path", ""): open_in_file_manager(
                     os.path.dirname(p)) if p else None,
                 kind="secondary", height=34).cv.pack(
                     side="left", padx=(0, px(8)))
            Pill(cur_row, "Remove file",
                 lambda e=entry: (self.remove_local(e),
                                  self.show_view(self._detail_back)),
                 kind="secondary", height=34).cv.pack(side="left")
        elif book.get("local_source") == "device":
            entry = book.get("_entry") or book
            Pill(cur_row, "Add to Library",
                 lambda e=entry: self.copy_device_to_library(e),
                 kind="primary", height=34).cv.pack(
                     side="left", padx=(0, px(8)))
            Pill(cur_row, "Remove from device",
                 lambda e=entry: (self.remove_device(e),
                                  self.show_view(self._detail_back)),
                 kind="secondary", height=34).cv.pack(side="left")
        else:
            fmts = info.get("formats") or []
            prim = next(
                (f for f in fmts if (f.get("extension") or "").lower() == "epub"),
                fmts[0] if fmts else None)
            dl_ext = ((prim.get("extension") if prim else None)
                      or book.get("extension") or "EPUB").upper()
            Pill(cur_row, f"Download {dl_ext}",
                 lambda b=book, i=info: self.download_smart(b, i),
                 kind="primary", height=34).cv.pack(
                     side="left", padx=(0, px(8)))
            if self._devices:
                dev = self._devices[self._dev_sel]
                dlabel = f"Add to {dev['kind'].title()}"
                Pill(cur_row, dlabel,
                     lambda b=book, i=info: self.add_to_device(b, i),
                     kind="secondary", height=34).cv.pack(
                         side="left", padx=(0, px(8)))
            if self.show_kindle_email:
                self._add_kindle_send_controls(
                    cur_row,
                    lambda em, nm, b=book: self.send_email(b, em, nm))
        related = info.get("related", [])
        if related:
            tk.Frame(fr, bg=BORDER, height=1).pack(
                fill="x", padx=px(28), pady=(px(26), 0))
            tk.Label(fr, text=f"More like this  ({len(related)})", bg=BG,
                     fg=FG, font="zf14b",
                     anchor="w").pack(fill="x", padx=px(28),
                                      pady=(px(18), px(8)))
            rel = tk.Frame(fr, bg=BG)
            rel.pack(fill="x", padx=px(21), pady=(0, px(20)))
            rw = px(158)
            rph = int(rw * POSTER_RATIO)
            rpad = px(3)
            width = self.canvas.winfo_width() or px(1120)
            cols = max(2, (width - px(48)) // (rw + px(14)))
            rcards = []
            for i, rbook in enumerate(related[:40]):
                card = PosterCard(rel, rw, rph,
                                  lambda r=rbook: self.open_detail(
                                      {"href": r["href"], "title": r["title"],
                                       "author": r["author"]}))
                card.set_meta(trunc(rbook.get("title") or "Untitled", 28),
                              trunc(rbook.get("author") or "", 24), "", "")
                key = ("card", i, rbook.get("cover", ""),
                       rw - 2 * px(8), rph)
                self._cover_widgets[key] = card.poster
                self._cover_loader.request(rbook.get("cover", ""), key)
                card.grid(row=i // cols, column=i % cols,
                          padx=rpad, pady=rpad)
                rcards.append(card)
            self._grid_state[rel] = {
                "cards": rcards, "cols": cols, "width": width,
                "cw": rw, "gap": px(14), "pad": rpad,
            }

    def _prune_covers(self):
        """Drop cover registrations whose card widget is gone. Never clear
        the whole dict: several grids (home, library, detail) register into
        it at once and must not wipe each other's covers."""
        for k in list(self._cover_widgets):
            try:
                alive = self._cover_widgets[k].winfo_exists()
            except tk.TclError:
                alive = False
            if not alive:
                del self._cover_widgets[k]

    def _show_cover(self, key, data=None, img=None):
        widget = self._cover_widgets.get(key)
        if widget is None or (img is None and not data):
            return
        w, h = key[-2], key[-1]
        try:
            canvas = img if img is not None else _prepare_cover_canvas(
                data, w, h, px(8), bool(IS_DARK))
            photo = ImageTk.PhotoImage(canvas)
            widget.configure(image=photo)
            # Hide centered EPUB placeholder label once real cover arrives
            clbl = getattr(widget, "_center_lbl", None)
            if clbl is not None:
                try:
                    clbl.place_forget()
                except tk.TclError:
                    pass
            # the widget keeps the only Python reference alive
            widget._cover_photo = photo
        except Exception:
            pass

    # ------------------------------------------------------------ events

    def _drain(self):
        processed = 0
        for _ in range(300):
            try:
                ev = self._q.get_nowait()
            except queue.Empty:
                break
            self._dispatch(ev)
            processed += 1
        # Fast 60 Hz drain while actively loading, gentle idle poll otherwise
        self.root.after(16 if processed else 40, self._drain)

    def _dispatch(self, ev):
        t = ev["t"]
        if t == "status":
            self.set_status(ev["text"], ev.get("color", FG2))
        elif t == "error":
            self._stop_spinner()
            self._stop_home_spinner()
            self.set_status(ev["text"], RED)
            self.prog.stop()
            self.prog.pack_forget()
        elif t == "progress":
            if not self.prog.winfo_ismapped():
                self.prog.pack(side="right", padx=10)
            if ev.get("total"):
                self.prog.configure(mode="determinate", maximum=ev["total"],
                                    value=ev["done"])
                self.set_status(f"Downloading... {fmt_size(ev['done'])} / "
                                f"{fmt_size(ev['total'])}")
            else:
                if self.prog.cget("mode") != "indeterminate":
                    self.prog.configure(mode="indeterminate")
                    self.prog.start()
        elif t == "progress_done":
            self.prog.stop()
            self.prog.configure(value=0)
            self.prog.pack_forget()
        elif t == "search":
            self._render_search_results(ev)
        elif t == "detail":
            if ev.get("seq") is None or ev["seq"] == self._detail_seq:
                self.render_detail(ev["info"], ev["book"])
        elif t == "cover":
            self._show_cover(ev["key"], data=ev.get("data"), img=ev.get("img"))
        elif t == "devices":
            self._set_devices(ev["devices"])
        elif t == "usb_state":
            self._update_usb_badge()
        elif t == "toast":
            self._show_toast(ev["text"], is_error=bool(ev.get("error")))
        elif t == "update_checked":
            self._update_busy = False
            info = ev["info"]
            if info.get("available"):
                self._pending_update = info
                self._update_status_text = info.get("detail") or "Update available"
                if not _current_mac_app_bundle():
                    self._update_status_text += " (install is macOS .app only)"
                self._update_status_color = ACCENT
            else:
                self._pending_update = None
                self._update_status_text = info.get("detail") or "Up to date"
                self._update_status_color = FG2
            self._refresh_update_controls()
        elif t == "update_error":
            self._update_busy = False
            self._update_status_text = ev["text"]
            self._update_status_color = RED
            self._refresh_update_controls()
            self.set_status(ev["text"], RED)
        elif t == "update_ready_restart":
            info = ev.get("info") or {}
            sig = (info.get("signature") or "").strip()
            if sig:
                self._update_installed_sig = sig
                self._save_prefs()
            self._update_status_text = "Restarting to finish update…"
            self._update_status_color = ACCENT
            self._refresh_update_controls()
            self.set_status("Restarting to apply update…", FG)
            self.root.after(150, self.root.destroy)
        elif t == "fetch_epub":
            self.download_smart({"title": ev["title"],
                                 "author": ev.get("author", ""),
                                 "href": ""})
        elif t == "device_books":
            self._render_device_books(ev)
        elif t == "local":
            self._render_local(ev["books"])
        elif t == "cats":
            self._cat_map = ev["map"]
        elif t == "mirror":
            dom = ev["domain"]
            self._save_prefs()
            if hasattr(self, "_domain_lbl"):
                self._domain_lbl.configure(text=dom)
            if hasattr(self, "_mirror_var"):
                self._mirror_var.set(dom)
            self.set_status(f"Switched to working mirror: {dom}", FG)
        elif t == "mirrors_checked":
            self._checking_mirrors = False
            self._online_mirrors = ev["online"]
            if self._online_mirrors and \
                    self.session.domain not in self._online_mirrors:
                self.session.domain = self._online_mirrors[0]
                self.session.cookies.clear()
                self._save_prefs()
                if hasattr(self, "_domain_lbl"):
                    self._domain_lbl.configure(text=self.session.domain)
                if hasattr(self, "_mirror_var"):
                    self._mirror_var.set(self.session.domain)
            self._refresh_mirror_menu()
            if hasattr(self, "_mirror_status_lbl"):
                n = len(self._online_mirrors)
                self._mirror_status_lbl.configure(
                    text=f"{n} online" if n else "Offline / unreachable")
        elif t == "xfer":
            if ev["state"] == "done":
                self._active_transfers.pop(ev["id"], None)
            else:
                self._active_transfers[ev["id"]] = {
                    "title": ev.get("title", ""),
                    "label": ev.get("label", ""),
                    "pct": ev.get("pct"),
                }
            self._update_xfer_ui()
        elif t == "glm_status":
            if ev.get("seq") == self._glm_seq and hasattr(self, "_ai_status_lbl"):
                self._ai_status_lbl.configure(
                    text=ev.get("text", ""), fg=FG2)
        elif t == "glm_result":
            if ev.get("seq") == self._glm_seq:
                self._glm_busy = False
                self._glm_summary = ev.get("summary", "")
                self._glm_books = ev.get("books", [])
                self._glm_reasons = ev.get("reasons", [])
                prompt_used = ev.get("prompt", "")
                if prompt_used and self._glm_reasons:
                    lines = []
                    if self._glm_summary:
                        lines.append(self._glm_summary)
                    lines.append("Recommended:")
                    for idx_r, r in enumerate(self._glm_reasons, 1):
                        a_part = f" — {r['author']}" if r.get("author") else ""
                        lines.append(f"{idx_r}. {r['title']}{a_part}")
                    self._glm_history.append({"role": "user", "content": prompt_used})
                    self._glm_history.append({"role": "assistant", "content": "\n".join(lines)})
                    if len(self._glm_history) > 12:
                        self._glm_history = self._glm_history[-12:]
                    self._glm_prompt_text = ""
                    if hasattr(self, "_ai_prompt_var"):
                        self._ai_prompt_var.set("")
                self._render_glm_chips()
                if hasattr(self, "_ai_status_lbl"):
                    n = len(self._glm_books)
                    total = len(self._glm_reasons)
                    self._ai_status_lbl.configure(
                        text=f"Matched {n} of {total} book{'s' if total != 1 else ''} in Z-Library"
                        if n else "No matching Z-Library covers found — click a title below to search.",
                        fg=FG2)
                self._render_glm_results()
        elif t == "glm_error":
            if ev.get("seq") == self._glm_seq:
                self._glm_busy = False
                if hasattr(self, "_ai_status_lbl"):
                    self._ai_status_lbl.configure(
                        text=ev.get("text", "GLM request failed."), fg=RED)

    # ------------------------------------------------------------ GLM AI picks

    def _ai_subtitle_text(self):
        cfg = load_glm_config()
        model = (cfg.get("model") or GLM_DEFAULT_MODEL).strip()
        prov = _ai_provider_label(cfg.get("base_url"))
        return f"Ask {model} ({prov}) for book recommendations inside the app"

    def _glm_summary_text(self):
        cfg = load_glm_config()
        base = (cfg.get("base_url") or GLM_DEFAULT_BASE_URL).rstrip("/")
        prov = _ai_provider_label(base)
        model = cfg.get("model") or GLM_DEFAULT_MODEL
        if not _ai_is_configured(cfg):
            return f"Not configured — add an API key for {prov} (or pick OpenCode Free)"
        return f"Configured · {model} · {prov}"

    def _refresh_glm_summary(self):
        lbl = getattr(self, "_glm_acct_lbl", None)
        if lbl is not None and lbl.winfo_exists():
            lbl.configure(text=self._glm_summary_text())
        sub = getattr(self, "_ai_sub_lbl", None)
        if sub is not None and sub.winfo_exists():
            sub.configure(text=self._ai_subtitle_text())

    def _set_glm_enabled(self, on):
        on = bool(on)
        if on == self.glm_enabled:
            return
        self.glm_enabled = on
        for val, pill in getattr(self, "_glm_pills", {}).items():
            try:
                pill.set_active(val == self.glm_enabled)
            except tk.TclError:
                pass
        self._save_prefs()
        if not on and self._view == "ai":
            self._view_nav = "settings"
        # Rebuild UI so the AI Picks sidebar item appears/disappears cleanly
        self.root.after(0, self._rebuild_ui)

    def _open_glm_config_dialog(self):
        existing = getattr(self, "_glm_dlg", None)
        if existing is not None and existing.winfo_exists():
            existing.lift()
            existing.focus_force()
            return
        cfg = load_glm_config()
        dlg = tk.Toplevel(self.root)
        self._glm_dlg = dlg
        dlg.title("AI Provider Account")
        dlg.configure(bg=BG)
        dlg.transient(self.root)
        dlg.resizable(False, False)
        dlg.withdraw()

        wrap = tk.Frame(dlg, bg=BG)
        wrap.pack(fill="both", expand=True, padx=px(24), pady=px(18))

        tk.Label(wrap, text="AI Provider Account", bg=BG, fg=FG,
                 font="zf17b", anchor="w").pack(fill="x")
        tk.Label(
            wrap,
            text="Connect Z.ai, OpenCode Free, or OpenRouter for "
                 "in-app book recommendations.",
            bg=BG, fg=FG2, font="zf10", anchor="w", wraplength=px(520),
            justify="left").pack(fill="x", pady=(px(3), px(12)))

        # Provider preset buttons
        tk.Label(wrap, text="Provider", bg=BG, fg=FG, font="zf10b",
                 anchor="w").pack(fill="x", pady=(px(2), px(4)))
        prow = tk.Frame(wrap, bg=BG)
        prow.pack(fill="x", pady=(0, px(8)))
        v_base = tk.StringVar(value=cfg.get("base_url") or GLM_DEFAULT_BASE_URL)
        v_model = tk.StringVar(value=cfg.get("model") or GLM_DEFAULT_MODEL)
        preset_pills = {}
        key_hint_lbl = [None]
        model_hint_lbl = [None]

        def _update_provider_hints(url):
            if key_hint_lbl[0] is not None:
                if not _ai_needs_api_key(url):
                    key_hint_lbl[0].configure(
                        text="Optional for OpenCode Free — leave blank to use the free public tier")
                elif bool(cfg.get("api_key")):
                    key_hint_lbl[0].configure(
                        text="Leave blank to keep your saved key, or paste a new one")
                else:
                    key_hint_lbl[0].configure(
                        text="Stored encrypted on Windows / chmod 600 on macOS")
            if model_hint_lbl[0] is not None:
                low = (url or "").lower()
                if "opencode.ai" in low:
                    model_hint_lbl[0].configure(
                        text="Free examples: big-pickle, nemotron-3-ultra-free")
                elif "openrouter.ai" in low:
                    model_hint_lbl[0].configure(
                        text="Auto-free: openrouter/free (or any :free / paid model slug)")
                else:
                    model_hint_lbl[0].configure(
                        text="Examples: glm-5.1, glm-5.3-flash")

        def pick_preset(key):
            _, url, def_model, _ = GLM_PRESETS[key]
            v_base.set(url)
            v_model.set(def_model)
            for k, p in preset_pills.items():
                p.set_active(k == key)
            _update_provider_hints(url)

        cur_base = (cfg.get("base_url") or GLM_DEFAULT_BASE_URL).rstrip("/")
        for i, (key, (label, url, _dm, _nk)) in enumerate(GLM_PRESETS.items()):
            pill = Pill(prow, label, lambda k=key: pick_preset(k),
                        kind="secondary", height=28)
            pill.cv.pack(side="left", padx=(0 if i == 0 else px(8), 0))
            pill.set_active(cur_base == url.rstrip("/"))
            preset_pills[key] = pill

        def make_field(label_text, var, hint="", secret=False):
            tk.Label(wrap, text=label_text, bg=BG, fg=FG, font="zf10b",
                     anchor="w").pack(fill="x", pady=(px(6), px(3)))
            row = tk.Frame(wrap, bg=INPUT, highlightbackground=INPUT_BORDER,
                           highlightthickness=1)
            row.pack(fill="x")
            ent = self._make_entry(row, textvariable=var, font="zf10",
                                   show="•" if secret else "")
            ent.pack(side="left", fill="x", expand=True,
                     padx=px(10), pady=px(6))
            if secret:
                shown = [False]

                def toggle():
                    shown[0] = not shown[0]
                    ent.configure(show="" if shown[0] else "•")
                    tbtn.configure(text="Hide" if shown[0] else "Show")

                tbtn = tk.Label(row, text="Show", bg=INPUT, fg=ACCENT_LINK,
                                font="zf9b", cursor="hand2", padx=px(10))
                tbtn.pack(side="right")
                tbtn.bind("<Button-1>", lambda _e: toggle())
            hlbl = tk.Label(wrap, text=hint, bg=BG, fg=FG3, font="zf9",
                            anchor="w")
            hlbl.pack(fill="x", pady=(px(2), 0))
            return ent, hlbl

        has_key = bool(cfg.get("api_key"))
        v_key = tk.StringVar(value="")
        e_key, key_hint_lbl[0] = make_field("API Key", v_key, hint="", secret=True)
        _, model_hint_lbl[0] = make_field("Model", v_model, hint="")
        make_field("API Base URL (HTTPS)", v_base,
                   hint="Any OpenAI-compatible /v1 or /coding/paas/v4 endpoint")
        _update_provider_hints(cur_base)

        lib_state = {"on": bool(cfg.get("include_library", True))}
        tk.Label(wrap, text="Share library & device titles with AI", bg=BG,
                 fg=FG, font="zf10b", anchor="w").pack(
                     fill="x", pady=(px(10), px(4)))
        lrow = tk.Frame(wrap, bg=BG)
        lrow.pack(fill="x")
        lib_pills = {}

        def set_inc(val):
            lib_state["on"] = bool(val)
            for k, p in lib_pills.items():
                p.set_active(k == lib_state["on"])

        for i, (val, label) in enumerate(((True, "On"), (False, "Off"))):
            p = Pill(lrow, label, lambda v=val: set_inc(v),
                     kind="secondary", height=28)
            p.cv.pack(side="left", padx=(0 if i == 0 else px(8), 0))
            p.set_active(lib_state["on"] == val)
            lib_pills[val] = p
        tk.Label(lrow, text="Helps avoid recommending books you already own",
                 bg=BG, fg=FG3, font="zf9").pack(side="left", padx=(px(10), 0))

        status_lbl = tk.Label(wrap, text="", bg=BG, fg=FG2, font="zf9",
                              anchor="w", wraplength=px(480), justify="left")
        status_lbl.pack(fill="x", pady=(px(10), px(4)))

        def collect_cfg():
            base = v_base.get().strip().rstrip("/")
            _require_https_url(base)
            entered_key = v_key.get().strip()
            saved_host = urllib.parse.urlparse(
                (cfg.get("base_url") or "").strip()).netloc.lower()
            new_host = urllib.parse.urlparse(base).netloc.lower()
            if entered_key:
                final_key = entered_key
            elif not _ai_needs_api_key(base):
                # OpenCode Free public tier: never leak another provider's saved key
                final_key = ""
            elif saved_host and saved_host == new_host:
                final_key = cfg.get("api_key", "")
            else:
                final_key = ""
            return {
                "api_key": final_key,
                "base_url": base,
                "model": v_model.get().strip() or GLM_DEFAULT_MODEL,
                "include_library": lib_state["on"],
            }

        def test_conn():
            try:
                test_cfg = collect_cfg()
                if not _ai_is_configured(test_cfg):
                    status_lbl.configure(text="Enter an API key first.", fg=RED)
                    return
            except Exception as ex:
                status_lbl.configure(text=str(ex), fg=RED)
                return
            status_lbl.configure(text="Testing connection…", fg=FG2)

            def work():
                try:
                    resp = _glm_chat_completion(
                        test_cfg,
                        [{"role": "user", "content": "Reply with OK only."}],
                        timeout=25)
                    txt = (((resp.get("choices") or [{}])[0].get("message") or {})
                           .get("content") or "OK").strip()
                    self.root.after(0, lambda: status_lbl.winfo_exists() and
                                    status_lbl.configure(
                                        text=f"Connected! ({test_cfg['model']} replied: {txt[:40]})",
                                        fg=FG))
                except Exception as ex:
                    msg = str(ex)
                    self.root.after(0, lambda m=msg: status_lbl.winfo_exists() and
                                    status_lbl.configure(text=m, fg=RED))
            threading.Thread(target=work, daemon=True).start()

        def save_and_close():
            try:
                new_cfg = collect_cfg()
            except Exception as ex:
                status_lbl.configure(text=str(ex), fg=RED)
                return
            try:
                save_glm_config(new_cfg)
            except Exception as ex:
                status_lbl.configure(text=f"Could not save: {ex}", fg=RED)
                return
            self._refresh_glm_summary()
            dlg.destroy()

        def clear_key():
            clear_glm_config_key()
            cfg["api_key"] = ""
            v_key.set("")
            self._refresh_glm_summary()
            status_lbl.configure(text="Saved API key cleared.", fg=FG2)

        btns = tk.Frame(wrap, bg=BG)
        btns.pack(fill="x", pady=(px(10), 0))
        Pill(btns, "Test connection", test_conn,
             kind="secondary", height=32).cv.pack(side="left")
        if has_key:
            Pill(btns, "Clear key", clear_key,
                 kind="secondary", height=32).cv.pack(
                     side="left", padx=(px(8), 0))
        Pill(btns, "Save", save_and_close,
             kind="primary", height=32).cv.pack(side="right")
        Pill(btns, "Cancel", dlg.destroy,
             kind="secondary", height=32).cv.pack(
                 side="right", padx=(0, px(8)))

        dlg.update_idletasks()
        w_px = max(px(540), dlg.winfo_reqwidth())
        h_px = dlg.winfo_reqheight()
        rx = self.root.winfo_rootx() + max(0, (self.root.winfo_width() - w_px) // 2)
        ry = self.root.winfo_rooty() + max(0, (self.root.winfo_height() - h_px) // 2)
        dlg.geometry(f"{w_px}x{h_px}+{rx}+{ry}")
        dlg.deiconify()
        dlg.bind("<Escape>", lambda _e: dlg.destroy())
        dlg.grab_set()
        e_key.focus_set()

    def _glm_quick_ask(self, prompt):
        if hasattr(self, "_ai_prompt_var"):
            self._ai_prompt_var.set(prompt)
            self._ai_prompt_has_ph = False
            if hasattr(self, "_ai_prompt_ent"):
                self._set_entry_ph_style(self._ai_prompt_ent, False)
        self._glm_ask()

    def _render_glm_chips(self):
        fr = getattr(self, "_ai_chips_frame", None)
        if fr is None or not fr.winfo_exists():
            return
        for w in fr.winfo_children():
            w.destroy()
        turns = len(self._glm_history) // 2
        if turns > 0:
            chips = (
                ("More like #1", "Give me 6 more books similar to #1, without repeating any previous recommendations."),
                ("Different authors", "Keep the same vibe, but pick completely different authors and don't repeat previous books."),
                ("Shorter reads", "Recommend shorter, tighter books (under 300 pages) with the same feel. Don't repeat previous books."),
                ("Darker tone", "Make the next 6 picks a bit darker and more intense, without repeating previous books."),
            )
            lbl = getattr(self, "_ai_thread_lbl", None)
            if lbl is not None and lbl.winfo_exists():
                lbl.configure(
                    text=f"Follow-up mode ({turns} turn{'s' if turns != 1 else ''} remembered) — ask to refine, or click Clear to start fresh.")
        else:
            chips = (
                ("Based on my library", "Recommend 6 books similar to the books in my library that I don't already own."),
                ("Dark sci-fi", "Recommend 6 atmospheric, thought-provoking dark sci-fi novels."),
                ("Fast-paced mystery", "Recommend 6 gripping, fast-paced mystery thrillers."),
                ("Short classics", "Recommend 6 classic novels under 250 pages that are great reads."),
            )
            lbl = getattr(self, "_ai_thread_lbl", None)
            if lbl is not None and lbl.winfo_exists():
                lbl.configure(text="")
        for i, (clbl, cprompt) in enumerate(chips):
            Pill(fr, clbl, lambda p=cprompt: self._glm_quick_ask(p),
                 kind="secondary", height=28).cv.pack(
                     side="left", padx=(0 if i == 0 else px(6), 0))

    def _glm_clear(self):
        self._glm_seq += 1
        self._glm_busy = False
        self._glm_prompt_text = ""
        self._glm_summary = ""
        self._glm_books = []
        self._glm_reasons = []
        self._glm_history = []
        if hasattr(self, "_ai_prompt_var"):
            self._ai_prompt_var.set("")
        if hasattr(self, "_ai_status_lbl"):
            self._ai_status_lbl.configure(text="", fg=FG2)
        self._render_glm_chips()
        self._render_glm_results()

    def _glm_search_catalog(self, query, limit=6):
        """In-app catalog lookup tool used by GLM 5.1 (and to resolve picks
        into real clickable Z-Library book cards)."""
        try:
            url = (f"https://{self.session.domain}/s/?q="
                   + urllib.parse.quote(query)
                   + "&languages%5B%5D=english")
            page_html = self.get_page(url)
            books = parse_search_cards(page_html)
            # Prefer EPUB results first
            books.sort(key=lambda b: 0 if (b.get("extension") or "").lower() == "epub" else 1)
            return books[:limit]
        except Exception:
            return []

    def _glm_ask(self):
        if not self.glm_enabled:
            return
        prompt = ("" if getattr(self, "_ai_prompt_has_ph", False)
                  else (self._ai_prompt_var.get()
                        if hasattr(self, "_ai_prompt_var") else "")).strip()
        if not prompt:
            return
        cfg = load_glm_config()
        if not _ai_is_configured(cfg):
            self._ai_status_lbl.configure(
                text="Configure an AI provider in Settings first.",
                fg=RED)
            self._open_glm_config_dialog()
            return
        model_name = (cfg.get("model") or GLM_DEFAULT_MODEL).strip()
        self._glm_prompt_text = prompt
        self._glm_seq += 1
        seq = self._glm_seq
        self._glm_busy = True
        self._ai_status_lbl.configure(text=f"Asking {model_name}…", fg=FG2)
        self._ai_summary_lbl.configure(text="")
        for w in self._ai_grid.winfo_children():
            w.destroy()
        for w in self._ai_reasons.winfo_children():
            w.destroy()
        owned_snapshot = list(self._local) + list(self._dev_books)
        history_snapshot = list(self._glm_history)

        def get_owned():
            seen = set()
            out = []
            for b in owned_snapshot:
                t = (b.get("title") or "").strip()
                a = (b.get("author") or "").strip()
                if not t:
                    continue
                k = (t.lower(), a.lower())
                if k in seen:
                    continue
                seen.add(k)
                out.append({"title": t, "author": a})
                if len(out) >= 250:
                    break
            return out

        def work():
            try:
                res = glm_recommend_books(
                    cfg, prompt, get_owned, self._glm_search_catalog,
                    on_status=lambda msg: self.post(
                        {"t": "glm_status", "seq": seq, "text": msg}),
                    history=history_snapshot)
                cache = res.get("catalog_cache") or {}
                recs = res["books"]
                total_recs = len(recs)
                self.post({"t": "glm_status", "seq": seq,
                           "text": f"Finding posters in Z-Library (0/{total_recs})…"})

                def _resolve_one(rec):
                    rt = rec["title"]
                    ra = rec["author"]
                    rr = rec["reason"]
                    nt = rt.lower()
                    na = ra.lower()
                    match = cache.get(f"{nt}|{na}")
                    if not match and na:
                        for cv in cache.values():
                            ct = (cv.get("title") or "").lower()
                            ca = (cv.get("author") or "").lower()
                            if nt and (nt == ct or nt in ct) and (na in ca or ca in na):
                                match = cv
                                break
                    if not match:
                        for cv in cache.values():
                            ct = (cv.get("title") or "").lower()
                            if nt and nt == ct:
                                match = cv
                                break
                    if not match:
                        hits = self._glm_search_catalog(
                            f"{rt} {ra}".strip(), limit=6)
                        if not hits and ra:
                            hits = self._glm_search_catalog(rt, limit=6)
                        if hits:
                            best = None
                            for h in hits:
                                ht = (h.get("title") or "").lower()
                                ha = (h.get("author") or "").lower()
                                sc = (
                                    (5 if ht == nt else (3 if nt in ht else 0))
                                    + (3 if na and (na in ha or ha in na) else 0)
                                    + (1 if (h.get("extension") or "").lower() == "epub" else 0)
                                )
                                if best is None or sc > best[0]:
                                    best = (sc, h)
                            match = best[1] if best else hits[0]
                    return {"title": rt, "author": ra, "reason": rr, "book": match}

                done_cnt = 0
                ordered_reasons = [None] * total_recs
                with concurrent.futures.ThreadPoolExecutor(
                        max_workers=min(4, max(1, total_recs))) as ex:
                    futs = {ex.submit(_resolve_one, rec): idx
                            for idx, rec in enumerate(recs)}
                    for fut in concurrent.futures.as_completed(futs):
                        idx = futs[fut]
                        ordered_reasons[idx] = fut.result()
                        done_cnt += 1
                        self.post({
                            "t": "glm_status", "seq": seq,
                            "text": f"Finding posters in Z-Library ({done_cnt}/{total_recs})…",
                        })

                resolved = []
                reasons = []
                seen_href = set()
                for item in ordered_reasons:
                    if not item:
                        continue
                    match = item.get("book")
                    if match and match.get("href") not in seen_href:
                        seen_href.add(match.get("href"))
                        resolved.append(match)
                    reasons.append(item)
                self.post({
                    "t": "glm_result", "seq": seq,
                    "prompt": prompt,
                    "summary": res.get("summary", ""),
                    "books": resolved,
                    "reasons": reasons,
                })
            except Exception as ex:
                self.post({"t": "glm_error", "seq": seq, "text": str(ex)})

        self.run(work)

    def _render_glm_results(self):
        if not hasattr(self, "_ai_reasons"):
            return
        self._ai_summary_lbl.configure(text=self._glm_summary or "")
        for w in self._ai_grid.winfo_children():
            w.destroy()
        for w in self._ai_reasons.winfo_children():
            w.destroy()
        self._prune_covers()
        if not self._glm_reasons:
            return
        pw, ph = px(116), int(px(116) * POSTER_RATIO)
        ph_key = (pw, ph, "book")
        if ph_key not in self._ph_cache:
            self._ph_cache[ph_key] = placeholder_photo(
                pw, ph, radius=px(8), book_style=True)
        placeholder = self._ph_cache[ph_key]

        for i, r in enumerate(self._glm_reasons):
            book = r.get("book")
            card_pad = px(3)
            ins_x = px(14) + card_pad
            ins_y = px(14) + card_pad
            card = tk.Canvas(self._ai_reasons, bg=BG,
                             highlightthickness=0, bd=0, cursor="hand2")
            card.pack(fill="x", pady=(0, px(10)))
            row = tk.Frame(card, bg=CARD, cursor="hand2")
            row_win = card.create_window(ins_x, ins_y, window=row, anchor="nw")

            def _sync_card(e=None, cv=card, rw=row, rwin=row_win,
                           ix=ins_x, iy=ins_y, cp=card_pad):
                cw = cv.winfo_width()
                if cw <= 2:
                    return
                rw_w = max(px(120), cw - 2 * ix)
                cv.itemconfig(rwin, width=rw_w)
                rw.update_idletasks()
                ch = max(px(80), rw.winfo_reqheight() + 2 * iy)
                if cv.winfo_reqheight() != ch:
                    cv.configure(height=ch)
                cv.delete("cbg")
                img = card_photo(
                    cw, ch, CARD, CARD_BORDER, radius=px(12),
                    shadow_y=1, shadow_blur=4, shadow_alpha=18, pad=cp)
                cv._bg_img = img
                cv.create_image(0, 0, image=img, anchor="nw", tags="cbg")
                cv.tag_lower("cbg")

            card.bind("<Configure>", _sync_card)
            row.bind("<Configure>", _sync_card)

            # Left: Poster cover
            poster = tk.Label(row, image=placeholder, bg=CARD,
                              width=pw, height=ph, cursor="hand2")
            poster.image = placeholder
            poster.pack(side="left", anchor="n")
            if book and book.get("cover"):
                key = ("ai_card", i, book.get("cover", ""), pw, ph)
                self._cover_widgets[key] = poster
                self._cover_loader.request(book.get("cover", ""), key)

            # Right: Title, Author, "Why it was chosen:", blurb
            info_col = tk.Frame(row, bg=CARD)
            info_col.pack(side="left", fill="both", expand=True,
                          padx=(px(20), 0), anchor="n")

            top_r = tk.Frame(info_col, bg=CARD)
            top_r.pack(fill="x")
            title_lbl = tk.Label(top_r, text=r["title"], bg=CARD, fg=FG,
                                 font="zf13b", anchor="w", justify="left",
                                 cursor="hand2")
            title_lbl.pack(side="left", fill="x", expand=True)

            if book:
                open_fn = lambda b=book: self.open_detail(b)
                rclick_fn = lambda b=book: self._open_card_menu(b, "search")
                Pill(top_r, "Open", open_fn,
                     kind="secondary", height=28, bg=CARD).cv.pack(
                         side="right", padx=(px(12), 0))
            else:
                q_str = f"{r['title']} {r.get('author', '')}".strip()
                open_fn = lambda q=q_str: (self.show_home(), self.do_search(1, q=q))
                rclick_fn = None
                Pill(top_r, "Search", open_fn,
                     kind="secondary", height=28, bg=CARD).cv.pack(
                         side="right", padx=(px(12), 0))

            author_lbl = None
            if r.get("author"):
                author_lbl = tk.Label(info_col, text=r["author"], bg=CARD,
                                      fg=FG2, font="zf10", anchor="w",
                                      cursor="hand2")
                author_lbl.pack(fill="x", pady=(px(2), 0))

            why_hdr = None
            why_lbl = None
            if r.get("reason"):
                why_hdr = tk.Label(info_col, text="Why it was chosen:",
                                   bg=CARD, fg=FG2, font="zf9b", anchor="w",
                                   cursor="hand2")
                why_hdr.pack(fill="x", pady=(px(12), px(2)))
                why_lbl = tk.Label(info_col, text=r["reason"], bg=CARD, fg=FG,
                                   font="zf10", anchor="w", justify="left",
                                   wraplength=px(580), cursor="hand2")
                why_lbl.pack(fill="x")

            # Action buttons row: Download EPUB, Add to Kobo/Kindle (if plugged in),
            # and Email to Kindle (if enabled in Settings).
            dl_book = book or {"title": r["title"], "author": r.get("author", "")}
            dl_info = {
                "title": r["title"],
                "author": r.get("author", ""),
                "cover": (book or {}).get("cover", ""),
            }
            btn_row = tk.Frame(info_col, bg=CARD)
            btn_row.pack(fill="x", pady=(px(12), 0))
            Pill(btn_row, "Download EPUB",
                 lambda b=dl_book, inf=dl_info: self.download_smart(b, inf),
                 kind="primary", height=30, bg=CARD).cv.pack(
                     side="left", padx=(0, px(8)))
            if self._devices:
                dev = self._devices[self._dev_sel]
                dlabel = f"Add to {dev['kind'].title()}"
                Pill(btn_row, dlabel,
                     lambda b=dl_book, inf=dl_info: self.add_to_device(b, inf),
                     kind="secondary", height=30, bg=CARD).cv.pack(
                         side="left", padx=(0, px(8)))
            if self.show_kindle_email and book and book.get("href"):
                self._add_kindle_send_controls(
                    btn_row,
                    lambda em, nm, b=book: self.send_email(b, em, nm),
                    bg=CARD, height=30)

            click_targets = [card, row, poster, info_col, title_lbl]
            if author_lbl is not None:
                click_targets.append(author_lbl)
            if why_hdr is not None:
                click_targets.append(why_hdr)
            if why_lbl is not None:
                click_targets.append(why_lbl)
            for w in click_targets:
                w.bind("<Button-1>", lambda _e, fn=open_fn: fn())
                if rclick_fn is not None:
                    w.bind("<Button-3>", lambda _e, fn=rclick_fn: fn())
                    if sys.platform == "darwin":
                        w.bind("<Button-2>", lambda _e, fn=rclick_fn: fn())
                        w.bind("<Control-Button-1>", lambda _e, fn=rclick_fn: fn())

    # ------------------------------------------------------------ search

    def show_home(self):
        self._view_nav = "home"
        self.show_view("home")

    def show_popular(self):
        self.set_status("Loading popular books...")
        self._render_home_loading("Loading popular books…")

        def work():
            page_html = self.get_page(
                f"https://{self.session.domain}/popular")
            m = re.search(r'<z-masonry source="mostpopular"[^>]*>(.*?)'
                          r'</z-masonry>', page_html, re.S)
            books = [b for b in (parse_masonry_books(m.group(1))
                                 if m else []) if is_english(b)][:80]
            self.post({"t": "search", "books": books, "page": 1,
                       "pages_total": 1, "query": ""})
        self.run(work)

    def _set_search_format(self, fmt):
        fmt = (fmt or "all").lower()
        if fmt == self._search_format:
            return
        self._search_format = fmt
        for fkey, pill in getattr(self, "_fmt_pills", {}).items():
            pill.set_active(fkey == fmt)
        if self._cat_href:
            self.do_category_page(1)
        elif self._query:
            self.do_search(1, q=self._query)

    def do_search(self, page=1, q=None):
        if q is None:
            raw = "" if getattr(self, "_search_has_ph", False) \
                else self.search_entry.get().strip()
            q = raw
        if not q and self._genre != "All":
            q = self._genre
        if not q:
            return
        self._cat_href = None
        self._query = q
        self._page = page
        self._view_nav = "home"
        self.show_view("home")
        self._render_home_loading(f"Searching for “{q}”…")
        self.set_status(f"Searching for '{q}'...")
        fmt = self._search_format

        def work():
            ext_q = f"&extensions%5B%5D={fmt}" if fmt != "all" else ""
            base = (f"https://{self.session.domain}/s/?q="
                    + urllib.parse.quote(q)
                    + "&languages%5B%5D=english" + ext_q)
            url = base if page <= 1 else f"{base}&page={page}"
            page_html = self.get_page(url)
            books = parse_search_cards(
                page_html, ext_filter=None if fmt == "all" else fmt)
            # If the English-filtered search returned nothing on page 1
            # (e.g. untagged language or non-English title), retry unfiltered.
            if not books and page <= 1:
                base = (f"https://{self.session.domain}/s/?q="
                        + urllib.parse.quote(q) + ext_q)
                page_html = self.get_page(base)
                books = parse_search_cards(
                    page_html, ext_filter=None if fmt == "all" else fmt,
                    english_only=False)
            m = re.search(r"pagesTotal:\s*(\d+)", page_html)
            if m:
                pages_total = int(m.group(1))
            else:
                pages_total = page + 1 if len(books) >= 40 else page
            self.post({"t": "search", "books": books, "page": page,
                       "pages_total": pages_total, "query": q})
            # warm the cache for the next page so Next is instant
            if page < pages_total:
                nxt = f"{base}&page={page + 1}"
                try:
                    self.get_page(nxt)
                except Exception:
                    pass
        self.run(work)

    def fetch_categories(self):
        """Load Z-Library's category index once so genre chips can open
        real category shelves instead of title-searching the genre name."""

        def work():
            html = self.get_page(
                f"https://{self.session.domain}/categories")
            pairs = re.findall(
                r'href="(/category/[^"]+)"[^>]*>\s*([^<]+?)\s*<', html)
            mapping = {}
            for href, name in pairs:
                key = name.replace("\xa0", " ").strip().lower()
                if key:
                    mapping.setdefault(key, href)
            self.post({"t": "cats", "map": mapping})
        self.run(work)

    def _cat_match(self, genre):
        if genre in GENRE_HREFS:
            return GENRE_HREFS[genre]
        g = genre.lower()
        for name, href in self._cat_map.items():
            if name == g:
                return href
        for name, href in self._cat_map.items():
            if g in name:
                return href
        return None

    def do_category_page(self, page):
        self._page = page
        self._view_nav = "home"
        fmt = self._search_format
        ext_q = f"&extensions%5B%5D={fmt}" if fmt != "all" else ""
        base = (f"https://{self.session.domain}{self._cat_href}"
                f"?languages%5B%5D=english{ext_q}")
        url = base if page <= 1 else f"{base}&page={page}"
        self.set_status(f"Loading {self._genre} books...")
        self._render_home_loading(f"Loading {self._genre} books…")

        def work():
            html = self.get_page(url)
            books = parse_search_cards(
                html, ext_filter=None if fmt == "all" else fmt)
            m = re.search(r"pagesTotal:\s*(\d+)", html)
            total = int(m.group(1)) if m else (
                page + 1 if len(books) >= 40 else page)
            self.post({"t": "search", "books": books, "page": page,
                       "pages_total": total, "query": self._genre,
                       "title": f"{self._genre} — popular books"})
            if page < total:
                try:
                    self.get_page(f"{base}&page={page + 1}")
                except Exception:
                    pass
        self.run(work)

    def page_prev(self):
        if self._cat_href:
            if self._page > 1:
                self.do_category_page(self._page - 1)
        elif self._query and self._page > 1:
            self.do_search(self._page - 1)

    def page_next(self):
        if self._cat_href:
            if self._page < self._pages_total:
                self.do_category_page(self._page + 1)
        elif self._query and self._page < self._pages_total:
            self.do_search(self._page + 1)

    def _search_author(self, author):
        name = author.split(",")[0].strip() if "," in author else author
        self._clear_search_placeholder()
        self.search_entry.delete(0, "end")
        self.search_entry.insert(0, name)
        self.do_search(1)

    def _find_english_edition(self, title, author=""):
        """Search Z-Library for an English edition (preferring EPUB) when a
        book link from Popular/Recommendations resolves to another language.
        Fetches candidate pages in parallel for fast switching."""
        q = f"{title} {author}".strip() if author else title.strip()
        if not q:
            return None, None
        url = (f"https://{self.session.domain}/s/?q="
               + urllib.parse.quote(q)
               + "&languages%5B%5D=english")
        try:
            page_html = self.get_page(url)
        except Exception:
            return None, None
        candidates = parse_search_cards(page_html)
        if not candidates:
            return None, None
        t_low = title.strip().lower()

        def score(c):
            ct = (c.get("title") or "").strip().lower()
            exact = 2 if ct == t_low else (
                1 if t_low in ct or ct in t_low else 0)
            epub = 1 if (c.get("extension") or "").lower() == "epub" else 0
            return (exact, epub)

        candidates.sort(key=score, reverse=True)
        top = candidates[:4]

        def fetch_cand(cand):
            href = cand.get("href", "")
            curl = href if href.startswith("http") else \
                f"https://{self.session.domain}{href}"
            try:
                chtml = self.get_page(curl)
                cinfo = parse_book_page(chtml, cand)
                if _is_english_lang(cinfo.get("language")):
                    cinfo["href"] = href
                    return cinfo, cand
            except Exception:
                pass
            return None

        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
            results = list(ex.map(fetch_cand, top))
        for res in results:
            if res:
                return res
        return None, None

    def open_detail(self, book):
        """Open the Detail view using Open Library API by default for rich
        metadata (description, publisher, ISBN, year, pages) so browsing books
        does not trigger Z-Library rate limits."""
        self._detail_seq += 1
        seq = self._detail_seq
        self._detail_back = self._view_nav or "home"
        self.show_view("detail")
        self._render_detail_loading(book)
        self.set_status("Loading book details...")

        def work():
            info = {
                "title": book.get("title", ""),
                "author": book.get("author", ""),
                "description": "",
                "publisher": "",
                "isbn": "",
                "year": book.get("year", ""),
                "language": book.get("language", "") or "English",
                "pages": "",
                "cover": book.get("cover", ""),
                "formats": [],
                "related": [],
                "href": book.get("href", ""),
            }
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
                f_ol = ex.submit(
                    fetch_openlibrary_meta, info, info["title"],
                    info["author"], not bool(info["cover"]))
                f_gr = ex.submit(
                    fetch_goodreads_rating, info["title"], info["author"])
                f_ol.result()
                gr_avg, gr_cnt = f_gr.result()
            if not info.get("description"):
                fetch_google_books_meta(info, info["title"], info["author"])
            if not info.get("description") and info.get("href"):
                try:
                    href = info["href"]
                    zurl = (href if href.startswith("http")
                            else f"https://{self.session.domain}{href}")
                    zinfo = parse_book_page(self.get_page(zurl), book)
                    for k in ("description", "publisher", "isbn", "pages", "year"):
                        if not info.get(k) and zinfo.get(k):
                            info[k] = zinfo[k]
                    if not info.get("related") and zinfo.get("related"):
                        info["related"] = zinfo["related"]
                except Exception:
                    pass
            if gr_avg:
                info["gr_rating"] = gr_avg
                info["gr_count"] = gr_cnt
            if seq != self._detail_seq:
                return
            self.post({"t": "status", "color": FG2, "text": "Ready."})
            self.post({"t": "detail", "info": info, "book": book,
                       "seq": seq})
        self.run(work)

    def _rerender_current(self):
        if self._view == "home":
            self._render_grid(self._home_grid, self._home_books, "search")
        elif self._view == "library":
            self._render_local(self._local)
        elif self._view == "device":
            self._render_device_grid()

    # ------------------------------------------------------------ downloads

    def _download_worker(self, book, fmt, copy_to_device=None, info=None):
        """Shared background download worker; optionally copies the finished
        file straight onto a connected Kobo/Kindle while updating the
        always-visible sidebar transfer indicator."""
        title = (info or {}).get("title") or book.get("title") or "book"
        total = parse_size(fmt.get("size"))
        out = self.downloads_dir
        os.makedirs(out, exist_ok=True)
        jid = self._xfer_start(
            title, f"Downloading ({fmt['extension'].upper()})…")
        tmp = os.path.join(
            out, f".zlib_tmp_{os.getpid()}_{jid}.{fmt['extension']}")
        self.post({"t": "status", "color": FG2,
                   "text": f"Downloading '{title}' ({fmt['extension'].upper()})..."})
        try:
            dl_url = f"https://{self.session.domain}{fmt['dl']}"
            with open(tmp, "wb") as fh:
                n, final_url = stream_fetch(
                    self.session, dl_url, fh,
                    lambda d, t: self._xfer_update(jid, title, d, t or total))
            # Verify the server actually sent a book file and not an HTML
            # error / daily-limit / login page saved with an .epub extension.
            ext_low = (fmt.get("extension") or "").lower()
            with open(tmp, "rb") as chk:
                head = chk.read(65536)
            head_low = head.lstrip().lower()
            is_html_resp = (head_low.startswith(b"<!doctype")
                            or head_low.startswith(b"<html")
                            or b"<title>" in head_low[:4096])
            bad_epub = (ext_low in ("epub", "cbz")
                        and (not head.startswith(b"PK")
                             or not zipfile.is_zipfile(tmp)))
            if is_html_resp or bad_epub:
                # Automatic LibGen fallback when Z-Library hits its daily limit
                if ext_low == "epub":
                    self._xfer_update(jid, title, 0, 0,
                                      label="Z-Lib limit — trying LibGen…")
                    self.post({
                        "t": "status", "color": FG2,
                        "text": f"Z-Library limit hit — trying LibGen for '{title}'…"})
                    lg_hits = libgen_find_epubs(
                        title,
                        (info or {}).get("author") or book.get("author") or "",
                        (info or {}).get("isbn") or "")
                    for lg_mirror, lg_md5, _ in lg_hits:
                        try:
                            with open(tmp, "wb") as fh:
                                n, final_url = libgen_stream_download(
                                    lg_mirror, lg_md5, fh,
                                    lambda d, t: self._xfer_update(
                                        jid, title, d, t,
                                        label=f"LibGen · {fmt_size(d)}"))
                            with open(tmp, "rb") as chk2:
                                if chk2.read(2) == b"PK" and zipfile.is_zipfile(tmp):
                                    is_html_resp = False
                                    bad_epub = False
                                    break
                        except Exception:
                            continue
                if is_html_resp or bad_epub:
                    if b"daily limit" in head_low or b"more than 5 downloads" in head_low:
                        raise RuntimeError(
                            "Z-Library daily limit reached (5/day per IP) and "
                            "no LibGen EPUB fallback found.")
                    if b"sign in" in head_low or b"login" in head_low:
                        raise RuntimeError(
                            "Z-Library requested a login or hit the daily limit "
                            "on this mirror.")
                    raise RuntimeError(
                        f"Mirror returned a webpage instead of a valid "
                        f"{ext_low.upper()} — try switching mirrors in Settings.")
            qs = urllib.parse.parse_qs(
                urllib.parse.urlparse(final_url).query)
            name = (qs.get("filename") or [None])[0]
            if name:
                stem, ext = os.path.splitext(name)
                stem = re.sub(r"\s*\([^)]*(?:z-lib|1lib)[^)]*\)\s*$",
                              "", stem).strip()
                name = (stem or os.path.basename(name)) + ext
            if not name:
                name = sanitize_filename(title) + \
                    "." + fmt["extension"].lower()
            path = os.path.join(out, os.path.basename(name))
            os.replace(tmp, path)
            if copy_to_device is not None:
                device, dev_idx = copy_to_device
                self._usb_begin()
                try:
                    self._xfer_update(
                        jid, title, n, n,
                        label=f"Sending to {device['kind'].title()}…")
                    self._copy_book_to_device(
                        path, device, dev_idx, title=title,
                        author=(info or {}).get("author") or book.get("author", ""))
                finally:
                    self._usb_end()
                self._xfer_done(jid)
                dname = device["kind"].title()
                self.post({"t": "status", "color": FG,
                           "text": f"Sent '{title}' to {dname}."})
                self.post({"t": "toast",
                           "text": f"✓  Sent “{title}” to {dname}"})
                self.refresh_local()
                self.refresh_device_books(dev_idx)
            else:
                if self.calibre_auto_add and self.calibre_dir:
                    self._xfer_update(jid, title, n, n,
                                      label="Adding to Calibre…")
                    meta = {
                        "path": path,
                        "title": (info or {}).get("title") or book.get("title") or "",
                        "author": (info or {}).get("author") or book.get("author") or "",
                        "publisher": (info or {}).get("publisher") or "",
                        "isbn": (info or {}).get("isbn") or "",
                        "year": (info or {}).get("year") or book.get("year") or "",
                        "description": (info or {}).get("description") or "",
                        "cover": (info or {}).get("cover") or book.get("cover") or "",
                    }
                    ok, cmsg, synced = add_books_to_calibre(
                        [path], self.calibre_dir, meta_map={path: meta})
                    if ok and synced:
                        self._mark_calibre_synced(synced)
                    self._xfer_done(jid)
                    self.post({
                        "t": "status",
                        "color": FG if ok else RED,
                        "text": (f"Saved '{os.path.basename(path)}' "
                                 f"({fmt_size(n)}) — {cmsg}"),
                    })
                else:
                    self._xfer_done(jid)
                    self.post({"t": "status", "color": FG,
                               "text": f"Saved '{os.path.basename(path)}' "
                                       f"({fmt_size(n)})"})
                self.refresh_local()
        except Exception as e:
            self._xfer_done(jid)
            try:
                os.remove(tmp)
            except OSError:
                pass
            self.post({"t": "error", "text": f"Download failed: {e}"})

    def download(self, book, fmt, info=None):
        self.run(lambda: self._download_worker(book, fmt, None, info=info))

    def download_smart(self, book, info=None, copy_to_device=None):
        """Unified EPUB download: tries Z-Library first and seamlessly falls
        back to LibGen if Z-Library is rate-limited, blocked, or fails."""
        title = (info or {}).get("title") or book.get("title") or "book"
        href = book.get("href") or (info or {}).get("href") or ""

        def work():
            # 1. Try Z-Library if we have a book page href
            if href:
                try:
                    url = href if href.startswith("http") else \
                        f"https://{self.session.domain}{href}"
                    page_html = self.get_page(url)
                    zinfo = parse_book_page(page_html, book)
                    fmts = zinfo.get("formats") or []
                    chosen = next(
                        (f for f in fmts
                         if (f.get("extension") or "").lower() == "epub"),
                        fmts[0] if fmts else None)
                    if chosen:
                        merged = dict(info or {})
                        for k, v in zinfo.items():
                            if v and not merged.get(k):
                                merged[k] = v
                        # _download_worker already falls back to LibGen if
                        # Z-Library hits the 5/day IP limit on /dl/...
                        self._download_worker(
                            book, chosen, copy_to_device, info=merged)
                        return
                except Exception:
                    pass
            # 2. Fallback to LibGen when Z-Library is blocked/unavailable
            self._download_libgen_sync(
                book, info=info, copy_to_device=copy_to_device)

        self.run(work)

    def _download_libgen_sync(self, book, info=None, copy_to_device=None):
        """Synchronous worker body for LibGen EPUB download."""
        title = (info or {}).get("title") or book.get("title") or "book"
        author = (info or {}).get("author") or book.get("author") or ""
        isbn = (info or {}).get("isbn") or ""
        out = self.downloads_dir
        os.makedirs(out, exist_ok=True)
        jid = self._xfer_start(title, "Searching LibGen…")
        tmp = os.path.join(out, f".zlib_tmp_{os.getpid()}_{jid}.epub")
        self.post({"t": "status", "color": FG2,
                   "text": f"Downloading '{title}'…"})
        try:
            lg_hits = libgen_find_epubs(title, author, isbn)
            if not lg_hits:
                raise RuntimeError(
                    f"No HTTPS English EPUB found for '{title}'.")
            last_err = None
            n = 0
            ok_dl = False
            for mirror, md5, _ in lg_hits:
                try:
                    with open(tmp, "wb") as fh:
                        n, _ = libgen_stream_download(
                            mirror, md5, fh,
                            lambda d, t: self._xfer_update(
                                jid, title, d, t,
                                label=f"Downloading · {fmt_size(d)}"))
                    with open(tmp, "rb") as chk:
                        if chk.read(2) == b"PK" and zipfile.is_zipfile(tmp):
                            ok_dl = True
                            break
                        last_err = RuntimeError(
                            "Download from LibGen was incomplete or corrupted — "
                            "please try again.")
                except Exception as ex:
                    last_err = ex
                    continue
            if not ok_dl:
                raise last_err or RuntimeError(
                    f"No HTTPS English EPUB download succeeded for '{title}'.")
            name = sanitize_filename(
                f"{title} - {author}" if author else title) + ".epub"
            path = os.path.join(out, name)
            os.replace(tmp, path)
            if copy_to_device is not None:
                device, dev_idx = copy_to_device
                self._usb_begin()
                try:
                    self._xfer_update(
                        jid, title, n, n,
                        label=f"Sending to {device['kind'].title()}…")
                    self._copy_book_to_device(
                        path, device, dev_idx, title=title,
                        author=(info or {}).get("author") or book.get("author", ""))
                finally:
                    self._usb_end()
                self._xfer_done(jid)
                dname = device["kind"].title()
                self.post({
                    "t": "status", "color": FG,
                    "text": f"Sent '{title}' to {dname}."})
                self.post({"t": "toast",
                           "text": f"✓  Sent “{title}” to {dname}"})
                self.refresh_local()
                self.refresh_device_books(dev_idx)
                return
            if self.calibre_auto_add and self.calibre_dir:
                self._xfer_update(jid, title, n, n,
                                  label="Adding to Calibre…")
                meta = {
                    "path": path,
                    "title": title,
                    "author": author,
                    "publisher": (info or {}).get("publisher") or "",
                    "isbn": isbn,
                    "year": (info or {}).get("year") or book.get("year") or "",
                    "description": (info or {}).get("description") or "",
                    "cover": (info or {}).get("cover") or book.get("cover") or "",
                }
                ok, cmsg, synced = add_books_to_calibre(
                    [path], self.calibre_dir, meta_map={path: meta})
                if ok and synced:
                    self._mark_calibre_synced(synced)
                self._xfer_done(jid)
                self.post({
                    "t": "status", "color": FG if ok else RED,
                    "text": f"Saved '{name}' ({fmt_size(n)}) — {cmsg}",
                })
            else:
                self._xfer_done(jid)
                self.post({
                    "t": "status", "color": FG,
                    "text": f"Saved '{name}' ({fmt_size(n)})",
                })
            self.refresh_local()
        except Exception as e:
            self._xfer_done(jid)
            try:
                os.remove(tmp)
            except OSError:
                pass
            self.post({"t": "error", "text": f"Download failed: {e}"})

    def download_libgen(self, book, info=None, copy_to_device=None):
        self.run(lambda: self._download_libgen_sync(
            book, info=info, copy_to_device=copy_to_device))

    def add_to_device(self, book, info):
        """Download EPUB (Z-Library first, LibGen fallback) and copy straight
        to the connected Kobo/Kindle."""
        if not self._devices:
            self.set_status("No device connected.", FG2)
            return
        device = self._devices[self._dev_sel]
        dev_idx = self._dev_sel
        self.download_smart(book, info, copy_to_device=(device, dev_idx))

    def copy_device_to_library(self, entry):
        """Add a book from the connected e-reader into the local Library.
        Unencrypted .kfx files are converted directly to clean .epub in pure
        Python (no Calibre needed)."""
        src = entry.get("path") or ""
        if not src or not os.path.isfile(src):
            self.set_status("Book file not found on device.", RED)
            return
        title = entry.get("title") or os.path.basename(src)
        author = entry.get("author") or ""
        ext = os.path.splitext(src)[1].lower()
        jid = self._xfer_start(title, "Adding to Library…")
        self.set_status(f"Adding '{title}' to Library…")

        def work():
            self._usb_begin()
            dest = None
            try:
                out = self.downloads_dir
                os.makedirs(out, exist_ok=True)
                clean_name = sanitize_filename(
                    f"{title} - {author}" if author else title) + ".epub"
                custom_cov = get_custom_cover(src, entry.get("size"))

                if ext == ".kfx":
                    self._xfer_update(jid, title, 1, 2,
                                      label="Converting KFX to EPUB…")
                    dest = os.path.join(out, clean_name)
                    kfx_to_epub(src, dest, title=title, author=author,
                                cover_bytes=custom_cov)
                elif _is_kepub_path(src):
                    self._xfer_update(jid, title, 1, 2,
                                      label="Converting KEPUB to EPUB…")
                    dest = os.path.join(out, _kepub_stem(src) + ".epub")
                    kepub_to_epub(src, dest, cover_bytes=custom_cov)
                    if custom_cov and os.path.isfile(dest):
                        set_custom_cover(dest, os.path.getsize(dest), custom_cov)
                else:
                    dest = os.path.join(out, os.path.basename(src))
                    if os.path.abspath(src) != os.path.abspath(dest):
                        shutil.copyfile(src, dest)
                    if custom_cov and os.path.isfile(dest):
                        set_custom_cover(dest, os.path.getsize(dest), custom_cov)
            except Exception as e:
                self._xfer_done(jid)
                self.post({"t": "error", "text": f"Add to Library failed: {e}"})
                return
            finally:
                self._usb_end()

            try:
                if self.calibre_auto_add and self.calibre_dir:
                    self._xfer_update(jid, title, 1, 1,
                                      label="Adding to Calibre…")
                    meta = {
                        "path": dest,
                        "title": title,
                        "author": author,
                    }
                    ok, cmsg, synced = add_books_to_calibre(
                        [dest], self.calibre_dir, meta_map={dest: meta})
                    if ok and synced:
                        self._mark_calibre_synced(synced)
                    self._xfer_done(jid)
                    self.post({
                        "t": "status", "color": FG if ok else RED,
                        "text": f"Added '{title}' to Library — {cmsg}",
                    })
                else:
                    self._xfer_done(jid)
                    fmt_tag = " (converted to EPUB)" if ext == ".kfx" else ""
                    self.post({
                        "t": "status", "color": FG,
                        "text": f"Added '{title}' to Library{fmt_tag}.",
                    })
                self.post({"t": "toast",
                           "text": f"✓  Added “{title}” to Library"})
                self.refresh_local()
            except Exception as e:
                self._xfer_done(jid)
                self.post({"t": "error", "text": f"Add to Library failed: {e}"})

        self.run(work)

    def _add_kindle_send_controls(self, parent, on_send, bg=None, height=34):
        """Render a themed Send to Kindle pill (or SplitPill 'Send to Kindle | ▾'
        where clicking anywhere opens the curved recipient menu when 2+
        Kindle recipients are configured)."""
        pbg = BG if bg is None else bg
        try:
            cfg = zlib_anon.load_kindle_config() if zlib_anon else {}
        except Exception:
            cfg = {}
        recs, default_em = self._kindle_recipients(cfg)
        if not recs:
            Pill(parent, "Email to Kindle (setup…)",
                 self._open_kindle_config_dialog,
                 kind="secondary", height=height, bg=pbg).cv.pack(
                     side="left", padx=(0, px(8)))
            return
        def_rec = next(
            (r for r in recs if r["email"].lower() == default_em.lower()),
            recs[0])
        if len(recs) == 1:
            Pill(parent, "Email to My Kindle",
                 lambda e=def_rec["email"]: on_send(e, "My"),
                 kind="secondary", height=height, bg=pbg).cv.pack(
                     side="left", padx=(0, px(8)))
            return

        # Put default recipient first ("Email to My Kindle"), then others
        ordered = [def_rec] + [
            r for r in recs
            if r["email"].lower() != def_rec["email"].lower()
        ]

        def open_picker(anchor_cv):
            items = []
            for i, r in enumerate(ordered):
                if i == 0:
                    disp = "Email to My Kindle"
                    send_nm = "My"
                else:
                    disp = f"Email to {self._kindle_display_name(r['name'])}"
                    send_nm = r["name"]
                items.append((
                    disp,
                    lambda e=r["email"], n=send_nm: on_send(e, n),
                    False,
                ))
            ax = anchor_cv.winfo_rootx()
            ay = anchor_cv.winfo_rooty() + anchor_cv.winfo_height() + px(4)
            self._show_curved_menu("Email to Kindle", items, x=ax, y=ay)

        sp = SplitPill(
            parent, "Email to Kindle",
            lambda: open_picker(sp.cv),
            open_picker, height=height, bg=pbg)
        sp.cv.pack(side="left", padx=(0, px(8)))

    def send_email(self, book, recipient_email=None, recipient_name=None):
        title = book.get("title") or "book"
        author = book.get("author") or ""
        who = (self._kindle_display_name(recipient_name)
               if recipient_name else (recipient_email or "Kindle"))
        self.set_status(f"Sending '{title}' to {who}...")

        def work():
            try:
                res = zlib_anon.send_english_epub(
                    self.session, book["href"], kindle_email=recipient_email)
                self.post({"t": "status", "color": FG,
                           "text": f"Sent '{res['title']}' to {who}"})
                self.post({"t": "toast",
                           "text": f"✓  Emailed “{res['title']}” to {who}"})
                return
            except Exception as first_err:
                # Fallback: grab EPUB via LibGen and email directly via SMTP
                lg = libgen_find_epub(title, author)
                if not lg:
                    self.post({"t": "error",
                               "text": f"Email send failed: {first_err}"})
                    return
                try:
                    mirror, md5, _ = lg
                    buf = io.BytesIO()
                    libgen_stream_download(
                        mirror, md5, buf, lambda _d, _t: None)
                    data = buf.getvalue()
                    if not data.startswith(b"PK"):
                        raise RuntimeError("LibGen returned invalid EPUB")
                    cfg = zlib_anon.load_kindle_config()
                    if recipient_email:
                        cfg["kindle_email"] = recipient_email
                    fname = sanitize_filename(title) + ".epub"
                    zlib_anon.smtp_send(cfg, fname, data, title)
                    self.post({"t": "status", "color": FG,
                               "text": f"Sent '{title}' to {who}"})
                    self.post({"t": "toast",
                               "text": f"✓  Emailed “{title}” to {who}"})
                except Exception as e2:
                    self.post({"t": "error",
                               "text": f"Email send failed: {e2}"})
        self.run(work)

    def send_local_email(self, entry, recipient_email=None, recipient_name=None):
        """Email an already-downloaded local EPUB straight to a Kindle."""
        path = entry.get("path") or ""
        title = entry.get("title") or os.path.basename(path)
        who = recipient_name or recipient_email or "Kindle"
        self.set_status(f"Sending '{title}' to {who}...")

        def work():
            try:
                cfg = zlib_anon.load_kindle_config()
                if recipient_email:
                    cfg["kindle_email"] = recipient_email
                custom_cov = get_custom_cover(path, entry.get("size"))
                if custom_cov and path.lower().endswith(".epub"):
                    data = epub_with_cover(path, custom_cov)
                else:
                    with open(path, "rb") as f:
                        data = f.read()
                zlib_anon.smtp_send(cfg, os.path.basename(path), data, title)
                self.post({"t": "status", "color": FG,
                           "text": f"Sent '{title}' to {who}"})
                self.post({"t": "toast",
                           "text": f"✓  Emailed “{title}” to {who}"})
            except Exception as e:
                self.post({"t": "error", "text": f"Email send failed: {e}"})
        self.run(work)

    # ------------------------------------------------------------ library

    def refresh_local(self):
        target = self.downloads_dir

        def work():
            os.makedirs(target, exist_ok=True)
            books, _ = list_books(target)
            self.post({"t": "local", "books": books})
        self.run(work)

    def _close_sub_menu(self):
        job = getattr(self, "_card_subpop_hover_job", None)
        if job is not None:
            try:
                self.root.after_cancel(job)
            except tk.TclError:
                pass
            self._card_subpop_hover_job = None
        sub = getattr(self, "_card_subpop", None)
        if sub is not None:
            try:
                sub.destroy()
            except tk.TclError:
                pass
            self._card_subpop = None

    def _close_card_menu(self):
        self._close_sub_menu()
        job = getattr(self, "_card_pop_hover_job", None)
        if job is not None:
            try:
                self.root.after_cancel(job)
            except tk.TclError:
                pass
            self._card_pop_hover_job = None
        pop = getattr(self, "_card_pop", None)
        if pop is not None:
            try:
                pop.destroy()
            except tk.TclError:
                pass
            self._card_pop = None
        _clear_active_hover()

    @staticmethod
    def _mac_objc_ctx():
        """Load libobjc + AppKit helpers for native macOS window rounding."""
        import ctypes
        ctypes.cdll.LoadLibrary(
            "/System/Library/Frameworks/AppKit.framework/AppKit")
        objc = ctypes.cdll.LoadLibrary("/usr/lib/libobjc.dylib")
        objc.objc_getClass.restype = ctypes.c_void_p
        objc.objc_getClass.argtypes = [ctypes.c_char_p]
        objc.sel_registerName.restype = ctypes.c_void_p
        objc.sel_registerName.argtypes = [ctypes.c_char_p]
        send_addr = ctypes.cast(objc.objc_msgSend, ctypes.c_void_p).value

        def call(restype, argtypes, target, sel_name, *args):
            fn = ctypes.CFUNCTYPE(
                restype, ctypes.c_void_p, ctypes.c_void_p, *argtypes)(send_addr)
            return fn(target, objc.sel_registerName(sel_name), *args)

        return ctypes, objc, call

    def _mac_nswindow_ptrs(self):
        """Return the set of current NSWindow pointers for matching a new Toplevel."""
        if sys.platform != "darwin":
            return set()
        try:
            ctypes, objc, call = self._mac_objc_ctx()
            app = call(ctypes.c_void_p, [], objc.objc_getClass(b"NSApplication"),
                       b"sharedApplication")
            wins = call(ctypes.c_void_p, [], app, b"windows")
            if not wins:
                return set()
            n = call(ctypes.c_size_t, [], wins, b"count")
            return {
                call(ctypes.c_void_p, [ctypes.c_size_t], wins,
                     b"objectAtIndex:", i)
                for i in range(n)
            }
        except Exception:
            return set()

    def _mac_round_toplevel(self, title_tag, before_ptrs, radius, border_hex):
        """Clip a borderless macOS Tk Toplevel to native rounded corners with
        true transparency outside the radius, a crisp Retina border, and a
        native Cocoa drop shadow (no BG square and no systemTransparent bug)."""
        if sys.platform != "darwin":
            return False
        try:
            ctypes, objc, call = self._mac_objc_ctx()
            app = call(ctypes.c_void_p, [], objc.objc_getClass(b"NSApplication"),
                       b"sharedApplication")
            wins = call(ctypes.c_void_p, [], app, b"windows")
            if not wins:
                return False
            n = call(ctypes.c_size_t, [], wins, b"count")
            target = None
            new_match = None
            for i in range(n):
                w = call(ctypes.c_void_p, [ctypes.c_size_t], wins,
                         b"objectAtIndex:", i)
                if not w:
                    continue
                if w not in before_ptrs:
                    new_match = w
                ns_t = call(ctypes.c_void_p, [], w, b"title")
                if ns_t:
                    c_t = call(ctypes.c_char_p, [], ns_t, b"UTF8String")
                    if c_t and c_t.decode("utf-8", "ignore") == title_tag:
                        target = w
                        break
            target = target or new_match
            if not target:
                return False

            ns_color = objc.objc_getClass(b"NSColor")
            clear = call(ctypes.c_void_p, [], ns_color, b"clearColor")
            call(None, [ctypes.c_bool], target, b"setOpaque:", False)
            call(None, [ctypes.c_void_p], target, b"setBackgroundColor:", clear)
            call(None, [ctypes.c_bool], target, b"setHasShadow:", True)
            call(None, [ctypes.c_bool], target,
                 b"setAcceptsMouseMovedEvents:", True)

            view = call(ctypes.c_void_p, [], target, b"contentView")
            if view:
                call(None, [ctypes.c_bool], view, b"setWantsLayer:", True)
                layer = call(ctypes.c_void_p, [], view, b"layer")
                if layer:
                    call(None, [ctypes.c_double], layer,
                         b"setCornerRadius:", float(radius))
                    call(None, [ctypes.c_bool], layer,
                         b"setMasksToBounds:", True)
                    r, g, b = ImageColor.getrgb(border_hex)
                    bcol = call(
                        ctypes.c_void_p,
                        [ctypes.c_double, ctypes.c_double,
                         ctypes.c_double, ctypes.c_double],
                        ns_color,
                        b"colorWithSRGBRed:green:blue:alpha:",
                        r / 255.0, g / 255.0, b / 255.0, 1.0)
                    cg_col = call(ctypes.c_void_p, [], bcol, b"CGColor")
                    call(None, [ctypes.c_double], layer,
                         b"setBorderWidth:", 1.0)
                    call(None, [ctypes.c_void_p], layer,
                         b"setBorderColor:", cg_col)
            call(None, [], target, b"invalidateShadow")
            return True
        except Exception:
            return False

    def _popup_surface_photo(self, w, h, radius, shadow_pad=0, chroma=None,
                             bg_fill=None):
        """Anti-aliased curved popover surface that renders identically on
        Windows (chroma-key transparency, zero fringe) and macOS (composited
        in-window rounded card surface, zero Toplevel transparency issues)."""
        s = 4
        img = Image.new("RGBA", (w * s, h * s), (0, 0, 0, 0))
        d = ImageDraw.Draw(img)
        fc = ImageColor.getrgb(CARD) + (255,)
        oc = ImageColor.getrgb(CARD_BORDER) + (255,)
        p = shadow_pad * s
        ins = max(1, s // 2)
        d.rounded_rectangle(
            [p + ins, p + ins, (w - shadow_pad) * s - 1 - ins,
             (h - shadow_pad) * s - 1 - ins],
            radius=max(0, radius * s - ins),
            fill=fc, outline=oc, width=max(1, int(round(1.2 * s))))
        out = img.resize((w, h), Image.LANCZOS)

        if bg_fill is not None:
            # In-window overlay (macOS): composite anti-aliased rounded CARD
            # cleanly onto bg_fill so corners are visibly rounded & crisp.
            base = Image.new("RGBA", (w, h), ImageColor.getrgb(bg_fill) + (255,))
            out = Image.alpha_composite(base, out)
        elif shadow_pad > 0 and chroma is None:
            # Soft shadow behind box when transparent window is active
            sh = Image.new("RGBA", (w, h), (0, 0, 0, 0))
            sd = ImageDraw.Draw(sh)
            sr, sg, sb = ImageColor.getrgb(SHADOW)
            sd.rounded_rectangle(
                [shadow_pad, shadow_pad + px(2),
                 w - 1 - shadow_pad, h - 1 - shadow_pad + px(2)],
                radius=radius, fill=(sr, sg, sb, min(110, SHADOW_ALPHA * 2)))
            sh = sh.filter(ImageFilter.GaussianBlur(radius=px(4)))
            out = Image.alpha_composite(sh, out)
        elif chroma is not None:
            # Windows -transparentcolor: composite semi-transparent edge pixels
            # onto CARD_BORDER so there is zero chroma fringe, and map only
            # exterior pixels to exact chroma key.
            cr, cg, cb = ImageColor.getrgb(chroma)
            br, bg_c, bb = ImageColor.getrgb(CARD_BORDER)
            pxs = out.load()
            for yy in range(h):
                for xx in range(w):
                    r, g, b, a = pxs[xx, yy]
                    if a < 80:
                        pxs[xx, yy] = (cr, cg, cb, 255)
                    elif a < 255:
                        inv = 255 - a
                        pxs[xx, yy] = (
                            (r * a + br * inv) // 255,
                            (g * a + bg_c * inv) // 255,
                            (b * a + bb * inv) // 255,
                            255,
                        )
        return ImageTk.PhotoImage(out)

    def _show_curved_menu(self, title, items, x=None, y=None, is_sub=False,
                          parent_x=None, parent_w=0):
        """Reusable curved cross-platform popover menu (supports side-by-side
        cascading submenus when an item's command is a list of sub-items)."""
        if is_sub:
            self._close_sub_menu()
        else:
            self._close_card_menu()
        title = trunc(title or "", 30)
        f_title = tkfont.nametofont("zf9b")
        f_item = tkfont.nametofont("zf10")
        pad_x = px(14)
        inset_x = px(6)
        row_h = px(34)
        head_h = px(34) if title else px(6)
        sep_h = px(9)
        pad_b = px(6)

        text_w = max(([f_title.measure(title)] if title else [0]) + [
            f_item.measure(lbl) for lbl, _, _ in items if lbl is not None
        ])
        box_w = max(px(210 if is_sub else 216), text_w + 2 * pad_x + px(14))
        box_h = (head_h + 1 + px(4) if title else px(6)) + pad_b
        for lbl, _, _ in items:
            box_h += sep_h if lbl is None else row_h

        # On macOS, use a borderless Toplevel clipped natively via NSWindow/
        # CALayer (true transparent rounded corners + native drop shadow +
        # opaque CARD fill, avoiding both systemTransparent see-through bugs
        # and the solid BG square behind rounded overlay Canvas corners).
        is_mac = (sys.platform == "darwin")
        chroma = None
        sh_pad = 0
        mac_tag = ""
        mac_before = self._mac_nswindow_ptrs() if is_mac else set()
        pop = tk.Toplevel(self.root)
        if is_mac:
            mac_tag = f"__zlib_pop_{id(pop)}"
            try:
                pop.title(mac_tag)
            except tk.TclError:
                pass
        pop.overrideredirect(True)
        try:
            pop.attributes("-topmost", True)
        except tk.TclError:
            pass
        if is_sub:
            self._card_subpop = pop
        else:
            self._card_pop = pop
        canvas_bg = CARD
        if sys.platform == "win32":
            try:
                chroma = "#010203"
                pop.wm_attributes("-transparentcolor", chroma)
                canvas_bg = chroma
            except tk.TclError:
                chroma = None
        pop.configure(bg=canvas_bg)
        pw = box_w + 2 * sh_pad
        ph = box_h + 2 * sh_pad
        cv = tk.Canvas(pop, width=pw, height=ph, bg=canvas_bg,
                       highlightthickness=0, bd=0)
        cv.pack(fill="both", expand=True)
        if not is_mac:
            bg_img = self._popup_surface_photo(
                pw, ph, radius=px(12), shadow_pad=sh_pad, chroma=chroma)
            cv._bg_img = bg_img
            cv.create_image(0, 0, image=bg_img, anchor="nw")

        ox, oy = sh_pad, sh_pad
        if title:
            cv.create_text(ox + pad_x, oy + head_h // 2 + px(1), text=title,
                           fill=FG3, font="zf9b", anchor="w")
            div_y = oy + head_h
            cv.create_line(ox + px(10), div_y, ox + box_w - px(10), div_y,
                           fill=BORDER, width=1)
            y_cur = div_y + px(5)
        else:
            y_cur = oy + px(6)

        pill_w = box_w - 2 * inset_x
        pill_h = row_h - px(2)
        hov_norm = rounded_photo(pill_w, pill_h, CHIP_HOVER, radius=px(7))
        hov_danger = rounded_photo(pill_w, pill_h, DANGER_BG, radius=px(7))
        cv._hov_imgs = (hov_norm, hov_danger)

        rows = []
        for label, cmd, danger in items:
            if label is None:
                sy = y_cur + sep_h // 2
                cv.create_line(ox + px(10), sy, ox + box_w - px(10), sy,
                               fill=BORDER, width=1)
                y_cur += sep_h
                continue
            fg_norm = RED if danger else FG
            fg_hov = RED if danger else CHIP_HOVER_FG
            bg_id = cv.create_image(ox + inset_x, y_cur + px(1),
                                    image=hov_danger if danger else hov_norm,
                                    anchor="nw", state="hidden")
            txt_id = cv.create_text(ox + pad_x, y_cur + row_h // 2, text=label,
                                    fill=fg_norm, font="zf10", anchor="w")
            rows.append({
                "y0": y_cur, "y1": y_cur + row_h, "bg": bg_id, "txt": txt_id,
                "fg_norm": fg_norm, "fg_hov": fg_hov,
                "danger": danger, "cmd": cmd,
            })
            y_cur += row_h

        sx = (self.root.winfo_pointerx() + 4 if x is None else x) - sh_pad
        sy = (self.root.winfo_pointery() + 4 if y is None else y) - sh_pad
        sw = self.root.winfo_screenwidth()
        sh = self.root.winfo_screenheight()
        px_x, px_y = sx, sy
        if is_sub and parent_x is not None and px_x + pw > sw - 12:
            # Flip submenu to the left side of the parent menu if near edge
            px_x = parent_x - box_w - px(4) - sh_pad
        if px_x + pw > sw - 12:
            px_x = sw - pw - 12
        if px_y + ph > sh - 12:
            px_y = sh - ph - 12
        pop.geometry(f"{pw}x{ph}+{px_x}+{px_y}")

        active_row = [None]
        open_sub_idx = [None]

        def _hit(ex, ey):
            if not (ox + inset_x <= ex <= ox + box_w - inset_x):
                return None
            for i, r in enumerate(rows):
                if r["y0"] <= ey < r["y1"]:
                    return i
            return None

        def _open_row_sub(idx):
            r = rows[idx]
            sub_items = r["cmd"]
            if open_sub_idx[0] == idx and getattr(self, "_card_subpop", None):
                return
            open_sub_idx[0] = idx
            sub_x = px_x + sh_pad + box_w + px(4)
            sub_y = px_y + r["y0"] - px(5)
            self._show_curved_menu(
                "", sub_items, x=sub_x, y=sub_y, is_sub=True,
                parent_x=px_x + sh_pad, parent_w=box_w)

        def _set_active(idx):
            # Keep the parent submenu row highlighted while cursor crosses
            # the margin/gap into the open submenu bubble
            if not is_sub and idx is None and open_sub_idx[0] is not None:
                idx = open_sub_idx[0]
            prev = active_row[0]
            if prev == idx:
                return
            if prev is not None:
                r = rows[prev]
                cv.itemconfig(r["bg"], state="hidden")
                cv.itemconfig(r["txt"], fill=r["fg_norm"], font="zf10")
            active_row[0] = idx
            if idx is not None:
                r = rows[idx]
                cv.configure(cursor="hand2")
                cv.itemconfig(r["bg"], state="normal")
                cv.itemconfig(r["txt"], fill=r["fg_hov"],
                              font="zf10b" if r["danger"] else "zf10")
                if not is_sub:
                    if isinstance(r["cmd"], list):
                        _open_row_sub(idx)
                    elif open_sub_idx[0] is not None:
                        open_sub_idx[0] = None
                        self._close_sub_menu()
            else:
                cv.configure(cursor="")

        def _on_leave(_e):
            # Keep parent row highlighted while cursor is inside open submenu
            if not is_sub and open_sub_idx[0] is not None:
                return
            _set_active(None)

        def _on_click(e):
            idx = _hit(e.x, e.y)
            if idx is not None:
                cmd = rows[idx]["cmd"]
                if isinstance(cmd, list):
                    _open_row_sub(idx)
                    return "break"
                self._close_card_menu()
                cmd()
                return "break"
            return "break"

        cv.bind("<Enter>", lambda e: _set_active(_hit(e.x, e.y)))
        cv.bind("<Motion>", lambda e: _set_active(_hit(e.x, e.y)))
        cv.bind("<Leave>", _on_leave)
        cv.bind("<Button-1>", _on_click)
        pop.update_idletasks()
        pop.lift()
        if is_mac:
            rounded_ok = self._mac_round_toplevel(
                mac_tag, mac_before, radius=px(12), border_hex=CARD_BORDER)
            if not rounded_ok:
                def _retry_mac_round():
                    try:
                        if not pop.winfo_exists():
                            return
                        if not self._mac_round_toplevel(
                                mac_tag, mac_before, radius=px(12),
                                border_hex=CARD_BORDER):
                            cv.create_rectangle(
                                0, 0, pw - 1, ph - 1,
                                outline=CARD_BORDER, width=1)
                    except tk.TclError:
                        pass
                self.root.after(15, _retry_mac_round)
            # Poll cursor lightly while open so hover highlights never stall
            # on borderless non-key macOS Aqua popups.
            hover_attr = "_card_subpop_hover_job" if is_sub else "_card_pop_hover_job"

            def _mac_hover_poll():
                try:
                    if not pop.winfo_exists():
                        return
                    rx = pop.winfo_pointerx() - cv.winfo_rootx()
                    ry = pop.winfo_pointery() - cv.winfo_rooty()
                    if 0 <= rx < pw and 0 <= ry < ph:
                        _set_active(_hit(rx, ry))
                    elif not (not is_sub and open_sub_idx[0] is not None):
                        _set_active(None)
                    setattr(self, hover_attr,
                            self.root.after(30, _mac_hover_poll))
                except tk.TclError:
                    pass

            setattr(self, hover_attr, self.root.after(30, _mac_hover_poll))
            pop.bind("<Escape>", lambda _e: self._close_card_menu())
        else:
            def _check_focus(_e=None):
                def _do():
                    p1 = getattr(self, "_card_pop", None)
                    p2 = getattr(self, "_card_subpop", None)
                    try:
                        fw = self.root.focus_displayof()
                    except Exception:
                        fw = None
                    top = fw.winfo_toplevel() if fw is not None else None
                    if top not in (p1, p2):
                        self._close_card_menu()
                self.root.after(25, _do)

            try:
                pop.focus_force()
            except tk.TclError:
                pass
            pop.bind("<FocusOut>", _check_focus)
            pop.bind("<Escape>", lambda _e: self._close_card_menu())
        if not is_sub:
            self._card_pop_t = time.monotonic()

    def _open_card_menu(self, b, kind):
        """Right-click curved popover menu for Home, Library, & Device books."""
        items = []
        if kind == "search":
            items.append(("Show info",
                          lambda: self.open_detail(b), False))
            dl_ext = (b.get("extension") or "EPUB").upper()
            items.append((f"Download {dl_ext}",
                          lambda: self.download_smart(b), False))
            if self._devices:
                dev = self._devices[self._dev_sel]
                items.append((f"Add to {dev['kind'].title()}",
                              lambda: self.add_to_device(b, {}), False))
            if self.show_kindle_email:
                try:
                    kcfg = zlib_anon.load_kindle_config() if zlib_anon else {}
                except Exception:
                    kcfg = {}
                recs, def_em = self._kindle_recipients(kcfg)
                if recs:
                    def_r = next(
                        (r for r in recs
                         if r["email"].lower() == def_em.lower()), recs[0])
                    if len(recs) == 1:
                        items.append((
                            "Email to My Kindle",
                            lambda e=def_r["email"]:
                                self.send_email(b, e, "My"),
                            False,
                        ))
                    else:
                        others = [
                            r for r in recs
                            if r["email"].lower() != def_r["email"].lower()
                        ]
                        sub_items = [
                            ("Email to My Kindle",
                             lambda e=def_r["email"]:
                                 self.send_email(b, e, "My"),
                             False)
                        ]
                        for r in others:
                            disp = f"Email to {self._kindle_display_name(r['name'])}"
                            sub_items.append((
                                disp,
                                lambda e=r["email"], n=r["name"]:
                                    self.send_email(b, e, n),
                                False,
                            ))
                        items.append(("Email to Kindle ▸", sub_items, False))
                else:
                    items.append(("Email to Kindle (setup…)",
                                  self._open_kindle_config_dialog, False))
        elif kind == "local":
            items.append(("Show info",
                          lambda: self.open_local_info(b, source="local"),
                          False))
            if self._devices:
                dev = self._devices[self._dev_sel]
                items.append((f"Send to {dev['kind'].title()}",
                              lambda: self.send_file(b), False))
            if self.show_kindle_email and (b.get("path") or "").lower().endswith(".epub"):
                try:
                    kcfg = zlib_anon.load_kindle_config() if zlib_anon else {}
                except Exception:
                    kcfg = {}
                recs, def_em = self._kindle_recipients(kcfg)
                if recs:
                    def_r = next(
                        (r for r in recs
                         if r["email"].lower() == def_em.lower()), recs[0])
                    if len(recs) == 1:
                        items.append((
                            "Email to My Kindle",
                            lambda e=def_r["email"]:
                                self.send_local_email(b, e, "My"),
                            False,
                        ))
                    else:
                        others = [
                            r for r in recs
                            if r["email"].lower() != def_r["email"].lower()
                        ]
                        sub_items = [
                            ("Email to My Kindle",
                             lambda e=def_r["email"]:
                                 self.send_local_email(b, e, "My"),
                             False)
                        ]
                        for r in others:
                            disp = f"Email to {self._kindle_display_name(r['name'])}"
                            sub_items.append((
                                disp,
                                lambda e=r["email"], n=r["name"]:
                                    self.send_local_email(b, e, n),
                                False,
                            ))
                        items.append(("Email to Kindle ▸", sub_items, False))
                else:
                    items.append(("Email to Kindle (setup…)",
                                  self._open_kindle_config_dialog, False))
            items.append(("Edit… ▸", [
                ("Edit Title and Author",
                 lambda: self._open_edit_title_dialog(
                     b, source="local", reopen_detail=False),
                 False),
                ("Change Cover",
                 lambda: self._open_cover_picker(
                     b, source="local", reopen_detail=False),
                 False),
            ], False))
            items.append(("Open containing folder",
                          lambda: open_in_file_manager(
                              os.path.dirname(b["path"])), False))
            items.append((None, None, False))
            items.append(("Remove file",
                          lambda: self.remove_local(b), True))
        else:
            items.append(("Show info",
                          lambda: self.open_local_info(b, source="device"),
                          False))
            items.append(("Add to Library",
                          lambda: self.copy_device_to_library(b), False))
            items.append(("Edit… ▸", [
                ("Edit Title and Author",
                 lambda: self._open_edit_title_dialog(
                     b, source="device", reopen_detail=False),
                 False),
                ("Change Cover",
                 lambda: self._open_cover_picker(
                     b, source="device", reopen_detail=False),
                 False),
            ], False))
            items.append((None, None, False))
            items.append(("Remove from device",
                          lambda: self.remove_device(b), True))

        self._show_curved_menu(b.get("title") or "Book", items)

    def open_local_info(self, entry, source="local"):
        """Show the full Detail view for a Library/Device book using
        embedded EPUB metadata + Open Library fallback for descriptions and
        covers."""
        self._detail_seq += 1
        seq = self._detail_seq
        self._detail_back = self._view_nav or (
            "device" if source == "device" else "library")
        book = {
            "title": entry.get("title") or "Untitled",
            "author": entry.get("author") or "",
            "path": entry.get("path") or "",
            "local_source": source,
            "_entry": entry,
        }
        self.show_view("detail")
        self._render_detail_loading(book)
        self.set_status("Loading book info...")

        def work():
            path = entry.get("path") or ""
            info = epub_full_meta(path) if path.lower().endswith(".epub") else {
                "title": "", "author": "", "description": "", "publisher": "",
                "isbn": "", "year": "", "language": "", "pages": "",
                "cover": "", "formats": [], "related": [],
            }
            ovr = get_book_override(path, entry.get("size"))
            if ovr and ovr.get("title"):
                info["title"] = ovr["title"]
            else:
                info["title"] = info["title"] or book["title"]
            if ovr and "author" in ovr:
                info["author"] = ovr["author"].strip(" ;,")
            else:
                info["author"] = (info["author"] or book["author"]).strip(" ;,")

            # Prefer custom user cover -> embedded cover -> Kindle thumbnail ->
            # cached/online Open Library cover (only when no local cover exists)
            local_cover_data = get_custom_cover(path, entry.get("size")) if path else None
            grey_fallback = None
            low_p = path.lower()
            if local_cover_data is None:
                emb = None
                if low_p.endswith(".epub"):
                    emb = epub_cover(path)
                elif low_p.endswith((".mobi", ".azw", ".azw2", ".azw3")):
                    emb = mobi_cover(path)
                elif low_p.endswith(".kfx"):
                    emb = kfx_cover(path)
                if emb and len(emb) > 512:
                    local_cover_data = emb
            if local_cover_data is None and path:
                kt = kindle_thumbnail(path)
                if kt and len(kt) > 512:
                    local_cover_data = kt
            if local_cover_data is not None and _is_greyscale_image(local_cover_data):
                lib_cov = self._cover_loader._find_library_colour_cover(
                    info["title"], info["author"], exclude_path=path)
                if lib_cov:
                    local_cover_data = lib_cov
            if local_cover_data is None:
                lib_cov = self._cover_loader._find_library_colour_cover(
                    info["title"], info["author"], exclude_path=path)
                if lib_cov:
                    local_cover_data = lib_cov
            if local_cover_data is None:
                ck = f"ol:{book['title'].strip().lower()}|{book['author'].strip().lower()}"
                cpath = os.path.join(
                    COVER_CACHE_DIR,
                    hashlib.sha1(ck.encode("utf-8")).hexdigest() + ".img")
                if os.path.exists(cpath):
                    try:
                        with open(cpath, "rb") as f:
                            cdata = f.read()
                        if cdata and len(cdata) > 512:
                            local_cover_data = cdata
                    except OSError:
                        pass

            # Online fallback via Open Library (and Google Books for missing
            # descriptions) — reuses the upgraded shared helpers and runs
            # Goodreads rating lookup in parallel for speed.
            need_cov = local_cover_data is None
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
                f_ol = None
                if (not info.get("description") or not info.get("year")
                        or not info.get("pages") or need_cov):
                    f_ol = ex.submit(
                        fetch_openlibrary_meta, info, info["title"],
                        info["author"], need_cov)
                f_gr = ex.submit(
                    fetch_goodreads_rating, info["title"], info["author"])
                if f_ol is not None:
                    f_ol.result()
                gr_avg, gr_cnt = f_gr.result()
            if not info.get("description"):
                fetch_google_books_meta(info, info["title"], info["author"])
            if gr_avg:
                info["gr_rating"] = gr_avg
                info["gr_count"] = gr_cnt
            if local_cover_data is None and not info.get("cover") and grey_fallback:
                local_cover_data = grey_fallback
            if local_cover_data is not None:
                info["cover"] = ""
            if seq != self._detail_seq:
                return
            self.post({"t": "status", "color": FG2, "text": "Ready."})
            self.post({"t": "detail", "info": info, "book": book, "seq": seq})
            if local_cover_data is not None:
                self.post({"t": "cover",
                           "key": ("detail", "", px(260), px(380)),
                           "data": local_cover_data})
        self.run(work)

    def _open_edit_title_dialog(self, entry, source="local", reopen_detail=False):
        """Modal dialog to edit a local/device book's title & author. Saved
        overrides persist across restarts and are used for display, cover
        lookup, and Open Library / Goodreads info searches."""
        dlg = tk.Toplevel(self.root)
        dlg.title("Edit Book Info")
        dlg.configure(bg=BG)
        dlg.resizable(False, False)
        dlg.transient(self.root)
        dlg.grab_set()

        pad = tk.Frame(dlg, bg=BG)
        pad.pack(fill="both", expand=True, padx=px(22), pady=px(18))

        tk.Label(pad, text="Edit title & author", bg=BG, fg=FG,
                 font="zf14b", anchor="w").pack(fill="x", pady=(0, px(4)))
        tk.Label(pad,
                 text="Used for display and searching Open Library & Goodreads.",
                 bg=BG, fg=FG2, font="zf9", anchor="w").pack(
                     fill="x", pady=(0, px(14)))

        def make_field(label, initial):
            tk.Label(pad, text=label, bg=BG, fg=FG2, font="zf9b",
                     anchor="w").pack(fill="x", pady=(0, px(4)))
            box = tk.Frame(pad, bg=INPUT, highlightbackground=INPUT_BORDER,
                           highlightthickness=1)
            box.pack(fill="x", pady=(0, px(12)))
            var = tk.StringVar(value=initial or "")
            ent = self._make_entry(box, textvariable=var, font="zf11", width=44)
            ent.pack(fill="x", padx=px(10), pady=px(7))
            return var, ent

        t_var, t_ent = make_field("Title", entry.get("title", ""))
        a_var, a_ent = make_field("Author", entry.get("author", ""))

        def apply_and_close(new_t, new_a, is_reset=False):
            path = entry.get("path") or ""
            size = entry.get("size")
            if is_reset:
                clear_book_override(path, size)
                ext = "." + (entry.get("ext") or "").lstrip(".")
                dt, da = book_meta(path, ext)
                new_t = dt or os.path.splitext(os.path.basename(path))[0]
                new_a = da or ""
            else:
                new_t = new_t.strip()
                new_a = new_a.strip()
                if not new_t:
                    return
                set_book_override(path, size, new_t, new_a)
            entry["title"] = new_t
            entry["author"] = new_a
            dlg.destroy()
            if source == "device":
                self._render_device_grid()
            else:
                self._render_local(self._local)
            if reopen_detail:
                self.open_local_info(entry, source=source)

        brow = tk.Frame(pad, bg=BG)
        brow.pack(fill="x", pady=(px(4), 0))
        if get_book_override(entry.get("path"), entry.get("size")):
            Pill(brow, "Reset",
                 lambda: apply_and_close("", "", is_reset=True),
                 kind="secondary", height=32).cv.pack(side="left")
        Pill(brow, "Save",
             lambda: apply_and_close(t_var.get(), a_var.get()),
             kind="primary", height=32).cv.pack(side="right")
        Pill(brow, "Cancel", dlg.destroy,
             kind="secondary", height=32).cv.pack(
                 side="right", padx=(0, px(8)))

        dlg.bind("<Return>", lambda _e: apply_and_close(t_var.get(), a_var.get()))
        dlg.bind("<Escape>", lambda _e: dlg.destroy())
        t_ent.focus_set()
        t_ent.select_range(0, "end")

        dlg.update_idletasks()
        dw, dh = dlg.winfo_reqwidth(), dlg.winfo_reqheight()
        rx = self.root.winfo_rootx() + (self.root.winfo_width() - dw) // 2
        ry = self.root.winfo_rooty() + (self.root.winfo_height() - dh) // 2
        dlg.geometry(f"{dw}x{dh}+{max(20, rx)}+{max(20, ry)}")

    def _open_cover_picker(self, entry, source="local", reopen_detail=False):
        """Modal cover picker: searches Open Library editions for posters,
        or lets the user pick a local image file or reset to default."""
        dlg = tk.Toplevel(self.root)
        dlg.title("Choose Cover")
        dlg.configure(bg=BG)
        dlg.transient(self.root)
        dlg.grab_set()
        W, H = px(660), px(580)
        rx = self.root.winfo_rootx() + (self.root.winfo_width() - W) // 2
        ry = self.root.winfo_rooty() + (self.root.winfo_height() - H) // 2
        dlg.geometry(f"{W}x{H}+{max(20, rx)}+{max(20, ry)}")
        dlg.minsize(px(520), px(440))

        pad = tk.Frame(dlg, bg=BG)
        pad.pack(fill="both", expand=True, padx=px(20), pady=px(16))

        tk.Label(pad, text="Choose a cover", bg=BG, fg=FG,
                 font="zf14b", anchor="w").pack(fill="x")
        tk.Label(pad, text=entry.get("title") or "Book", bg=BG, fg=FG2,
                 font="zf9", anchor="w").pack(fill="x", pady=(px(2), px(8)))

        # Source toggle (Open Library | Z-Library)
        src_row = tk.Frame(pad, bg=BG)
        src_row.pack(fill="x", pady=(0, px(8)))
        tk.Label(src_row, text="Source:", bg=BG, fg=FG2, font="zf9b").pack(
            side="left", padx=(0, px(8)))
        src_state = {"mode": "ol", "pills": {}}

        def set_source(mode):
            if src_state["mode"] == mode:
                return
            src_state["mode"] = mode
            for k, pill in src_state["pills"].items():
                pill.set_active(k == mode)
            run_search()

        for sk, slabel in (("ol", "Open Library"), ("zlib", "Z-Library")):
            p = Pill(src_row, slabel, lambda m=sk: set_source(m),
                     kind="chip", height=26)
            if sk == "ol":
                p.set_active(True)
            p.cv.pack(side="left", padx=(0, px(6)))
            src_state["pills"][sk] = p

        # Rounded pill search bar matching the main app
        srow = tk.Frame(pad, bg=BG)
        srow.pack(fill="x", pady=(0, px(8)))
        sh = px(34)
        scv = tk.Canvas(srow, height=sh, bg=BG, highlightthickness=0, bd=0)
        scv.pack(side="left", fill="x", expand=True, padx=(0, px(8)))
        init_q = f"{entry.get('title', '')} {entry.get('author', '')}".strip()
        q_var = tk.StringVar(value=init_q)
        q_ent = self._make_entry(scv, textvariable=q_var, font="zf10")
        scv_state = {"bg_item": None, "ent_win": None, "img": None}

        def _redraw_search(e):
            w = max(px(120), e.width)
            ph_bg = rounded_photo(w, sh, INPUT, INPUT_BORDER, radius=sh // 2)
            scv_state["img"] = ph_bg
            if scv_state["bg_item"] is None:
                scv_state["bg_item"] = scv.create_image(0, 0, anchor="nw", image=ph_bg)
                scv_state["ent_win"] = scv.create_window(
                    px(14), sh // 2, anchor="w", window=q_ent,
                    width=max(px(80), w - px(28)), height=sh - px(8))
            else:
                scv.itemconfigure(scv_state["bg_item"], image=ph_bg)
                scv.itemconfigure(scv_state["ent_win"],
                                  width=max(px(80), w - px(28)))

        scv.bind("<Configure>", _redraw_search)
        scv.bind("<Button-1>", lambda _e: q_ent.focus_set())

        status_lbl = tk.Label(pad, text="Searching Open Library…", bg=BG,
                              fg=FG2, font="zf9", anchor="w")
        status_lbl.pack(fill="x", pady=(0, px(8)))

        # Scrollable grid container with sleek MiniScroll pill scrollbar
        wrap = tk.Frame(pad, bg=BG)
        wrap.pack(fill="both", expand=True)
        cv = tk.Canvas(wrap, bg=BG, highlightthickness=0, bd=0)
        sb = MiniScroll(wrap, cv)
        sb.cv.pack(side="right", fill="y")
        cv.pack(side="left", fill="both", expand=True)
        inner = tk.Frame(cv, bg=BG)
        win_id = cv.create_window((0, 0), window=inner, anchor="nw")

        inner.bind("<Configure>",
                   lambda _e: cv.configure(scrollregion=cv.bbox("all")))
        cv.bind("<Configure>",
                lambda e: cv.itemconfigure(win_id, width=e.width))

        def _on_wheel(e):
            if sys.platform == "darwin":
                cv.yview_scroll(-int(e.delta), "units")
            else:
                cv.yview_scroll(-int(e.delta / 120), "units")
            return "break"
        dlg.bind("<MouseWheel>", _on_wheel)
        cv.bind("<MouseWheel>", _on_wheel)
        inner.bind("<MouseWheel>", _on_wheel)

        state = {"seq": 0, "photos": [], "shown": 0, "closed": False}
        ev_q = queue.Queue()
        pool = concurrent.futures.ThreadPoolExecutor(max_workers=6)

        def finish_with_bytes(img_bytes):
            if source == "device" and entry.get("path"):
                # Apply the cover directly to the book file on the device so
                # the Kindle/Kobo itself actually shows the new cover!
                close_dlg()
                self._apply_cover_on_device(entry, img_bytes, reopen_detail=reopen_detail)
                return
            set_custom_cover(entry.get("path"), entry.get("size"), img_bytes)
            close_dlg()
            self._render_local(self._local)
            if reopen_detail:
                self.open_local_info(entry, source=source)

        def select_ol_cover(cid, fallback_bytes):
            if cid is None:
                finish_with_bytes(fallback_bytes)
                return
            status_lbl.configure(text="Saving full-resolution cover…")
            seq = state["seq"]
            def fetch_hi():
                data = fallback_bytes
                try:
                    req = urllib.request.Request(
                        f"https://covers.openlibrary.org/b/id/{cid}-L.jpg",
                        headers={"User-Agent": UA})
                    with urllib.request.urlopen(req, timeout=8) as resp:
                        hi = resp.read()
                    if hi and len(hi) > 2048:
                        data = hi
                except Exception:
                    pass
                ev_q.put(("apply", seq, data))
            pool.submit(fetch_hi)

        def render_thumb(cid, data):
            tw, th = px(124), px(182)
            pad_c = px(7)
            cw, ch = tw + pad_c * 2, th + pad_c * 2
            try:
                img = Image.open(io.BytesIO(data)).convert("RGBA")
                if img.width < 30 or img.height < 30:
                    return
                # Scale to fill poster box cleanly (upscaling small thumbnails up to 2x)
                ratio = min(tw / img.width, th / img.height, 2.0)
                nw = max(1, int(round(img.width * ratio)))
                nh = max(1, int(round(img.height * ratio)))
                img = img.resize((nw, nh), Image.LANCZOS)
                ox, oy = (tw - nw) // 2, (th - nh) // 2
                canvas = Image.new("RGBA", (tw, th), (0, 0, 0, 0))
                canvas.paste(img, (ox, oy), img)
                # Anti-aliased rounded corners on the poster art
                s = 2
                rad = px(6)
                m_hi = Image.new("L", (tw * s, th * s), 0)
                ImageDraw.Draw(m_hi).rounded_rectangle(
                    [ox * s, oy * s, (ox + nw) * s - 1, (oy + nh) * s - 1],
                    radius=rad * s, fill=255)
                mask = m_hi.resize((tw, th), Image.LANCZOS)
                canvas.putalpha(ImageChops.darker(canvas.getchannel("A"), mask))
                ph = ImageTk.PhotoImage(canvas)
                state["photos"].append(ph)
            except Exception:
                return
            idx = state["shown"]
            state["shown"] += 1
            r, c = divmod(idx, 4)
            bg_norm = rounded_photo(cw, ch, CARD, CARD_BORDER, radius=px(10))
            bg_hov = rounded_photo(cw, ch, CARD_HOVER, CARD_HOVER_BORDER,
                                   radius=px(10), line=2)
            cell = tk.Canvas(inner, width=cw, height=ch, bg=BG,
                             highlightthickness=0, bd=0, cursor="hand2")
            cell.grid(row=r, column=c, padx=px(6), pady=px(6))
            bg_item = cell.create_image(0, 0, anchor="nw", image=bg_norm)
            cell.create_image(pad_c, pad_c, anchor="nw", image=ph)
            cell._refs = (bg_norm, bg_hov, ph)

            cell.bind("<Enter>",
                      lambda _e, cv_=cell, bi=bg_item, bh=bg_hov:
                          cv_.itemconfigure(bi, image=bh))
            cell.bind("<Leave>",
                      lambda _e, cv_=cell, bi=bg_item, bn=bg_norm:
                          cv_.itemconfigure(bi, image=bn))
            cell.bind("<Button-1>",
                      lambda _e, c_id=cid, raw=data: select_ol_cover(c_id, raw))
            cell.bind("<MouseWheel>", _on_wheel)

        def pump_queue():
            if state["closed"] or not dlg.winfo_exists():
                return
            try:
                while True:
                    ev = ev_q.get_nowait()
                    kind = ev[0]
                    seq = ev[1]
                    if seq != state["seq"]:
                        continue
                    if kind == "status":
                        status_lbl.configure(text=ev[2])
                    elif kind == "thumb":
                        render_thumb(ev[2], ev[3])
                        status_lbl.configure(
                            text=f"Click a cover to apply ({state['shown']} loaded)")
                    elif kind == "done":
                        if state["shown"] == 0 and ev[2] == 0:
                            status_lbl.configure(
                                text="No Open Library covers found — try shortening the search or Choose file….")
                    elif kind == "apply":
                        finish_with_bytes(ev[2])
                        return
            except queue.Empty:
                pass
            if not state["closed"] and dlg.winfo_exists():
                dlg.after(40, pump_queue)

        def run_search():
            q = q_var.get().strip()
            if not q:
                return
            mode = src_state["mode"]
            state["seq"] += 1
            seq = state["seq"]
            state["photos"].clear()
            state["shown"] = 0
            for w in inner.winfo_children():
                w.destroy()
            cv.yview_moveto(0)
            src_name = "Open Library" if mode == "ol" else "Z-Library"
            status_lbl.configure(text=f"Searching {src_name} for “{q}”…")

            def load_ol_one(cid):
                if state["closed"] or seq != state["seq"]:
                    return
                try:
                    req = urllib.request.Request(
                        f"https://covers.openlibrary.org/b/id/{cid}-M.jpg",
                        headers={"User-Agent": UA})
                    with urllib.request.urlopen(req, timeout=10) as resp:
                        raw = resp.read()
                    if raw and len(raw) > 1024 and not state["closed"] and seq == state["seq"]:
                        ev_q.put(("thumb", seq, cid, raw))
                except Exception:
                    pass

            def load_url_one(url):
                if state["closed"] or seq != state["seq"]:
                    return
                for cand in CoverLoader._cover_variants(url):
                    try:
                        req = urllib.request.Request(
                            cand, headers={"User-Agent": UA,
                                           "Referer": f"https://{self.session.domain}/"})
                        with urllib.request.urlopen(req, timeout=10) as resp:
                            raw = resp.read()
                        if raw and len(raw) > 1024 and not state["closed"] and seq == state["seq"]:
                            ev_q.put(("thumb", seq, None, raw))
                            return
                    except Exception:
                        continue

            def worker():
                if mode == "ol":
                    def on_ids(batch):
                        if state["closed"] or seq != state["seq"]:
                            return
                        for cid in batch:
                            pool.submit(load_ol_one, cid)
                    try:
                        total = _openlibrary_search_covers_stream(
                            q, on_ids, max_covers=24)
                        ev_q.put(("done", seq, total))
                    except Exception:
                        ev_q.put(("done", seq, 0))
                else:
                    try:
                        surl = (f"https://{self.session.domain}/s/?q="
                                + urllib.parse.quote(q))
                        page_html = self.get_page(surl)
                        cards = parse_search_cards(page_html)
                        urls = []
                        seen_u = set()
                        for c in cards:
                            cu = (c.get("cover") or "").strip()
                            if cu and cu not in seen_u and "cover-not-exists" not in cu:
                                seen_u.add(cu)
                                urls.append(cu)
                                if len(urls) >= 24:
                                    break
                        for cu in urls:
                            if state["closed"] or seq != state["seq"]:
                                return
                            pool.submit(load_url_one, cu)
                        ev_q.put(("done", seq, len(urls)))
                    except Exception:
                        ev_q.put(("done", seq, 0))

            pool.submit(worker)

        Pill(srow, "Search", run_search,
             kind="primary", height=30).cv.pack(side="right")

        def choose_local_file():
            fpath = filedialog.askopenfilename(
                parent=dlg,
                title="Choose cover image",
                filetypes=[("Image files", "*.jpg *.jpeg *.png *.webp"),
                           ("All files", "*.*")],
            )
            if not fpath:
                return
            try:
                with open(fpath, "rb") as f:
                    raw = f.read()
                with Image.open(io.BytesIO(raw)) as im:
                    im.verify()
                finish_with_bytes(raw)
            except Exception as ex:
                messagebox.showerror("Invalid image",
                                     f"Could not read image:\n{ex}", parent=dlg)

        def reset_cover():
            clear_custom_cover(entry.get("path"), entry.get("size"))
            close_dlg()
            if source == "device":
                self._render_device_grid()
            else:
                self._render_local(self._local)
            if reopen_detail:
                self.open_local_info(entry, source=source)

        def close_dlg():
            state["closed"] = True
            state["seq"] += 1
            pool.shutdown(wait=False)
            if dlg.winfo_exists():
                dlg.destroy()

        # Footer buttons
        frow = tk.Frame(pad, bg=BG)
        frow.pack(fill="x", pady=(px(12), 0))
        Pill(frow, "Choose file…", choose_local_file,
             kind="secondary", height=32).cv.pack(side="left", padx=(0, px(8)))
        if get_custom_cover(entry.get("path"), entry.get("size")):
            Pill(frow, "Reset", reset_cover,
                 kind="secondary", height=32).cv.pack(side="left")
        Pill(frow, "Cancel", close_dlg,
             kind="secondary", height=32).cv.pack(side="right")

        q_ent.bind("<Return>", lambda _e: run_search())
        dlg.bind("<Escape>", lambda _e: close_dlg())
        dlg.protocol("WM_DELETE_WINDOW", close_dlg)
        dlg.after(40, pump_queue)
        run_search()

    def remove_local(self, entry):
        if not messagebox.askyesno(
                "Remove file",
                f"Delete '{entry['title']}' from your downloads?"):
            return
        dl_root = self.downloads_dir
        other_books = list(self._local) + list(self._dev_books)

        def work():
            path = entry["path"]
            title = entry.get("title") or ""
            author = entry.get("author") or ""
            sizes = {entry.get("size")}
            if os.path.isfile(path):
                try:
                    sizes.add(os.path.getsize(path))
                except OSError:
                    pass
                os.remove(path)
            if dl_root and os.path.isdir(dl_root):
                _prune_empty_dirs(os.path.dirname(path), dl_root)
            for sz in sizes:
                clear_custom_cover(path, sz)
                clear_book_override(path, sz)
            _remove_ol_cover_cache(title, author, exclude_path=path,
                                   other_books=other_books)
            self.post({"t": "status", "color": FG,
                       "text": f"Removed '{entry['title']}'"})
            self.refresh_local()
        self.run(work)

    def remove_device(self, entry):
        dev_idx = self._dev_sel
        dev = self._devices[dev_idx] if self._devices and dev_idx < len(self._devices) else None
        dname = dev["name"] if dev else "the device"
        if not messagebox.askyesno(
                "Remove from device",
                f"Remove '{entry['title']}' from {dname}?\n\n"
                f"This will permanently delete the file from your e-reader."):
            return
        other_books = list(self._local) + list(self._dev_books)

        def work():
            path = entry["path"]
            dev_kind = dev.get("kind") if dev else None
            dev_root = dev.get("path") if dev else None
            title = entry.get("title") or ""
            author = entry.get("author") or ""
            sizes = {entry.get("size")}
            if os.path.isfile(path):
                try:
                    sizes.add(os.path.getsize(path))
                except OSError:
                    pass
            # Collect/clear device cover caches BEFORE removing the book & .sdr
            if dev_kind == "kindle":
                _remove_kindle_thumbnails(path, kindle_root=dev_root)
            elif dev_kind == "kobo" and dev_root:
                clear_kobo_cover_cache(dev_root, path)
            if os.path.isfile(path):
                os.remove(path)
            if dev_kind == "kindle":
                sdr = os.path.splitext(path)[0] + ".sdr"
                if os.path.isdir(sdr):
                    shutil.rmtree(sdr, ignore_errors=True)
                stop_root = os.path.join(dev_root, "documents") if dev_root else None
                if stop_root and os.path.isdir(stop_root):
                    _prune_empty_dirs(os.path.dirname(path), stop_root)
            elif dev_kind == "kobo" and dev_root:
                _prune_empty_dirs(os.path.dirname(path), dev_root)
            for sz in sizes:
                clear_custom_cover(path, sz)
                clear_book_override(path, sz)
            _remove_ol_cover_cache(title, author, exclude_path=path,
                                   other_books=other_books)
            self.post({"t": "status", "color": FG,
                       "text": f"Removed '{entry['title']}' from the device"})
            self.refresh_device_books(dev_idx)
        self.run(work)

    def _send_dir(self, device, idx):
        if device["kind"] == "kindle":
            return os.path.join(device["path"], "documents")
        dirs = self._device_dirs.get(idx) or {}
        if dirs:
            return max(dirs, key=dirs.get)
        return device["path"]

    def _copy_book_to_device(self, src, device, dev_idx, title="", author="",
                             custom_cov=None):
        """Standalone (zero-Calibre) USB transfer:
        - Kindle: converts .epub -> .mobi with embedded cover + ASIN thumbnail
          so Kindle reads it natively over USB with the exact cover.
        - Kobo: converts .kfx/.mobi -> .epub (or embeds custom cover into .epub)
          so Kobo always receives a clean .epub with the exact cover."""
        target = self._send_dir(device, dev_idx)
        os.makedirs(target, exist_ok=True)
        ext = os.path.splitext(src)[1].lower()
        stem = sanitize_filename(
            f"{title} - {author}" if (title and author)
            else (title or os.path.splitext(os.path.basename(src))[0]))
        kind = device.get("kind")

        if kind == "kindle":
            if ext == ".epub":
                if boko is not None:
                    if self.kindle_usb_format == "azw3":
                        dest = os.path.join(target, stem + ".azw3")
                        _, bk_id, cov_jpg = epub_to_azw3_boko(
                            src, dest, cover_bytes=custom_cov)
                    else:
                        dest = os.path.join(target, stem + ".kfx")
                        _, bk_id, cov_jpg = epub_to_kfx(
                            src, dest, cover_bytes=custom_cov)
                    if cov_jpg and bk_id:
                        write_kindle_asin_thumbnail(device["path"], bk_id, cov_jpg)
                    return dest
                dest = os.path.join(target, stem + ".mobi")
                _, asin, cov_jpg = epub_to_mobi(
                    src, dest, title=title, author=author,
                    cover_bytes=custom_cov)
                if cov_jpg:
                    write_kindle_asin_thumbnail(device["path"], asin, cov_jpg)
                return dest
            dest = os.path.join(target, os.path.basename(src))
            shutil.copyfile(src, dest)
            if custom_cov:
                update_kindle_thumbnail(dest, custom_cov)
            return dest
        else:
            # Kobo: everything becomes a clean .kepub.epub (Kobo WebKit engine)
            # with the cover embedded so CSS and font scaling work natively.
            if ext == ".epub":
                dest = os.path.join(target, _kepub_stem(src) + ".kepub.epub")
                if _is_kepub_path(src):
                    if custom_cov:
                        with open(dest, "wb") as f:
                            f.write(epub_with_cover(src, custom_cov))
                    else:
                        shutil.copyfile(src, dest)
                else:
                    epub_to_kepub(src, dest, cover_bytes=custom_cov)
                clear_kobo_cover_cache(device["path"], dest)
                return dest
            if ext == ".kfx":
                dest = os.path.join(target, stem + ".kepub.epub")
                fd, tmp_ep = tempfile.mkstemp(suffix=".epub")
                os.close(fd)
                try:
                    kfx_to_epub(src, tmp_ep, title=title, author=author,
                                cover_bytes=custom_cov)
                    epub_to_kepub(tmp_ep, dest)
                finally:
                    if os.path.isfile(tmp_ep):
                        try:
                            os.remove(tmp_ep)
                        except OSError:
                            pass
                clear_kobo_cover_cache(device["path"], dest)
                return dest
            if ext in (".mobi", ".azw", ".azw2", ".azw3"):
                dest = os.path.join(target, stem + ".kepub.epub")
                fd, tmp_ep = tempfile.mkstemp(suffix=".epub")
                os.close(fd)
                try:
                    mobi_to_epub(src, tmp_ep, title=title, author=author,
                                 cover_bytes=custom_cov)
                    epub_to_kepub(tmp_ep, dest)
                finally:
                    if os.path.isfile(tmp_ep):
                        try:
                            os.remove(tmp_ep)
                        except OSError:
                            pass
                clear_kobo_cover_cache(device["path"], dest)
                return dest
            dest = os.path.join(target, os.path.basename(src))
            shutil.copyfile(src, dest)
            return dest

    def _apply_cover_on_device(self, entry, img_bytes, reopen_detail=False):
        """Actually rewrite/replace the book on the connected Kindle or Kobo
        so the e-reader itself displays the new cover permanently:
        - Kobo (.epub): embeds cover into the .epub in-place.
        - Kindle (.kfx/.mobi/.azw3): converts to a clean .mobi with the new
          cover + fresh ASIN thumbnail and replaces the old file on the Kindle."""
        if not self._devices or self._dev_sel >= len(self._devices):
            return
        device = self._devices[self._dev_sel]
        dev_idx = self._dev_sel
        src = entry.get("path") or ""
        title = entry.get("title") or os.path.basename(src)
        author = entry.get("author") or ""
        ext = os.path.splitext(src)[1].lower()
        jid = self._xfer_start(title, f"Updating cover on {device['kind'].title()}…")
        self.set_status(f"Updating cover for '{title}' on {device['kind'].title()}…")

        def work():
            self._usb_begin()
            tmp_ep = None
            try:
                old_sizes = {entry.get("size")}
                if os.path.isfile(src):
                    try:
                        old_sizes.add(os.path.getsize(src))
                    except OSError:
                        pass
                if device.get("kind") == "kobo":
                    if ext == ".epub" and _is_kepub_path(src):
                        updated = epub_with_cover(src, img_bytes)
                        tmp_out = src + ".tmp"
                        with open(tmp_out, "wb") as f:
                            f.write(updated)
                        os.replace(tmp_out, src)
                        new_path = src
                    elif ext == ".epub":
                        new_path = os.path.join(
                            os.path.dirname(src),
                            _kepub_stem(src) + ".kepub.epub")
                        epub_to_kepub(src, new_path, cover_bytes=img_bytes)
                        if os.path.abspath(new_path) != os.path.abspath(src) and os.path.isfile(src):
                            os.remove(src)
                    elif ext == ".kfx":
                        new_path = os.path.join(
                            os.path.dirname(src),
                            _kepub_stem(src) + ".kepub.epub")
                        fd, tmp_ep = tempfile.mkstemp(suffix=".epub")
                        os.close(fd)
                        kfx_to_epub(src, tmp_ep, title=title, author=author,
                                    cover_bytes=img_bytes)
                        epub_to_kepub(tmp_ep, new_path)
                        if os.path.abspath(new_path) != os.path.abspath(src) and os.path.isfile(src):
                            os.remove(src)
                    elif ext in (".mobi", ".azw", ".azw2", ".azw3"):
                        new_path = os.path.join(
                            os.path.dirname(src),
                            _kepub_stem(src) + ".kepub.epub")
                        fd, tmp_ep = tempfile.mkstemp(suffix=".epub")
                        os.close(fd)
                        mobi_to_epub(src, tmp_ep, title=title, author=author,
                                     cover_bytes=img_bytes)
                        epub_to_kepub(tmp_ep, new_path)
                        if os.path.abspath(new_path) != os.path.abspath(src) and os.path.isfile(src):
                            os.remove(src)
                    else:
                        raise ValueError(f"Cannot embed cover into {ext} on Kobo.")
                    clear_kobo_cover_cache(device["path"], new_path)
                    if os.path.abspath(new_path) != os.path.abspath(src):
                        clear_kobo_cover_cache(device["path"], src)
                else:
                    # Kindle: convert to a fresh .kfx/.azw3/.mobi with the new
                    # cover + fresh ASIN thumbnail and replace the old file so
                    # Amazon's cloud thumbnail sync cannot revert it!
                    old_thumb_keys = _kindle_thumb_keys(
                        src, _kindle_thumb_map(device["path"]))
                    fd, tmp_ep = tempfile.mkstemp(suffix=".epub")
                    os.close(fd)
                    if ext == ".kfx":
                        kfx_to_epub(src, tmp_ep, title=title, author=author,
                                    cover_bytes=img_bytes)
                    elif ext in (".mobi", ".azw", ".azw2", ".azw3"):
                        mobi_to_epub(src, tmp_ep, title=title, author=author,
                                     cover_bytes=img_bytes)
                    elif ext == ".epub":
                        with open(tmp_ep, "wb") as f:
                            f.write(epub_with_cover(src, img_bytes))
                    else:
                        raise ValueError(f"Cannot update cover for {ext} on Kindle.")
                    stem = sanitize_filename(
                        f"{title} - {author}" if author else title)
                    docs_dir = os.path.join(device["path"], "documents")
                    dest_dir = docs_dir if os.path.isdir(docs_dir) else os.path.dirname(src)
                    new_id = ""
                    if boko is not None:
                        if self.kindle_usb_format == "azw3":
                            new_path = os.path.join(dest_dir, stem + ".azw3")
                            tmp_out = new_path + ".tmp"
                            _, bk_id, cov_jpg = epub_to_azw3_boko(
                                tmp_ep, tmp_out, cover_bytes=img_bytes)
                        else:
                            new_path = os.path.join(dest_dir, stem + ".kfx")
                            tmp_out = new_path + ".tmp"
                            _, bk_id, cov_jpg = epub_to_kfx(
                                tmp_ep, tmp_out, cover_bytes=img_bytes)
                        os.replace(tmp_out, new_path)
                        new_id = bk_id or ""
                        if cov_jpg and bk_id:
                            write_kindle_asin_thumbnail(device["path"], bk_id, cov_jpg)
                    else:
                        new_path = os.path.join(dest_dir, stem + ".mobi")
                        tmp_out = new_path + ".tmp"
                        _, asin, cov_jpg = epub_to_mobi(
                            tmp_ep, tmp_out, title=title, author=author,
                            cover_bytes=img_bytes)
                        os.replace(tmp_out, new_path)
                        new_id = asin or ""
                        if cov_jpg:
                            write_kindle_asin_thumbnail(device["path"], asin, cov_jpg)
                    # Remove old EBOK/PDOC thumbnails that don't match the new book ID
                    if new_id and old_thumb_keys:
                        stale_keys = set(old_thumb_keys) - {new_id.upper()}
                        _remove_kindle_thumbnails_by_keys(device["path"], stale_keys)
                    # Remove old .kfx / .sdr so Kindle doesn't keep the old copy
                    if os.path.abspath(new_path) != os.path.abspath(src):
                        if os.path.isfile(src):
                            os.remove(src)
                        old_sdr = os.path.splitext(src)[0] + ".sdr"
                        if os.path.isdir(old_sdr):
                            shutil.rmtree(old_sdr, ignore_errors=True)
                        if os.path.isdir(docs_dir):
                            _prune_empty_dirs(os.path.dirname(src), docs_dir)

                new_size = os.path.getsize(new_path)
                set_custom_cover(new_path, new_size, img_bytes)
                # Migrate any edited title/author override and remove stale old
                # custom cover/override entries for the replaced path/size.
                new_key = _book_override_key(new_path, new_size)
                for old_sz in old_sizes:
                    if _book_override_key(src, old_sz) != new_key:
                        old_ovr = get_book_override(src, old_sz)
                        if old_ovr and (old_ovr.get("title") or "author" in old_ovr):
                            cur_new = get_book_override(new_path, new_size) or {}
                            if not cur_new.get("title") and "author" not in cur_new:
                                set_book_override(
                                    new_path, new_size,
                                    old_ovr.get("title", title),
                                    old_ovr.get("author", author))
                        clear_custom_cover(src, old_sz)
                        clear_book_override(src, old_sz)
                entry["path"] = new_path
                entry["ext"] = os.path.splitext(new_path)[1].lstrip(".")
                entry["size"] = new_size
                self._xfer_done(jid)
                dname = device["kind"].title()
                self.post({"t": "status", "color": FG,
                           "text": f"Updated cover for '{title}' on {dname}."})
                self.post({"t": "toast",
                           "text": f"✓  Updated cover for “{title}” on {dname}"})
                self.refresh_device_books(dev_idx)
            except Exception as e:
                self._xfer_done(jid)
                self.post({"t": "error",
                           "text": f"Could not update cover on device: {e}"})
            finally:
                if tmp_ep and os.path.isfile(tmp_ep):
                    try:
                        os.remove(tmp_ep)
                    except OSError:
                        pass
                self._usb_end()

        self.run(work)

    def send_file(self, entry):
        if not self._devices:
            self.set_status("No device connected.", FG2)
            return
        device = self._devices[self._dev_sel]
        dev_idx = self._dev_sel
        title = entry.get("title") or "book"
        author = entry.get("author") or ""
        jid = self._xfer_start(title, f"Sending to {device['kind'].title()}…")
        self.set_status(f"Sending '{title}' to {device['kind'].title()}...")

        def work():
            self._usb_begin()
            try:
                src = entry["path"]
                custom_cov = get_custom_cover(src, entry.get("size"))
                self._copy_book_to_device(
                    src, device, dev_idx, title=title, author=author,
                    custom_cov=custom_cov)
                self._xfer_done(jid)
                dname = device["kind"].title()
                self.post({"t": "status", "color": FG,
                           "text": f"Sent '{title}' to {dname}"})
                self.post({"t": "toast",
                           "text": f"✓  Sent “{title}” to {dname}"})
                self.refresh_device_books(dev_idx)
            except Exception as e:
                self._xfer_done(jid)
                self.post({"t": "error", "text": f"Send failed: {e}"})
            finally:
                self._usb_end()
        self.run(work)

    def _poll_devices(self):
        """Lightweight background watcher (every 3s) that detects USB
        plug/unplug for Kindle & Kobo automatically."""
        def work():
            try:
                devs = detect_devices()
                sig = [(d.get("kind"), d.get("path"), d.get("label"))
                       for d in devs]
                if sig != self._dev_sig:
                    self.post({"t": "devices", "devices": devs})
            except Exception:
                pass
        threading.Thread(target=work, daemon=True).start()
        self.root.after(5000, self._poll_devices)

    def refresh_devices(self):
        self.set_status("Looking for connected devices...")

        def work():
            self.post({"t": "devices", "devices": detect_devices()})
        self.run(work)

    def refresh_device_books(self, idx):
        if idx >= len(self._devices):
            return
        device = self._devices[idx]
        self.set_status(f"Reading {device['name']}...")

        def work():
            books, dirs = list_books(device["path"],
                                     device_kind=device.get("kind"))
            self.post({"t": "device_books", "idx": idx, "books": books,
                       "dirs": dirs})
        self.run(work)


# ---------------------------------------------------------------- main

def main():
    if sys.platform == "win32":
        # Windows locks process DPI awareness when the first window is
        # created, so this has to run before tk.Tk()
        try:
            import ctypes
            try:
                ctypes.windll.shcore.SetProcessDpiAwareness(2)
            except AttributeError:
                ctypes.windll.user32.SetProcessDpiAwareness(1)
        except Exception:
            pass
    root = tk.Tk()
    global SCALE
    if sys.platform == "win32":
        try:
            import ctypes
            dpi = ctypes.windll.user32.GetDpiForWindow(root.winfo_id())
            if dpi:
                SCALE = max(1.0, dpi / 96.0)
        except Exception:
            pass
    if zlib_anon is None:
        messagebox.showerror(
            "Z-Library Browser",
            "zlib_anon.py was not found next to zlib_gui.py.\n"
            "Copy both files into the same folder.")
        root.destroy()
        return
    if Image is None:
        messagebox.showerror(
            "Z-Library Browser",
            "Pillow is required:  pip install pillow")
        root.destroy()
        return
    App(root)
    # Record any unhandled main-thread, worker-thread, or Tk callback crashes
    sys.excepthook = lambda t, v, tb: log_crash("main", t, v, tb)
    threading.excepthook = lambda args: log_crash(
        f"thread:{args.thread.name if args.thread else '?'}",
        args.exc_type, args.exc_value, args.exc_traceback)
    root.report_callback_exception = lambda t, v, tb: log_crash(
        "tk", t, v, tb)
    try:
        root.iconphoto(True, make_icon_photo())
    except Exception:
        pass
    if sys.platform == "darwin":
        try:
            root.lift()
        except Exception:
            pass
    root.mainloop()


if __name__ == "__main__":
    main()
