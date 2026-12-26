#!/bin/sh
# Build "Z-Library Browser.app" — run this on a Mac.
set -e
cd "$(dirname "$0")"
python3 -m pip install --upgrade pip pillow pyinstaller boko-ebook certifi
python3 -c "import os, tkinter, PIL, boko, certifi; assert os.path.isfile(certifi.where())"
python3 gen_icon.py
python3 - <<'PY'
import datetime, json, os, subprocess
sha = os.environ.get("GITHUB_SHA", "").strip()
if not sha:
    try:
        sha = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    except Exception:
        sha = ""
repo = os.environ.get("GITHUB_REPOSITORY", "brandonrjguth/zlib-browser").strip()
info = {
    "commit": sha,
    "short_commit": sha[:7] if sha else "",
    "built_at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "repo": repo,
}
with open("build_info.json", "w", encoding="utf-8") as f:
    json.dump(info, f, indent=2)
PY
python3 -m PyInstaller --noconfirm --onedir --windowed \
    --collect-binaries boko \
    --collect-data certifi \
    --add-data "build_info.json:." \
    --hidden-import zlib_anon \
    --exclude-module numpy \
    --name "Z-Library Browser" --icon icon.ico zlib_gui.py
codesign --force --deep --sign - "dist/Z-Library Browser.app"
echo "Built: dist/Z-Library Browser.app"
