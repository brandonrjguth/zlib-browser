#!/bin/sh
# Build "Z-Library Browser.app" — run this on a Mac.
set -e
cd "$(dirname "$0")"
python3 -m pip install --upgrade pip pillow pyinstaller boko-ebook
python3 -c "import tkinter, PIL, boko"
python3 gen_icon.py
python3 -m PyInstaller --noconfirm --onedir --windowed \
    --collect-binaries boko \
    --hidden-import zlib_anon \
    --name "Z-Library Browser" --icon icon.ico zlib_gui.py
codesign --force --deep --sign - "dist/Z-Library Browser.app"
echo "Built: dist/Z-Library Browser.app"
