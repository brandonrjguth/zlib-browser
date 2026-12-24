#!/bin/sh
# Build "Z-Library Browser.app" — run this on a Mac.
set -e
cd "$(dirname "$0")"
python3 -m pip install --upgrade pip pillow pyinstaller boko-ebook certifi
python3 -c "import os, tkinter, PIL, boko, certifi; assert os.path.isfile(certifi.where())"
python3 gen_icon.py
python3 -m PyInstaller --noconfirm --onedir --windowed \
    --collect-binaries boko \
    --collect-data certifi \
    --hidden-import zlib_anon \
    --exclude-module numpy \
    --name "Z-Library Browser" --icon icon.ico zlib_gui.py
codesign --force --deep --sign - "dist/Z-Library Browser.app"
echo "Built: dist/Z-Library Browser.app"
