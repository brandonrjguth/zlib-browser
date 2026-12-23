@echo off
cd /d "%~dp0"
python gen_icon.py
python -m pip install --upgrade pillow pyinstaller
python -m PyInstaller --noconfirm --onefile --windowed --name "Z-Library Browser" --icon icon.ico zlib_gui.py
echo.
echo Built: dist\Z-Library Browser.exe
pause
