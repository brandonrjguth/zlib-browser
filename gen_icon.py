from PIL import Image, ImageColor, ImageDraw

PANEL = "#141414"
FG = "#f2f2f2"
ACCENT = "#4a4a4a"


def draw(s):
    img = Image.new("RGBA", (s, s), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    d.rounded_rectangle([0, 0, s - 1, s - 1], radius=max(2, s // 4),
                        fill=ImageColor.getrgb(PANEL))
    fg = ImageColor.getrgb(FG)
    k = s / 64
    # Open book flipped upright so the pages lift open upward from the spine
    d.polygon([(10 * k, 14 * k), (29 * k, 19 * k), (29 * k, 50 * k),
               (10 * k, 45 * k)], fill=fg)
    d.polygon([(35 * k, 19 * k), (54 * k, 14 * k), (54 * k, 45 * k),
               (35 * k, 50 * k)], fill=fg)
    d.rectangle([29 * k, 19 * k, 35 * k, 50 * k],
                fill=ImageColor.getrgb(ACCENT))
    return img


draw(256).save("icon.ico",
               sizes=[(16, 16), (24, 24), (32, 32), (48, 48), (64, 64),
                      (128, 128), (256, 256)])
print("icon.ico written")
