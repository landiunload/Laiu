"""Print and handwriting from the same Studio release, embedded in standalone lessons."""
from base64 import b64encode
from hashlib import sha256

from offline import ROOT

FACES = {
    "BloomNarrow": ("Печатный", "6781b771cca171aa40283e4feec338fe981f919176e9221efb66fb6ed3c5336f"),
    "FlowNarrow": ("Рукописный сжатый", "583da1f9b61fe8a6bea24fcc4e65bc76fb9263a0b4fb0a0de0feefcfc2bd0ed5"),
    "MonoNarrow": ("Табличный", "c203150afa322f7936bcaf581cb14b00c4ebe45823346daee7887ab3d4339ba5"),
}


def filename(family):
    return f"Laiu{family}-Regular.ttf"


def content(family):
    raw = (ROOT / "Письмо" / filename(family)).read_bytes()
    if sha256(raw).hexdigest() != FACES[family][1]:
        raise ValueError(f"{family} не совпадает с изданием Studio 1.331")
    return raw


# A light second pass raises edge contrast at text sizes without changing
# advances. Keep a little more air inside the joined handwriting.
INK = ('-webkit-text-stroke:min(var(--pen,.013em),.27px);'
       'text-shadow:0 0 color-mix(in srgb,currentColor 45%,transparent)')


def css(*families, folder=None, ink=None):
    """Keep foreign Latin names out of the faces' phonetic transcription maps."""
    # A short sign fills .69 em. Match the .51 em x-height of the text faces.
    out = []
    for family in families or FACES:
        raw = content(family)
        src = (folder + filename(family) if folder is not None
               else "data:font/ttf;base64," + b64encode(raw).decode("ascii"))
        out.append(f'@font-face{{font-family:{family};src:url("{src}") format("truetype");'
                   'size-adjust:74%;unicode-range:U+0020-0021,U+002C-002E,U+003A,U+003F,U+0410-044F}')
    # CSS selection also works in a standalone document with scripting off.
    out.append(':root{--writing:BloomNarrow}')
    for family in FACES:
        out.append(f':root:has(#scriptFace option[value="{family}"]:checked){{--writing:{family}}}')
    if ink:
        out.append(':root:has(#scriptFace option[value="FlowNarrow"]:checked){--pen:.008em}')
        out.append(ink + '{' + INK + '}')
    return "\n".join(out)


def selector():
    items = "".join(f'<option value="{f}">{name} · {f[:-6]} Narrow</option>' for f, (name, _) in FACES.items())
    return f'<select id="scriptFace" aria-label="Начертание Laiu">{items}</select>'
