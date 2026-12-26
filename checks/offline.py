"""Local single-file tools. Only create a new HTML file outside the source tree."""
from pathlib import Path
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def save_html(html, target=None):
    if target:
        path = Path(target).resolve()
        if path.is_relative_to(ROOT.resolve()) or path.suffix.lower() != ".html":
            raise ValueError("Выберите новый файл .html за пределами репозитория")
        out = path.open("x", encoding="utf-8", newline="\n")
    else:
        folder = Path(tempfile.gettempdir()).resolve()
        if folder.is_relative_to(ROOT.resolve()):
            raise ValueError("Укажите --html с путём вне репозитория")
        out = tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", prefix="laiu-",
                                         suffix=".html", dir=folder, delete=False, newline="\n")
    with out:
        out.write(html)
        return Path(out.name)
