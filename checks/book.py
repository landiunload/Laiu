"""Public empty reader and an explicit, separate export for a personal offline copy."""
import json
from pathlib import Path
import re

import interface
import lettering

LOCAL = "book.local.js"
MAX_BYTES = 8 * 1024 * 1024
MAX_ROWS = 5000
MAX_LINE = 4096
PARTS = ("street", "home", "news")
MARKER = r"\bconst\s+d\s*=\s*(?=\{)"
UI = {
    "Книга · Laiu": "Book · Laiu",
    "Чтение": "Reading",
    "Открыть книгу": "Open a book",
    "Выбери HTML-книгу Laiu с краткой и полной записью.": (
        "Choose a Laiu HTML book with both short and full forms."),
    "Текст останется на этом устройстве. Страница работает без сети.": (
        "The text stays on this device. You can read offline."),
    "Выбрать файл": "Choose file",
    "Другая книга": "Open another book",
    "Закрыть книгу": "Close book",
    "Открой книгу в браузере с JavaScript.": "Enable JavaScript in your browser to open a book.",
    "Не удалось открыть книгу. Проверь формат HTML и кодировку UTF-8.": (
        "Could not open this book. Check the HTML format and UTF-8 encoding."),
    "Файл больше 8 МБ.": "The file exceeds 8 MB.",
    "Читаю файл…": "Opening file…",
    "Форма Laiu": "Laiu form",
    "Краткая": "Short",
    "Полная": "Full",
    "По шесть фраз": "Six phrases per page",
    "Исходный текст": "Source text",
    "Поиск по книге": "Search the book",
    "Слово или фраза": "Word or phrase",
    "Очистить поиск": "Clear search",
    "Совпадение {0} из {1}": "Match {0} of {1}",
    "Совпадений нет": "No matches",
    "Фраза {0} из {1}": "Phrase {0} of {1}",
    "Перейти к фразе": "Go to phrase",
    "Назад": "Previous",
    "Дальше": "Next",
    "Перелистывай стрелками клавиатуры.": "Turn pages with the arrow keys.",
    "В поиске стрелки переходят между совпадениями.": (
        "While searching, the arrows move between matches."),
    "Введи другой запрос или очисти поиск.": "Try a different query or clear the search.",
}


def render() -> str:
    """The supported site is identical whether or not a local book exists."""
    page = Path(__file__).with_suffix(".html").read_text(encoding="utf-8")
    fields = {
        "FONTS": lettering.css(folder="Письмо/", ink="#glyph"),
        "FACES": lettering.selector().replace('value="FlowNarrow"', 'value="FlowNarrow" selected'),
        "PARTS": json.dumps(PARTS),
        "MARKER": MARKER,
        "LOCAL": LOCAL,
        "BYTES": str(MAX_BYTES),
        "ROWS": str(MAX_ROWS),
        "LINE": str(MAX_LINE),
    }
    page = re.sub(r"@@([A-Z]+)@@", lambda m: fields[m[1]], page)
    return interface.screen(page, "book", kit=True, core=True, english_override=UI)


def _rows(data):
    # The first block includes an unnumbered title. Only its last two
    # variants are the two readings. The other blocks already have one pair.
    result = []
    first = data["variants"]
    if not isinstance(first, list) or len(first) < 2:
        raise ValueError
    for part in (None, *PARTS):
        if part is None:
            versions, ru, en = first[-2:], data["russian"], data["english"]
        else:
            group = data[part]
            versions, ru, en = group["versions"], group["ru"], group["en"]
        if not isinstance(versions, list) or len(versions) != 2:
            raise ValueError
        columns = [*versions, ru, en]
        if not all(isinstance(col, list) for col in columns):
            raise ValueError
        for i, row in enumerate(zip(*columns, strict=True)):
            if part is None and i == 0:
                continue
            if len(result) >= MAX_ROWS or any(
                not isinstance(text, str) or not text.strip()
                or len(text.encode("utf-16-le")) > 2 * MAX_LINE for text in row
            ):
                raise ValueError
            result.append(row)
    if not result:
        raise ValueError
    return result


def private(path: Path) -> str:
    """Only for a separate offline folder. Do not include this in a release."""
    with path.open("rb") as stream:
        raw = stream.read(MAX_BYTES + 1)
    if len(raw) > MAX_BYTES:
        raise ValueError("Файл больше 8 МБ.")
    try:
        text = raw.decode("utf-8-sig")
        marker = re.search(MARKER, text)
        if not marker:
            raise ValueError
        data, _ = json.JSONDecoder().raw_decode(text, marker.end())
        lines = _rows(data)
    except (ValueError, KeyError, TypeError, RecursionError):
        raise ValueError("Не удалось прочитать книгу Laiu.") from None
    # Export only the four text fields. Nothing in the input is interpreted as code.
    payload = json.dumps(lines, ensure_ascii=True, separators=(",", ":")).replace("<", r"\u003c")
    return f"window.laiuOpenBook({payload});\n"
