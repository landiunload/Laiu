"""Проверка внешних имён Laiu по английскому PUD. Не изменяет перевод и не читает имя вслух."""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import unicodedata

from check_pud_lock import LOCK, canonicalize_newlines
from pud_laiu import NAME, ORDER, build, reviews
from report_pud_baseline import parse_conllu

MANIFEST = json.loads(LOCK.read_text(encoding="utf-8"))
EN = next(x for x in MANIFEST["languages"] if x["code"] == "en")
APOSTROPHES = "'’ʼ"
HYPHENS = "-‐‑"
VERSION = "laiu-pud-labels/1"


@dataclass(frozen=True)
class Sentence:
    sid: str
    text: str
    spans: tuple[tuple[int, int], ...]


def sentence(sid, block):
    """Проверить # text по поверхностным токенам, включая составные токены UD."""
    text = next(line[9:] for line in block.splitlines() if line.startswith("# text = "))
    spans = []
    end = last_part = 0
    space = trailing = False
    combined = ""
    for line in block.splitlines():
        if line.startswith("#"):
            continue
        cols = line.split("\t")
        index = cols[0]
        if "-" in index:
            last_part = int(index.split("-")[1])
            combined = cols[1]
            trailing = "SpaceAfter=No" not in cols[-1].split("|")
            continue
        if not index.isdecimal():
            continue
        start = end + int(space)
        if text[end:start] != (" " if space else "") or not text.startswith(cols[1], start):
            raise ValueError(f"{sid}: поверхность и границы слов расходятся")
        end = start + len(cols[1])
        spans.append((start, end))
        if int(index) <= last_part:
            # В этой версии английского PUD составные формы (включая
            # притяжательный суффикс) точно собираются из соседних частей.
            if not combined.startswith(cols[1]):
                raise ValueError(f"{sid}: составной токен")
            combined = combined[len(cols[1]):]
            space = int(index) == last_part and trailing
        else:
            space = "SpaceAfter=No" not in cols[-1].split("|")
    if end != len(text) or not spans or combined:
        raise ValueError(f"{sid}: неполное покрытие поверхности")
    return Sentence(sid, text, tuple(spans))


def load_source(folder):
    source = folder / EN["repository"] / EN["file"]
    raw = canonicalize_newlines(source.read_bytes())
    if hashlib.sha256(raw).hexdigest() != EN["sha256"]:
        raise ValueError("SHA-256 английского PUD расходится с манифестом")
    ids = [row["sent_id"] for row in parse_conllu(raw, "en")]
    if len(ids) != MANIFEST["sentences_per_language"]:
        raise ValueError("Размер английского PUD")
    blocks = (b for b in raw.decode("utf-8").split("\n\n") if b.strip())
    return tuple(sentence(sid, block) for sid, block in zip(ids, blocks, strict=True))


def project(raw):
    """Ключ поиска. Строчные и прописные, знаки внутри слов и границы значимы."""
    chars = []
    if any(c.isalpha() and c not in APOSTROPHES and
           not unicodedata.name(c, "").startswith("LATIN ") for c in raw):
        return None
    for c in unicodedata.normalize("NFD", raw):
        if c.isascii() and c.isalnum():
            chars.append(c)
        elif (unicodedata.category(c) == "Mn" and unicodedata.combining(c)
              and chars and chars[-1].isalpha()):
            continue
        elif c == " " or c in HYPHENS:
            chars.append(" ")
        elif c in APOSTROPHES:
            chars.append("'")
        else:
            return None
    # Внутри названия допускается апостроф в начале очередного слова.
    key = "".join(chars).replace(" '", " ")
    return key if re.fullmatch(r"[A-Z][A-Za-z0-9]*(?:[ '][A-Za-z0-9]+)*", key) else None


def candidates(row, keys):
    """Только непрерывные отрезки целых токенов того же предложения."""
    found = defaultdict(dict)
    text = row.text
    for i, (start, _) in enumerate(row.spans):
        if not text[start].isupper():
            continue
        if start > 1 and text[start - 1] in HYPHENS + APOSTROPHES and text[start - 2].isalnum():
            continue
        for left, end in row.spans[i:]:
            tok = text[left:end]
            # Не спутать отдельную кавычку с апострофом внутри токена.
            if tok in APOSTROPHES and left and text[left - 1] == " ":
                break
            if len(tok) == 1 and not tok.isalnum() and tok not in HYPHENS + APOSTROPHES:
                break
            if end < len(text) and text[end] in HYPHENS:
                continue
            if end < len(text) and text[end] in APOSTROPHES and end + 1 < len(text):
                # Разрешаем отдельно размеченное английское притяжательное окончание.
                if text[end + 1].isalnum() and not re.match(r"s\b", text[end + 1:]):
                    continue
            raw = text[start:end]
            key = project(raw)
            if key in keys:
                # Несколько повторов точно того же написания не доказывают тождества объектов.
                found[key].setdefault(raw, (start, end))
    return found


@dataclass(frozen=True)
class Label:
    position: int
    slot: int
    name: str
    state: str
    span: tuple[int, int] | None = None

    def original(self, row):
        if not self.span:
            return None
        a, b = self.span
        raw = row.text[a:b]
        key = project(raw)
        if not (0 <= a < b <= len(row.text)) or key is None or key != project(self.name):
            raise ValueError("Отрезок не восстанавливает ключ имени")
        # На обратном пути шаблон задаёт только вид разделителей.
        back = "".join("-" if sep == "-" and c == " " else c
                       for c, sep in zip(key, self.name, strict=True))
        if back != self.name:
            raise ValueError("Не восстановлено историческое написание")
        return raw


def classify(position, form, row):
    names = [name[1:-1] for name in re.findall(NAME, form)]
    if not names:
        return
    matches = candidates(row, {project(name) for name in names})
    for slot, name in enumerate(names, 1):
        hits = matches.get(project(name), {})
        if len(hits) != 1:
            yield Label(position, slot, name, "ambiguous" if hits else "missing")
        else:
            (raw, span), = hits.items()
            yield Label(position, slot, name, "exact" if raw == name else "restored", span)


@dataclass(frozen=True)
class Audit:
    size: int
    cards_hash: str
    labels: tuple[Label, ...]

    def index(self):
        # Для совпавших форм дополнительная запись не нужна.
        refs = [[x.position, x.slot, *x.span] for x in self.labels if x.state == "restored"]
        payload = dict(version=VERSION, source=EN["sha256"], size=self.size,
                       cards=self.cards_hash, spans=refs)
        return (json.dumps(payload, separators=(",", ":"), sort_keys=True) + "\n").encode("ascii")


def audit(deck, rows, limit=None):
    if limit is None:
        limit = len(deck)
    if not 1 <= limit <= len(deck):
        raise ValueError(f"Ожидается от 1 до {len(deck)} карточек")
    digest = hashlib.sha256()
    labels = []
    for item in list(deck.values())[:limit]:
        if not 1 <= item.position <= len(rows) or item.sid != rows[item.position - 1].sid:
            raise ValueError(f"{item.position}: ID перевода и источника не совпадают")
        # Дигест карточки уже связывает позицию, ID, запись и использованные глоссы.
        digest.update(bytes.fromhex(item.digest))
        labels.extend(classify(item.position, item.form, rows[item.position - 1]))
    return Audit(limit, digest.hexdigest(), tuple(labels))


def verify(data, expected, rows):
    """Повторное построение по двум входам обнаруживает также пропуски и подмену ссылки."""
    if data != expected.index():
        raise ValueError("Индекс устарел или изменён")
    refs = {(p, i): (a, b) for p, i, a, b in json.loads(data)["spans"]}
    for item in expected.labels:
        row = rows[item.position - 1]
        span = refs.pop((item.position, item.slot), None)
        if span is not None:
            raw = row.text[slice(*span)]
        elif item.state == "exact":
            raw = item.name
        else:
            raw = None
        if raw != item.original(row):
            raise ValueError("Расхождение при восстановлении написания")
    if refs:
        raise ValueError("Лишняя ссылка в индексе")


def checked(folder, limit=None):
    rows = load_source(folder)
    deck = build()
    # Существующие пересказы привязаны к исходному дайджесту вместе с глоссами.
    # Новые, ещё не проверенные карточки также могут участвовать в подсчёте.
    reviewed = {card.sid for card, *_ in reviews(deck)}
    result = audit(deck, rows, limit)
    count = sum(sid in reviewed for sid in list(deck)[:result.size])
    return rows, result, count


def write_new(path, data):
    with path.open("xb") as out:
        out.write(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="каталог закреплённых PUD r2.19")
    parser.add_argument("--limit", type=int, help="число первых карточек в порядке перевода")
    parser.add_argument("--position", type=int, action="append", default=[],
                        help="показать обе формы в одной позиции PUD")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write-index", type=Path, help="создать новый индекс без строк корпуса")
    group.add_argument("--check-index", type=Path, help="сверить индекс с источником и переводами")
    args = parser.parse_args()
    try:
        rows, result, reviewed = checked(args.source, args.limit)
        data = result.index()
        if args.check_index:
            with args.check_index.open("rb") as src:
                data = src.read(len(data) + 1)
        verify(data, result, rows)
        if set(args.position) - set(ORDER[:result.size]):
            parser.error("Позиция вне выбранных карточек")
        if args.write_index:
            write_new(args.write_index, data)
    except (OSError, ValueError) as error:
        parser.error(str(error))

    counts = Counter(x.state for x in result.labels)
    print(f"Карточек {result.size}, привязано пересказов {reviewed}, имён {len(result.labels)}")
    print(f"Без изменений {counts['exact']}, восстановлено {counts['restored']}, "
          f"разных оригиналов {counts['ambiguous']}, нет соответствия {counts['missing']}")
    print(f"Индекс {len(data)} байт, SHA-256 {hashlib.sha256(data).hexdigest()}")
    print(f"UD English PUD r2.19 · Google · {MANIFEST['license']} · {MANIFEST['license_url']}")
    for item in result.labels:
        if item.position in args.position:
            row = rows[item.position - 1]
            name = item.original(row)
            print(f"{item.position}.{item.slot} {row.sid} {item.state} "
                  f"‹{item.name}› | {name!r}")


if __name__ == "__main__":
    main()
