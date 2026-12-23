"""4б · Assemble the experimental dialogue deck without copying the source corpus."""
import argparse
import hashlib
import re
from dataclasses import dataclass
from pathlib import Path

from sense_frequency import DIALOGUES, TOKEN, VOWELS, dialogues, inventory

CANDIDATES = DIALOGUES.with_name("Диалоги 1.0.md")
ARCHIVE = DIALOGUES.with_name("dialogue-back-52bf8e3.tsv")
ARCHIVE_SHA256 = "f45378b079576444902460018e75a0789ab557aec9b438c34bc776a07ca939cb"
SIDES = "АБ"
COLUMNS = "Код\tLaiu А\tLaiu Б\tПересказ А\tПересказ Б"
ARCHIVE_COLUMNS = "Код\tПересказ А\tПересказ Б"
WORD = r"[аэиоупбтквсмнрл]+"
FORM = re.compile(rf"{WORD}(?:[,.!?]? {WORD})*[.!?]")
SWAP = {"и": "а", "а": "и", "сули": "сула", "сула": "сули"}


@dataclass(frozen=True)
class Pair:
    number: int
    a: str
    b: str
    ru_a: str
    ru_b: str
    trials: str
    permits: tuple[str, str]

    @property
    def pending(self):
        return "".join(side for side, flag in zip(SIDES, self.permits) if flag != "—")

    @property
    def code(self):
        return hashlib.sha256(f"{self.a}\n{self.b}".encode()).hexdigest()[:12]


def _patches(text):
    patches = {}
    for line in text.splitlines():
        if not re.match(r"^\| \d", line):
            continue
        _, side, spoken, permits, note, end = map(str.strip, line.split("|"))
        if (end or not note or not re.fullmatch(rf"—|\+|{WORD}(?: {WORD})*(?: \+)?", permits)
                or not re.fullmatch(r"\d{3}[АБ]", side)
                or side in patches or not re.fullmatch(r"`[^`]+`", spoken)):
            raise ValueError(f"Проверьте строку {line}")
        patches[side] = spoken[1:-1], permits
    return patches


def _outside(form, stock):
    if not FORM.fullmatch(form):
        raise ValueError(f"Неполная реплика {form}")
    return {w for w in TOKEN.findall(form) if w.isalpha() and w not in stock}


def build(source=None, overlay=None):
    if source is None:
        source = DIALOGUES.read_text(encoding="utf-8-sig")
    if overlay is None:
        overlay = CANDIDATES.read_text(encoding="utf-8-sig")
    stock = inventory()
    patches = _patches(overlay)
    turns = list(dialogues(source))  # strict scene order, both quoted turns
    trial_words = {w for turn in turns for w in turn if w.isalpha() and w not in stock}
    deck = []
    for line in source.splitlines():
        if not re.match(r"^\| [0-9]{3} ", line):
            continue
        _, number, ru_a, a, ru_b, b, note, end = map(str.strip, line.split("|"))
        match = re.match(r"Проба (АБ|А|Б) · ", note)
        trials = match[1] if match else ""
        if end or not ru_a or not ru_b or (not trials and note.startswith("Проба")):
            raise ValueError(f"Неполная сцена {number}")
        output = []
        flags = []
        for side, original in zip(SIDES, (a, b), strict=True):
            label = number + side
            form = original[1:-1]
            if side in trials:
                if label not in patches:
                    raise ValueError(f"Нет решения для {label}")
                form, permits = patches.pop(label)
            else:
                permits = "—"
            words = set(permits.split()) - {"+", "—"}
            if words != _outside(form, stock) or not words <= trial_words:
                raise ValueError(f"Не совпадают допуски для {label}")
            output.append(form)
            flags.append(permits)
        deck.append(Pair(int(number), *output, ru_a, ru_b, trials, tuple(flags)))
    if patches or len({pair.code for pair in deck}) != 100:
        raise ValueError("Повтор реплики целой пары или лишняя пометка")
    return deck


def polar(question, reply, *, intact=True):
    """Expand only the initial polar particle for one intact turn of this deck."""
    if (not intact or question.count("?") != 1 or not question.endswith("?")
            or not FORM.fullmatch(question) or not FORM.fullmatch(reply)):
        return None
    answer = re.match(r"^(ла|ли)[.,!]", reply)
    if not answer:
        return None
    # In 027 the initial sentence points out a tree. A vocative is outside the question.
    clause = question.rsplit(".", 1)[-1].rsplit(",", 1)[-1]
    tokens = TOKEN.findall(clause)
    if len(tokens) < 3 or tokens[-2] not in ("эм", "лам", "лим"):
        return None
    body = tokens[:-2]
    first = int(body[0] in ("тумлу", "лэлэ", "мэс"))
    if first >= len(body):
        return None
    if body[first] not in ("и", "а", "ну", "ил", "то"):
        body.insert(first, "а")
    predicate = first + 1
    if predicate >= len(body):
        return None
    if answer[1] == "ли":
        if body[predicate] == "ли":
            body.pop(predicate)
        else:
            body.insert(predicate, "ли")
    return " ".join(SWAP.get(word, word) for word in body) + "."


def report(pair, readings=None):
    lines = [f"{pair.number:03d}"]
    for i, (text, ru) in enumerate(((pair.a, pair.ru_a), (pair.b, pair.ru_b))):
        lines.append(f"{SIDES[i]} · {text} — {ru}")
        if pair.permits[i] != "—":
            lines.append(f"Проба · {pair.permits[i]}")
        if readings is not None:
            lines.append(f"Пересказ · {readings[pair.code][i]}")
    if expanded := polar(pair.a, pair.b):
        lines.append(f"Начало ответа Б · {expanded}")
    return "\n".join(lines)


def fingerprint(deck):
    rows = (f"{report(p)}\n{p.trials}" for p in deck)
    return hashlib.sha256("\n".join(rows).encode()).hexdigest()


def costs(turns):
    """Whole exchanges, including the first question and any repeated material."""
    words = [word for turn in turns for word in turn if word.isalpha()]
    letters = "".join(words)
    return len(words), sum(c in VOWELS for c in letters), len(letters)


def blind(deck):
    """Keep a pair together, remove the source order, targets, notes and trial flags."""
    rows = (f"{p.code}\t{p.a}\t{p.b}\t\t" for p in deck)
    return "\n".join([COLUMNS, *sorted(rows)])


def compare(deck, stream, *, archive=False):
    """Only the fixed archive omits the original turns, which determine pair.code."""
    header = ARCHIVE_COLUMNS if archive else COLUMNS
    if next(stream, "").rstrip("\r\n") != header:
        raise ValueError("Неверные столбцы TSV")
    expected = {p.code: p for p in deck}
    if len(expected) != len(deck):
        raise ValueError("Повтор кода исходной пары")
    readings = {}
    for i, row in enumerate(stream, 2):
        fields = row.rstrip("\r\n").split("\t")
        if len(fields) != (3 if archive else 5):
            raise ValueError(f"Неверное число полей в строке {i}")
        code, *utterances, first, second = fields
        pair = expected.pop(code, None)
        if not pair or (not archive and utterances != [pair.a, pair.b]):
            raise ValueError(f"Изменённая или повторная пара в строке {i}")
        if any(not s.strip() or not s.isprintable() for s in (first, second)):
            raise ValueError(f"Проверьте оба пересказа в строке {i}")
        readings[code] = first, second
    if expected:
        raise ValueError(f"Не хватает пар — {len(expected)}")
    if archive:
        # A code identifies the stimulus. Pin its answers too, independent of row order.
        rows = ("\t".join((code, *readings[code])) for code in sorted(readings))
        snapshot = "\n".join([header, *rows, ""])
        if hashlib.sha256(snapshot.encode()).hexdigest() != ARCHIVE_SHA256:
            raise ValueError("Изменены сохранённые пересказы или их соответствие кодам")
    return readings


def main():
    parser = argparse.ArgumentParser(description="Кандидаты LaiU 1.0 · независимый пересказ")
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--all", action="store_true", help="все пары с ключом")
    modes.add_argument("--cost", action="store_true", help="сравнить длину полных пар")
    modes.add_argument("--scene", type=int, help="одна сцена от 001 до 100")
    modes.add_argument("--blind", action="store_true", help="TSV без ответов и номеров")
    modes.add_argument("--compare", type=Path, help="показать пересказы из TSV рядом с ключом")
    modes.add_argument("--archive", action="store_true", help="сверить сохранённые пересказы 52bf8e3")
    args = parser.parse_args()
    deck = build()
    if args.cost:
        source = dialogues(DIALOGUES.read_text(encoding="utf-8-sig"))
        print("Слова, доли, буквы · исходные пары", costs(source))
        print("Слова, доли, буквы · кандидаты", costs(
            TOKEN.findall(turn) for pair in deck for turn in (pair.a, pair.b)))
        return
    if args.blind:
        print(blind(deck))
        return
    if args.scene is not None:
        if not 1 <= args.scene <= len(deck):
            parser.error("Номер сцены вне диапазона")
        deck = [deck[args.scene - 1]]
    readings = None
    if args.compare or args.archive:
        try:
            path = ARCHIVE if args.archive else args.compare
            with path.open(encoding="utf-8-sig") as file:
                readings = compare(deck, file, archive=args.archive)
        except (OSError, ValueError) as error:
            parser.error(str(error))
    print("Эксперимент · решение о точности принимает проверяющий")
    print("\n\n".join(report(pair, readings) for pair in deck))


if __name__ == "__main__":
    main()
