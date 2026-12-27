"""Rescore a local laiu-listening-1 export against the current course.

python checks/listening_results.py laiu-listening.json [--lang en]

Only aggregate counts leave the scorer. Browser flags serve as a cross-check.
The export has no recording hash, participant identity or proof of playback.
"""
import argparse
from dataclasses import dataclass
from functools import cache
import json
from pathlib import Path
import re
import sys

import core_ear


MAX_BYTES = 8 * 1024 * 1024
MAX_ROUNDS = 256
MAX_ITEMS = 10_000
MAX_SAFE_INTEGER = 2**53 - 1
ENTRY = {"id", "language", "expected", "typed", "paraphrase", "skipped", "exact", "stream",
         "plays", "attempts", "stops", "failures", "elapsedMs", "afterFirstPlayMs"}
# ECMAScript WhiteSpace + LineTerminator. Python's \s includes extra controls
# and omits the byte order mark, so do not use it to decide word boundaries.
SPACE = "\t\n\v\f\r \xa0\u1680" + "".join(map(chr, range(0x2000, 0x200b))) + "\u2028\u2029\u202f\u205f\u3000\ufeff"
BREAKS = re.compile("[" + re.escape(SPACE + ',.!?…;:«»"“”‘’()[]—–-') + "]+")
LATIN = "aeioupbtkvsmnrlɛɾ"
CYRILLIC = str.maketrans(LATIN, "аэиоупбтквсмнрлэр")


class InvalidExport(ValueError):
    """Contains only fixed diagnostics, never the supplied keys or values."""


def _require(ok, category):
    if not ok:
        raise InvalidExport(category)


def _unique(pairs):
    obj = dict(pairs)
    _require(len(obj) == len(pairs), "JSON")
    return obj


def _reject_number(_):
    raise InvalidExport("JSON")


def _number(value, minimum=0, maximum=MAX_SAFE_INTEGER):
    _require(type(value) is int and minimum <= value <= maximum, "number")
    return value


def _fields(value, keys):
    _require(isinstance(value, dict) and value.keys() == keys, "fields")


def _text(value, limit):
    _require(isinstance(value, str) and len(value) <= limit and "\r" not in value and "\0" not in value,
             "text")
    # HTML maxlength counts UTF-16 code units. Unpaired surrogates are invalid.
    try:
        units = len(value.encode("utf-16-le")) // 2
    except UnicodeEncodeError:
        raise InvalidExport("text") from None
    _require(units <= limit, "text")
    return value


def _words(text):
    # Only complete Latin tokens can match the Cyrillic prompts. A mixed
    # alphabet inside one word must remain a mismatch, even without spaces.
    return tuple(word.translate(CYRILLIC) if all(c in LATIN for c in word) else word
                 for word in BREAKS.split(text.lower()) if word)


@cache
def _bank():
    result = {}
    seen = set()
    for group, rows in core_ear.build().items():
        result[group] = {}
        for row in rows:
            key = row["id"]
            if key in seen:
                raise ValueError("Duplicate course item")
            seen.add(key)
            result[group][key] = row["lines"]
    return result


@dataclass
class Counts:
    rounds: int = 0
    planned: int = 0
    answered: int = 0
    exact: int = 0
    stream: int = 0
    skipped: int = 0
    paraphrases: int = 0
    plays: int = 0
    disagreements: int = 0

    @property
    def boundaries(self):
        return self.stream - self.exact

    @property
    def wrong(self):
        return self.answered - self.stream - self.skipped

    @property
    def remaining(self):
        return self.planned - self.answered


@dataclass
class Report:
    total: Counts
    groups: dict[tuple[str, str], Counts]


def _answer(row, deck, seen, counts):
    _fields(row, ENTRY)
    key = row["id"]
    _require(isinstance(key, str) and key in deck and key not in seen, "id")
    seen.add(key)
    lines = deck[key]
    _require(row["expected"] == lines, "expected")
    _require(row["language"] in ("ru", "en"), "language")
    _require(all(type(row[k]) is bool for k in ("skipped", "exact", "stream")), "flags")
    plays = _number(row["plays"], 1)
    _require(_number(row["attempts"], 1) == plays + _number(row["stops"]) + _number(row["failures"]),
             "attempts")
    _require(_number(row["afterFirstPlayMs"]) <= _number(row["elapsedMs"]), "time")
    meaning = _text(row["paraphrase"], 600)
    _require(meaning == meaning.strip(SPACE), "paraphrase")
    typed = row["typed"]
    skip = row["skipped"]
    _require(isinstance(typed, list) and len(typed) == (0 if skip else len(lines)), "typed")
    exact = stream = not skip
    if not skip:
        for answer, line in zip(typed, lines, strict=True):
            actual = _words(_text(answer, 200))
            _require(actual and "\n" not in answer, "typed")
            expected = _words(line[0])
            exact &= actual == expected
            # Keep turn boundaries even when ignoring spaces.
            stream &= "".join(actual) == "".join(expected)
    counts.answered += 1
    counts.exact += exact
    counts.stream += stream
    counts.skipped += skip
    counts.paraphrases += bool(meaning)
    counts.plays += plays
    counts.disagreements += (exact, stream) != (row["exact"], row["stream"])


def parse(raw: bytes) -> Report:
    """Validate all rounds atomically. No partial result on an invalid export."""
    _require(isinstance(raw, bytes) and 0 < len(raw) <= MAX_BYTES, "size")
    try:
        doc = json.loads(raw.decode("utf-8"), object_pairs_hook=_unique,
                         parse_constant=_reject_number, parse_float=_reject_number)
    except (ValueError, RecursionError):
        raise InvalidExport("JSON") from None
    _fields(doc, {"format", "audio", "rounds"})
    _require(doc["format"] == "laiu-listening-1" and doc["audio"] == "synthetic", "format")
    rounds = doc["rounds"]
    _require(isinstance(rounds, list) and 1 <= len(rounds) <= MAX_ROUNDS, "rounds")
    bank = _bank()
    groups = {}
    entries = 0
    for block in rounds:
        _fields(block, {"group", "mode", "planned", "answers"})
        group, mode = block["group"], block["mode"]
        _require(isinstance(group, str) and group in bank and mode in ("practice", "test"), "group/mode")
        deck = bank[group]
        # "All" can refer to a smaller available pool if some clips failed
        # to load. Early completion keeps planned unchanged in the export.
        planned = _number(block["planned"], 1, len(deck))
        answers = block["answers"]
        _require(isinstance(answers, list) and 1 <= len(answers) <= planned, "answers")
        entries += len(answers)
        _require(entries <= MAX_ITEMS, "size")
        counts = groups.setdefault((group, mode), Counts())
        counts.rounds += 1
        counts.planned += planned
        seen = set()
        for row in answers:
            _answer(row, deck, seen, counts)
    total = Counts(**{key: sum(vars(c)[key] for c in groups.values()) for key in vars(Counts())})
    return Report(total, groups)


def read(path: Path) -> Report:
    _require(not str(path).startswith(("\\\\", "//")), "file")
    try:
        _require(path.is_file(), "file")
        with path.open("rb") as stream:
            raw = stream.read(MAX_BYTES + 1)
    except OSError:
        raise InvalidExport("file") from None
    return parse(raw)


def render(report: Report, lang="ru") -> str:
    en = lang == "en"
    labels = {
        "words": "Слова", "course": "Примеры курса", "dialogues": "Диалоги",
        "transfer": "Дополнительные сцены", "practice": "Тренировка", "test": "Проверка",
    }
    header = ("Set / mode | Rounds | Recorded | Exact | Spaces only | Letter errors | Skipped | "
              "Unanswered | Letters match | Paraphrases | Plays | Flag discrepancies" if en else
              "Набор / режим | Раунды | Записано | Точно | Только пробелы | Ошибки в буквах | Пропуски | "
              "Без ответа | Буквы совпали | Пересказы | Прослушивания | Расхождения флагов")

    def row(name, c):
        return " | ".join(map(str, (name, c.rounds, c.answered, c.exact, c.boundaries, c.wrong,
                                    c.skipped, c.remaining, c.stream, c.paraphrases, c.plays, c.disagreements)))

    lines = [header]
    for key, counts in sorted(report.groups.items()):
        lines.append(row(" / ".join(k.capitalize() if en else labels[k] for k in key), counts))
    lines.append(row("Total" if en else "Всего", report.total))
    lines.append("One dialogue counts as one item. Letter matches include exact matches." if en else
                 "Диалог считается одним заданием. Совпадения букв включают точные ответы.")
    lines.append("Paraphrases are counted only. The file cannot establish comprehension or verify playback." if en else
                 "У пересказов учтено только наличие. Файл не подтверждает понимание или факт воспроизведения.")
    if report.total.disagreements:
        lines.append("Browser flags differ from the recalculated scores." if en else
                     "Флаги браузера расходятся с пересчётом.")
    return "\n".join(lines)


def main(argv=None):
    cli = argparse.ArgumentParser(description="Пересчёт результатов Слух.html · Rescore listening results")
    cli.add_argument("file", type=Path)
    cli.add_argument("--lang", choices=("ru", "en"), default="ru")
    args = cli.parse_args(argv)
    try:
        result = read(args.file)
    except InvalidExport as exc:
        message = "Cannot validate the export" if args.lang == "en" else "Не удалось проверить выгрузку"
        print(f"{message} ({exc})", file=sys.stderr)
        return 2
    print(render(result, args.lang))
    return int(bool(result.total.disagreements))


if __name__ == "__main__":
    sys.exit(main())
