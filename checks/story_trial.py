"""Read the public miniatures, measure whole utterances and issue a key-free sheet."""
import argparse
import csv
from dataclasses import dataclass, replace
import hashlib
from pathlib import Path
import re
from statistics import median
import sys

from sense_frequency import ROOT, VOWELS, inventory

SOURCE = ROOT / "Корпус" / "Сюжеты.md"
WORD = r"[аиоуэпбтквсмнрл]+"
LINE = re.compile(rf"(?:— )?{WORD}(?:,? {WORD}|[.?!] (?:— )?{WORD})*[.?!]")
HEADER = ("code", "form", "reading")
REQUEST = "мо ролу мит то."


@dataclass(frozen=True)
class Story:
    number: str
    scene: str
    context: str
    compact: str
    expanded: str
    key: str
    details: str

    def form(self, full=False):
        return self.context + " " + (self.expanded if full else self.compact)


def cost(form):
    return {
        "words": len(re.findall(WORD, form)),
        "beats": sum(c in VOWELS for c in form),
        "letters": sum(c.isalpha() for c in form),
        "signs": sum(not c.isspace() for c in form),
        "turns": form.count("—") or 1,
        "ends": sum(c in ".?!" for c in form),
        "commas": form.count(","),
    }


def one_repeat(story):
    """Conditional cost only. Neither arm has observed repeat requests yet."""
    return cost(story.form() + " " + REQUEST + " " + story.form(True))["beats"]


def build(source=None):
    if source is None:
        source = SOURCE.read_text(encoding="utf-8-sig")
    stock = inventory()
    deck = []
    sections = source.split("## Слепая передача")
    if len(sections) != 2:
        raise ValueError("Проверьте границу таблицы сюжетов")
    for line in sections[0].splitlines():
        if not re.match(r"^\| \d+ \|", line):
            continue
        cells = [x.strip() for x in line.split("|")]
        if (len(cells) != 9 or cells[0] or cells[-1] or not all(cells[1:-1])
                or cells[1] != f"{len(deck)+1:02d}"):
            raise ValueError(f"Структура строки {line}")
        for i in (3, 4, 5):
            if not re.fullmatch("`[^`]+`", cells[i]):
                raise ValueError(f"Неверные границы {cells[1]}")
            text = cells[i][1:-1]
            if not LINE.fullmatch(text):
                raise ValueError(f"Запись {cells[1]} · {text}")
            unknown = set(re.findall(WORD, text)) - stock.keys()
            if unknown:
                raise ValueError(f"Проба вне Атласа {cells[1]} · {sorted(unknown)}")
            cells[i] = text
        story = Story(*cells[1:-1])
        if re.findall("[—,.!?]", story.compact) != re.findall("[—,.!?]", story.expanded):
            raise ValueError(f"Смена голосов или пунктуации {story.number}")
        deck.append(story)
    if len(deck) != 8 or any(len({s.form(f) for s in deck}) != len(deck) for f in (True, False)):
        raise ValueError("Нужны восемь разных сюжетов")
    return deck


def protected(deck):
    """Keep the supplied closing word only after a final embedded question."""
    result = []
    for story in deck:
        short = story.compact
        if short.endswith((" эм.", " лам.", " лим.")) and story.expanded.endswith(" эт."):
            candidate = short[:-1] + " эт."
            if candidate.split(". ")[-1] != story.expanded.split(". ")[-1]:
                raise ValueError(f"Изменилась и другая часть фразы {story.number}")
            story = replace(story, compact=candidate)
        result.append(story)
    return result


def sheet(deck, full=False):
    items = {}
    for story in deck:
        form = story.form(full)
        code = hashlib.sha256(form.encode()).hexdigest()[:16]
        if code in items:
            raise ValueError("Повтор кода")
        items[code] = (form, story)
    return dict(sorted(items.items()))


def blind(deck, full, out):
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(HEADER)
    for code, (form, _) in sheet(deck, full).items():
        writer.writerow((code, form, ""))


def collect(deck, full, src):
    pending = sheet(deck, full)
    answers = []
    rows = csv.reader(src, delimiter="\t", strict=True)
    if next(rows, []) != list(HEADER):
        raise ValueError("Проверьте заголовок")
    for row in rows:
        if len(row) != 3:
            raise ValueError("Проверьте поля")
        code, form, reading = row
        pair = pending.pop(code, None)
        if not pair or pair[0] != form:
            raise ValueError("Изменённый стимул, чужой код или повтор")
        if not reading or reading.strip() != reading or len(reading) > 4096 or not reading.isprintable():
            raise ValueError("Нужен непустой пересказ в одной строке")
        answers.append((pair[1].number, code, reading))
    if pending:
        raise ValueError("Не все пересказы получены")
    return sorted(answers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--blind", action="store_true", help="выдать пустой лист для пересказа")
    mode.add_argument("--collect", type=Path, help="проверить заполненный лист")
    form = parser.add_mutually_exclusive_group()
    form.add_argument("--full", action="store_true", help="использовать развёртки для слепой пробы")
    form.add_argument("--protect", action="store_true", help="сохранить эт после внутреннего вопроса")
    args = parser.parse_args()
    deck = build()
    if args.protect:
        deck = protected(deck)
    if args.blind:
        blind(deck, args.full, sys.stdout)
    elif args.collect:
        with args.collect.open(encoding="utf-8-sig", newline="") as src:
            answers = collect(deck, args.full, src)
        print("№", "code", "reading", sep="\t")
        for answer in answers:
            print(*answer, sep="\t")
    else:
        for story in deck:
            print(story.number, cost(story.context)["beats"], cost(story.form()),
                  cost(story.form(True)), "с одним повтором", one_repeat(story))
        for kind in ("words", "beats", "letters", "signs"):
            for name, forms in [("завязка", [s.context for s in deck]),
                                ("основной", [s.form() for s in deck]),
                                ("полный", [s.form(True) for s in deck])]:
                values = [cost(form)[kind] for form in forms]
                print(kind, name, sum(values), median(values), min(values), max(values))
        print("Реплики или монологи, концы предложений и запятые",
              *(sum(cost(s.form())[k] for s in deck) for k in ("turns", "ends", "commas")))
        print("Разных форм", len({w for s in deck for f in (True, False)
                                  for w in re.findall(WORD, s.form(f))}))


if __name__ == "__main__":
    main()
