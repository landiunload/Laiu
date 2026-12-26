"""TALK 3д/4б. Assemble the practice edition and replay two independent readings."""
import argparse
from dataclasses import dataclass, replace
from hashlib import sha256
from pathlib import Path
import re

import dialogue_release as base

EDITS = base.CANDIDATES.with_name("dialogue-practice.tsv")
ARCHIVE = base.CANDIDATES.with_name("dialogue-practice-back.tsv")
ARCHIVE_SHA256 = "ca6ad9c297cba6f7b70c995bf300b345acef4e9ccd906a4e88060438b22c9d0d"
CONDITIONS = {"013Б": "вода", "038А": "звёзды", "024А": "цель", "030А": "цель"}
SINGLE = "Код\tLaiu\tПересказ"
HEAD = "Сторона\tКод реплики\tКод пары\tОтдельно\tВ паре"
# Glosses actually issued with the two blind decks. They remain experimental.
TRIALS = {
    "тун": "ждать кого-то", "пум": "помогать кому-то", "вэл": "обнимать", "вэн": "усталый",
    "малэ": "пожалуйста, прошу", "мэмиам": "сновидения", "мэра": "сказка", "пур": "утро",
    "лав": "рядом с", "нэн": "за ориентиром со стороны говорящего", "лан": "вместе с",
    "рэв": "до начала периода или события", "лэм": "на тему",
    "мэс": "уже, к моменту отсчёта", "тумлэ": "сегодня", "тумлу": "завтра",
}


@dataclass(frozen=True)
class Edit:
    text: str
    condition: str
    note: str


def rows(stream, header):
    if next(stream, "").rstrip("\r\n") != header:
        raise ValueError(f"Ожидался заголовок {header}")
    for i, line in enumerate(stream, 2):
        fields = line.rstrip("\r\n").split("\t")
        if len(fields) != header.count("\t") + 1 or any(
                not s or len(s) > 4096 or s != s.strip() or not s.isprintable() for s in fields):
            raise ValueError(f"Неверные поля в строке {i}")
        yield fields


def edits(path=EDITS):
    table = {}
    with path.open(encoding="utf-8-sig") as file:
        for label, form, condition, note in rows(file, "Сторона\tПроизнести\tУсловие\tРешение"):
            if not re.fullmatch(r"(?:00[1-9]|0[1-9][0-9]|100)[АБ]", label) or label in table:
                raise ValueError(f"Неверная или повторная сторона {label}")
            if condition != CONDITIONS.get(label, "—") or (condition != "—" and form == "="):
                raise ValueError(f"Условие {label}")
            table[label] = Edit(form, condition, note)
    return table


def build(deck, table, *, one_visible=False, trial=False):
    """Default to explicit destinations. Only the test used shortened destinations."""
    stock = base.inventory()
    result = []
    remaining = table.copy()
    for pair in deck:
        turns = [pair.a, pair.b]
        permits = list(pair.permits)
        for i, side in enumerate(base.SIDES):
            label = f"{pair.number:03d}{side}"
            entry = remaining.pop(label, None)
            if entry is None:
                if side in pair.trials:
                    raise ValueError(f"Нет решения {label}")
                continue
            if entry.text == "=":
                continue
            outside = base._outside(entry.text, stock)
            previous = permits[i].split()
            if not outside <= set(previous) or entry.text == turns[i]:
                raise ValueError(f"Чужая проба или повтор {label}")
            choice = entry.condition in ("вода", "звёзды")
            if choice != (permits[i] == "+"):
                raise ValueError(f"Неверный допуск выбора {label}")
            if not trial and (entry.condition == "цель" or (choice and not one_visible)):
                continue
            turns[i] = entry.text
            # A restricted choice replaces the entire trial question in the exercise only.
            keep = [w for w in previous if w in outside or (w == "+" and not choice)]
            permits[i] = " ".join(keep) or "—"
        result.append(replace(pair, a=turns[0], b=turns[1], permits=tuple(permits)))
    if remaining or len({p.code for p in result}) != len(deck):
        raise ValueError("Лишняя пометка или повтор пары")
    return result


def selection(deck, table):
    """Take both sides whenever at least one of them needed review."""
    numbers = {int(label[:3]) for label in table}
    return [p for p in build(deck, table, trial=True) if p.number in numbers]


def singles(cards):
    index = {}
    for pair in cards:
        for side, turn in zip(base.SIDES, (pair.a, pair.b), strict=True):
            code = sha256(turn.encode()).hexdigest()[:16]
            if code in index:
                raise ValueError("Повтор кода отдельной реплики")
            index[code] = (turn, f"{pair.number:03d}{side}", pair.code)
    return index


def blind(cards, layout):
    if layout == "pairs":
        return base.blind(cards)
    if layout == "alone":
        lines = (f"{key}\t{turn}\t" for key, (turn, _, _) in sorted(singles(cards).items()))
        return "\n".join([SINGLE, *lines])
    if layout != "lex":
        raise ValueError(f"Формат выдачи {layout}")
    stock = base.inventory()
    words = {w for p in cards for s in (p.a, p.b) for w in base.TOKEN.findall(s) if w.isalpha()}
    glosses = (f"{w}\t{stock[w]['d'] if w in stock else TRIALS[w]}" for w in sorted(words))
    return "\n".join(["Слово\tЗначение", *glosses])


def collect(cards, alone, pairs):
    joint = base.compare(cards, pairs)
    expected = singles(cards)
    output = []
    for code, text, reading in rows(alone, SINGLE):
        item = expected.pop(code, None)
        if not item or item[0] != text:
            raise ValueError(f"Повтор или замена реплики {code}")
        _, label, group = item
        second = joint[group][base.SIDES.index(label[-1])]
        if len(second) > 4096 or second.strip() != second:
            raise ValueError(f"Проверьте пересказ {label}")
        output.append("\t".join((label, code, group, reading, second)))
    if expected:
        raise ValueError("Неполная выдача отдельных реплик")
    return "\n".join([HEAD, *sorted(output)])


def archive(cards, path=ARCHIVE):
    expected = singles(cards)
    answers, records = {}, []
    with path.open(encoding="utf-8-sig") as file:
        for label, code, pair, alone, together in rows(file, HEAD):
            item = expected.pop(code, None)
            if not item or item[1:] != (label, pair):
                raise ValueError(f"Нужна новая обратная проверка {label}")
            answers[label] = alone, together
            records.append("\t".join((label, code, pair, alone, together)))
    if expected:
        raise ValueError("Неполный архив")
    raw = "\n".join([HEAD, *sorted(records), ""])
    if sha256(raw.encode()).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("Сохранённые пересказы изменились")
    return answers


def costs(deck):
    return base.costs(base.TOKEN.findall(turn) for p in deck for turn in (p.a, p.b))


def show(pair, table, answers=None):
    lines = [base.report(pair)]
    for side in base.SIDES:
        key = f"{pair.number:03d}{side}"
        if key in table:
            entry = table[key]
            if entry.condition in ("вода", "звёзды") and entry.text not in (pair.a, pair.b):
                lines.append(f"{side} · Для задания с одним видимым выбором есть вариант --one-visible.")
            else:
                lines.append(f"{side} · {entry.note}")
        if answers:
            alone, together = answers[key]
            lines.extend([f"{side} отдельно · {alone}", f"{side} в паре · {together}"])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--all", action="store_true", help="все 100 пар")
    mode.add_argument("--scene", type=int, help="одна пара от 1 до 100")
    mode.add_argument("--cost", action="store_true", help="слова, доли, буквы и открытые пробы")
    mode.add_argument("--blind", choices=("alone", "pairs", "lex"), help="повторить выдачу без ответов")
    mode.add_argument("--compare", type=Path, nargs=2, metavar=("ALONE", "PAIRS"))
    mode.add_argument("--archive", action="store_true", help="показать проверенные варианты и оба пересказа")
    parser.add_argument("--one-visible", action="store_true",
                        help="в 013 и 038 доступны только показанные варианты и нужен ровно один ответ")
    args = parser.parse_args()
    if args.one_visible and not args.all and args.scene is None:
        parser.error("--one-visible требует --all или --scene")
    deck, table = base.build(), edits()
    cards = selection(deck, table)
    if args.blind:
        print(blind(cards, args.blind))
        return
    if args.compare:
        one, two = args.compare
        try:
            with one.open(encoding="utf-8-sig") as a, two.open(encoding="utf-8-sig") as b:
                print(collect(cards, a, b))
        except (ValueError, OSError) as exc:
            parser.error(str(exc))
        return
    print("Эксперимент. Русская строка задаёт цель упражнения.")
    lesson = build(deck, table, one_visible=args.one_visible)
    if args.cost:
        for heading, version in (("Кандидаты", deck), ("Практика", lesson),
                                 ("Один выбор", build(deck, table, one_visible=True)),
                                 ("Выдача на пересказ", cards)):
            print(heading, len(version), costs(version), "пробных реплик", sum(len(p.pending) for p in version),
                  "пар с пробами", sum(bool(p.pending) for p in version))
        return
    if args.scene is not None:
        if not 1 <= args.scene <= len(lesson):
            parser.error("Номер от 1 до 100")
        lesson = [lesson[args.scene - 1]]
    if args.archive:
        print("Показаны предъявленные формы. Переводчики не видели условий и русских целей.")
        readings = archive(cards)
        print("\n\n".join(show(p, table, readings) for p in cards))
    else:
        print("\n\n".join(show(p, table) for p in lesson))


if __name__ == "__main__":
    main()
