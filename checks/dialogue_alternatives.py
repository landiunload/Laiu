"""TALK 4б · Варианты без новых слов. Разбор не равен сохранению намерения."""
import argparse
from collections import Counter
from dataclasses import dataclass, replace
from hashlib import sha256
from pathlib import Path
import re

import dialogue_practice as practice
import dialogue_release as base
import preference_grammar as grammar
from preference_profiles import profile

DOCUMENT = base.CANDIDATES.with_name("Варианты диалогов.md")
BASELINE = "821606b2497c81ea9e818063a0e3e938bc953b8c07f072f51650313f333cc96a"
ARCHIVE = DOCUMENT.with_name("dialogue-alternatives-back.tsv")
ARCHIVE_SHA256 = "32ed452dd82f59f4fbb42820b1c780fd5429e0cd65b293f6591994a06d7cf3da"
MODES = ("выбор", "карта", "часть", "контроль")


@dataclass(frozen=True)
class Variant:
    text: str
    mode: str
    meaning: str
    limit: str


def read(text=None):
    if text is None:
        text = DOCUMENT.read_text(encoding="utf-8-sig")
    table = {}
    for line in text.splitlines():
        if not re.match(r"^\|\s*\d", line):
            continue
        _, label, spoken, mode, meaning, limit, end = map(str.strip, line.split("|"))
        if (end or not re.fullmatch(r"[0-9]{3}[АБ]", label) or label in table
                or not re.fullmatch(r"`[^`]+`", spoken) or mode not in MODES
                or any(not s or not s.isprintable() or s == "—" for s in (meaning, limit))):
            raise ValueError(f"Проверьте вариант {label}")
        table[label] = Variant(spoken[1:-1], mode, meaning, limit)
    return table


def build(table):
    """Only alter the spoken sides. Trial flags and Russian goals belong to the baseline."""
    edits = practice.edits()
    lesson = practice.build(base.build(), edits)
    selected = [p for p in lesson if p.pending]
    if base.fingerprint(selected) != BASELINE:
        raise ValueError("Практика изменилась. Пересмотрите варианты.")
    expected = {f"{p.number:03d}{side}" for p in selected for side in p.pending}
    if set(table) != expected:
        raise ValueError(f"Расхождение сторон {sorted(expected ^ table.keys())}")

    stock = base.inventory()
    variants = []
    for pair in selected:
        turns = [pair.a, pair.b]
        for i, side in enumerate(base.SIDES):
            key = f"{pair.number:03d}{side}"
            if key in table:
                item = table[key]
                choice = edits[key].condition in ("вода", "звёзды")
                if choice != (item.mode == "выбор") or (choice and item.text != edits[key].text):
                    raise ValueError(f"Подменено условие одного выбора {key}")
                if item.text == turns[i]:
                    raise ValueError(f"Повтор исходной пробы {key}")
                turns[i] = item.text
            if outside := base._outside(turns[i], stock):
                raise ValueError(f"Вне Атласа {key} {sorted(outside)}")
        variants.append(replace(pair, a=turns[0], b=turns[1]))
    practice.singles(variants)  # A repeated turn would invalidate code-based matching.
    return selected, variants


def sentences(table):
    for key, item in table.items():
        for i, phrase in enumerate(re.split(r"(?<=[.!?]) ", item.text), 1):
            yield "варианты", key, i, phrase


def archive(cards, path=ARCHIVE):
    """Lock both actual blind readings to these words and these turn pairings."""
    with path.open(encoding="utf-8-sig") as file:
        rows = list(practice.rows(file, practice.HEAD))
    expected = {(side, code, pair) for code, (_, side, pair) in practice.singles(cards).items()}
    if len(rows) != len(expected) or {tuple(row[:3]) for row in rows} != expected:
        raise ValueError("Архив не соответствует предъявленным репликам и парам")
    canonical = "\n".join([practice.HEAD, *sorted("\t".join(row) for row in rows), ""])
    if sha256(canonical.encode()).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("Пересказы изменились")
    return {side: (alone, joint) for side, _, _, alone, joint in rows}


def check(table, original, variants):
    """Whole utterances and separately presented sentences are different experiments."""
    print("Стороны по режимам", dict(Counter(v.mode for v in table.values())))
    for label, cards in (("Практика", original), ("Варианты", variants)):
        turns = {f"{p.number:03d}{side}": text for p in cards
                 for side, text in zip(base.SIDES, (p.a, p.b), strict=True)}
        results = grammar.inspect(list(turns.values()))
        missed = [k for k, r in zip(turns, results, strict=True) if r["status"] != "ok"]
        print(label, "· слова, доли, буквы", practice.costs(cards),
              "· стыки", sum(profile(text).marked_joins for text in turns.values()),
              "· целиком", len(turns) - len(missed), "из", len(turns))
        print("Без полного разбора", *missed)
    counts, details = grammar.assess(sentences(table))
    if counts["covered_only_original_accepted"] != counts["presentations"]:
        raise ValueError("Пересмотрите разбор или конкурирующие границы слов")
    print("По предложениям", dict(sorted(counts.items())))
    for _, key, i, text, _, _, outcomes, _ in details:
        if outcomes["check"]:
            print("Есть разбиение для проверки", key, i, text)
    readings = archive(variants)
    same = {key for key, (one, two) in readings.items() if one == two}
    print("Дословно совпали пересказы", len(same), "из", len(readings),
          "· на изменённых сторонах", len(same & table.keys()), "из", len(table))


def show(pair, table, readings):
    lines = [f"Эксперимент {pair.number:03d} · исходная цель и границы варианта"]
    for side, text, goal in (("А", pair.a, pair.ru_a), ("Б", pair.b, pair.ru_b)):
        lines.append(f"{side} · цель «{goal}»")
        key = f"{pair.number:03d}{side}"
        item = table.get(key)
        if item:
            lines.extend((f"{item.mode} · {text}", f"Смысл · {item.meaning}", f"Граница · {item.limit}"))
        else:
            lines.append(f"Без изменения · {text}")
        alone, joint = readings[key]
        lines.extend((f"Пересказ отдельно · {alone}", f"Пересказ в паре · {joint}"))
    if expanded := base.polar(pair.a, pair.b):
        lines.append(f"Начало ответа Б в этой паре · {expanded}")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="сравнить цену, проверить разбор и границы слов")
    mode.add_argument("--scene", type=int, help="одна пара с указанием потерь")
    mode.add_argument("--blind", choices=("alone", "pairs", "lex"), help="выдача без ключа")
    mode.add_argument("--compare", type=Path, nargs=2, metavar=("ALONE", "PAIRS"))
    args = parser.parse_args()
    try:
        table = read()
        original, cards = build(table)
        if args.check:
            check(table, original, cards)
        elif args.blind:
            print(practice.blind(cards, args.blind))
        elif args.compare:
            one, two = args.compare
            with one.open(encoding="utf-8-sig") as a, two.open(encoding="utf-8-sig") as b:
                print(practice.collect(cards, a, b))
        else:
            pair = next((p for p in cards if p.number == args.scene), None)
            if pair is None:
                parser.error("Нужен номер одной из спорных пар")
            print(show(pair, table, archive(cards)))
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
