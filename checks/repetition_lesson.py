"""Первый повтор · сверка двух независимых машинных чтений и выдача без ключа."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
from typing import NamedTuple

import dialogue_alternatives as previous
import dialogue_practice as practice
import dialogue_release as base
import preference_grammar as grammar

DOCUMENT = previous.DOCUMENT.with_name("Первый повтор.md")
ARCHIVE = DOCUMENT.with_name("repetition-lesson.tsv")
HEADER = "Код\tLaiu\tКонтроль\tС уроком"
FILES = {"forms": "", "lex": "-lex", "control": "-control", "taught": "-taught"}
# Original TSV files, including the final LF. The prompts are pinned separately.
DIGEST = {
    "forms": "fef210e83f5439473bcc408d2613eb7737f26265a878587cd3495a9cfec30c0b",
    "lex": "6014512ba25d1807ab141de0c37075718c452d87eb9b123cbe00edf22259a117",
    "control": "91942589d0a4b85d63646ffd7b3d62f48a0fc3f563c946578ffa0baa429d5a9e",
    "taught": "9022d2da5d62e228dacd5222ecdc08272c65473812cc0edf0f7eee15bb04e3ab",
    "shared": "e535faae1ceb0b727ea8ff91738ffd6d0d55b3737cedfc8d5345a88cd345558e",
    "lesson": "b19dee21fa1dbadbb6f4e96efa8397275b894d6e979fa5ae8991e4f96c6c6097",
}


class Card(NamedTuple):
    code: str
    phrase: str
    control: str
    taught: str


def pinned(name, text):
    if sha256(text.encode()).hexdigest() != DIGEST[name]:
        raise ValueError(f"Изменилась выдача {name}")
    return text


def prompt(path, start, name):
    lines = path.read_text(encoding="utf-8-sig").splitlines()
    text, = (line[2:] for line in lines if line.startswith("> " + start))
    return pinned(name, text)


def lesson():
    return prompt(DOCUMENT, "В одной глагольной группе", "lesson")


def examples():
    return re.findall("«([^»]+)»", lesson())


def source(cards, name):
    if name == "lex":
        stock = base.inventory()
        texts = [card.phrase for card in cards] + examples()
        words = {w for text in texts for w in base.TOKEN.findall(text) if w.isalpha()}
        rows = [f"{w}\t{stock[w]['d'] if w in stock else practice.TRIALS[w]}" for w in sorted(words)]
        return "\n".join(["Слово\tЗначение", *rows, ""])
    if name not in ("forms", "control", "taught"):
        raise ValueError("Неизвестная выдача")
    rows = (f"{c.code}\t{c.phrase}\t{getattr(c, name, '')}" for c in cards)
    return "\n".join([practice.SINGLE, *rows, ""])


def blind(cards, name):
    if name in ("forms", "lex"):
        return source(cards, name)
    shared = prompt(previous.DOCUMENT, "Подсказка по грамматике.", "shared")
    if name not in ("control", "taught"):
        raise ValueError("Неизвестная группа")
    return shared + ("\n\n" + lesson() if name == "taught" else "") + "\n"


def archive(path=ARCHIVE):
    with path.open(encoding="utf-8-sig") as file:
        cards = [Card(*fields) for fields in practice.rows(file, HEADER)]
    codes = [c.code for c in cards]
    if codes != sorted(set(codes)) or any(sha256(c.phrase.encode()).hexdigest()[:16] != c.code for c in cards):
        raise ValueError("Нарушен код или порядок предъявлений")
    for name in FILES:
        pinned(name, source(cards, name))
    return cards


def compare(cards, control, taught):
    """Match both new readings in exact presentation order. Never reuse old grades."""
    left, right = (practice.rows(stream, practice.SINGLE) for stream in (control, taught))
    rows = [HEADER]
    for card, first, second in zip(cards, left, right, strict=True):
        if first[:2] != second[:2] or tuple(first[:2]) != card[:2]:
            raise ValueError(f"Подмена реплики или её позиции {card.code}")
        rows.append("\t".join((*first, second[2])))
    return "\n".join([*rows, ""])


def repetitions(phrase, stock):
    """Candidate spans in this deck, not a recognizer of well-formed clauses."""
    tokens = base.TOKEN.findall(phrase)
    for i, word in enumerate(tokens[:-1]):
        if stock.get(word, {}).get("group") != "Глаголы":
            continue
        j = i + 1 + (tokens[i+1] in ("ло", "лэ", "лу"))
        if j < len(tokens) and tokens[j] == word:
            yield word


def grades(targets):
    table = {}
    for line in DOCUMENT.read_text(encoding="utf-8-sig").splitlines():
        if not line.startswith("| `"):
            continue
        _, quoted, control, taught, note, end = map(str.strip, line.split("|"))
        phrase = quoted[1:-1]
        if (not quoted.endswith("`") or not note or end or phrase in table
                or not {control, taught} <= {"неясно", "сдвиг", "явно", "близко"}):
            raise ValueError(f"Проверьте разметку {phrase}")
        table[phrase] = control, taught
    if table.keys() != targets.keys():
        raise ValueError("Разметка не совпадает с отбором повторов")
    return table


def targets_and_scenes(cards):
    stock = base.inventory()
    targets = {}
    reused = practice.singles(previous.build(previous.read())[1])
    scenes = {}
    for card in cards:
        found = list(repetitions(card.phrase, stock))
        if found:
            verb, = found
            targets[card.phrase] = verb
        if card.code in reused:
            phrase, side, _ = reused[card.code]
            if phrase != card.phrase:
                raise ValueError("Расхождение с опытом диалогов")
            scenes[card.phrase] = side
    if set(scenes.values()) != {"007Б", "009А", "047А", "094Б", "098А"}:
        raise ValueError("Изменились общие реплики двух опытов")
    training = {w for s in examples() for w in base.TOKEN.findall(s) if stock[w]["group"] == "Глаголы"}
    if any(w in training for c in cards for w in base.TOKEN.findall(c.phrase)):
        raise ValueError("Глагол из объяснения попал в проверку")
    return targets, scenes


def cost(texts):
    return base.costs(base.TOKEN.findall(t) for t in texts)


def check(cards):
    blind(cards, "control")
    targets, scenes = targets_and_scenes(cards)
    marked = grades(targets)
    uncovered = []
    for phrase, parsed in zip(targets, grammar.inspect(list(targets)), strict=True):
        if parsed["status"] != "ok":
            uncovered.append(phrase)
        elif parsed["signature"]["main"]["continuing"] != targets[phrase]:
            raise ValueError(f"Разбор не подтвердил продолжение {phrase}")
    print("Без полного разбора ввода", *uncovered)
    explanation = re.sub("«[^»]+»", "", lesson())
    print("Урок · знаков", len(lesson()), "· русских слов", len(re.findall("[А-Яа-яЁё]+", explanation)))
    for title, forms in (("Учебные примеры", examples()), ("Вся выдача", (c.phrase for c in cards)),
                         ("Перенос", targets), ("Вторые вхождения", targets.values())):
        print(title, "· слова, доли, буквы", cost(forms))
    print("Глаголов переноса", len(set(targets.values())))
    for name, group in (("Все повторы", targets), ("Из диалогов", targets.keys() & scenes.keys())):
        for i, label in enumerate(("Контроль", "С уроком")):
            totals = Counter(marked[text][i] for text in group)
            print(name, "·", label, "· явно", totals["явно"], "из", len(group),
                  "· с близкими", totals["явно"] + totals["близко"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="проверить архив и измерить перенос")
    mode.add_argument("--blind", choices=tuple(FILES), help="выдать задания, словарь или инструкцию")
    mode.add_argument("--verify", type=Path, help="сверить четыре файла laiu-lesson-26*.tsv")
    mode.add_argument("--compare", type=Path, nargs=2, metavar=("CONTROL", "TAUGHT"))
    args = parser.parse_args()
    try:
        cards = archive()
        if args.check:
            check(cards)
        elif args.blind:
            print(blind(cards, args.blind), end="")
        elif args.verify:
            for name, suffix in FILES.items():
                path = args.verify / f"laiu-lesson-26{suffix}.tsv"
                if path.read_text(encoding="utf-8-sig") != source(cards, name):
                    raise ValueError(f"Источник изменён {path}")
            print("Совпали все четыре выдачи")
        else:
            one, two = args.compare
            with one.open(encoding="utf-8-sig") as a, two.open(encoding="utf-8-sig") as b:
                print(compare(cards, a, b), end="")
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
