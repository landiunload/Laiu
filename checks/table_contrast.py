"""Эксперимент FOOD-01. Оба названия стола в одних и тех же фразах."""
import argparse
import json
import subprocess
from typing import NamedTuple

import pud_laiu as pud
import pud_sounds as sound
import trial_usage


NAMES = ("тул", "сэпату")


class Stimulus(NamedTuple):
    position: int
    form: str


def stimuli():
    pools = sound.vocabularies()
    terms = pud.glossary()
    words = set().union(*pools.values(), terms)
    if not {"тул", "тулам"} <= pools["Стол"] or not {"сэпату", "сэпатуам"} <= terms.keys():
        raise ValueError("Пересмотрите варианты стола")
    rows = pud.read(trial_usage.TABLE, trial_usage.HEADER)
    trial = {word: form for word, _, _, form, _, _ in rows}
    work, = (c.form for c, *_ in pud.latest_reviews(pud.build()) if c.position == 814)
    forms = [
        "пулэ ри ба тул.", "вэс ри ин тул.", trial["сувам"], trial["сэпату"],
        "эмбо тул ри?", "то ри тул эм?", "то тул ри ва эм?", trial["тулам"], work,
    ]
    variants = {name: [] for name in NAMES}
    for line in forms:
        tokens, labels = pud.tokenize(line)
        slots = [w for w in tokens if w.removesuffix("ам") in NAMES]
        if labels or len(slots) != 1 or not set(tokens) <= words:
            raise ValueError(f"Нужно одно упоминание стола среди известных слов · {line}")
        original = slots[0]
        for name in NAMES:
            replacement = name if original in NAMES else name + "ам"
            variants[name].append("".join(replacement if t == original else t
                                          for t in pud.TOKEN.findall(line)))
    return variants, words


def cost(line):
    tokens, _ = pud.tokenize(line)
    return sum(ch in pud.VOWELS for word in tokens for ch in word), sum(map(len, tokens))


def compare(variants, words, loss):
    """Report one- and two-word rivals. Keep a separate stress set of all distinct pairs."""
    forms = [w for name in variants for w in (name, name + "ам")]
    lines = [(name, text) for name, items in variants.items() for text in items]
    size = len(lines)

    def inputs():
        for i, (_, line) in enumerate(lines):
            yield Stimulus(i, line)
        for i, table in enumerate(forms, size):
            for word in sorted(words):
                yield Stimulus(i, table + " " + word)
                if word != table:
                    yield Stimulus(i, word + " " + table)

    result = sound.probe(set(forms), inputs(), {"все": words}, loss)
    cases = {i: {} for i in range(size)}
    stress = {table: {} for table in forms}
    for i, a, b, others in result["recut"]:
        row = cases[i] if i < size else stress[forms[i - size]]
        row[a + " " + b] = others
    by_name = {name: [] for name in variants}
    for i, (name, _) in enumerate(lines):
        by_name[name].append(cases[i])
    return by_name, stress


def dialogues(words, loss):
    """Keep the grammatical frame fixed. No inference that every label fits it."""
    norm = sound._profile if loss else str
    questions = sound.index(words, lambda w: norm("тори" + w + "эм"))
    replies = sound.index(words, lambda w: norm("латори" + w))
    return {w: (questions[norm("тори" + w + "эм")], replies[norm("латори" + w)])
            for w in (*NAMES, "тулэ")}


def check_lean(variants):
    """Check trial noun recognition and shorter replies with the project's actual parser."""
    def literal(tokens):
        return json.dumps(tokens, ensure_ascii=False)

    source = ["""import Laiu.ObjectLocations
open Laiu Laiu.ObjectLocations
def accepted : NounTest := fun w =>
  ["пулэ", "вэс", "сувам", "мэвату", "тул", "сэпату"].contains w
"""]
    source.extend([
        '#guard Phonology.withoutSoundLength "торитулэм" == Phonology.withoutSoundLength "торитулээм"',
        '#guard Phonology.withoutSoundLength "латоритул" != Phonology.withoutSoundLength "латоритулэ"',
    ])
    for name, lines in variants.items():
        source.append(f'#guard (Morphology.NounForm.mk "{name}" .plural).word == "{name}ам"')
        for line, pos in zip(lines[:4], ("onTop", "inside", "onTop", "below"), strict=True):
            words, _ = pud.tokenize(line)
            subject = words[0]
            question = literal(["эмбо", subject, "ри"])
            other = literal(["эмбо", "пулэ" if subject == "вэс" else "вэс", "ри"])
            short = literal(words[-1:] if pos == "inside" else words[-2:])
            full = literal(words)
            source.extend([
                f'#guard (readFull accepted {full}).map Fact.position == some .{pos}',
                f'#guard (readFull canonical {full}).isNone',
                f'#guard compact accepted [{question}] {full} == {short}',
                f'#guard (recover accepted [{question}] {short}).map Fact.full == some {full}',
                f'#guard (recover accepted [{question}] ["{name}"]).map Fact.position == some .inside',
                f'#guard (recover accepted [{question},{other}] {short}).isNone',
            ])
    run = subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(source),
                         cwd=pud.ROOT / "Lean", capture_output=True, encoding="utf-8", timeout=90)
    if run.returncode:
        raise ValueError(run.stdout + run.stderr)
    print("Lean · проверок", len(source) - 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    variants, words = stimuli()
    for name, rows in variants.items():
        for row in rows:
            print(*cost(row), row)
        print(name, "всего", *map(sum, zip(*map(cost, rows))))
    for loss in (False, True):
        cases, stress = compare(variants, words, loss)
        print("Без долготы" if loss else "С долготой", "· разных пар на форму", 2 * len(words) - 1)
        for table, rows in stress.items():
            print(table, len(rows), "· соседей в одну правку", len(sound.neighbours(table, words)))
        for name, rows in cases.items():
            print(name, [(i, row) for i, row in enumerate(rows, 1) if row])
        for name, (questions, replies) in dialogues(words, loss).items():
            print(name, "· вопрос", *questions, "· полный ответ", *replies)
    if args.lean:
        sound.verify_lean({w for row in variants.values() for line in row for w in pud.tokenize(line)[0]}
                          | {"тулун", "тулэ"}, sound.vocabularies())
        check_lean(variants)


if __name__ == "__main__":
    main()
