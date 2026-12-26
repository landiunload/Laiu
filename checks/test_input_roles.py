"""Passive voice, causation and subject scope in the offline reference reader."""
from collections import Counter
from hashlib import sha256
from itertools import permutations, product
import json
import subprocess
import unittest

from grammar_reference import CHAPTERS
from sense_frequency import ROOT, inventory


ATLAS = inventory()
PERSONS = sorted(w for w, data in ATLAS.items()
                 if data["group"] in {"Местоимения", "Ясные формы"})
VERBS = ("пи", "би", "бис", "ко", "мил", "та")
TIMES = ("", "ло", "лэ", "лу")
NEGATIVE = ("", "ли")
QUOTES = {
    "и сэ пи рэн у": "passive|и|||пи|||у",
    "и сэ пи": "passive|и|||пи|||",
    "и мут а кэ ил": "cause|и||а|кэ|||ил",
    "ам ир мил иам ир": "witness|ам ир|иам ир|мил||||each",
    "иам ир сэ мил рэн ам ир": "witness|ам ир|иам ир|мил||сэ|рэн|common",
    "ли ам ир но": "sleep|ли|ам|ир||но||notAll",
    "ам ир ли но": "sleep||ам|ир|ли|но||none",
}
OUTSIDE = (
    "у пи и", "и му ил куа а", "и пи ли ам ир", "и ли пи иам ир", "а пи сии", "а сэ пи рэн а",
    "и сэ пи рэн", "и сэ пи у", "и сэ пи ас у", "сэ пи рэн у", "и сэ пи рэн у рэн о",
    "и сэ ли пи", "и сэ пи ин тив", "и сэ пи эм?", "и сэ пи?", "и сэ пи. ла.",
    "о та тэ и сэ пи эт", "и сэ пи сул", "и мут кэ ил", "и мут а кэ", "и мут и кэ ил",
    "и мут а кэ ил куа у", "и мут а мит куа а", "и мут а ки там", "и мут а кэ а",
    "ам ир мил иам", "ам ир мил ли иам ир", "ам ир мил ирам", "ам ир сэ мил иам ир",
    "иам ир сэ мил ас ам ир", "иам ир сэ мил рэн ам ир наау", "ли ам ир ли пи иам ир",
    "иам ир сэ мил рэн ам ир эм?", "ли ам ирам но", "ам и но", "ли ли ам ир но",
    "ам ир ли ли но", "ам ир но ир", "ам ир но но", "ам ир но тэ", "ам ир но..",
)


def phrase(*parts):
    return " ".join(filter(None, parts))


def cases():
    rows = set(OUTSIDE) | set(QUOTES)
    for form in QUOTES:
        rows.update(" ".join(order) for order in permutations(form.split()))
        rows.update((form + ".", form + "?", form + " эм?", form + " эт"))
    for i, args in enumerate(product(PERSONS, NEGATIVE, ("", "тиа", "нэо"), VERBS, TIMES, ("", "ка"))):
        patient, neg, phase, verb, time, result = args
        by = "рэн " + PERSONS[i % len(PERSONS)] if i % 3 else ""
        rows.add(phrase(patient, neg, "сэ", phase, verb, time, result, by))
    for actor, performer, action in product(PERSONS, PERSONS, (
            "кэ ил", "ву ас вус", "но лу", "мит", "ки куа тив", "ки ло ка", "кэ лу ка ас там")):
        rows.add(phrase(actor, "мут", "ло" if "ло" in action else "", performer, action))
    for outer, q, inner, time in product(NEGATIVE, ("ам", "иам", "нэ"), NEGATIVE, TIMES):
        rows.add(phrase(outer, q, "ир", inner, "но", time))
    for verb, time, marker, (first, second) in product(
            VERBS, TIMES, ("", "ас", "рэн"), (("ам", "иам"), ("иам", "ам"))):
        rows.add(phrase(first, "ир", "сэ" if marker == "рэн" else "", verb, time, marker, second, "ти"))
    for w in ATLAS:
        rows.update((f"{w} сэ пи", f"мон сэ би рэн {w}", f"и мут а кэ {w}",
                     f"ам {w} ли но", f"иам {w} сэ пи рэн ам ир", f"ам ир пи иам {w}"))
    return sorted(rows)


def browser(texts):
    p = subprocess.run(["node", "checks/input_roles.mjs"], cwd=ROOT, timeout=60,
                       input=json.dumps(texts), encoding="utf-8", capture_output=True, check=True)
    return dict(zip(texts, json.loads(p.stdout), strict=True))


def signature(reading):
    if reading is None:
        return "reject"
    parts, notes = reading

    def role(name):
        return parts.get(name, "")

    if "Количество" in parts:
        scope = {"Все": "all", "Не": "notAll", "Хотя": "some", "Никто": "none"}[notes[-1].split()[0]]
        out = ["sleep", role("Отрицание количества"), role("Количество"), role("О ком речь"),
               role("Отрицание сна"), role("Глагол"), role("Время"), scope]
    elif "Кто побуждает" in parts:
        assert role("Побуждение другого") == "мут"
        out = ["cause", role("Кто побуждает"), role("Время побуждения"), role("Кто действует"),
               role("Действие исполнителя"), role("Время действия"), role("Результат действия"),
               phrase(role("Перед объектом"), role("Объект"), role("Куда"))]
    elif " " in role("Кого или что"):
        scope = {"Для": "each", "Хотя": "common"}[notes[0].split()[0]]
        out = ["witness", role("Кто действует"), role("Кого или что"), role("Глагол"), role("Время"),
               role("Пассив"), role("Перед исполнителем") or role("Перед объектом"), scope]
    else:
        assert role("Пассив") == "сэ"
        assert role("Перед исполнителем") == ("рэн" if role("Кто действует") else "")
        out = ["passive", role("Кого или что"), role("Отрицание"), role("Начало") or role("Прекращение"),
               role("Глагол"), role("Время"), role("Результат"), role("Кто действует")]
    return "|".join(out)


class InputRoles(unittest.TestCase):
    def test_scope_in_small_groups(self):
        # All positive sleep patterns, including the empty group. Moving ли
        # from before ам to before но changes the answer for a mixed group.
        groups = [g for n in range(4) for g in product((False, True), repeat=n)]
        truth = {
            "all": [all(g) for g in groups], "notAll": [not all(g) for g in groups],
            "some": [any(g) for g in groups], "none": [not any(g) for g in groups],
        }
        quant = {"ам": all, "иам": any, "нэ": lambda g: not any(g)}
        forms = {phrase(outer, q, "ир", inner, "но"): (outer, q, inner)
                 for outer, q, inner in product(NEGATIVE, quant, NEGATIVE)}
        for text, reading in browser(list(forms)).items():
            outer, q, inner = forms[text]
            actual = truth[signature(reading).split("|")[-1]]
            expected = [bool(outer) != quant[q](bool(inner) != x for x in g) for g in groups]
            self.assertEqual(actual, expected, text)

    def test_reference(self):
        forms = {s for _, chapter in CHAPTERS for topic in chapter
                 if topic.key in ("roles", "cause", "quantity", "witness") for s, _ in topic.examples}
        actual = browser(sorted(forms | set(OUTSIDE) | {"У  сэ пи рэн и.", "а мут ло и ки ло ка"}))
        accepted = {s: signature(actual[s]) for s in forms if actual[s]}
        self.assertEqual(accepted, QUOTES)
        self.assertEqual(signature(actual["У  сэ пи рэн и."]), "passive|у|||пи|||и")
        self.assertEqual(signature(actual["а мут ло и ки ло ка"]), "cause|а|ло|и|ки|ло|ка|")
        for text in OUTSIDE:
            self.assertIsNone(actual[text], text)
        self.assertIn("не назван", " ".join(actual["и сэ пи"][1]))
        self.assertIn("Исполнитель «кэ» — «а»", " ".join(actual["и мут а кэ ил"][1]))
        self.assertIn("разные", actual["ам ир мил иам ир"][1][-1])
        self.assertIn("несколько", actual["иам ир сэ мил рэн ам ир"][1][-1])
        self.assertIn("Хотя бы один не спит", actual["ли ам ир но"][1][-1])
        self.assertIn("Никто в группе не спит", actual["ам ир ли но"][1][-1])

    @unittest.skipUnless(all((ROOT / "Lean/.lake/build/lib/lean/Laiu" / (name + ".olean")).is_file()
                             for name in ("Modality", "Quantifiers")), "Requires the Lean build")
    def test_against_lean(self):
        rows = cases()
        data = "\n".join(rows) + "\n"
        p = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/input_roles.lean"],
            cwd=ROOT / "Lean", input=data, encoding="utf-8", capture_output=True, timeout=120)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        readings = browser(rows)
        counts = Counter()
        for text, expected in zip(rows, p.stdout.splitlines(), strict=True):
            self.assertEqual(signature(readings[text]), expected, text)
            counts[expected.split("|")[0]] += 1
        print(f"Roles {len(rows)} · {dict(counts)} · {sha256(data.encode()).hexdigest()}")


if __name__ == "__main__":
    unittest.main()
