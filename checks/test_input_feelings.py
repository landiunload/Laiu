"""Cross-check the optional EXPR common-moment reading against Python and Lean."""
from collections import Counter
from itertools import product
import json
import subprocess
import unittest

from expression_mixture import parse, timing
from grammar_reference import CHAPTERS
from sense_frequency import ROOT, inventory


BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/ExpressionMixture.olean"
WORDS = inventory()
PERSONS = [w for w, d in WORDS.items() if d["group"] in {"Местоимения", "Ясные формы"}]
FULL, SHORT = (text for _, topics in CHAPTERS for t in topics if t.key == "experiment-feelings"
               for text, _ in t.examples)
CLEAR = "имэ лэ мэу на нэм тэ авэ ли но ло эт."
LONG = "лэлэ и ли мэу лэ ааму тэ а ли роки лу эт на и ли нэм лэ ооу тэ а ли роки лу эт."
NEGATED = "лэлэ и ли мэу лэ ааму тэ а роки лу эт на и ли нэм лэ ооу тэ а роки лу эт"
OTHER = [FULL.replace("на и", "на а"), FULL.replace("и нэм", "и ли нэм"),
         FULL.replace("и мэу", "и ли мэу"), FULL.replace(" и ", " у "), FULL.replace(" а ", " о ")]
DIFFERENT = [FULL.removesuffix("а роки лу эт") + child + " эт"
             for child in ("а ли роки лу", "а роки ло", "а роки лэ", "у роки лу", "а ру лу")]
BAD = (
    "", ".", "и ми ми", "и ки.", SHORT + "?", SHORT + " эм?", FULL + "!", SHORT + ". " + FULL,
    SHORT.replace(" лэ ", " "), SHORT.replace(" лэ ", " ло "), SHORT.replace(" лэ ", " лу "),
    SHORT.replace("мэу", "ли мэу"), SHORT.replace("на", "эна"), SHORT.replace("на", "на и"),
    SHORT.replace("мэу", "нэм"), SHORT.replace("мэу", "ми"), SHORT.replace("ооу", "ааму ооу"),
    SHORT.replace("роки лу", "роки"), SHORT.replace("роки", "вэри"), SHORT.replace("лу", "лу ка"),
    SHORT.replace("а роки", "а ру тэ а роки") + " эт", SHORT + " тэ а роки лу эт",
    FULL.removeprefix("лэлэ "), FULL.replace("на и", "на"), FULL.replace("лэлэ", "лэ"),
    FULL.replace("мэу лэ", "мэу ло"), FULL.replace("нэм лэ", "нэм лу"),
    FULL.replace("мэу лэ", "мэу"), FULL.replace("нэм лэ", "нэм"),
    FULL.replace(" тэ а роки лу эт", "", 1), FULL.removesuffix(" тэ а роки лу эт"),
    FULL.replace(" тэ а роки лу эт", " а", 1), FULL.replace("мэу", "нэм"),
    LONG.removesuffix(".") + " и и и",
)


def trials():
    rows = {FULL, SHORT, CLEAR, LONG, NEGATED, *BAD, *OTHER, *DIFFERENT}
    for i, (who, actor) in enumerate(product(PERSONS, repeat=2)):
        a, b = ("мэу", "нэм") if i % 2 else ("нэм", "мэу")
        marker = ("лэ", "лэлэ")[i % 2]
        x, y = ("", "ааму ", "ооу ")[i % 3], ("", "ооу ", "ааму ")[i // 3 % 3]
        neg = "ли " if i // 2 % 2 else ""
        verb, time = ("ки", "ру", "роки", "но")[i // 4 % 4], ("ло", "лэ", "лу")[i // 16 % 3]
        frame = f"тэ {actor} {neg}{verb} {time} эт"
        rows.add(f"{who} {marker} {a} {x}на {b} {y}{frame}.")
        rows.add(f"лэлэ {who} {a} лэ {x}{frame} на {who} {b} лэ {y}{frame}")
    for text in (FULL, SHORT):
        ws = text.split()
        for i in range(len(ws)):
            for change in ([], [ws[i], ws[i]], ["ли"], ["лэ"], ["эт"], ["ааму"]):
                rows.add(" ".join(ws[:i] + change + ws[i+1:]))
    return sorted(rows)


def project(text, row):
    if row is None:
        return "reject"
    def suggestion(prefix):
        return next((note.split(" — ")[1].removesuffix(".") for note in row["notes"]
                     if note.startswith(prefix)), "")
    if text.startswith("лэлэ "):
        full = " ".join(WORDS[w].get("alias", w) for w in text.removesuffix(".").split())
        return "full|" + full + "|" + suggestion("Краткая запись")
    return "short|" + suggestion("Полная запись") + "|"


class InputFeelings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        texts = trials()
        result = subprocess.run(["node", "checks/input_feelings.mjs"], cwd=ROOT, timeout=30,
                                input=json.dumps(texts), encoding="utf-8", capture_output=True)
        if result.returncode:
            raise AssertionError(result.stderr)
        cls.rows = dict(zip(texts, json.loads(result.stdout), strict=True))

    def test_examples_and_scope(self):
        for text in BAD:
            self.assertIsNone(self.rows[text], text)
        self.assertEqual(len(LONG.removesuffix(".").split()), 24)
        self.assertTrue(self.rows[LONG])
        self.assertEqual(project(FULL, self.rows[FULL]), f"full|{FULL}|{SHORT}")
        self.assertEqual(project(SHORT, self.rows[SHORT]), f"short|{FULL}|")
        self.assertEqual(parse(SHORT), parse(FULL))
        for text in (FULL, SHORT):
            notes = " ".join(self.rows[text]["notes"])
            for signal in ("Эксперимент EXPR", "У двух чувств есть общий момент",
                           "Одно содержание для обоих чувств", "Сила надежды — высокая",
                           "Сила страха — слабая"):
                self.assertIn(signal, notes)
        self.assertIn("с обычными местоимениями", " ".join(self.rows[CLEAR]["notes"]))
        self.assertTrue(timing(parse(SHORT), (0, 3), (2, 4)))
        self.assertFalse(timing(parse(FULL), (0, 2), (2, 4)))
        self.assertIsNone(timing(parse(FULL), None, (2, 4)))

    def test_no_inferred_identity(self):
        for text in DIFFERENT + OTHER + [LONG]:
            notes = " ".join(self.rows[text]["notes"])
            self.assertIn("Сохрани обе рамки", notes)
            self.assertNotIn("Одно содержание", notes)
            self.assertNotIn("Краткая запись", notes)
            if text in DIFFERENT:
                self.assertIn("Содержание различается", notes)
                self.assertNotEqual(parse(text).left.target, parse(text).right.target)
        self.assertIn("«Ли» внутри", " ".join(self.rows[DIFFERENT[0]]["notes"]))
        self.assertNotIn("«Ли» перед", " ".join(self.rows[DIFFERENT[0]]["notes"]))
        self.assertIn("«Ли» перед «нэм»", " ".join(self.rows[OTHER[1]]["notes"]))
        self.assertNotIn("«Ли» внутри", " ".join(self.rows[OTHER[1]]["notes"]))
        notes = " ".join(self.rows[NEGATED]["notes"])
        self.assertNotIn("Сила надежды — высокая", notes)
        self.assertNotIn("Сила страха — слабая", notes)
        self.assertIn("сильная надежда", notes)
        self.assertIn("слабый страх", notes)
        self.assertEqual(notes.count("Реальная сила неизвестна"), 2)

    def test_independent_meaning(self):
        for text, row in self.rows.items():
            if row is None:
                continue
            with self.subTest(text=text):
                p = parse(text.removesuffix("."))
                form, full, short = project(text, row).split("|")
                self.assertEqual(parse(full), p)
                if form == "full":
                    self.assertEqual(short, p.short() or "")
                for f in (p.left, p.right):
                    name = "Сила надежды" if f.verb == "мэу" else "Сила страха"
                    degree = {"ааму": "высокая", "ооу": "слабая", "": "не указана"}[f.degree]
                    self.assertEqual(f"{name} — {degree}." in " ".join(row["notes"]), not f.negative)
                    tokens = text.removesuffix(".").split()
                    self.assertEqual([tokens[i] for label, i, _ in row["parts"] if label == name],
                                     [f.degree] if f.degree else [])

    @unittest.skipUnless(BUILT.is_file(), "Build Lean first (lake build)")
    def test_lean_round_trip(self):
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/input_feelings.lean"],
            cwd=ROOT / "Lean", input="\n".join(self.rows) + "\n", encoding="utf-8",
            capture_output=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        counts = Counter()
        for text, line in zip(self.rows, result.stdout.splitlines(), strict=True):
            with self.subTest(text=text):
                self.assertEqual(project(text, self.rows[text]), line)
                counts[line.split("|")[0]] += 1
        self.assertEqual(counts, Counter(full=378, short=367, reject=202))


if __name__ == "__main__":
    unittest.main()
