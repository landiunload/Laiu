"""Cross-check number, nominal and count spans against the existing Lean readers."""
from collections import Counter
from itertools import product
import json
import subprocess
import unittest

from grammar_reference import CHAPTERS
from sense_frequency import ROOT, inventory


BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu"
WORDS = inventory()
PERSONS = [w for w, d in WORDS.items() if d["group"] in {"Местоимения", "Ясные формы"}]
TOPICS = {"owner", "noun", "family", "event-count", "numbers", "digits", "beats"}
EXAMPLES = {text: t.key for _, topics in CHAPTERS for t in topics if t.key in TOPICS
            for text, _ in t.examples}
ROLES = {
    "Местоимение": "person", "Имя": "noun", "Имя во множественном числе": "plural",
    "Признак": "quality", "Что принадлежит": "owned", "Владелец": "owner",
    "Количество": "count", "Порядок": "order", "Номер": "index", "Черта дроби": "divider",
    "Числитель": "numerator", "Знаменатель": "denominator", "Число случаев": "events",
    "Число предметов": "items", "Кто видит": "who", "Действие": "verb", "Результат": "result",
    "Прошлое": "ло", "Настоящее": "лэ", "Будущее": "лу", "Объект": "object",
}
BAD = (
    "", ".", "и ки.", "ии ки.", "кити ти?", "«кити»", "кити, ти", "кити 2 ти", "кити ти. ти",
    "кити тиам", "кити ви тивам", "тив ви", "кити ви", "ви кити тив", "ви ки", "киурамам",
    "ирман там", "и ал мав", "и ми ми", "вим си", "вим сул", "вим си сули", "вим сули сула",
    "вим си и си а", "вим си ир си", "вим сулимэ си ти", "вим си тиам", "вим си киур",
    "катим катим", "кати катим", "кити кати", "нэ кити", "кити нэ", "нэ па кати",
    "па", "кати па", "па кити", "кати па па кити", "кити па нэ кати", "ит", "ит нэ",
    "ит ит кати", "ит кати тэл кити", "тэл кити", "кати тэл", "кати тэл нэ", "кати тэл кити тэл коти",
    "китивэ кати", "кативэ китивэ", "эмкивэ", "китивэ ти", "и пи нэ ти", "и пи ло ка кити тиам",
    "и пи ло ка китивэ ти", "и кити пи ти", "и китивэ пи кити ти", "и китивэ пи ка ло ти",
    "и китивэ пи ти эм?", "пи ло ка кити ти", "и ли китивэ пи ти", "и китивэ пи", "и пи ти",
)


def spell(n):
    """Independent decimal encoding, highest nonzero rank first in each block."""
    digits = ("", "кати", "кити", "коти", "оти", "ото", "уки", "ики", "оки", "ати")
    suffixes = ("", "м", "ми", "к", "ки", "л", "ли")
    blocks = []
    while True:
        n, block = divmod(n, 10**7)
        words = [digits[int(d)] + suffixes[i] for i, d in enumerate(str(block)[::-1]) if d != "0"]
        blocks.append(" ".join(reversed(words)) or "нэ")
        if not n:
            return " па ".join(reversed(blocks))


VALUES = [0, 1, 2, 17, 107, 24005, 9999999, 10**7, 10**14 + 2, 2**53 + 1, 10**41 + 5, 10**350 + 23]


def trials():
    rows = set(EXAMPLES) | set(BAD) | set(WORDS)
    for word in WORDS:
        rows.update((f"кити ви {word}", f"вим си {word}"))
    for person in PERSONS:
        rows.update((f"вим сул{person}", f"вим си ир сул{person}", f"мон си ир си {person}"))
    for n in VALUES:
        number = spell(n)
        rows.update((number, f"ит {number}", f"ит {number} ти", f"{number} тэл кити",
                     f"кати тэл {number}", f"{number} ви тив", number + "вэ"))
    for i, (who, time, result) in enumerate(product(PERSONS, ("", "ло", "лэ", "лу"), ("", "ка"))):
        amount = spell(VALUES[i % (len(VALUES) - 1)])
        action = " ".join(filter(None, ("пи", time, result)))
        rows.update((f"{who} {action} {amount} ти.", f"{who} {amount}вэ {action} ти."))
    rows.update(("ви мэли тив", "кити ви мэли тив", "вим си ир си ур сули", "нэ ти",
                 "кити тэл оти", "и китим кативэ пи ло ка ти.", "и пи ло ка китим кати ти."))
    return sorted(rows)


def project(row):
    if row is None:
        return "reject"
    fields = [row["kind"]]
    for label, start, end in row["parts"]:
        role, *value = label.split(" · ")
        fields.append(":".join([ROLES[role], str(end - start + 1), *value]))
    return "|".join(fields)


class InputNumbers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        texts = trials()
        result = subprocess.run(["node", "checks/input_numbers.mjs"], cwd=ROOT, timeout=60,
                                input=json.dumps(texts), encoding="utf-8", capture_output=True)
        if result.returncode:
            raise AssertionError(result.stderr)
        cls.rows = dict(zip(texts, json.loads(result.stdout), strict=True))

    def test_examples_and_scope(self):
        for text, topic in EXAMPLES.items():
            if text in ("и ки.", "ии ки."):
                continue  # Both are already handled by the movement grammar.
            kind = "statement" if topic == "event-count" else "group"
            self.assertEqual(self.rows[text]["kind"], kind, text)
        for text in BAD:
            self.assertIsNone(self.rows[text], text)
        self.assertIn("items:1:2", project(self.rows["и пи ло ка кити ти."]))
        self.assertIn("events:1:2", project(self.rows["и китивэ пи ло ка ти."]))
        self.assertIn("events:2:21", project(self.rows["и китим кативэ пи ло ка ти."]))
        self.assertIn("items:2:21", project(self.rows["и пи ло ка китим кати ти."]))
        self.assertIn("число", " ".join(self.rows["ви тивам"]["notes"]))
        self.assertIn("си ии", " ".join(self.rows["вим сулии"]["notes"]))
        self.assertIn("ни одного", " ".join(self.rows["нэ ти"]["notes"]))
        self.assertIn("2/4", " ".join(self.rows["кити тэл оти"]["notes"]))
        for word, role in [("киур", "деятель"), ("киас", "средство"), ("киив", "место"), ("кири", "процесс")]:
            note = " ".join(self.rows[word]["notes"])
            self.assertIn("«ки»", note)
            self.assertIn(role, note)

    def test_exact_values_and_block_order(self):
        for n in VALUES:
            number = spell(n)
            width = len(number.split())
            self.assertEqual(project(self.rows[number]), f"group|count:{width}:{n}")
            self.assertEqual(project(self.rows[number + "вэ"]), f"group|events:{width}:{n}")
            self.assertEqual(project(self.rows[f"ит {number}"]),
                             f"group|order:1|index:{width}:{n}" if n else "reject")
            self.assertEqual(project(self.rows[f"кати тэл {number}"]),
                             f"group|numerator:1:1|divider:1|denominator:{width}:{n}" if n else "reject")

    @unittest.skipUnless(all((BUILT / f"{m}.olean").is_file() for m in ("Voice", "Repetitions")),
                         "Build Lean first (lake build)")
    def test_independent_lean_roles(self):
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/input_numbers.lean"],
            cwd=ROOT / "Lean", input="\n".join(self.rows) + "\n", encoding="utf-8",
            capture_output=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        counts = Counter()
        for text, line in zip(self.rows, result.stdout.splitlines(), strict=True):
            with self.subTest(text=text):
                self.assertEqual(project(self.rows[text]), line)
                counts[line.split("|")[0]] += 1
        self.assertEqual(counts, Counter(group=1041, statement=294, reject=1659))


if __name__ == "__main__":
    unittest.main()
