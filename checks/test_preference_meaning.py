import unittest
from pathlib import Path
import subprocess

from preference_grammar import inspect
from preference_meaning import ORIGINAL, MARKED, assess, projection


class PreferenceMeaning(unittest.TestCase):
    def test_actual_fragment_structure(self):
        rows = inspect([*ORIGINAL, *MARKED])
        self.assertEqual([row["status"] for row in rows], ["ok"] * 7)
        keys = [projection(row) for row in rows]
        expected = [("и", "бис", "а"), ("и", "би", "са"),
                    ("и", "нэм", "ил"), ("инэ", "мил", None)]
        actual = [(dict(k)["who"], dict(k)["verb"], dict(k)["object"]) for k in keys]
        self.assertEqual(actual, expected + expected[:3])
        self.assertEqual(len(set(keys[:4])), 4)
        self.assertEqual(keys[4:], keys[:3])
        self.assertEqual([row["signature"]["main"]["mark"] for row in rows],
                         [None]*4 + ["ас"]*3)

    def test_every_finite_assignment_and_counterexample(self):
        assignments, _ = assess()
        self.assertEqual(len(assignments), 16)
        # Independent arithmetic over four distinct positions of a 4-bit vector.
        expected = {(tuple(bool(n & (1 << i)) for i in range(4)),
                     tuple(bool(n & (1 << i)) for i in (0,1,2,3,0,1,2)))
                    for n in range(16)}
        self.assertEqual(set(assignments), expected)
        self.assertEqual(sum(r[0]!=r[1] for _,r in assignments), 8)
        self.assertEqual(sum(r[2]!=r[3] for _,r in assignments), 8)
        self.assertEqual(sum(r[0]!=r[1] and r[2]!=r[3] for _,r in assignments),4)

    def test_written_tradeoff(self):
        _, changes = assess()
        self.assertEqual([r[2:] for r in changes], [(1,1,0),(1,1,1),(1,1,0)])
        for original, marked, *rest in changes:
            self.assertEqual(len(marked.replace(" ",""))-len(original.replace(" ","")),2)

    def test_refusal_not_a_predicate(self):
        for result in [{"status":"outside"}, {"status":"check"}]:
            with self.assertRaises(ValueError):
                projection(result)
        with self.assertRaises(ValueError):
            projection(inspect(["а ки эм?"])[0])

    def test_lean_actual_semantics(self):
        root = Path(__file__).resolve().parents[1]
        built = root / "Lean/.lake/build/lib/lean/Laiu/EmotionalContent.olean"
        if not built.is_file():
            self.skipTest("Build Lean EmotionalContent first")
        output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                 "../checks/preference_meaning.lean"], cwd=root / "Lean",
                                encoding="utf-8", capture_output=True, timeout=120,
                                check=True).stdout
        self.assertIn("arbitrary_four_predicate_meanings", output)
        self.assertIn("marked_meanings_preserved", output)
        import re
        axioms = re.findall(r"depends on axioms: \[([^\]]*)\]", output)
        self.assertEqual(len(axioms), 5)
        for listed in axioms:
            self.assertLessEqual({item.strip() for item in listed.split(",")},
                                 {"propext", "Classical.choice", "Quot.sound"})
