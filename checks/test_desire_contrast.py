"""Desire as a continuing action or as its own goal, with no supplied subject."""
from itertools import product
import subprocess
import unittest

from preference_grammar import ROOT, inspect
from test_quantified_readings import BUILT, PERSONS


def trials():
    expected = {}
    for who, period in product(PERSONS, ("", ".")):
        for mode, tail in [("continuing", "ми ми"), ("nested", "ми тэ ми эт")]:
            expected[f"{who} {tail}{period}"] = (PERSONS[who], mode, f"{PERSONS[who]} {tail}")
        for tail in ("ми", "ми ми ми", "ми тэ ми", "ми ми эт", "ми тэ эт", "ми тэ а ми эт",
                     "ми лэ ми", "ми тэ ми ми эт", "ми тэ ми эт эм", "ми ми эм", "ми ми ка",
                     "ли ми ми", "ми тэ лип эт", "ми тэ ми эт эт", "ми ми тэ ми эт"):
            expected[f"{who} {tail}{period}"] = None
    for tail in ("ми ми", "ми тэ ми эт"):
        expected[tail] = None
        for who in PERSONS:
            for ending in ("?", "!", " эм?", " эм? ла.", " эм? ли."):
                expected[f"{who} {tail}{ending}"] = None
    return expected


def project(row):
    if row["status"] != "ok":
        return None
    interpretation = row["signature"]
    main, child = interpretation["main"], interpretation["child"]
    if (interpretation["kind"] != "statement" or main["verb"] != "ми" or main["negative"]
            or main["time"] or main["object"] or main["result"] or main["question"]):
        raise AssertionError(row)
    actor = PERSONS[main["who"]]
    if main["continuing"] == main["verb"] and child is None:
        return actor, "continuing", " ".join((actor, main["verb"], main["continuing"]))
    if (not main["continuing"] and child and child["shared"] and child["who"] == main["who"]
            and not child["time"] and not child["negative"] and not child["continuing"]
            and child["verb"] == "ми" and not interpretation["complete"]):
        return actor, "nested", " ".join((actor, main["verb"], "тэ", child["verb"], "эт"))
    raise AssertionError(row)


class DesireTest(unittest.TestCase):
    def test_scopes_and_boundaries(self):
        rows = trials()
        self.assertEqual((len(rows), sum(v is not None for v in rows.values())), (838, 76))
        for text, row in zip(rows, inspect(list(rows)), strict=True):
            self.assertEqual(project(row), rows[text], text)

    @unittest.skipUnless((BUILT / "DesireContrast.olean").is_file(), "Build Lean first (lake build)")
    def test_normalized_round_trip(self):
        rows = trials()
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/input_desire.lean"],
            cwd=ROOT / "Lean", input="\n".join(rows) + "\n", encoding="utf-8",
            capture_output=True, check=True, timeout=120)
        for text, line, row in zip(rows, result.stdout.splitlines(), inspect(list(rows)), strict=True):
            typed = None if line == "reject" else tuple(line.split("|"))
            self.assertEqual(typed, rows[text], text)
            self.assertEqual(project(row), typed, text)


if __name__ == "__main__":
    unittest.main()
