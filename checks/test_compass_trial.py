"""Опыт о частях территории, перечислении и направлении движения."""
from itertools import product, zip_longest
from pathlib import Path
import subprocess
import tempfile
import unittest

from expression_persons import CLEAR, PEOPLE, _profile
from pud_laiu import ROOT, build, glossary, latest_reviews, reviews
from sense_frequency import VOWELS, inventory

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/CompassTrial.olean"
SIDES = ("буман", "нимэк", "пивут", "болум")
PAIRS = [(a, b) for a, b in product(SIDES, repeat=2) if (a in SIDES[:2]) != (b in SIDES[:2])]
BASES = ("‹Europe›", "‹Asia›", "‹India›", "‹Ukraine›", "‹Africa›", "тив", "там")
PREPS = ("ин", "эн", "куа")
BLIND = (
    "ин ларос тосу си тэ буман си ‹Europe› на болум си ‹Europe› эт",
    "ин буман си ‹Europe› на ин болум си ‹Europe›",
    "и ки куа лэсик буман на болум",
    "ин ларос тосу си тэ нимэк на пивут эт си ‹Asia›",
    "эн ларос тосу си тэ буман на болум эт си ‹India›",
)
PUD = {
    444: ("w01029083", "ин буман на болум си ‹Europe›"),
    603: ("w01091016", "ин нимэк на пивут си ‹Asia›"),
    620: ("w01098043", "эн буман на болум си ‹India›"),
}
REJECT = (
    *(fragment for _, fragment in PUD.values()),
    "ин ларос тосу си тэ буман на болум си ‹India› эт",
    "ин ларос тосу си тэ буман си ‹India› на болум эт",
    "ин ларос тосу си тэ буман си ‹India› на болум си ‹Asia› эт",
    "ин ларос тосу си тэ буман на болум эт",
    "ин тосу си тэ буман на болум эт си ‹India›",
    "ин ларос тосу си тэ буман на болум си ‹India›",
    "ин ларос тосу си тэ буман на болум эт эт си ‹India›",
    "ин ларос тосу си тэ буман на нимэк эт си ‹India›",
    "ин ларос тосу си тэ буман на буман эт си ‹India›",
    "ин ларос тосу си тэ буман на болум эт си ‹India› на эн ‹Europe›",
    "ин буман си ‹India› на болум си ‹India›",
    "эн буман си ‹India› на ин болум си ‹Europe›",
    "и ки куа лэсик буман на нимэк", "и ки куа лэсик болум на пивут",
    "и ки куа лэсик буман на буман", "и ки лэсик буман на болум",
    "и ки куа лэсик буман на болум си ‹Europe›",
)


def rows():
    for role, base, (a, b) in product(PREPS, BASES, PAIRS):
        other = "‹Ukraine›" if base != "‹Ukraine›" else "‹Africa›"
        for tail in ("", f" на {role} {other}"):
            head = f"{role} ларос тосу си тэ "
            full = head + f"{a} си {base} на {b} си {base} эт" + tail
            short = head + f"{a} на {b} эт си {base}" + tail
            yield full, f"explicit|shared|{full}|{short}"
            yield short, f"conditional|shared|{full}|-"
    for role, x, y, a, b in product(PREPS, BASES, BASES, SIDES, SIDES):
        text = f"{role} {a} си {x} на {role} {b} си {y}"
        yield text, f"explicit|list|{text}|-"
    for who, (a, b) in product(PEOPLE, PAIRS):
        text = f"{who} ки куа лэсик {a} на {b}"
        yield text, f"explicit|heading|{text}|-"
    for text in REJECT:
        yield text, "reject"


def cost(form):
    local = "".join(w for w in form.split() if not w.startswith("‹"))
    return sum(c in VOWELS for c in local), len(local), form.count("‹")


DRIVER = r"""
import Laiu.CompassTrial
open Laiu.CompassTrial

def tag : Reading → String
  | .bearing .. => "heading"
  | .shared .. => "shared"
  | .listed .. => "list"

def inspect (ws : Words) : String := Id.run do
  let some r := parse ws true | return "reject"
  let status := if parse ws == some r then "explicit" else
    if (parse ws).isNone then "conditional" else "different"
  let proposal := ((candidate ws).map (String.intercalate " ")).getD "-"
  return String.intercalate "|" [status,tag r,String.intercalate " " (r.render false),proposal]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    IO.println (inspect (row.trimAscii.toString.splitOn " "))
"""


class CompassTrial(unittest.TestCase):
    def test_pud_evidence(self):
        found = {}
        for card, _, result, _ in reviews(build()):
            if card.position in PUD:
                sid, fragment = PUD[card.position]
                self.assertIn(fragment, card.form)
                self.assertEqual((card.sid, result), (sid, "риск"))
                found[card.position] = fragment
        self.assertEqual(PUD.keys(), found.keys())
        self.assertTrue(set(SIDES + ("ларос", "тосу", "лэсик")) <= glossary().keys())
        self.assertTrue({"ин", "эн", "куа", "си", "на", "тэ", "эт"} <= inventory().keys())

    def test_cost_and_profiles(self):
        self.assertEqual(list(map(cost, BLIND)),
                         [(15, 33, 2), (9, 20, 2), (11, 23, 0), (14, 31, 1), (14, 31, 1)])
        self.assertEqual(cost(BLIND[0] + " на ин ‹Ukraine›"), (17, 37, 3))
        self.assertEqual(cost("ин ларос тосу си тэ буман си тив на болум си тив эт"), (17, 39, 0))
        self.assertEqual(cost("ин ларос тосу си тэ буман на болум эт си тив"), (15, 34, 0))
        matrix = dict(rows())
        self.assertEqual(len(matrix), 3148)
        self.assertEqual(sum(v.startswith("conditional|") for v in matrix.values()), 336)
        for text in BLIND:
            self.assertNotEqual(matrix[text], "reject")
        headings = [text for text, value in matrix.items() if "|heading|" in value]
        self.assertEqual((len(headings), len(set(map(_profile, headings)))), (104, 56))
        crisp = [CLEAR[text.split()[0]] + " " + text.split(" ", 1)[1] for text in headings]
        self.assertEqual(len(set(map(_profile, crisp))), 104)

    @unittest.skipUnless(BUILT.is_file(), "Сначала lake build Laiu.CompassTrial")
    def test_lean(self):
        cases = list(rows())
        # These are frames embedded in longer sentences. Check the actual
        # unshortened spans and leave the surrounding clauses to the readers.
        found = []
        for card, *_ in latest_reviews(build()):
            if card.position not in (378, 400):
                continue
            words = card.form.split()
            for i, word in enumerate(words):
                if word != "ларос":
                    continue
                span = words[i - 1:words.index("эт", i) + 1]
                found.append((card.position, span[5], span[9], span[7]))
                full = " ".join(span)
                short = " ".join(span[:6] + span[8:10] + ["эт", "си", span[7]])
                cases.append((full, f"explicit|shared|{full}|{short}"))
                cases.append((short, f"conditional|shared|{full}|-"))
        self.assertEqual(found, [(378, "буман", "болум", "‹Siberia›"),
                                 (400, "нимэк", "пивут", "‹Moravia›"),
                                 (400, "нимэк", "болум", "‹Slovakia›")])
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder) / "Probe.lean"
            source.write_text(DRIVER, encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", "--run", str(source)],
                                 cwd=ROOT / "Lean", encoding="utf-8", timeout=90,
                                 input="".join(q + "\n" for q, _ in cases), stdout=subprocess.PIPE)
        self.assertEqual(run.returncode, 0, run.stdout[:900])
        for row, got in zip_longest(cases, run.stdout.splitlines()):
            self.assertIsNotNone(row)
            self.assertEqual(got, row[1], row[0])


if __name__ == "__main__":
    unittest.main()
