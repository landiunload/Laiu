"""Сверка разборов без пунктуации. Результаты моделирования, без оценок слушателей."""
from itertools import product, zip_longest
from pathlib import Path
import subprocess
import tempfile
import unittest

from expression_persons import CLEAR, PEOPLE, _profile
from pud_laiu import glossary
from sense_frequency import ROOT, VOWELS, inventory

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/DurationGap.olean"
DIGITS = {int(v["d"].split()[1]): w for w, v in inventory().items() if v["d"].startswith("число ")}
UNITS = ("тилис", "томис")
TRIALS = (
    "рэв тэ у тиа ки ло эт и тун ло а кити томис",
    "кити томис рэв тэ у тиа ки ло эт и тиа тун ло а",
    "лурос тэ о тиа но ло эт и тун ло а коти тилис",
    "коти тилис рэв тэ о тиа но ло эт и нэо тун ло а",
)
REJECT = (
    "и тун ло а кити томис рэв тэ у тиа ки ло эт",
    "кити томис рэв тэ у тиа ки ло эт и тун ло а",
    "рэв тэ у тиа ки ло эт и тиа тун ло а кити томис",
    "кити томис рэв тэ у тиа ки ло эт и нэо тун ло а кити томис",
    "кити томис лурос тэ у тиа ки ло эт и тиа тун ло а",
    "рэв тэ у тиа ки ло эт и тун ло а нэ томис",
    "рэв тэ у тиа ки ло эт и тун ло а кати катим томис",
    "рэв тэ у тиа ки ло эт и тун ло а томис",
    "рэв тэ у тиа ки ло эт и тун ло а кити",
    "рэв тэ у тиа ки ло эт и тун ло а кити тумо",
    "рэв тэ у тиа ки ло эт и тун ло а морэ катик тумо",
    "рэв тэ у тиа ки ло эт и тун ло а лэпо кити томис",
    "рэв тэ у тиа ки ло и тун ло а кити томис",
    "рэв тэ у тиа ки ло эт эт и тун ло а кити томис",
    "рэв тэ у тиа ки лу эт и тун ло а кити томис",
    "рэв тэ у ки ло эт и тун ло а кити томис",
    "рэв тэ у ли тиа ки ло эт и тун ло а кити томис",
    "рэв тэ у тиа ки ло эт и ли тун ло а кити томис",
    "рэв тэ у тиа ки ло эт и тун ло кити томис",
    "рэв тэ у тиа ки ло эт и тун ло а кити томис эм",
)
# Начало и конец всего ожидания, начало и конец измеренного отрезка, ориентир.
SCENES = ((0, 120, 0, 120, 180), (0, 120, 0, 120, 120), (0, 140, 0, 120, 120),
          (2, 10, 4, 7, 7), (0, 10, 7, 10, 13), (0, 0, 0, 0, 3), (0, 60, 0, 60, 60))


def signature(k, n):
    def holds(a, b, x, y, t):
        measured = a <= x < y <= b and y - x == n
        return (a < b and (
            measured and y <= t, measured and y == t, t - a == n, t - b == n
        )[k])

    return "".join(str(int(holds(*s))) for s in SCENES)


def say(n):
    if n == 10000002:
        return "кати па кити"
    if n in DIGITS:
        return DIGITS[n]
    return DIGITS[n - n % 10] + " " + DIGITS[n % 10]


def numbers():
    for n, unit, action in product((*range(1, 100), 107, 10000002), UNITS, ("ки", "но")):
        amount = say(n) + " " + unit
        frame = f"тэ у тиа {action} ло эт"
        minutes = n * (60 if unit == "томис" else 1)
        for k, text in enumerate((
            f"рэв {frame} и тун ло а {amount}",
            f"лурос {frame} и тун ло а {amount}",
            f"{amount} рэв {frame} и тиа тун ло а",
            f"{amount} рэв {frame} и нэо тун ло а",
        )):
            yield text, f"{text}|и а у {action}|{k}|{n} {unit}|{minutes}|{signature(k, minutes)}"


def people(clear):
    for subject, obj, actor in product(PEOPLE, repeat=3):
        if subject == obj:
            continue
        def phrase(x, y, z):
            return f"рэв тэ {z} тиа ки ло эт {x} тун ло {y} кити томис"

        p = subject, obj, actor
        text = phrase(*(CLEAR[w] if clear else w for w in p))
        yield text, f"{phrase(*p)}|{subject} {obj} {actor} ки|0|2 томис|120|{signature(0, 120)}"


DRIVER = r"""
import Laiu.DurationGap
open Laiu.DurationGap

def inspect (s : String) : String := Id.run do
  let some r := parse (s.splitOn " ") | return "reject"
  let k := match r.scope with
    | .durationBefore => 0
    | .durationUntil => 1
    | .startGap => 2
    | .stopGap => 3
  let snapshots : List (Nat × Nat × Nat × Nat × Nat) := [
    (0,120,0,120,180), (0,120,0,120,120), (0,140,0,120,120),
    (2,10,4,7,7), (0,10,7,10,13), (0,0,0,0,3), (0,60,0,60,60)]
  let truth := snapshots.map fun (a,b,x,y,t) =>
    if r.holds ⟨fun _ _ => ⟨a,b,x,y⟩, fun _ _ => t⟩ then "1" else "0"
  let roles := [r.waiter.word,r.expected.word,r.actor.word,r.activity.word]
  return String.intercalate "|" [String.intercalate " " r.render, String.intercalate " " roles,
    toString k, s!"{r.measure.number} {r.measure.unit.word}",
    toString r.measure.minutes, String.join truth]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    IO.println (inspect row.trimAscii.toString)
"""


class DurationGap(unittest.TestCase):
    def test_trial_cost(self):
        forms = set(glossary()) | inventory().keys()
        costs = []
        for line in TRIALS:
            self.assertFalse(set(line.split()) - forms)
            costs.append((sum(c in VOWELS for c in line), len(line.replace(" ", ""))))
        self.assertEqual(costs, [(16, 31), (18, 34), (17, 33), (18, 34)])

    def test_profiles(self):
        forms = {s for s, _ in numbers()}
        self.assertEqual((len(forms), len({_profile(s) for s in forms})), (1616, 1600))
        self.assertEqual(_profile(say(17)), _profile(say(107)))
        for clear, expected in ((False, 329), (True, 2028)):
            rows = {s for s, _ in people(clear)}
            self.assertEqual((len(rows), len({_profile(s) for s in rows})), (2028, expected))

    @unittest.skipUnless(BUILT.is_file(), "Сначала lake build Laiu.DurationGap")
    def test_lean(self):
        rows = [*numbers(), *people(False), *people(True), *((s, "reject") for s in REJECT)]
        # Две реплики слепого пересказа имеют другой ориентир, сохраняем их отдельно.
        rows.extend([(TRIALS[2], f"{TRIALS[2]}|и а о но|1|3 тилис|3|{signature(1, 3)}"),
                     (TRIALS[3], f"{TRIALS[3]}|и а о но|3|3 тилис|3|{signature(3, 3)}")])
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder) / "Probe.lean"
            source.write_text(DRIVER, encoding="utf-8")
            proc = subprocess.run(["lake", "env", "lean", "--run", str(source)],
                                  cwd=ROOT / "Lean", timeout=90, encoding="utf-8",
                                  input="".join(q + "\n" for q, _ in rows), stdout=subprocess.PIPE)
        self.assertEqual(proc.returncode, 0, proc.stdout[:900])
        for row, got in zip_longest(rows, proc.stdout.splitlines()):
            self.assertIsNotNone(row)
            self.assertEqual(got, row[1], row[0])


if __name__ == "__main__":
    unittest.main()
