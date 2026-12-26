"""Эксперимент. Если сообщение оборвалось, различимость полных строк недостаточна."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from expression_persons import _profile
import expr_transfer
from number_edges import Vocabulary
from pud_laiu import build, glossary
from sense_frequency import ROOT, VOWELS


BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/ClockDayTrial.olean"


def clocks(v, keep):
    for (h, m), (x, unit, y, end) in v.clocks():
        yield 60 * h + m, f"ин {x} {unit} {y}" + (f" {end}" if keep(m) else "")


def single(m):
    return m < 10 or m % 10 == 0


def cuts(rows, normalize):
    # Несколько разных записей могут дать одно и то же правильное время.
    readings = {}
    for minute, words in rows:
        key = normalize(words)
        if readings.setdefault(key, minute) != minute:
            raise AssertionError(f"Два времени у {key}")
    pairs = {(longer, readings[key[:k]]) for key, longer in readings.items()
             for k in range(1, len(key)) if key[:k] in readings and readings[key[:k]] != longer}
    return len(readings), len(pairs), len({a for a, _ in pairs})


def probes(v):
    for n, form in clocks(v, lambda _: True):
        short = form.removesuffix(" тилис")
        candidate = form if single(n % 60) else short
        expected = f"{n}|{form}|{candidate}"
        yield form, "full|" + expected
        yield short, "reject" if candidate == form else "short|" + expected
    for h in range(24):
        base = f"ин {v.spell(h)} томис"
        yield base, f"hour|{h}"
        for bad in ("тилис", "нэ", "уким тилис", "катим нэ тилис", "нэ тилис эм"):
            yield base + " " + bad, "reject"
    for bad in ("ин китим оти томис нэ тилис", "ин китим оти томис", "ин томис нэ тилис",
                "ин нэ томис нэ томис", "кити томис", "ин нэ тилис", "ин нэ торик нэ тилис",
                "ин катим кати тилис", "ин катим кати", "ин ит кати томис"):
        yield bad, "reject"

    # Ночь, полдень, соседние минуты, одинаковые отметки на двух датах.
    times = dict(clocks(v, lambda _: True))
    limits = (0, 1, 359, 360, 390, 600, 719, 720, 721, 1079, 1080, 1425, 1439)
    for start in limits:
        for stop in limits:
            x, y = (times[i].removeprefix("ин ") for i in (start, stop))
            same = str(stop - start) if stop > start else "-"
            yield f"эн {x} лурос {y}", f"range|-|{same}|{1440 + stop - start}"
    for bad in ("эн уки томис котим тилис лурос катим томис",
                "эн уки томис котим тилис лурос катим томис ин пур",
                "эн китим коти томис отим ото лурос нэ томис нэ тилис",
                "эн кити томис нэ тилис лурос нэ томис кати тилис лурос нэ томис"):
        yield bad, "range|-|-|-"


DRIVER = r"""
import Laiu.ClockDayTrial
import Laiu.PudNumbers
open Laiu.ClockDayTrial

#guard (Laiu.PudNumbers.extract "ин катим кати тилис").toOption ==
  some [⟨.minutes,11,false⟩]
#guard (Laiu.PudNumbers.extract "(эн уки томис котим тилис лурос катим томис ин пур)").toOption ==
  some [⟨.opensAt,390,false⟩, ⟨.closesAt,600,false⟩]

def amount (value : Option Nat) := (value.map toString).getD "-"

def inspect (ws : Words) : String := Id.run do
  if ws.head? == some "эн" then
    let spans := [none, some Day.same, some Day.next].map fun day => amount (elapsed ws day)
    return String.intercalate "|" ("range" :: spans)
  let some r := parse ws true | return "reject"
  let full := String.intercalate " " r.render
  let some n := exact ws true | do
    if r.minute.isSome || (parse ws).isNone then return "wrong precision"
    if (Laiu.PudNumbers.extract full).toOption != some [⟨.hours,r.hour.val,false⟩] then
      return "unexpected PUD reading"
    return s!"hour|{r.hour.val}"
  if (Laiu.PudNumbers.extract full).toOption != some [⟨.atMinute,n,false⟩] then
    return "different PUD minute"
  if parse r.render != some r || parse (r.render true) true != some r then
    return "failed to recover"
  let tag := if parse ws == some r then "full" else "short"
  return String.intercalate "|" [tag, toString n, full, String.intercalate " " (r.render true)]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    IO.println (inspect (row.trimAscii.toString.splitOn " "))
"""


class ClockDayTrial(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.v = Vocabulary()

    def test_examples(self):
        forms = dict(clocks(self.v, lambda _: True))
        self.assertEqual(forms[0], "ин нэ томис нэ тилис")
        self.assertEqual(forms[720], "ин катим кити томис нэ тилис")
        self.assertEqual(forms[1425], "ин китим коти томис отим ото тилис")
        cards = {c.position: c.form for c in build().values()}
        self.assertIn(forms[1425], cards[804])
        self.assertIn("эн уки томис котим тилис лурос катим томис ин пур", cards[245])
        self.assertEqual([glossary()[w] for w in ("томис", "тилис")], ["час", "минута"])

    def test_cuts(self):
        full = list(clocks(self.v, lambda _: True))
        safe = list(clocks(self.v, single))
        for rows, cost, by_word, by_sound in (
            (full, (35808, 16476), 0, (0, 0)),
            (list(clocks(self.v, lambda _: False)), (28608, 13596), 1080, (2280, 1200)),
            (list(clocks(self.v, lambda m: m % 10 == 0 and m != 0)), (29208, 13836), 0, (1200, 1200)),
            (list(clocks(self.v, lambda m: 1 <= m <= 5 or m in (10, 20, 30, 40, 50))),
             (29808, 14076), 0, (0, 0)),
            (safe, (30408, 14316), 0, (0, 0)),
        ):
            joined = "".join(form for _, form in rows).replace(" ", "")
            self.assertEqual((len(joined), sum(c in VOWELS for c in joined)), cost)
            self.assertEqual(cuts(rows, lambda s: tuple(s.split())), (1440, by_word, by_word))
            self.assertEqual(cuts(rows, lambda s: s.replace(" ", "")), (1440, *by_sound))
            self.assertEqual(cuts(rows, _profile), (1440, *by_sound))
        self.assertEqual(cuts(full + safe, _profile), (2520, 0, 0))

    @unittest.skipUnless(BUILT.is_file(), "Сначала lake build Laiu.ClockDayTrial Laiu.PudNumbers")
    def test_parser(self):
        rows = list(probes(self.v))
        self.assertEqual(len(rows), 3207)
        forms = [c.form.removesuffix(".") for c in expr_transfer.cards() if c.sid.startswith("c")]
        cases = dict(rows)
        self.assertEqual([cases[text].split("|")[:2] for text in forms],
                         [["hour", "18"], ["full", "1080"], ["short", "462"], ["full", "462"]])
        with TemporaryDirectory() as temp:
            path = Path(temp) / "Probe.lean"
            path.write_text(DRIVER, encoding="utf-8")
            proc = subprocess.run(["lake", "env", "lean", "--run", str(path)],
                                  cwd=ROOT / "Lean", timeout=90, encoding="utf-8",
                                  input="".join(q + "\n" for q, _ in rows), capture_output=True)
        self.assertEqual(proc.returncode, 0, (proc.stderr + proc.stdout)[:900])
        for (row, want), got in zip(rows, proc.stdout.splitlines(), strict=True):
            self.assertEqual(got, want, row)


if __name__ == "__main__":
    unittest.main()
