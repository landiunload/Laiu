"""TALK 098 и VOICE-16. Не смешивать правый край просьбы и время ухода."""
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import expr_report
import pud_laiu as pud


MODULE = pud.ROOT / "Lean/.lake/build/lib/lean/Laiu/MorningTrial.olean"
PROBE = """
import Laiu.MorningTrial
def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let s :: f :: l :: r :: dawn :: words := row.trimAscii.toString.splitOn " "
      | throw (IO.userError "incomplete trial")
    IO.println (Laiu.MorningTrial.toLine words
      ⟨s.toNat!, f.toNat!, l.toNat!, r.toNat!⟩ dawn.toNat?)
"""


def cases():
    card, = [c for c in expr_report.BLOCKS["first"] if c["id"] == 49]
    for v in card["variants"]:
        text = v["text"]
        name = {0: "before", 1: "through", "unsaid": "open"}[v["key"]]
        for s, f, left, right, dawn in product(range(4), range(4), range(4), range(4), (None, 0, 1, 2, 3)):
            valid = s <= left < right <= f
            if name == "open":
                answer = valid
            elif dawn is None:
                answer = None
            elif name == "before":
                answer = valid and right <= dawn
            else:
                answer = valid and right == dawn
            anchor = "?" if dawn is None else str(dawn)
            yield (f"{s} {f} {left} {right} {anchor} {text}",
                   name + " " + ("?" if answer is None else str(answer).lower()))
    for bad in ("а мо ри лан и рэв", "а мо ри лан и пур", "а мо ри лан и рэв лурос пур",
                "и ри тоу", "а мо ри лан", "а мо ри лан и лурос пур эм"):
        yield "0 2 0 1 1 " + bad, "-"


class Morning(unittest.TestCase):
    def test_cost_of_each_recording(self):
        practice = (pud.CORPUS / "Практика разговоров.md").read_text(encoding="utf-8")
        table = {}
        for line in practice.splitlines():
            if line.startswith("| `а мо ри лан и"):
                _, quote, _, beats, letters, _ = line.split("|")
                table[quote.strip().strip("`")] = (int(beats), int(letters))
        card, = [c for c in expr_report.BLOCKS["first"] if c["id"] == 49]
        self.assertEqual(len(table), 3)
        for variant in card["variants"]:
            form = variant["text"]
            self.assertEqual(table[form], (sum(c in pud.VOWELS for c in form), len(form.replace(" ", ""))))

    @unittest.skipUnless(MODULE.is_file(), "Сначала lake build Laiu.MorningTrial")
    def test_requested_part_and_anchor(self):
        matrix = dict(cases())
        self.assertEqual(len(matrix), 3846)
        with TemporaryDirectory() as work:
            source = Path(work) / "Probe.lean"
            source.write_text(PROBE, encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", "--run", str(source)], cwd=pud.ROOT / "Lean",
                                 input="\n".join(matrix)+"\n", capture_output=True, timeout=100, encoding="utf-8")
        self.assertEqual(run.returncode, 0, (run.stderr + run.stdout)[:800])
        for (text, expected), result in zip(matrix.items(), run.stdout.splitlines(), strict=True):
            self.assertEqual(result, expected, text)
