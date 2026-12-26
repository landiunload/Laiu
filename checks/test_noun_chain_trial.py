"""Явные си. Восстановление написания и проверка связей независимо от структуры Lean."""
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import pilot_transfer as trial


LEAN = Path(__file__).resolve().parents[1] / "Lean"
MODULE = LEAN / ".lake/build/lib/lean/Laiu/NounChainTrial.olean"
WORDS = "рэвари восуам бисурам куру куро мэту волак мэса мопуам лури кису".split()
PROBE = """
import Laiu.NounChainTrial
open Laiu.NounChainTrial

def check (line : List String) : String := Id.run do
  let some c := read pilot line | return "-"
  if c.render id != line then return "!"
  return String.intercalate "/" c.nouns

def models (nodes : List String) (ws : List String) : String := Id.run do
  let some c := read pilot ws | return "-"
  let domain := [0,1,2]
  let kind := fun x i => nodes[i]? == some x
  let mut result := ""
  for mask in [:512] do
    let edge := fun i j => mask.testBit (3 * i + j)
    result := result ++ if holds domain kind edge c 0 then "1" else "0"
  return result

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let words := line.trimAscii.toString.splitOn " "
    if let "@" :: x :: y :: z :: ws := words then
      IO.println (models [x,y,z] ws)
    else IO.println (check words)
"""


def matrix():
    for length in (1, 2, 3):
        for sequence in product(WORDS, repeat=length):
            text = " си ".join(sequence)
            yield text, "/".join(sequence)
            fields = text.split()
            for index in range(len(fields)):
                yield " ".join(fields[:index] + fields[index+1:]), "-"
    for other in ("и", "ми", "‹Miami Bass›", "сум", "сулсии", "си", "на", "кисуам"):
        yield f"мэту си {other}", "-"
        yield f"{other} си лури", "-"
    yield "рэвари си восуам си бисурам кувис ва кутоал", "-"
    yield "мэту си лури си волак си куру", "мэту/лури/волак/куру"


def paths(nodes, sequence):
    # Enumerate assignments of denotations, then demand all edges of one path.
    possible = []
    for path in product(range(3), repeat=len(sequence)):
        if path[0] == 0 and [nodes[i] for i in path] == list(sequence):
            possible.append(set(zip(path, path[1:])))
    for mask in range(512):
        edges = {divmod(i, 3) for i in range(9) if mask & (1 << i)}
        yield "1" if any(required <= edges for required in possible) else "0"


@unittest.skipUnless(MODULE.is_file(), "Сначала lake build Laiu.NounChainTrial")
class ChainCheck(unittest.TestCase):
    def test_isolated_chains(self):
        forms = dict(matrix())
        self.assertEqual(sum(r != "-" for r in forms.values()), 1464)
        self.assertEqual(sum(r == "-" for r in forms.values()), 3186)
        self.assertTrue(set(WORDS) <= set(trial.pud.glossary()) | set(trial.pud.inventory()))
        self.assertIn("рэвари си восуам си бисурам", trial.VARIANTS[0])
        for group in ("рэвари восуам бисурам", "мэту лури волак", "куру куро куру"):
            nodes = group.split()
            for length in (2, 3):
                for sequence in product(dict.fromkeys(nodes), repeat=length):
                    forms[f"@ {group} " + " си ".join(sequence)] = "".join(paths(nodes, sequence))
        self.assertEqual(sum(row.startswith("@ ") for row in forms), 84)
        quantity = forms["@ мэту лури волак мэту си волак"]
        duration = forms["@ мэту лури волак мэту си лури си волак"]
        self.assertEqual(set(zip(quantity, duration)), set(product("01", repeat=2)))
        with TemporaryDirectory() as work:
            source = Path(work) / "Probe.lean"
            source.write_text(PROBE, encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", "--run", str(source)], cwd=LEAN,
                                 input="\n".join(forms) + "\n", capture_output=True,
                                 timeout=100, encoding="utf-8")
        self.assertEqual(run.returncode, 0, (run.stderr + run.stdout)[:800])
        for (row, expected), result in zip(forms.items(), run.stdout.splitlines(), strict=True):
            self.assertEqual(result, expected, row)
