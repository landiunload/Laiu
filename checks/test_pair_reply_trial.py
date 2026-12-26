"""TALK 078. Открытый вопрос, взаимный ответ и границы текущей пары."""
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import dialogue_release
import selection_lesson
from expression_persons import CLEAR, PEOPLE

LEAN = Path(__file__).resolve().parents[1] / "Lean"
MODULE = LEAN / ".lake/build/lib/lean/Laiu/PairReplyTrial.olean"
PROBE = """
import Laiu.PairReplyTrial
open Laiu Laiu.QuestionContextReview

def main : IO Unit := do
  let input ← IO.getStdin
  let old : Scene := ⟨⟨2,5,7⟩,8⟩
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let [a,b,ctx,domain,group,graph] := row.trimAscii.toString.splitOn "|"
      | throw (IO.userError "incomplete trial")
    let numbers := fun (s : String) => (s.splitOn " ").map String.toNat!
    let [count,x,y,t,id] := numbers ctx | throw (IO.userError "bad context")
    let now : Scene := ⟨⟨x,y,t⟩,id⟩
    let pending : Pending := match count with
      | 0 => .zero
      | 1 => .one old (a.splitOn " ")
      | _ => .many old
    let edges := graph.splitOn " "
    let fact : PairReplyTrial.Facts := fun v i j => edges.contains s!"{v.word}:{i}:{j}"
    let verdict := PairReplyTrial.check pending now (numbers domain) (numbers group)
      (b.splitOn " ") fact
    IO.println ((verdict.map toString).getD "?")
"""


def cases(question, reply):
    current = "1 5 2 7 8"
    domain = "2 5 9"
    mutual = "мил:2:5 мил:5:2"
    pairs = [f"мил:{x}:{y}" for x, y in product(domain.split(), repeat=2)]
    # Exhaust all relations, including loops and actions involving a third person.
    for mask in product((False, True), repeat=len(pairs)):
        edges = [edge for edge, yes in zip(pairs, mask, strict=True) if yes]
        yield (question, reply, current, domain, "2 5", " ".join(edges) or "-"), (
            "true" if set(mutual.split()).issubset(edges) else "false")

    verbs = ("пи", "би", "бис", "ко", "мил", "та")
    persons = sorted(set(PEOPLE) | set(CLEAR.values()))
    for v, w, p, obj, mark in product(verbs, verbs, persons, ("наа", "сии"), ("", "ас ")):
        q, r = f"эмир {v} эмир", f"{p} {w} {mark}{obj}"
        graph = f"{v}:5:2 {v}:2:5"
        linked = v == w and p == "ила" and obj == "наа"
        yield (q, r, current, domain, "5 2", graph), "true" if linked else "?"

    # Ambiguity about ила cannot be resolved by visible mutual affection.
    for n, x, y, t, topic, scope, group in product(
            (0, 1, 2), (5, 9), (2, 9), (7, 8), (8, 9), ("9 5 2", "2 9", "5 9"),
            ("2 5", "5 2", "2 5 9", "2 2", "2", "5 9")):
        context = f"{n} {x} {y} {t} {topic}"
        linked = (context == current and {"2", "5"} <= set(scope.split())
                  and sorted(group.split()) == ["2", "5"])
        yield (question, reply, context, scope, group, mutual), "true" if linked else "?"

    for other in ("ила ли мил наа", "ила мил ло наа", "ила мил ка наа", "ила тиа мил наа",
                  "ила мил наа ин там", "ила мил на", "и мил а", "а мил и", "ла", "и"):
        yield (question, other, current, domain, "2 5", mutual), "?"
    for other in ("эмир мил", "эмир мил ну", "эмир мил эм", "эмир эмир мил"):
        yield (other, reply, current, domain, "2 5", mutual), "?"


class PairReplyTrial(unittest.TestCase):
    @unittest.skipUnless(MODULE.is_file(), "Сначала lake build Laiu.PairReplyTrial")
    def test_reciprocal_answer(self):
        pair, = (p for p in dialogue_release.build() if p.number == 78)
        self.assertEqual((pair.a, pair.b), ("эмир мил эмир?", "ила мил наа."))
        rows = dict(cases(pair.a[:-1], pair.b[:-1]))
        self.assertEqual(len(rows), 512 + 2736 + 864 + 14)
        scenes = selection_lesson.cards()
        for number, verdict in ((5, "?"), (10, "true"), (12, "true")):
            question, reply = selection_lesson.utterances(scenes[number-1])
            verb = question.split()[1]
            probe = (question, reply, "1 5 2 7 8", "2 5 9", "5 2", f"{verb}:5:2 {verb}:2:5")
            self.assertEqual(rows[probe], verdict)
        with TemporaryDirectory() as work:
            source = Path(work) / "Probe.lean"
            source.write_text(PROBE, encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", "--run", str(source)], cwd=LEAN,
                                 input="".join("|".join(row) + "\n" for row in rows),
                                 capture_output=True, timeout=100, encoding="utf-8")
        self.assertEqual(run.returncode, 0, (run.stderr + run.stdout)[:800])
        for (row, expected), result in zip(rows.items(), run.stdout.splitlines(), strict=True):
            self.assertEqual(result, expected, row)
