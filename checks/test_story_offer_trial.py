"""TALK 094. Одна просьба, один следующий вопрос и границы переноса куа/лэм."""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import dialogue_release
from check_docs import read_trial_script
from expression_persons import CLEAR, PEOPLE, _profile
import topic_roles as roles


LEAN = Path(__file__).resolve().parents[1] / "Lean"
MODULE = LEAN / ".lake/build/lib/lean/Laiu/StoryOfferTrial.olean"
PROBE = """
import Laiu.StoryOfferTrial
open Laiu Laiu.QuestionContextReview

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let [a,b,ctx] := row.trimAscii.toString.splitOn "|" | throw (IO.userError "bad line")
    let [count,i,j,x,y,t,id] := (ctx.splitOn " ").map String.toNat!
      | throw (IO.userError "bad context")
    let old : Scene := ⟨⟨i,j,7⟩,8⟩
    let now : Scene := ⟨⟨x,y,t⟩,id⟩
    let pending : Pending := match count with
      | 0 => .zero
      | 1 => .one old (a.splitOn " ")
      | _ => .many old
    match StoryOfferTrial.check pending now (b.splitOn " ") with
    | none => IO.println "-"
    | some q => IO.println (String.intercalate " " q.render)
"""


def request(who="а", recipient="и", topic=""):
    return f"{who} мо мит мэра куа {recipient}" + (" лэм " + topic if topic else "")


def question(who="и", recipient="а", topic="ну", scope=""):
    body = f"{who} мит " + ("лу " if scope == "лу" else "") + f"мэра куа {recipient}"
    if topic:
        body += " лэм " + topic
    if scope and scope != "лу":
        body = f"{scope} ми тэ {body} эт"
    return body + " эм"


def cases():
    standard = "1 2 5 5 2 7 8"
    words = sorted(set(PEOPLE) | set(CLEAR.values()))
    for holder, teller, recipient in product(["", "лу", *words], words, words):
        text = question(teller, recipient, scope=holder)
        matches = teller == "и" and recipient == "а" and holder in ("", "лу", "а")
        yield (request(), text, standard), text if matches else "-"
    for caller, target in product(words, repeat=2):
        matches = caller == "а" and target == "и"
        yield (request(caller, target), question(), standard), question() if matches else "-"
    topics = ("", "ну", "там", "ир", "ар", "вус")
    for first, second, scope in product(topics, topics, ("", "лу", "а")):
        text = question(topic=second, scope=scope)
        yield (request(topic=first), text, standard), text if not first or first == second else "-"
    people = (2, 5, 6)
    for count, i, j, x, y, t, scene in product(range(3), people, people, people, people, (7, 9), (8, 9)):
        ctx = f"{count} {i} {j} {x} {y} {t} {scene}"
        matches = count == 1 and x != y and (x, y) == (j, i) and (t, scene) == (7, 8)
        yield (request(), question(), ctx), question() if matches else "-"
    for first in ("а мит мэра куа и", "а мо мит мэра и", "а мо мит мэра куа и лэм ки",
                  "а мо мит мэра лэм ну куа и", "а мо мит мэра куа и лэм ну лэм ир"):
        yield (first, question(), standard), "-"
    for second in ("и мит мэра лэм ну куа а эм", "и мит мэра куа а лэм ки эм",
                   "и мит мэра куа а лэм ну", "и мит мэра куа а лэм ар лэм ну эм",
                   "а ми тэ и мит мэра куа а лэм ну эм эт", "и мит мэра куа а лэм ну куа ир эм"):
        yield (request(), second, standard), "-"


class StoryOfferTrial(unittest.TestCase):
    def test_corpus(self):
        both = list(roles.samples())
        self.assertEqual(len(both), 38)
        self.assertEqual({p for p, _, group in both if not group}, {93, 96, 322, 375, 467, 558, 867})
        rows = [(p, status, s) for p, status, group in both for s in group]
        self.assertEqual((len(rows), len({p for p, _, _ in rows})), (31, 31))
        self.assertEqual(Counter((roles.order(s), status) for _, status, s in rows), {
            ("куа → лэм", "ядро"): 7, ("куа → лэм", "риск"): 5,
            ("лэм → куа", "ядро"): 7, ("лэм → куа", "риск"): 9,
            ("оба", "ядро"): 1, ("оба", "риск"): 2})
        self.assertEqual({p for p, _, s in rows if "мит" in s}, {48, 73, 108, 370, 545, 691, 737, 786})
        adjacent = {p: s for p, _, s in rows if roles.adjacent(s)}
        self.assertEqual(set(adjacent), {227, 332, 370, 997, 999})
        self.assertEqual(adjacent[370], ("о", "мит", "ло", "куа", "‹CNN Style›", "лэм", "вэкут"))
        self.assertIn("тусони куа тинак лэм то тутиум", " ".join(adjacent[227]))
        example = "куа ‹A B› лэм ну. и мит ло куа а? лэм там!"
        self.assertEqual([roles.order(s) for s in roles.sentences(example)], ["куа → лэм", None, None])
        with self.assertRaises(ValueError):
            list(roles.sentences("куа ‹A. B› лэм ну."))

    def test_surface_confusions(self):
        for clear, expected in ((False, 18), (True, 1)):
            words = [CLEAR[w] if clear else w for w in PEOPLE]
            direct = [question(t, r) for t, r in product(words, repeat=2)
                      if _profile(question(t, r)) == _profile(question())]
            self.assertEqual(len(direct), 1 if clear else 6)
            heard = _profile(question(scope="а"))
            matching = [question(t, r, scope=h) for t, r, h in product(words, repeat=3)
                        if _profile(question(t, r, scope=h)) == heard]
            self.assertEqual(len(matching), expected)
            self.assertIn(question(scope="а"), matching)

    @unittest.skipUnless(MODULE.is_file(), "Сначала lake build Laiu.StoryOfferTrial")
    def test_follow_up(self):
        pair, = (p for p in dialogue_release.build() if p.number == 94)
        self.assertEqual((pair.a, pair.b), (request() + ".", question() + "?"))
        rows = {}
        for row, expected in cases():
            self.assertEqual(rows.setdefault(row, expected), expected)
        self.assertEqual(len(rows), 9028)
        self.assertEqual(sum(r != "-" for r in rows.values()), 38)
        speech = read_trial_script(LEAN.parent / "Звучание" / "expr-speech.js", "laiuExpressionSpeech")
        for card in speech:
            if card["id"] not in (33, 34, 35):
                continue
            for variant in card["variants"]:
                text = variant["text"]
                key = request(), text, "1 2 5 5 2 7 8"
                if card["id"] == 33:
                    self.assertEqual(rows[key], text)
                else:
                    rows[key] = "-"
        self.assertEqual(len(rows), 9033)
        with TemporaryDirectory() as work:
            source = Path(work) / "Probe.lean"
            source.write_text(PROBE, encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", "--run", str(source)], cwd=LEAN,
                                 input="".join("|".join(row) + "\n" for row in rows),
                                 capture_output=True, timeout=100, encoding="utf-8")
        self.assertEqual(run.returncode, 0, (run.stderr + run.stdout)[:800])
        for (row, expected), result in zip(rows.items(), run.stdout.splitlines(), strict=True):
            self.assertEqual(result, expected, row)
