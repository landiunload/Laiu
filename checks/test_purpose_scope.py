"""Эксперимент. Область отрицания при каи и остановка в PUD 715."""
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from expression_persons import PEOPLE, CLEAR, _profile
import expr_transfer
from pud_laiu import CORPUS, ROOT, glossary, read
from sense_frequency import VOWELS, inventory

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/PurposeScopeTrial.olean"
GOALS = ("пи ну", "нум ил", "сэ пэвэ рэн кусилурам си тэлут")
REJECT = (
    "и нэо ки ло каи", "и нэо ки ло пи ну", "и нэо ки ло каи пи ну каи нум ил",
    "тэ и нэо ки ло каи пи ну ли ри тисэк", "и нэо ки ло каи пи ну эт ли ри тисэк",
    "тэ и нэо ки ло эт каи пи ну ли ри тисэк", "тэ и нэо ки ло каи пи ну эт ли ри",
    "тэ и нэо ки ло каи пи ну эт ри тисэк ли", "тэ и ли нэо ки ло каи пи ну эт ли ри тисэк",
    "эмэ ли нэо ру ло ба тэлут каи сэ пэвэ кусилурам си тэлут",
    "и ки ло роки каи пи ну", "и нэо ки ло ки каи пи ну", "и нэо ки ло каи ли ли пи ну",
    "и нэо ки ло каи пи ну эт", "и нэо ки ло каи пи ну ка", "и нэо ки ло каи а пи ну",
)


def rows(persons):
    for (form, actor), verb, time, target, neg in product(
            persons, ("ки", "роки", "ру"), ("", " ло", " лэ", " лу"), GOALS, ("", "ли ")):
        for ongoing in (False, True):
            motion = f"{verb}{time} {verb}" if ongoing else f"нэо {verb}{time}"
            body = f"{motion} каи {neg}{target}"
            plain = f"{form} {body}"
            normal = f"{actor} {body}"
            yield plain, normal, "positive"
            yield f"тэ {plain} эт ри тисэк", f"тэ {normal} эт ри тисэк", "positive"
            yield f"тэ {plain} эт ли ри тисэк", f"тэ {normal} эт ли ри тисэк", "wide"
            if not ongoing:
                yield f"{form} ли {body}", f"{actor} ли {body}", "both"


def evidence():
    for name in ("focus", "binding"):
        table = read(CORPUS / f"pud-{name}.tsv", "sent_id original form")
        sentence, = [s for sid, _, s in table if sid == "w01137087"]
        yield sentence.rsplit(". ", 1)[1].removesuffix(".")
    mixed = read(CORPUS / "pud-binding-mixed.tsv", "item position code form reading")
    for item, _, _, form, _ in mixed:
        if item in ("scope1", "scope2", "scope3"):
            yield form.removesuffix(".")


def truth(scope):
    values = []
    for happened, purpose, other in product((False, True), repeat=3):
        positive = happened and purpose
        narrow = not happened and other
        decisions = {"positive": [positive], "wide": [not positive], "both": [not positive, narrow]}
        values.append("".join(str(int(v)) for v in decisions[scope]))
    return ",".join(values)


DRIVER = r"""
import Laiu.PurposeScopeTrial
open Laiu.PurposeScopeTrial

def inspect (ws : Words) : String := Id.run do
  let some f := parse ws | return "reject"
  let mut entries := #[]
  for i in [:8] do
    let s : Scene := ⟨fun _ => i.testBit 2, fun _ act _ => i.testBit (if act then 1 else 0),
                      fun _ _ => false⟩
    let bs := f.evaluate s
    entries := entries.push (String.join (bs.map (fun b => if b then "1" else "0")))
  return String.intercalate " " f.render ++ "|" ++ String.intercalate "," entries.toList

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    IO.println (inspect (row.trimAscii.toString.splitOn " "))
"""


class PurposeScope(unittest.TestCase):
    def test_phrase_and_cost(self):
        forms = list(evidence())
        self.assertEqual(len(forms), 5)
        self.assertEqual(forms[1], "тэ " + forms[0].replace(" ли нэо", " нэо").replace(" ба тэлут", "")
                         + " эт ли ри тисэк")
        self.assertEqual(forms[2:], ["тэ и нэо ки ло каи пи ну эт ли ри тисэк",
                                     "и ли нэо ки ло каи пи ну", "тэ и нэо ки ло каи ли пи ну эт ри тисэк"])
        forms.extend(["и ки ло ки каи пи ну", forms[1].replace(" ло каи", " ло ба тэлут каи")])
        self.assertTrue(set(" ".join(forms).split()) <= inventory().keys() | glossary().keys())
        self.assertEqual([(sum(c in VOWELS for c in s), len(s.replace(" ", ""))) for s in forms],
                         [(23, 47), (25, 51), (15, 28), (10, 17), (15, 28), (8, 14), (28, 58)])
        for group, count in [(zip(PEOPLE, PEOPLE), 3528), (zip(CLEAR.values(), PEOPLE), 6552)]:
            data = [s for s, *_ in rows(group)]
            self.assertEqual(len(set(data)), 6552)
            self.assertEqual(len(set(map(_profile, data))), count)

    @unittest.skipUnless(BUILT.is_file(), "Сначала lake build Laiu.PurposeScopeTrial")
    def test_lean(self):
        aliases = dict(zip(PEOPLE, PEOPLE))
        aliases.update(zip(CLEAR.values(), PEOPLE))
        cases = {s: f"{normal}|{truth(scope)}" for s, normal, scope in rows(aliases.items())}
        self.assertEqual(len(cases), 9576)
        transfer = [c.form.removesuffix(".") for c in expr_transfer.cards() if c.sid.startswith("a")]
        for text, kind in zip(transfer, ("both", "wide", "positive", "positive"), strict=True):
            self.assertEqual(cases[text], text + "|" + truth(kind))
        for s, kind in zip(evidence(), ("both", "wide", "wide", "both", "positive"), strict=True):
            cases[s] = s.replace("эмэ", "ээ") + "|" + truth(kind)
        cases.update(dict.fromkeys(REJECT, "reject"))
        self.assertEqual(len(cases), 9577 + len(REJECT))
        with TemporaryDirectory() as temp:
            path = Path(temp) / "Probe.lean"
            path.write_text(DRIVER, encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", "--run", str(path)], cwd=ROOT / "Lean",
                                 capture_output=True, timeout=100, encoding="utf-8", input="\n".join(cases) + "\n")
        self.assertEqual(run.returncode, 0, (run.stderr + run.stdout)[:800])
        for (text, want), got in zip(cases.items(), run.stdout.splitlines(), strict=True):
            self.assertEqual(got, want, text)
