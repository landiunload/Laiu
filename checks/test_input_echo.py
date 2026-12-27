"""Two adjacent turns by different speakers, including replies that must stay explicit."""
from itertools import product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import standard

ROOT = standard.ROOT
LEAN = """
import Laiu.Echo

open Laiu

def earlier : EmotionalReplies.Turn := ⟨0, 1, 0⟩
def later : EmotionalReplies.Turn := ⟨1, 0, 0⟩

def expand (before now : List String) : Option (List String) := do
  match now with
  | [ans, ".", "на", "эм"] =>
    let pair ← WarmTurns.askBack [(earlier,before)] later [ans] WarmTurns.prompt
    return [ans, "."] ++ pair.follow.render
  | _ =>
    let added := TurnReplies.expand [before] now
    let echoed := Echo.expand [(earlier,⟨none,before⟩)] later ⟨none,now⟩
    match added, echoed with
    | some words, none => some words
    | none, some line => some line.body
    | _, _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [source,reply] := line.trimAscii.toString.splitOn "|" | break
    let restored := expand (source.splitOn " ") (reply.splitOn " ")
    IO.println (String.intercalate " " (restored.getD ["-"]))
"""

NODE = """
const assert = require('node:assert/strict');
const {stock, cases} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
globalThis.window = {};
require('./Письмо/input_check.js');
require('./Письмо/input_echo.js');
const {read,suggest} = window.inputEcho.prepare(stock);
const scan = window.inputCheck.prepare(stock,{});
const tokens = s => Object.freeze(scan(s).map(Object.freeze));
const beats = s => (s.match(/[аиоуэ]/giu)||[]).length;
const result = cases.map(([before,now])=>{
  const a=tokens(before), b=tokens(now);
  const expanded=read(a,b), saving=suggest(a,b);
  if (expanded!==null) {
    assert.ok(expanded.notes.length && expanded.notes.every(n=>window.inputEcho.labels[n]),now);
    assert.ok(/[.?!]$/.test(expanded.restored),now);
    assert.ok(!tokens(expanded.restored).some(t=>t.error),expanded.restored);
    assert.equal(saving,null,now);
  }
  if (saving!==null) {
    assert.equal(saving.saved,beats(now)-beats(saving.short),now);
    assert.ok(saving.saved>0,now);
    assert.equal(read(a,tokens(saving.short))?.restored,now,now);
  }
  return [expanded?.restored ?? null,saving];
});
process.stdout.write(JSON.stringify(result));
"""


def stock():
    atlas = standard.atlas().decode().removeprefix("window.LAIU = ").strip().removesuffix(";")
    return json.loads(atlas)["words"]


def browser(cases):
    cases = list(cases)
    payload = {"stock": stock(), "cases": cases}
    result = subprocess.run(["node", "-e", NODE], cwd=ROOT, timeout=60, encoding="utf-8",
                            input=json.dumps(payload, ensure_ascii=False), stdout=subprocess.PIPE, check=True)
    return dict(zip(cases, json.loads(result.stdout), strict=True))


def phrase(*parts):
    return " ".join(x for x in parts if x)


class Echo(unittest.TestCase):
    def test_endearments_belong_to_their_turn(self):
        names = [name for name, row in stock().items() if row.get("op") == "-ун"]
        self.assertGreaterEqual(len(names), 33)
        examples = {}
        for i, name in enumerate(names):
            spoken = names[i-1]+", и мэло лу а."
            examples[spoken, name+", и мэло лу а."] = name+", на мэло."
            examples[spoken, "и мэло лу а, "+name+"."] = "на мэло, "+name+"."
        for pair, row in browser(examples).items():
            self.assertEqual(row[1], {"short": examples[pair], "saved": 2}, pair)

    def test_examples(self):
        dialogue = {
            ("и ки лу.", "на и."): "на и ки лу.",
            ("о ли ки ло.", "на и."): "на и ли ки ло.",
            ("и мил ну.", "на и."): "на и мил ну.",
            ("и ми ки.", "на и."): "на и ми ки.",
            ("и ли ми ки.", "на и."): "на и ли ми ки.",
            ("и ми ли ки.", "на и."): "на и ми ли ки.",
            ("и ми тэ ву на нум эт.", "на и."): "на и ми тэ ву на нум эт.",
            ("и ми тэ о нум эт.", "на и."): "на и ми тэ о нум эт.",
            ("у му ло ил куа и.", "на и."): "на и му ло ил куа а.",
            ("и му ло ил куа о.", "на куа и."): "на а му ло ил куа и.",
            ("у му ло ил бу куа о.", "на куа и."): "на у му ло ил бу куа и.",
            ("у му ло ил куа о бу.", "на и."): "на и му ло ил куа о бу.",
            ("и кэ ло ил бу эн у.", "на эн о."): "на а кэ ло ил бу эн о.",
            ("и мэло лу там.", "на имэ."): "на имэ мэло лу там.",
            ("и мэло лу там.", "на инэ."): "на инэ мэло лу там.",
            ("и ро тив.", "на и."): "на и ро тив.",
            ("и нэм.", "на и."): "на и нэм.",
            ("и мэло там.", "на и."): "на и мэло там.",
            ("нулун, и мил а.", "вимун, на мил."): "вимун, и мил а.",
            ("и мэло лу а.", "нулун, на мэло."): "нулун, и мэло лу а.",
            ("и мэло лу а.", "на мэло, вимун."): "и мэло лу а, вимун.",
            ("нулун, мэло лу и эм?", "ла. на эм?"): "ла. а мэло лу и эм?",
            ("тим и эм?", "ли. на эм?"): "ли. а тим и эм?",
            ("рэл и эм?", "ла. на эм?"): "ла. а рэл и эм?",
            ("ро ло и эм?", "ла. на эм?"): "ла. а ро ло и эм?",
            ("а мэло там эм?", "ли. вимун, на эм?"): "ли. вимун, а мэло там эм?",
            ("мил и эм?", "ла, вимун. на эм?"): "ла, вимун. а мил и эм?",
        }
        expanded = browser(dialogue)
        suggestions = browser([(old, full) for (old, _), full in dialogue.items()])
        for pair, full in dialogue.items():
            self.assertEqual(expanded[pair][0], full, pair)
            suggestion = suggestions[pair[0], full][1]
            self.assertIsNotNone(suggestion, pair)
            self.assertEqual(suggestion["short"], pair[1], pair)
        self.assertEqual(suggestions["нулун, и мил а.", "вимун, и мил а."][1]["saved"], 1)
        self.assertEqual(suggestions["и мэло лу а.", "нулун, и мэло лу а."][1]["saved"], 2)

    def test_context_and_role_refusals(self):
        bad = [
            ("", "на и."), ("и ки.", ""), ("и ки. у ки.", "на и."), ("и ки эм?", "на и."),
            ("им и ки.", "на и."), ("и ки, у ки.", "на и."), ("«и мил а».", "на мил."),
            ("и мил а.", "на и."), ("и мэло а.", "на и."), ("и мил о.", "на мил."),
            ("и ли мил а.", "на мил."), ("и мил ас а.", "на мил."), ("и мэло лу а.", "на рэл."),
            ("и мил а.", "на мил эм?"), ("и мил а.", "вимун на мил."), ("и мил а.", "там, на мил."),
            ("и мил а.", "на мил, нулун, вимун."), ("и мил а.", "вимун, на мил, нулун."),
            ("и мэло там.", "на ии."), ("и мэло там.", "на ила."), ("и ли мэло там.", "на и."),
            ("и мэло там сули.", "на и."), ("и мэло там.", "на иэ."), ("и ми тэ и нум эт.", "на и."),
            ("и ми тэ а нум эт.", "на и."), ("и ми тэ о нум.", "на и."), ("и ми тэ эт.", "на и."),
            ("и ми тэ нум на эт.", "на и."), ("и ми ми.", "на и."), ("и лип а.", "на и."),
            ("и ки.", "на а."), ("и ки.", "на у."), ("а ки.", "на и."), ("ила ки.", "на и."),
            ("аа ки.", "на и."), ("и му ил.", "на куа и."), ("и му ил.", "на эн о."),
            ("у му ло ил куа о бу.", "на куа и."), ("у бу му ил куа о.", "на и."),
            ("у кэ ил эн о бу.", "на эн и."), ("у кэ бу ил бу эн о.", "на эн и."),
            ("у му ил куа а.", "на и."), ("и му ил куа а.", "на куа и."), ("у му ил куа у.", "на куа и."),
            ("и мэло а.", "ла. на эм?"), ("тим и эм?", "на эм?"), ("тим и эм?", "ла, на эм?"),
            ("тим и эм?", "ла. на эм."), ("тим и лам?", "ла. на эм?"), ("тим и лим?", "ли. на эм?"),
            ("ли тим и эм?", "ли. на эм?"), ("тим о эм?", "ла. на эм?"), ("тим и эм?", "ла. на лим?"),
            ("тим и эм? ро и эм?", "ли. на эм?"), ("а ми тэ о ки эт эм?", "ла. на эм?"),
            ("и мэло а.", "на мэло. на мэло."), ("‹и мил а›.", "на мил."), ("и мил а.", "на ‹мил›."),
        ]
        for pair, row in browser(bad).items():
            self.assertEqual(row, [None, None], pair)

    def test_refuse_loss_of_meaning(self):
        cases = [
            ("и мил а.", "на и мил а."), ("и мил а.", "и ли мил а."), ("и мил а.", "и мил о."),
            ("и мэло лу а.", "нулун, и мэло лэ а."), ("и мил а.", "ла. вимун, и мил а."),
            ("и мэло там.", "на и мэло тив."), ("и ки лу.", "и ки лу."), ("и ки лу.", "на и ки."),
            ("и ми ли ки.", "на и ли ми ки."), ("у му ил бу куа о.", "на у му ил куа и бу."),
            ("у му ил куа о.", "на и му ил куа а."), ("нэм эм?", "ла. а нэм эм?"),
            ("ро ло и эм?", "ла. а ро лу и эм?"), ("ро ло и эм?", "ла. а ро ло и лам?"),
            ("тим и эм?", "ли. а ли тим и эм?"), ("тим и эм?", "ли. и тим а эм?"),
        ]
        for pair, row in browser(cases).items():
            self.assertEqual(row, [None, None], pair)

    @unittest.skipUnless((ROOT / "Lean/.lake/build/lib/lean/Laiu/Echo.olean").is_file(),
                         "Requires lake build Laiu.Echo")
    def test_lean(self):
        samples = set()
        persons = ("и", "а", "ила", "инэ", "о", "у", "э", "имэ", "амэ", "авэ", "омэ", "умэ", "эмэ")
        for actor, other, verb in product(persons, persons, ("ки", "ру", "роки")):
            samples.add((f"{actor} ли тиа {verb} ло ка куа тив", "на "+other))
        for actor, role, other, focus in product(("и", "у", "ила", "а"), ("", "куа", "эн"), persons, range(6)):
            slots = [actor, "му лу ка", "ил", "эн о", "куа э"]
            if focus:
                slots[focus-1] += " бу"
            samples.add((phrase(*slots), phrase("на", role, other)))
        for actor, verb, time, obj in product(
                ("и", "а", "э", "ила"), ("пи", "би", "бис", "мил", "та", "ко"),
                ("", "ло", "лэ", "лу"), ("а", "и", "у", "о", "сии", "ну", "ил")):
            samples.add((phrase(actor, verb, time, obj), "на и"))
        for verb, time, obj, reply in product(
                ("мил", "тим", "ро", "мэло", "рэл", "мэу", "нэм"), ("", "ло", "лэ", "лу"),
                ("а", "", "там", "тив"), ("и", "инэ", "имэ", "а", "verb")):
            samples.add((phrase("и", verb, time, obj), "на "+(verb if reply=="verb" else reply)))
        for verb, time, obj, reply in product(
                ("пи", "би", "бис", "мил", "та", "ко", "тим", "ро", "мэло", "рэл", "мэу", "нэм"),
                ("", "ло", "лэ", "лу"), ("и", "о", "там", ""), ("ла", "ли")):
            samples.add((phrase(verb, time, obj, "эм"), reply+" . на эм"))
        for op, neg, body in product(
                ("ми", "лип", "тал", "тил", "мэру"), ("", "ли"),
                ("ки", "ли ки", "тэ о нум эт", "тэ ву на нум эт", "тэ и ву эт", "тэ а нум эт",
                 "ки лу ин тив", "ву вус", "сум ил", "ил", "тэ о ми ки эт", "пи ну")):
            samples.add((phrase("и", neg, op, body), "на и"))
        for source in ("и мил а", "и мэло лу а", "и ли мил а", "и мэло ли а", "и мэло а эм",
                       "и мил ас а", "и мэло лэ там", "и сум ил", "и ми тэ ву на эт", "а ми нум"):
            for reply in ("на и", "на мил", "на мэло", "на имэ", "ла . на эм"):
                samples.add((source, reply))
        for neg, body in product(("ли", "ли ли", "ли ли ли"), (
                "мил а", "му ил куа о", "кэ ил эн о", "мэло там", "ми тэ о ву эт")):
            for reply in ("на и", "на мил", "на куа и", "на эн и"):
                samples.add((phrase("и", neg, body), reply))
            samples.add((phrase("и ми", neg, "ки"), "на и"))
            samples.add((phrase("и ми тэ о", neg, "ми", neg, "ки эт"), "на и"))
            samples.add((phrase("а", neg, "мил и эм"), "ли . на эм"))
        for verb, time, obj, place in product(
                ("пи", "мил", "ко"), ("", "ло", "лэ", "лу"),
                ("о", "у", "ээ", "э", "ила", "ур", "ну", "ас у", "ас и"), ("", "ин тив", "эн там", "куа ти")):
            samples.add((phrase("у", verb, time, obj, place), "на и"))
        rows = sorted(samples)
        with TemporaryDirectory() as temp:
            driver = Path(temp) / "Probe.lean"
            driver.write_text(LEAN, encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", str(driver)],
                                 cwd=ROOT / "Lean", encoding="utf-8", capture_output=True, timeout=120,
                                 input="".join(old+"|"+new+"\n" for old, new in rows))
        self.assertEqual(run.returncode, 0, (run.stdout + run.stderr)[:800])
        parsed = browser(rows)
        diffs = []
        expected = run.stdout.splitlines()
        for pair, result in zip(rows, expected, strict=True):
            full = parsed[pair][0]
            got = full[:-1].replace(". ", " . ") if full else "-"
            if got != result:
                diffs.append((pair, result, got))
        self.assertFalse(diffs, f"{len(diffs)} divergences. First examples {diffs[:10]}")
        print(f"Echo · {len(rows)} pairs compared with Lean, including {expected.count('-')} refusals")
