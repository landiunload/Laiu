"""Independent turn readings, canonical boundaries and replay of both dialogue sets."""
from itertools import product
import json
import re
import subprocess
import unittest

import core_dialogues
import study
from test_input_echo import ROOT, stock
from test_input_talk import browser as conversation

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/ShortReply.olean"
NODE = r"""
const assert = require('node:assert/strict');
const {stock,cases} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
globalThis.window = {};
for (const name of ['input_check','short_seams','input_reply']) require('./Письмо/'+name+'.js');
const scan=window.inputCheck.prepare(stock,{});
let shared=false;
const {read,suggest}=window.inputReply.prepare(stock,{sharedPlace:()=>shared});
const tokens=s=>Object.freeze(scan(s).map(Object.freeze));
const beats=s=>(s.match(/[аиоуэ]/giu)||[]).length;
const result=cases.map(([first,second,here=false])=>{
  shared=here;
  const before=tokens(first), now=tokens(second);
  const a=read(before,now), b=suggest(before,now);
  if(a){
    assert.equal(b,null,second);
    assert.ok(a.notes.length && a.notes.every(t=>window.inputReply.labels[t]),second);
    assert.ok(!tokens(a.restored).some(t=>t.error),a.restored);
  }
  if(b){
    assert.equal(b.saved,beats(second)-beats(b.short),second);
    assert.ok(b.saved>0,second);
    assert.equal(read(before,tokens(b.short))?.restored,second,first+' / '+second);
  }
  return [a?.restored??null,b?.short??null,b?.saved??0];
});
process.stdout.write(JSON.stringify(result));
"""


def surface(cases):
    data = json.dumps({"stock": stock(), "cases": cases}, ensure_ascii=False)
    result = subprocess.run(["node", "-e", NODE], input=data, encoding="utf-8", cwd=ROOT,
                            check=True, timeout=60, stdout=subprocess.PIPE)
    return json.loads(result.stdout)


def formal(cases):
    records = []
    for question, reply, shared in cases:
        words = reply.rstrip(".").replace(",", " ,").replace(".", " .")
        records.append(f"{question.rstrip('?')}|{words}|{int(shared)}")
    executable = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/reply.lean"]
    result = subprocess.run(executable, cwd=ROOT / "Lean", encoding="utf-8", capture_output=True,
                            timeout=90, input="\n".join(records))
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return [s.replace(" ,", ",").replace(" .", ".") + "." if s != "-" else None
            for s in result.stdout.splitlines()]


def phrase(*parts):
    return " ".join(x for x in parts if x)


def comparisons():
    # The formal reader handles the core vocabulary, without the acoustic
    # rejection step. Choose seams without collisions in this matrix.
    for who, time in product(["", "и", "а", "о", "у", "ила"], ["", "ло", "лэ", "лу"]):
        for verb in ["пи", "би", "бис", "ко", "ми", "нум", "ву"]:
            q = phrase(who, verb, time, "ар эм?")
            for answer in ["ли, ну.", "ли. там.", "ли, ну бу.", "ли, о.", "ла, ну."]:
                yield q, answer, False
        for verb in ["ки", "ру", "роки"]:
            plain = phrase(who, verb, time, "эм?")
            yield plain, "ли, о.", False
            yield plain, "ли, омэ.", False
            yield plain, "ли, а.", False
            yield phrase(who, verb, time, "сиу эм?"), "ли, носу.", False
            for source, target in [("лоло", "лулу"), ("аруу", "нуу"), ("тумло", "тумлу")]:
                yield phrase(source, plain), f"ли. {target}.", False
                yield phrase(who, verb, time, source, "эм?"), f"ли, {target}.", False
        yield phrase(who, "би", time, "ас и эм?"), "ла, бис а.", False
        yield phrase(who, "би", time, "ас и эм?"), "ли, бис а.", False
    for shared in (False, True):
        for q in ["то ри ари эм?", "ил ри нар эм?", "там ри ул эм?"]:
            for word in ["ну", "пар", "сим"]:
                yield q, "ли. " + word + ".", shared
    for answer in ["ли, тумлэ нуу.", "ли. тумло аруу.", "ли, тумлу нуу.", "ли, нуу."]:
        yield "тумлу а роки эм?", answer, False


class TestInputReply(unittest.TestCase):
    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.ShortReply")
    def test_formal_matrix(self):
        cases = list(comparisons())
        oracle = formal(cases)
        self.assertGreater(sum(x is not None for x in oracle), 400)
        self.assertGreater(sum(x is None for x in oracle), 400)
        for case, expected, (actual, _, _) in zip(cases, oracle, surface(cases), strict=True):
            self.assertEqual(expected, actual, case)
        accepted = [(q, short, full, shared) for (q, short, shared), full in zip(cases, oracle) if full]
        replay = conversation([[q + "\n" + full, True, True, shared] for q, _, full, shared in accepted])
        for (q, short, full, _), reply in zip(accepted, replay, strict=True):
            self.assertEqual(reply, ["ok", None, short.split(". ")[-1], full.split(". ")[-1]], q)
        print(f"ShortReply · {len(cases)} pairs compared with Lean, "
              f"{len(accepted)} replays and {oracle.count(None)} refusals")

    def test_dialogues_and_replay(self):
        main = core_dialogues.build()[0]
        all_pairs = study.build(core=True)[1]["scenes"]
        for deck, n, gain in [(main, 100, 18), (all_pairs, 117, 21)]:
            pairs = [(a[0], b[0], True) for a, b in deck]
            self.assertEqual(len(pairs), n)
            offers = surface(pairs)
            self.assertEqual(sum(saved for _, _, saved in offers), gain)
            replay = conversation([[q + "\n" + full, True, True, shared] for q, full, shared in pairs])
            comparisons = []
            for (q, full, shared), (read, short, _), reply in zip(pairs, offers, replay, strict=True):
                self.assertIsNone(read, (q, full))
                if not short:
                    continue
                self.assertEqual(reply, ["ok", None, short.split(". ")[-1], full.split(". ")[-1]], q)
                comparisons.append((q, short, shared))
            expected = [full for (_, full, _), (_, short, _) in zip(pairs, offers) if short]
            self.assertEqual(len(expected), 8 if n == 100 else 9)
            if BUILT.is_file():
                self.assertEqual(formal(comparisons), expected)

    def test_independent_readings(self):
        pairs = [
            ("би ас и эм?", "ла, бис а.", "ла, и бис а."),
            ("би ло ас и эм?", "ла, бис а.", "ла, и бис ло а."),
            ("и пи лу ар эм?", "ли, ну.", "ли, а пи лу ну."),
            ("а пи ло ар эм?", "ли, ну, вимун.", "ли, и пи ло ну, вимун."),
            ("ти ри сим эм?", "ли. пар.", "ли. ти ри пар."),
            ("а нум ил эм?", "ли, нэпу.", "ли, и нум нэпу."),
            ("а ки лу эм?", "ли, о.", "ли, о ки лу."),
            ("ки сиу эм?", "ли, вимун, носу.", "ли, вимун, и ки носу."),
            ("а ки лу эм?", "ла. на эм?", "ла. а ки лу эм?"),
            ("ми нум эм?", "ли. на эм?", "ли. а ми нум эм?"),
            ("и но лу.", "на и.", "на и но лу."),
            ("и ки сиу.", "на и.", "на и ки сиу."),
            ("и нум ил.", "на и.", "на и нум ил."),
            ("и ки лулу.", "на и.", "на и ки лулу."),
            ("и нум ло ил.", "вимун, на и!", "вимун, на и нум ло ил!"),
        ]
        decoded = surface([(q, short) for q, short, _ in pairs])
        encoded = surface([(q, full) for q, _, full in pairs])
        for (q, short, full), (got, _, _), (_, proposal, saved) in zip(pairs, decoded, encoded, strict=True):
            self.assertEqual(got, full, (q, short))
            self.assertEqual(proposal, short, (q, full))
            self.assertEqual(saved, len(re.findall("[аиоуэ]", full)) - len(re.findall("[аиоуэ]", short)))

    def test_refusal(self):
        bad = [
            ("", "ли, ну."), ("пи ло ар эм? пи ло ар эм?", "ли, ну."),
            ("пи ло ар эм? и ки.", "ли, ну."), ("пи ло ар эм?", "ли, ну. ну."),
            ("пи ло ар эм?", "ли ну."), ("пи ло ар эм?", "ли, ли ну."),
            ("пи ло ар эм?", "ли, и ли пи ло ну."), ("пи ло ар эм?", "ли, ну?"),
            ("пи ло ар эм?", "ли, и пи ну."), ("пи ло ар эм?", "ли, о пи ло ну."),
            ("пи ло ар эм?", "ли, ил."), ("пи ло ар эм?", "ли, нуу."),
            ("пи ло ар эм?", "ли, и пи ло ил."), ("пи ло ар эм?", "ли, и пи ло бу ну."),
            ("пи ло ар эм?", "ли, и пи ло ну, вимун, нулун."),
            ("пи ло ар бу эм?", "ли, ну."), ("пи ло ар лам?", "ли, ну."),
            ("а ли пи ар эм?", "ли, ну."), ("а ли ли пи ар эм?", "ли, ну."),
            ("а тиа пи ар эм?", "ли, ну."), ("а пи ло ка ар эм?", "ли, ну."),
            ("а ми тэ и пи ар эт эм?", "ли, ну."), ("а пи ас и эм?", "ли, у."),
            ("аа ки эм?", "ли, о."), ("имэ ки эм?", "ли, о."), ("и ки эм?", "ли, а."),
            ("а ки эм?", "ли, и."), ("а ки эм?", "ли, ии."), ("ила ки эм?", "ли, о."),
            ("то ри ари эм?", "ли, ну."), ("аруу а роки лу эм?", "ли, ну."),
            ("лэлэ а ки лэ эм?", "ли, лулу."), ("тумлу а ки лу эм?", "ли. тумло."),
            ("тумло ки эм?", "ли. тумлу."), ("а ки тумло эм?", "ли. тумлу."),
            ("а ми но эм?", "ли, нум."), ("ву ло эм?", "ли, нум ил."),
            ("нэм лап эм?", "ли, ил."), ("мил и эм?", "ла. вимун, и мил а."),
            ("и мил а.", "на и."), ("и мэло а.", "на и."), ("и ли но.", "на и."),
            ("а ву эм?", "на эм?"), ("а ву эм?", "ли, на эм?"), ("а ли ву эм?", "ла. на эм?"),
            ("и ки эм?", "ла. на эм?"), ("о ву эм?", "ла. на эм?"), ("а ки лам?", "ли. на эм?"),
            ("и но ло.", "на и но лу."), ("и ки сиу.", "на и ки носу."),
            ("и ву.", "на и ву ил."), ("и ки.", "на и нум."), ("аруу и ки.", "на и."),
        ]
        for pair, row in zip(bad, surface(bad), strict=True):
            self.assertEqual(row, [None, None, 0], pair)

    def test_integrated_boundaries(self):
        for result in conversation([[s, True, True] for s in [
                "пи ар эм? пи ло ар эм?\nли, ну.", "пи ар эм?\n\nли, ну.",
                "пи ар эм?\nли ну.", "а ли пи ар эм?\nли, ну."]]):
            self.assertIsNone(result[1], result)
            self.assertIsNone(result[2], result)


if __name__ == "__main__":
    unittest.main()
