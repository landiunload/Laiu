"""Check explicit topic and line references against the live JS and Lean.

The routing matrix starts with normalized histories. The reply comparison
uses the full text reader, including topic extraction and spoken replay.
"""
from itertools import permutations, product
import json
from pathlib import Path
import subprocess
import unittest

from test_input_talk import READERS, polarity, sources, spatial, transfers, typed

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "Lean"
BUILT = LEAN / ".lake/build/lib/lean/Laiu/TopicReturn.olean"
PAIRS = tuple(permutations("ABCD", 2))
DIRECTIONS = (*PAIRS, *((name, "") for name in "ABCD"))
SCRIPT = """
globalThis.window = {};
require('./Письмо/input_scene.js');
const {recall} = window.inputScene;
const records = require('node:fs').readFileSync(0,'utf8').trim().split('\\n');
const result = records.map(line=>{
  const {history,speaker,listener,topics,numbers} = JSON.parse(line);
  return [...topics,...numbers].map(cue=>{
    const ref=recall(history,speaker,listener,cue);
    if (!Number.isInteger(ref) || ref<0 || ref>history.length) throw Error(line);
    return ref;
  });
});
process.stdout.write(result.map(row=>JSON.stringify(row)).join('\\n'));
"""


def turn(pair, *topics, ok=True):
    return dict(speaker=pair[0], listener=pair[1], topics=topics, ok=ok)


def query(pair, history, topics=("ил", "вус", "нэпу"), numbers=(1, 2)):
    return dict(speaker=pair[0], listener=pair[1], history=history, topics=topics, numbers=numbers)


def run(cases, *, lean=False):
    data = "\n".join(json.dumps(case, ensure_ascii=False, separators=(",", ":")) for case in cases)
    command = (["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/topic_return.lean"]
               if lean else ["node", "-e", SCRIPT])
    proc = subprocess.run(command, cwd=LEAN if lean else ROOT, input=data, encoding="utf-8",
                          capture_output=True, timeout=90)
    if proc.returncode:
        raise AssertionError(proc.stdout[-1000:] + proc.stderr[-1000:])
    return [json.loads(row) for row in proc.stdout.splitlines()]


@unittest.skipUnless(BUILT.exists(), "Build Laiu.TopicReturn first")
class TopicReturn(unittest.TestCase):
    def compare(self, cases, expected):
        for case, want, formal, live in zip(cases, expected, run(cases, lean=True), run(cases), strict=True):
            self.assertEqual(formal, want, case)
            self.assertEqual(live, want, case)

    def test_two_turns(self):
        # Two ordered turns over four names, including broadcasts. The
        # shared word is repeated within the first turn and across turns.
        # Each exclusive word must choose exactly the same line as its number.
        cases, expected = [], []
        for a, b, pair, ok1, ok2 in product(DIRECTIONS, DIRECTIONS, PAIRS, (False, True), (False, True)):
            history = [turn(a, "ил", "вус", "ил", ok=ok1), turn(b, "ил", "нэпу", ok=ok2)]
            cases.append(query(pair, history))
            left, right = a == pair[::-1], b == pair[::-1]
            first, second = int(left and ok1), 2 * int(right and ok2)
            common = first + second if left != right else 0
            expected.append([common, first, second, first, second])
        self.assertEqual(len(cases), 12288)
        self.compare(cases, expected)

    def test_intervening_turns(self):
        # Returning to a topic is different from answering the latest turn.
        # Even a new partner or a failed unrelated reading does not erase it.
        cases, expected = [], []
        for pair, other, ok in product(PAIRS, DIRECTIONS, (False, True)):
            history = [turn(pair[::-1], "ил"), turn(other, "вус", ok=ok),
                       turn(pair), turn(pair[::-1], "нэпу")]
            cases.append(query(pair, history, numbers=(1, 2, 3, 4)))
            middle = 2 if other == pair[::-1] and ok else 0
            expected.append([1, middle, 4, 1, middle, 0, 4])
        self.compare(cases, expected)

    def test_boundaries(self):
        again = turn("AB", "ил")
        cases = [
            query("BA", []),
            query("BA", [again, again]),
            query("BA", [again, turn("AB", "ил", ok=False)]),
            query("BA", [turn("AB", "ил", ok=False), again]),
            query("BA", [turn("AB")], numbers=(0, 1, 2, 99999)),
            query("BA", [again], topics=("", "и", "ИЛ", "ил", "илу", "1"), numbers=()),
            query("AA", [turn("AA", "ил")]),
            query(("", "A"), [turn(("A", ""), "ил")]),
            query(("A", ""), [turn(("", "A"), "ил")]),
        ]
        self.compare(cases, [
            [0]*5, [0, 0, 0, 1, 2], [0, 0, 0, 1, 0], [0, 0, 0, 0, 2],
            [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0], [0]*5, [0]*5, [0]*5,
        ])


REPLIES = """
globalThis.window = {};
const {sources,cases} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
for (const [filename,source] of Object.entries(sources))
  require('node:vm').runInThisContext(source,{filename});
const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock);
const syntax = window.inputDialogue.prepare(stock,window.inputSyntax.prepare(stock));
const readers = ['Numbers','Relations','Roles','Links','Turns'].map(n=>window['input'+n].prepare(stock));
const complete = window.inputComplete.prepare(stock);
const compact = window.inputShort.prepare(stock);
let shared = false;
const talk = window.inputTalk.prepare(stock,{check,syntax,readers,complete,compact,sharedPlace:()=>shared});
const trace = scene=>scene.turns.map(t=>[t.source,...t.rows.map(r=>[r.kind,r.reading,r.expanded||r.text])]);
const results = cases.map(([text,place])=>{
  shared=place;
  const scene=talk.read(text,true,true,true);
  const {source,rows,reference}=scene.turns.at(-1), last=rows.at(-1);
  if (reference?.spoken) {
    const {start,end,spoken}=reference;
    const topic=/^лэм ([^, ]+), $/u.exec(spoken)?.[1];
    if (!topic || text.slice(start,end)!=='#1 ') throw Error(text);
    const aloud=text.slice(0,start)+spoken+text.slice(end);
    const back=talk.read(aloud,true,true,false);
    if (back.turns.at(-1).reference?.cue!==topic ||
        JSON.stringify(trace(scene))!==JSON.stringify(trace(back))) throw Error(text+' => '+aloud);
  }
  return [source,last.reading,last.expanded||null,!!reference?.spoken];
});
process.stdout.write(JSON.stringify(results));
"""


class DistantReplies(unittest.TestCase):
    @unittest.skipUnless(all((BUILT.parent / f"{m}.olean").exists() for m in READERS), "Build Lean first")
    def test_return_and_replay(self):
        # Two intervening turns preserve the original direction in a dialogue.
        # No context is carried into the independent spoken replay.
        cases = [*spatial(), *transfers(), *polarity()]
        texts = [[" ".join(q+"?" for q in questions)+"\nмалу.\nмалу.\n#1 "+reply+".",
                  family == "modalShared"] for family, questions, reply, _ in cases]
        data = json.dumps({"sources": sources(), "cases": texts}, ensure_ascii=False)
        proc = subprocess.run(["node", "-e", REPLIES], cwd=ROOT, input=data, encoding="utf-8",
                              stdout=subprocess.PIPE, timeout=90, check=True)
        successes = offers = 0
        for case, forms, row in zip(cases, typed(cases), json.loads(proc.stdout), strict=True):
            source, status, expanded, spoken = row
            self.assertEqual(bool(forms), case[-1], case)
            if forms:
                self.assertEqual((source, status), (1, "ok"), case)
                self.assertIn(expanded, forms, case)
                successes += 1
                offers += spoken
            else:
                self.assertEqual((status, expanded, spoken), ("context", None, False), case)
        self.assertEqual((len(cases), successes, offers), (2388, 1573, 448))


class LabelNormalization(unittest.TestCase):
    def test_live_names_and_invalid_numbers(self):
        # Normalization of raw labels and non-natural numbers belong to JS.
        first = turn(("Ёля", "Лия"), "ил")
        pair = ("лИЯ", "Е\u0308ля")
        cases = [
            query(pair, [first], numbers=(-1, 0, 1, 1.5, 2)),
            query(pair, [first, turn(("е\u0308ля", "ЛИЯ"), "ил")]),
            query(("Ёля", "е\u0308ля"), [turn(("Ёля", "Ёля"), "ил")]),
        ]
        self.assertEqual(run(cases), [[1, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 2], [0]*5])


if __name__ == "__main__":
    unittest.main()
