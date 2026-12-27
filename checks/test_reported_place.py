"""Which direct location report can ground a speaker's «тоу» for this listener?"""
from itertools import chain, product
import json
import subprocess
import unittest

from test_implicit import DIRECTIONS, FLAGS, LEAN, PAIRS, ROOT

BUILT = LEAN / ".lake/build/lib/lean/Laiu/ReportedPlace.olean"
HERE, THERE = "ин тив", "ин там"
SCRIPT = """
globalThis.window = {};
require('./Письмо/input_scene.js');
const {reportedPlace} = window.inputScene;
const [first,...lines] = require('node:fs').readFileSync(0,'utf8').trim().split('\\n');
const pairs = JSON.parse(first);
const result = lines.map(line=>{
  const history=JSON.parse(line);
  return pairs.map(([speaker,listener])=>{
    const ref=reportedPlace(history,speaker,listener);
    if (!Number.isInteger(ref) || ref<0 || ref>history.length) throw Error(line);
    return ref;
  });
});
process.stdout.write(result.map(row=>JSON.stringify(row)).join('\\n'));
"""


def turn(pair, site="", *, ok=True, reset=False):
    return dict(speaker=pair[0], listener=pair[1], ok=ok, site=site, reset=reset)


def run(histories, pairs=PAIRS, *, lean=False):
    data = "\n".join(json.dumps(item, ensure_ascii=False, separators=(",", ":"))
                     for item in chain([pairs], histories))
    cmd = (["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/reported_place.lean"]
           if lean else ["node", "-e", SCRIPT])
    proc = subprocess.run(cmd, cwd=LEAN if lean else ROOT, input=data, encoding="utf-8",
                          capture_output=True, timeout=90)
    if proc.returncode:
        raise AssertionError(proc.stdout[-1000:] + proc.stderr[-1000:])
    return [json.loads(row) for row in proc.stdout.splitlines()]


def two_turns():
    # Exhaust both directions, including public announcements, all flag
    # combinations, and unchanged / changed / missing place words.
    first = product(DIRECTIONS, ("", HERE), FLAGS, FLAGS)
    second = product(DIRECTIONS, ("", HERE, THERE), FLAGS, FLAGS)
    for (a, site, ok, reset), (b, next_site, valid, stale) in product(first, second):
        history = [turn(a, site, ok=ok, reset=reset), turn(b, next_site, ok=valid, reset=stale)]
        claims = {}
        if site and ok and not reset and (a[0] != b[0] or valid and not stale and not next_site):
            claims[a] = 1
        if next_site and valid and not stale:
            claims[b] = 2
        yield history, [claims.get(pair, 0) for pair in PAIRS]


def interrupted():
    # Four initial locations, then three changes. Check each potential
    # witness against the complete suffix. This avoids simulating either
    # the forward Lean state or the reverse JS search.
    start = [turn("AB", HERE), turn("BA", THERE), turn("CD", THERE), turn("DC", HERE)]
    events = [turn("AB", HERE), turn("AB", THERE), turn("AC", HERE), turn(("A", ""), HERE),
              turn("AC"), turn("AD", reset=True), turn("AB", HERE, reset=True),
              turn("AC", ok=False), turn("BA", ok=False), turn("CA", HERE), turn("DB", THERE)]
    for tail in product(events, repeat=3):
        history = [*start, *tail]
        claims = {}
        for n, report in enumerate(history, 1):
            if not report["ok"] or report["reset"] or not report["site"]:
                continue
            author = report["speaker"]
            if all(later["ok"] and not later["reset"] and not later["site"]
                   for later in history[n:] if later["speaker"] == author):
                claims[author, report["listener"]] = n
        yield history, [claims.get(pair, 0) for pair in PAIRS]


@unittest.skipUnless(BUILT.exists(), "Build Laiu.ReportedPlace first")
class ReportedPlace(unittest.TestCase):
    def compare(self, pairs, histories, expected):
        formal = run(histories, pairs, lean=True)
        live = run(histories, pairs)
        for history, want, reference, actual in zip(histories, expected, formal, live, strict=True):
            self.assertEqual(reference, want, history)
            self.assertEqual(actual, want, history)

    def test_matrix(self):
        histories, expected = zip(*two_turns(), *interrupted())
        self.assertEqual((len(histories), sum(map(len, expected)),
                          sum(n > 0 for row in expected for n in row)), (25907, 310884, 9117))
        self.compare(PAIRS, histories, expected)

    def test_no_fallback(self):
        # A tells B «и ри ин тив». A message in the other direction
        # gives B their own «тоу» without overwriting A's report.
        a, b = turn("AB", HERE), turn("BA", THERE)
        pairs = (("A", "B"), ("B", "A"), ("A", "C"), ("A", ""), ("", "B"), ("A", "A"))
        histories = [
            [], [a, b], [a, b, turn("AC", HERE)], [a, b, turn(("A", ""), HERE)],
            [a, b, turn("AC", reset=True)], [a, b, turn("AC", HERE, ok=False)],
            [a, b, turn("AB", THERE, reset=True)], [a, b, turn("AC"), turn("BC", ok=False)],
            [a, b, turn("AC", reset=True), a], [a, b, turn("AA", HERE)], [turn(("", "B"), HERE)],
        ]
        self.compare(pairs, histories, [
            [0]*6, [1, 2, 0, 0, 0, 0], [0, 2, 3, 0, 0, 0], [0, 2, 0, 0, 0, 0],
            [0, 2, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0],
            [4, 2, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0], [0]*6,
        ])


class LabelNormalization(unittest.TestCase):
    def test_mixed_case_and_nfc(self):
        # Lean receives normalized labels. JS also normalizes the transcript.
        first = turn(("Ёля", "Лия"), HERE)
        pairs = (("е\u0308ля", "ЛИЯ"), ("ёЛя", "том"), ("Ёля", "е\u0308ля"))
        scenes = [[first], [first, turn(("Е\u0308ЛЯ", "Том"), HERE)],
                  [first, turn(("ёЛЯ", "Том"), reset=True)], [turn(("ёля", "Ёля"), HERE)]]
        self.assertEqual(run(scenes, pairs), [[1, 0, 0], [0, 2, 0], [0]*3, [0]*3])


if __name__ == "__main__":
    unittest.main()
