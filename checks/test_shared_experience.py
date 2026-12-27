"""Choosing a mutually known episode and binding the two local perspectives."""
from collections import defaultdict
from itertools import chain, product
import json
import subprocess
import unittest

from test_implicit import DIRECTIONS, FLAGS, LEAN, PAIRS, ROOT

BUILT = LEAN / ".lake/build/lib/lean/Laiu/SharedExperience.olean"
X, Y = "тив", "там"
TOPICS = ("", X, Y)
SCRIPT = """
globalThis.window = {};
require('./Письмо/input_scene.js');
const {sharedEpisode} = window.inputScene;
const [first,...lines] = require('node:fs').readFileSync(0,'utf8').trim().split('\\n');
const {pairs,topics} = JSON.parse(first);
const result = lines.map(line=>{
  const episodes = JSON.parse(line);
  return pairs.flatMap(([speaker,listener])=>topics.map(topic=>{
    const ref=sharedEpisode(episodes,speaker,listener,topic);
    if (!Number.isInteger(ref) || Math.abs(ref)>episodes.length) throw Error(line);
    return ref;
  }));
});
process.stdout.write(result.map(row=>JSON.stringify(row)).join('\\n'));
"""


def run(histories, pairs, topics, *, lean=False):
    header = dict(pairs=pairs, topics=topics)
    data = "\n".join(json.dumps(item, ensure_ascii=False, separators=(",", ":"))
                     for item in chain([header], histories))
    cmd = (["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/shared_experience.lean"]
           if lean else ["node", "-e", SCRIPT])
    proc = subprocess.run(cmd, cwd=LEAN if lean else ROOT, input=data, encoding="utf-8",
                          capture_output=True, timeout=90)
    if proc.returncode:
        raise AssertionError(proc.stdout[-1000:] + proc.stderr[-1000:])
    return [json.loads(row) for row in proc.stdout.splitlines()]


def episode(pair, topics=(), ok=True):
    return dict(speaker=pair[0], listener=pair[1], topics=topics, ok=ok)


def histories():
    # Two positions, all public and private directions, both validity
    # flags, no topic, a different topic, duplicate and overlapping cues.
    first = product(DIRECTIONS, ((X,), (X, Y)), FLAGS)
    second = product(DIRECTIONS, ((), (X,), (Y, Y), (Y, X)), FLAGS)
    for left, right in product(first, second):
        yield [episode(*left), episode(*right)]
    # A and B have a shared memory. Later occasions may add another
    # topic, repeat an old one in reverse, or belong to someone else.
    initial = [episode("CD", (Y,)), episode("AB", (X, X)), episode("CA", (X,), False)]
    options = [episode("AB"), episode("BA", (X,)), episode("AB", (Y,)),
               episode("BA", (X, Y)), episode("BA", (Y,), False), episode("AB", (X,), False),
               episode("AC", (X,)), episode("DC", (X, Y)), episode(("A", ""), (X,), False)]
    for suffix in product(options, repeat=3):
        yield initial + list(suffix)


def indexed_answers(records):
    # Index a record once per distinct keyword and once for an unqualified
    # query. Keep failures in the index. Keys ignore participant order.
    lookup = defaultdict(list)
    for n, record in enumerate(records, 1):
        people = frozenset((record["speaker"], record["listener"]))
        for word in {"", *record["topics"]}:
            lookup[people, word].append(n)
    for pair, word in product(PAIRS, TOPICS):
        hits = lookup[frozenset(pair), word]
        if len(hits) != 1 or not records[hits[0] - 1]["ok"]:
            yield 0
        else:
            n = hits[0]
            yield n if pair[0] == records[n - 1]["speaker"] else -n


@unittest.skipUnless(BUILT.exists(), "Build Laiu.SharedExperience first")
class SharedExperience(unittest.TestCase):
    def compare(self, records, pairs, topics, expected):
        formal = run(records, pairs, topics, lean=True)
        live = run(records, pairs, topics)
        for history, want, reference, actual in zip(records, expected, formal, live, strict=True):
            self.assertEqual(reference, want, history)
            self.assertEqual(actual, want, history)

    def test_matrix(self):
        records = list(histories())
        expected = [list(indexed_answers(row)) for row in records]
        self.assertEqual((len(records), sum(map(len, expected)),
                          sum(k > 0 for row in expected for k in row),
                          sum(k < 0 for row in expected for k in row)), (8921, 321156, 14155, 14155))
        self.compare(records, PAIRS, TOPICS, expected)

    def test_signed_references_and_refusals(self):
        direct, reverse = ("мия", "лия"), ("лия", "мия")
        a = episode(direct, (X, X))
        b = episode(reverse, (Y,))
        bad = episode(reverse, (X,), False)
        other = episode(("мия", "том"), (X, Y), False)
        records = [[], [a], [b], [a, b], [a, a], [bad], [a, bad, b], [bad, b, a],
                   [other, b, a], [episode(direct)], [episode(direct, (X, Y))]]
        expected = [
            [0]*6, [1, 1, 0, -1, -1, 0], [-1, 0, -1, 1, 0, 1], [0, 1, -2, 0, -1, 2],
            [0]*6, [0]*6, [0, 0, -3, 0, 0, 3], [0, 0, -2, 0, 0, 2],
            [0, 3, -2, 0, -3, 2], [1, 0, 0, -1, 0, 0], [1, 1, 1, -1, -1, -1],
        ]
        self.compare(records, (direct, reverse), TOPICS, expected)

    def test_missing_or_identical_participants(self):
        pairs = (("Аня", ""), ("", "Аня"), ("Аня", "Аня"), ("", ""))
        records = [[episode(pair, (X,))] for pair in pairs]
        self.compare(records, pairs, ("", X), [[0]*8 for _ in records])


class Labels(unittest.TestCase):
    def test_nfc_and_case_only_for_names(self):
        # The production selector normalizes people but never topic words.
        a = episode(("Ёля", "ЛИЯ"), (X, X))
        b = episode(("Лия", "Е\u0308ЛЯ"), (Y,))
        pairs = (("е\u0308ля", "Лия"), ("лия", "ёЛя"), ("Ёля", "е\u0308ля"))
        self.assertEqual(run([[a], [a, b]], pairs, ("", X, Y, X.upper())), [
            [1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0],
            [0, 1, -2, 0, 0, -1, 2, 0, 0, 0, 0, 0],
        ])


if __name__ == "__main__":
    unittest.main()
