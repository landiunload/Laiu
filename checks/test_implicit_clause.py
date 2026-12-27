"""Independent choices of a turn and clause for a delayed reply."""
from itertools import product
import json
import subprocess
import unittest

from test_implicit import DIRECTIONS, FLAGS, LEAN, PAIRS, ROOT

BUILT = LEAN / ".lake/build/lib/lean/Laiu/ImplicitClause.olean"
NONE = [0, 0]
COUNT, OWNER = "count:ти", "owner:пулэ"
ROLES = (COUNT, OWNER, "when", "count:пулэ", "owner:ти")
SCRIPT = """
globalThis.window = {};
require('./Письмо/input_scene.js');
const {implicitClause} = window.inputScene;
const records = require('node:fs').readFileSync(0,'utf8').trim().split('\\n');
const answers = records.map(line=>{
  const {history,speaker,listener,roles}=JSON.parse(line);
  return roles.map(slot=>{
    const ref=implicitClause(history,speaker,listener,slot);
    if (!Array.isArray(ref) || ref.length!==2 || !ref.every(Number.isInteger)) throw Error(line);
    return ref;
  });
});
process.stdout.write(answers.map(row=>JSON.stringify(row)).join('\\n'));
"""


def turn(pair, *slots, ok=True, answers=()):
    return dict(speaker=pair[0], listener=pair[1], slots=slots, ok=ok, answers=answers)


def query(pair, *history, roles=ROLES[:3]):
    return dict(speaker=pair[0], listener=pair[1], history=history, roles=roles)


def run(cases, *, lean=False):
    data = "\n".join(json.dumps(case, ensure_ascii=False, separators=(",", ":")) for case in cases)
    command = (["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/implicit_clause.lean"]
               if lean else ["node", "-e", SCRIPT])
    proc = subprocess.run(command, cwd=LEAN if lean else ROOT, input=data, encoding="utf-8",
                          capture_output=True, timeout=90)
    if proc.returncode:
        raise AssertionError(proc.stdout[-1000:] + proc.stderr[-1000:])
    return [json.loads(row) for row in proc.stdout.splitlines()]


def directions():
    # The same count question sits at different offsets. Each of the two
    # other roles is exclusive to one turn, even when both share an author.
    for a, b, pair, ok1, ok2 in product(DIRECTIONS, DIRECTIONS, PAIRS, FLAGS, FLAGS):
        case = query(pair, turn(a, "", OWNER, COUNT, ok=ok1), turn(b, COUNT, "", "when", ok=ok2))
        left, right = a == pair[::-1], b == pair[::-1]
        first, second = left and ok1, right and ok2
        count = [1, 3] if first and not right else [2, 1] if second and not left else NONE
        yield case, [count, [1, 2] if first else NONE, [2, 3] if second else NONE]


def closures():
    # Three occurrences of COUNT. Only closing exactly two can produce a
    # choice. The unaffected owner and time must retain their coordinates.
    locations = ([1, 1], [1, 3], [2, 2])
    for closer, ok1, ok2, valid, mask in product(DIRECTIONS, FLAGS, FLAGS, FLAGS, range(8)):
        answers = [loc for i, loc in enumerate(locations) if mask & (1 << i)]
        case = query("BA", turn("AB", COUNT, "", COUNT, OWNER, ok=ok1),
                     turn("AB", "when", COUNT, ok=ok2), turn(closer, "", ok=valid, answers=answers))
        remaining = mask ^ 7 if valid and closer == ("B", "A") else 7
        count = NONE
        if remaining in (1, 2, 4):
            candidate = locations[remaining.bit_length() - 1]
            if (ok1, ok2)[candidate[0] - 1]:
                count = candidate
        yield case, [count, [1, 4] if ok1 else NONE, [2, 1] if ok2 else NONE]


def independent_parts():
    # Include two identical roles and roles differing only by their head
    # or suffix. The middle statement carries no slot but occupies part 2.
    for pair, a, b, left, right, valid in product(PAIRS, ROLES, ROLES, FLAGS, FLAGS, FLAGS):
        answers = [[1, 3]] * right + [[1, 1]] * left
        case = query(pair, turn(pair[::-1], a, "", b), turn(pair, "", ok=valid, answers=answers),
                     roles=ROLES)
        first, last = not (valid and left), not (valid and right)
        choices = {}
        if a != b or first != last:
            if first:
                choices[a] = [1, 1]
            if last:
                choices[b] = [1, 3]
        yield case, [choices.get(role, NONE) for role in ROLES]


def examples():
    # Two distinct replies to turn 1, each leaving the other question open
    # until addressed. Replies may themselves contain a new question.
    both = turn("AB", "goal", "", "place")
    one = turn("BA", "when", answers=[[1, 1], [1, 1]])
    other = turn("BA", "", answers=[[1, 3]])
    roles = ("goal", "place", "when")
    yield query("BA", both, one, roles=roles), [NONE, [1, 3], NONE]
    yield query("AB", both, one, roles=roles), [NONE, NONE, [2, 1]]
    yield query("BA", both, one, other, roles=roles), [NONE]*3
    yield query("BA", both, turn("BA", "", answers=[[1, 2], [1, 4], [2, 3], [0, 1], [1, 0]]),
                roles=roles), [[1, 1], [1, 3], NONE]
    yield query("BA", turn("BA", "", answers=[[2, 1]]), both, roles=roles), [[2, 1], [2, 3], NONE]
    yield query("BA", turn("AB", COUNT, answers=[[1, 1]])), [[1, 1], NONE, NONE]
    yield query("BA", turn("AB", "", "custom:Ж"), roles=("", "custom:ж", "custom:Ж")), [NONE, NONE, [1, 2]]
    yield query("BA"), [NONE]*3
    for pair in (("", "A"), ("A", ""), ("A", "A")):
        yield query(pair, turn(pair[::-1], COUNT, OWNER, "when")), [NONE]*3


class ImplicitClause(unittest.TestCase):
    @unittest.skipUnless(BUILT.exists(), "Build Laiu.ImplicitClause first")
    def test_choice(self):
        cases, expected = zip(*directions(), *closures(), *independent_parts(), *examples())
        self.assertEqual((len(cases), sum(map(len, expected)),
                          sum(ref != NONE for row in expected for ref in row)), (15723, 51969, 5526))
        for case, want, formal, live in zip(cases, expected, run(cases, lean=True), run(cases), strict=True):
            self.assertEqual(formal, want, case)
            self.assertEqual(live, want, case)

    def test_normalized_names(self):
        first = turn(("Ёля", "Лия"), COUNT, "", COUNT)
        pair = ("лИЯ", "Е\u0308ля")
        cases = [
            query(pair, first),
            query(pair, first, turn(("лия", "ёля"), "", answers=[[1, 1]])),
            query(("Ёля", "е\u0308ля"), turn(("Ёля", "Ёля"), COUNT)),
        ]
        self.assertEqual(run(cases), [[NONE]*3, [[1, 3], NONE, NONE], [NONE]*3])


if __name__ == "__main__":
    unittest.main()
