"""Independent checks for spatial, temporal and repetition answers."""
from itertools import permutations, product
import json
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "Lean"
BUILT = LEAN / ".lake/build/lib/lean/Laiu/ImplicitTurn.olean"
PAIRS = tuple(permutations("ABCD", 2))
DIRECTIONS = (*PAIRS, *((name, "") for name in "ABCD"))
ROLES = ("place", "goal", "source")
ALL_ROLES = (*ROLES, "when", "times")
FLAGS = (False, True)
SCRIPT = """
globalThis.window = {};
require('./Письмо/input_scene.js');
const {implicit} = window.inputScene;
const records = require('node:fs').readFileSync(0,'utf8').trim().split('\\n');
const answers = records.map(line=>{
  const {history,speaker,listener,roles}=JSON.parse(line);
  return roles.map(slot=>{
    const ref=implicit(history,speaker,listener,slot);
    if (!Number.isInteger(ref) || ref<0 || ref>history.length) throw Error(line);
    return ref;
  });
});
process.stdout.write(answers.map(row=>JSON.stringify(row)).join('\\n'));
"""


def turn(pair, *slots, ok=True, answer=0):
    return dict(speaker=pair[0], listener=pair[1], slots=slots, ok=ok, answerTo=answer)


def query(pair, *history, roles=ROLES):
    return dict(speaker=pair[0], listener=pair[1], history=history, roles=roles)


def run(cases, *, lean=False):
    data = "\n".join(json.dumps(case, ensure_ascii=False, separators=(",", ":")) for case in cases)
    command = (["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/implicit.lean"]
               if lean else ["node", "-e", SCRIPT])
    proc = subprocess.run(command, cwd=LEAN if lean else ROOT, input=data, encoding="utf-8",
                          capture_output=True, timeout=90)
    if proc.returncode:
        raise AssertionError(proc.stdout[-1000:] + proc.stderr[-1000:])
    return [json.loads(row) for row in proc.stdout.splitlines()]


def directions():
    # The questions share the place slot but have different exclusive roles.
    # A failed turn can block a shared role without affecting another role.
    for a, b, pair, ok1, ok2 in product(DIRECTIONS, DIRECTIONS, PAIRS, FLAGS, FLAGS):
        case = query(pair, turn(a, "place", "goal", ok=ok1), turn(b, "place", "source", ok=ok2))
        left, right = a == pair[::-1], b == pair[::-1]
        goal, source = int(left and ok1), 2 * int(right and ok2)
        yield case, [goal + source if left != right else 0, goal, source]


def closures():
    # Only a valid reply from the intended pair closes either question.
    # Closing one turn removes all its roles, including unsuccessful ones.
    for pair, closer, target, ok1, ok2, valid in product(PAIRS, DIRECTIONS, range(4), FLAGS, FLAGS, FLAGS):
        case = query(pair, turn(pair[::-1], "place", "goal", ok=ok1),
                     turn(pair[::-1], "place", "source", ok=ok2),
                     turn(closer, answer=target, ok=valid))
        closed = target if closer == pair and valid else 0
        goal, source = int(ok1 and closed != 1), 2 * int(ok2 and closed != 2)
        place = source if closed == 1 else goal if closed == 2 else 0
        yield case, [place, goal, source]


def repeated():
    # Duplicate roles in the same question compete. Swap all three roles so
    # a duplicate can never be mistaken for a second use of the same word.
    for pair, i, valid, ok, target in product(PAIRS, range(3), FLAGS, FLAGS, range(3)):
        duplicate, other, last = ROLES[i:] + ROLES[:i]
        case = query(pair, turn(pair[::-1], duplicate, other, duplicate, ok=ok),
                     turn(pair[::-1], duplicate, last), turn(pair, answer=target, ok=valid))
        closed = target if valid else 0
        expected = {duplicate: 2 if closed == 1 else 0,
                    other: int(ok and closed != 1), last: 2 if closed != 2 else 0}
        yield case, [expected[role] for role in ROLES]


def boundaries():
    first = turn("AB", *ROLES)
    yield query("BA"), [0]*3
    yield query("AA", turn("AA", *ROLES)), [0]*3
    for pair in (("", "A"), ("A", "")):
        yield query(pair, turn(pair[::-1], *ROLES)), [0]*3
    # No indication of place, goal or source: never select an earlier turn.
    absent = ("", "ла", "тив", "PLACE")
    yield query("BA", turn("AB", *absent), roles=absent), [0]*4
    yield query("BA", first, roles=absent), [0]*4
    # A forward reference cannot close a future question. An answer can
    # itself open a question in the opposite direction.
    yield query("BA", turn("BA", answer=2), first), [2]*3
    yield query("BA", first, turn("BA", "place", answer=1)), [0]*3
    yield query("AB", first, turn("BA", "place", answer=1)), [2, 0, 0]
    yield query("BA", first, turn("BA", answer=1), first, turn("BA", answer=1)), [3]*3
    yield query("BA", first, turn("BA", answer=1), first, turn("BA", answer=3)), [0]*3
    yield query("BA", first, turn("BA", answer=1), turn("AB", *ROLES, "source")), [3, 3, 0]


def five_roles():
    # Cross every ordered role pair, including when vs times. Each question
    # can be clear, unreadable or contain two gaps of the same kind.
    states = ("clear", "failed", "repeated")
    for pair, a, b, left, right, closed in product(PAIRS, ALL_ROLES, ALL_ROLES, states, states, range(3)):
        def question(role, state):
            slots = (role, role) if state == "repeated" else (role,)
            return turn(pair[::-1], *slots, ok=state != "failed")

        case = query(pair, question(a, left), question(b, right), turn(pair, answer=closed), roles=ALL_ROLES)
        expected = {}
        if a != b or closed:
            if closed != 1 and left == "clear":
                expected[a] = 1
            if closed != 2 and right == "clear":
                expected[b] = 2
        yield case, [expected.get(role, 0) for role in ALL_ROLES]


class ImplicitTurn(unittest.TestCase):
    @unittest.skipUnless(BUILT.exists(), "Build Laiu.ImplicitTurn first")
    def test_choice(self):
        cases, expected = zip(*directions(), *closures(), *repeated(), *boundaries())
        self.assertEqual((len(cases), sum(map(len, expected)),
                          sum(n > 0 for row in expected for n in row)), (18876, 56630, 8253))
        for case, want, formal, live in zip(cases, expected, run(cases, lean=True), run(cases), strict=True):
            self.assertEqual(formal, want, case)
            self.assertEqual(live, want, case)

    @unittest.skipUnless(BUILT.exists(), "Build Laiu.ImplicitTurn first")
    def test_five_roles(self):
        cases, expected = zip(*five_roles())
        self.assertEqual((len(cases), sum(map(len, expected)),
                          sum(n > 0 for row in expected for n in row)), (8100, 40500, 3240))
        for case, want, formal, live in zip(cases, expected, run(cases, lean=True), run(cases), strict=True):
            self.assertEqual(formal, want, case)
            self.assertEqual(live, want, case)

    def test_normalized_names(self):
        # The JS interface also accepts labels not yet normalized by the caller.
        first = turn(("Ёля", "Лия"), *ROLES)
        pair = ("лИЯ", "Е\u0308ля")
        self.assertEqual(run([query(pair, first),
                              query(pair, first, turn(("лия", "ёля"), answer=1)),
                              query(("Ёля", "е\u0308ля"), turn(("Ёля", "Ёля"), *ROLES))]),
                         [[1]*3, [0]*3, [0]*3])


if __name__ == "__main__":
    unittest.main()
