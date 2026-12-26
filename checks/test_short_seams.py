"""Independent seam checks. Browser code uses only the public Atlas, never Lean output."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import subprocess
import unittest

from pud_sounds import avoided

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "Lean"
BUILT = LEAN / ".lake/build/lib/lean/Laiu"

# The same requests are sent to both engines. No generated answers are stored.
JS = r"""
'use strict';
global.window = {};
require('./Атлас/data.js');
require('./Письмо/short_seams.js');
const stock = Object.freeze(window.LAIU.words);
const s = window.shortSeams.prepare(stock);
const bit = value => {
  if (typeof value !== 'boolean') throw Error('Expected a boolean');
  return Number(value);
};
const data = {forms: Object.keys(stock), profiles: Object.keys(stock).map(s.reduced),
  phases: [...s.phases].map(([w, [op, v]]) => [w, op, v].join(':')),
  groups: [...s.groups].map(entry => entry.join(':')), degree: bit(s.degreeEligible)};
console.log(JSON.stringify(data));
const output = [];
for (const row of require('node:fs').readFileSync(0, 'utf8').trimEnd().split(/\r?\n/)) {
  const [rule, a, ...tail] = row.split(' ');
  output.push(rule === 'safe' ? bit(s.safe(a ? [a, ...tail] : []))
    : tail.map(b => bit(s[rule](a, b))).join(''));
}
console.log(output.join('\n'));
"""


def request(rows):
    return "".join(" ".join(row) + "\n" for row in rows)


def run_js(rows, extra=""):
    result = subprocess.run(["node", "-e", JS + extra], input=request(rows), encoding="utf-8",
                            cwd=ROOT, capture_output=True, check=True, timeout=30)
    header, *answers = result.stdout.splitlines()
    return json.loads(header), answers


def cases(stock):
    words = list(stock)
    verbs = [w for w, item in stock.items() if item["group"] == "Глаголы"]
    people = [w for w, item in stock.items() if item["group"] in ("Местоимения", "Ясные формы")]
    heads = [item["base"] + "ман" for item in stock.values() if item.get("op") == "-ун"]
    adj = [w for w, item in stock.items() if item["group"] == "Прилагательные"]
    joins = [prefix + v for prefix in ("рун", "нон") for v in verbs]
    places = ["ти", "тив", "там", "сок", "или"]

    def matrix(rule, left, right):
        for a in left:
            yield [rule, a, *right]

    yield from matrix("phase", people + ["ли"], joins)
    yield from matrix("phase", joins, words)
    yield from matrix("inside", heads, words)
    yield from matrix("degree", people, adj)
    yield from matrix("degree", adj, ["мав"])
    yield from matrix("degree", ["мав"], words)
    yield from matrix("goal", words, places)
    yield from matrix("goal", places, ["эм", "лам", "лим"])
    yield from matrix("owner", ["пи", "би", "бис", "ко", "мил", "та", "ло", "лэ", "лу", "ка"], words)
    yield from matrix("owner", words, ["сул"])

    # A counterexample using a phase form, the degree marker or the clause link
    # distinguishes pools even when real nouns do not expose that difference.
    for rule in ("phase", "degree", "owner", "goal"):
        yield [rule, "и", "нонки", "мав", "ран", "нат"]
        yield [rule, "ки", "ру", "иру", "ти", "или", "ии", "пп", "ки"]
        yield [rule, "ка", "ки", "ка", "ти", "ко"]
    yield ["safe"]
    yield ["safe", "п", "и", "с", "у", "н"]
    yield ["safe", "и", "каа", "ки", "ло"]
    # Every partition into up to four words of every profile covered by Lean.
    for word in sorted(avoided()):
        for n in range(min(4, len(word))):
            for cuts in combinations(range(1, len(word)), n):
                parts = [word[a:b] for a, b in zip((0, *cuts), (*cuts, len(word)))]
                yield ["safe", "о", *parts, "и"]


class ShortSeams(unittest.TestCase):
    def test_inventory_and_contrasts(self):
        rows = [
            ["phase", "и", "нонки", "мав", "ран"], ["degree", "и", "нонки", "мав", "ран"],
            ["owner", "и", "нонки", "мав", "ран"], ["inside", "ирман", "там", "тивам", "ил", "ну"],
            ["goal", "ки", "ти", "тив", "или", "ру"], ["phase", "ки", "ру"],
            ["safe", "и", "каа", "ки", "ло"], ["safe", "п", "и", "с", "у", "н"],
            ["safe", "п", "и", "су", "н"],
        ]
        data, answers = run_js(rows, """
const assert = require('node:assert/strict');
assert.equal(window.shortSeams.prepare(stock), s);
assert.deepEqual(s.phases.get('рунки'), ['ролу', 'ки']);
assert.equal(s.phases.has('нонно'), false);
assert.equal(s.groups.get('ирман'), 'ир');
assert.equal(s.groups.has('тамман'), false);
// A new sound conflict in a copy must disable the corresponding candidates.
const shadow = window.shortSeams.prepare({...stock, 'рунки':{}, 'ирман':{}, 'мав':{}});
assert.equal(shadow.phases.has('рунки'), false);
assert.equal(shadow.groups.has('ирман'), false);
assert.equal(shadow.degreeEligible, false);
""")
        self.assertEqual(len(data["forms"]), 830)
        self.assertEqual(len(data["phases"]), 50)
        self.assertEqual(len(data["groups"]), 15)
        self.assertEqual(data["degree"], 1)
        self.assertEqual(answers, ["011", "101", "010", "1100", "0101", "0", "0", "1", "0"])

    @unittest.skipUnless(all((BUILT / f"{m}.olean").is_file()
                             for m in ("PhaseJoin", "PluralInside", "ClauseLink")), "Build Lean first")
    def test_lean(self):
        source = (ROOT / "Атлас/data.js").read_text(encoding="utf-8-sig")
        stock = json.loads(source.split("=", 1)[1].strip().rstrip(";"))["words"]
        rows = list(cases(stock))
        data, actual = run_js(rows)
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/short_seams.lean"],
            cwd=LEAN, input=request(rows), encoding="utf-8", capture_output=True, timeout=150)
        self.assertEqual(result.returncode, 0, (result.stderr + result.stdout)[:2000])
        forms, profiles, pool, phases, groups, eligible, *expected = result.stdout.splitlines()
        self.assertCountEqual(data["forms"], forms.split())
        self.assertEqual(dict(zip(data["forms"], data["profiles"], strict=True)),
                         dict(zip(forms.split(), profiles.split(), strict=True)))
        self.assertCountEqual(data["phases"], phases.split())
        self.assertCountEqual(data["groups"], groups.split())
        self.assertEqual(data["degree"], int(eligible))
        phase_words = {item.split(":")[0] for item in data["phases"]}
        self.assertEqual(set(pool.split()), set(data["profiles"]) | phase_words | {"ран", "нат"})
        outcomes = Counter()
        for row, left, right in zip(rows, actual, expected, strict=True):
            self.assertEqual(len(left), 1 if row[0] == "safe" else len(row)-2)
            if left != right:
                if row[0] == "safe":
                    self.fail(f"{row}: JS={left}, Lean={right}")
                for b, js, lean in zip(row[2:], left, right, strict=True):
                    self.assertEqual(js, lean, (row[0], row[1], b))
            outcomes.update((row[0], value) for value in left)
        for rule in ("phase", "inside", "degree", "owner", "goal", "safe"):
            for value in "01":
                self.assertGreater(outcomes[rule, value], 0)


if __name__ == "__main__":
    unittest.main()
