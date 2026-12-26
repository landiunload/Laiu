"""Compare the browser's contextual сул with BoundOwner, including both sound seams."""
from hashlib import sha256
from itertools import product
import json
import subprocess
import unittest

from sense_frequency import ROOT, inventory


WORDS = inventory()
PERSONS = {w: d.get("alias", w) for w, d in WORDS.items()
           if d["group"] in {"Местоимения", "Ясные формы"}}
VERBS = ("пи", "би", "бис", "ко", "мил", "та")
TIMES = ("ло", "лэ", "лу")
PRECEDING = (*VERBS, *TIMES, "ка")
BOUND = "Грамматика"
TRIALS = (
    "сул", "мон сул", "ирам мил са сул.", "мил мон сул.", "нулун, мил мон сул эм?",
    "о мил мон сул?", "о мил мон сул!", "о мил мон сул эм?", "о мил мон сул лам?",
    "о мил мон сул лим? ла.", "о мил мон сул ин там.", "о мил мон сул. ла.",
    "а та тэ о мил мон сул эт.", "а та тэ о мил мон сул", "ла, о мил мон сул.",
    "о мо мил мон сул.", "о ро мон сул.", "о мил ас мон сул.", "о мил ам мон сул.",
    "о ли ли мил мон сул.", "о мил мил мон сул.", "о мил сим мон сул.",
    "о мил ари сул.", "о мил лиил сул.", "о пи вус сул.", "о мил лап сул.",
    "о мил мон сулсии.", "о мил мон сул сул.", "о мил мон сул,",
)


def cases():
    # All ten words immediately before the object, including the result marker.
    # Offer *every* Atlas entry, even where an object would be ungrammatical.
    rows = {f"о {v if v in VERBS else 'мил ' + v} {w} сул."
            for v, w in product(PRECEDING, WORDS)}
    for who, neg, phase, v, time, result in product(
            PERSONS, ("", "ли"), ("", "тиа", "нэо"), VERBS, ("", *TIMES), ("", "ка")):
        item = "бисум" if result or (v == "та" and not time) else "мон"
        rows.add(" ".join(filter(None, (who, neg, phase, v, time, result, item, "сул"))))
    # The 13 × 33 × 2 diagonal of the historical 11,154 owner pairs.
    rows.update(audit_rows())
    return sorted(rows.union(TRIALS, ("о мил мон суло.", "о мил мон сула.", "и ли мил мон сул.")))


def audit_rows():
    actors = set(PERSONS) - {d["alias"] for d in WORDS.values() if d.get("alias")}
    nouns = {w for w, d in WORDS.items() if d["group"] == "Существительные"}
    nouns.update(("савак", "тусар", "пэкат"))
    return {f"{p} {verb} {n} сул." for p, verb, n in product(actors, ("мил", "ли пи ло"), nouns)}


JS = """
globalThis.window = {};
await import('./Атлас/data.js');
await import('./Письмо/input_trials.js');
await import('./Письмо/input_check.js');
await import('./Письмо/short_seams.js');
await import('./Письмо/input_syntax.js');
const [texts, mode] = JSON.parse((await import('node:fs')).readFileSync(0,'utf8'));
if (mode === 'absent') delete window.shortSeams;
if (mode === 'broken') window.shortSeams = {prepare(){throw Error()}};
if (mode === 'atlas') delete window.inputTrials;
const stock = window.LAIU.words;
const check = window.inputCheck.prepare(stock, window.inputTrials);
const read = window.inputSyntax.prepare(stock);
function inspect(text) {
  const tokens = check(text);
  const t = tokens.findLast(t => t.word?.startsWith('сул'));
  const r = read(tokens);
  const c = r.main;
  const roles = r.status === 'ok' && r.kind === 'statement' && c?.localOwner && c.owner === t
    ? ['who','negative','phase','verb','time','result','object','owner'].map(k => c[k]?.word || '')
    : null;
  return [t?.source, r.status, roles, t?.gloss, t?.word, read(tokens, true).status];
}
console.log(JSON.stringify(texts.map(inspect)));
"""


def browser(texts, mode="normal"):
    p = subprocess.run(["node", "--input-type=module", "-e", JS], cwd=ROOT, timeout=60,
                       input=json.dumps([texts, mode]), encoding="utf-8", check=True, capture_output=True)
    return dict(zip(texts, json.loads(p.stdout), strict=True))


class InputSul(unittest.TestCase):
    def test_optional_modules(self):
        bound, ordinary = "о мил мон сул.", "и би а."
        for mode in ("absent", "broken"):
            result = browser([bound, ordinary], mode)
            self.assertEqual(result[bound][:3], ["OWN", "outside", None])
            self.assertEqual(result[ordinary][1], "ok")
        # Grammar does not require the separate glossary of experimental words.
        self.assertEqual(browser([bound], "atlas")[bound][:2], [BOUND, "ok"])

    def test_examples(self):
        readings = browser(["О мил мон сул.", "и ли мил мон сул", "о мил мон суло.", *TRIALS])
        for text, actor, negative in (("О мил мон сул.", "о", ""), ("и ли мил мон сул", "и", "ли")):
            source, status, roles, gloss, _, _ = readings[text]
            self.assertEqual((source, status), (BOUND, "ok"))
            self.assertEqual(roles, [actor, negative, "", "мил", "", "", "мон", "сул"])
            self.assertNotIn("проб", gloss)
        self.assertEqual(readings["о мил мон суло."][0:5:2], ["Атлас", None, "суло"])
        for text in TRIALS:
            source, status, roles, _, _, single = readings[text]
            self.assertEqual((source, status, roles, single), ("OWN", "outside", None, "outside"), text)

    @unittest.skipUnless((ROOT / "Lean/.lake/build/lib/lean/Laiu/BoundOwner.olean").is_file(),
                         "Requires the Lean build")
    def test_against_bound_owner(self):
        texts = cases()
        data = "\n".join(texts) + "\n"
        p = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/input_sul.lean"],
            cwd=ROOT / "Lean", input=data, encoding="utf-8",
            capture_output=True, check=True, timeout=120)
        lines = p.stdout.splitlines()
        expected = dict(zip(texts, lines, strict=True))
        actual = browser(texts)
        for text, row in expected.items():
            source, status, roles, _, owner, single = actual[text]
            if row == "reject":
                self.assertIsNone(roles, text)
                self.assertNotEqual(source, BOUND, text)
                if owner == "сул":
                    self.assertNotIn("ok", (status, single), text)
            else:
                self.assertEqual((source, status, single), (BOUND, "ok", "ok"), text)
                roles[0] = PERSONS[roles[0]]
                self.assertEqual(roles, row.split("|"), text)
        diagonal = audit_rows()
        self.assertEqual(len(diagonal), 858)
        self.assertEqual(sum(expected[t] != "reject" for t in diagonal), 351)
        passed = sum(s != "reject" for s in lines)
        print(f"BoundOwner {passed}/{len(texts)} · {sha256(data.encode()).hexdigest()}")


if __name__ == "__main__":
    unittest.main()
