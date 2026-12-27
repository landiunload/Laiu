"""Compare the two closed abbreviations with Lean and a larger stock of seams."""
from itertools import product
import json
import subprocess
import unittest

from expression_persons import CLEAR
import standard


ROOT = standard.ROOT
LEAN = ROOT / "Lean"
BUILT = LEAN / ".lake/build/lib/lean/Laiu"
PEOPLE = sorted(set(CLEAR) | set(CLEAR.values()))
MOTIONS = ("ки", "ру", "роки")
TIMES = ("", "ло", "лэ", "лу")


def inventory(source):
    return json.loads(source.removeprefix("window.LAIU = ").strip().removesuffix(";"))["words"]


BASE = inventory((ROOT / "Атлас/data.js").read_text(encoding="utf-8-sig"))
CURRENT = inventory(standard.atlas().decode())
ADJECTIVES = {w for w, item in CURRENT.items() if item["group"] == "Прилагательные"}
ACTIVE = {w for w in ADJECTIVES if not CURRENT[w].get("lexicalOnly")}
ADVERBS = {item["base"]: w for w, item in CURRENT.items() if item.get("op") == "-у"}

# A successful read must identify the same person, motion, tense and adjective
# as the wording suggested to a writer. Check both directions on actual tokens.
NODE = r"""
const assert = require('node:assert/strict');
const {stock,rows} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
globalThis.window = {};
for (const name of ['short_seams','input_check','input_brief']) require('./Письмо/'+name+'.js');
const check = window.inputCheck.prepare(stock);
const brief = window.inputBrief.prepare(stock);
const tokens = s => Object.freeze(check(s).map(Object.freeze));
function inspect([short,full]) {
  const words = short.split(' ');
  const parsed = brief(tokens(short));
  const options = brief.suggestions(tokens(full));
  assert.equal(brief(tokens(full)),null,full);
  if (!parsed) {
    assert.deepEqual(options,[],full);
    return '-';
  }
  const state = words.length === 2;
  const family = state ? 'state' : 'manner';
  const last = words.length-1;
  assert.equal(parsed.restored,full,short);
  assert.equal(parsed.kind,'statement',short);
  assert.deepEqual(parsed.grammar,[],short);
  assert.deepEqual(parsed.parts, state
    ? [['Участник',0,0],['Свойство',1,1]]
    : [['Участник',0,0],['Движение',1,last-1],['Способ движения',last,last]], short);
  assert.deepEqual(options,[{short:words,kind:'statement',family,saved:1}],full);
  assert.equal(brief(tokens(short+'.')).restored,full+'.',short);
  assert.equal(brief(tokens(short+'?')),null,short);
  assert.deepEqual(brief.suggestions(tokens(full+'?')),[],full);
  return parsed.restored;
}
process.stdout.write(JSON.stringify(rows.map(inspect)));
"""


def examples():
    # Include the six non-clear pronouns and all roots that actually carry
    # -у, even where the source is a demonstrative or a degree, not an adjective.
    pairs = {}
    for who, adj in product(PEOPLE, sorted(ADJECTIVES | ADVERBS.keys())):
        pairs[f"{who} {adj}"] = f"{who} ри {adj}"
        for move, time in product(MOTIONS, TIMES):
            action = " ".join(filter(None, (who, move, time)))
            pairs[f"{action} {adj}"] = f"{action} {ADVERBS.get(adj, adj + 'у')}"
    return pairs


def refusals():
    for who, adj in product(PEOPLE, sorted(ADJECTIVES & ADVERBS.keys())):
        yield f"{who} ли {adj}", f"{who} ли ри {adj}"
        for tail in ("ло", "ка", "там", "эм"):
            yield f"{who} {adj} {tail}", f"{who} ри {adj} {tail}"
        for move in MOTIONS:
            for action in (f"ли {move}", f"тиа {move}", f"нэо {move}", f"{move} ка",
                           f"{move} куа тив", f"{move} ин там", f"{move} эн ти"):
                yield f"{who} {action} {adj}", f"{who} {action} {ADVERBS[adj]}"
            for tail in ("ир", "куа тив", "эм"):
                yield f"{who} {move} {adj} {tail}", f"{who} {move} {ADVERBS[adj]} {tail}"


def browser(stock, rows):
    proc = subprocess.run(["node", "-e", NODE], cwd=ROOT, timeout=60, encoding="utf-8",
                          input=json.dumps({"stock": stock, "rows": list(rows.items())}, ensure_ascii=False),
                          capture_output=True)
    if proc.returncode:
        raise AssertionError(proc.stderr)
    return dict(zip(rows, json.loads(proc.stdout), strict=True))


def lean(rows):
    stream = [" ".join(CURRENT), " ".join(sorted(ACTIVE)), *rows]
    proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/final_forms.lean"],
                          cwd=LEAN, timeout=120, encoding="utf-8", input="\n".join(stream) + "\n",
                          capture_output=True)
    if proc.returncode:
        raise AssertionError(proc.stderr + proc.stdout)
    adjectives, stock, *results = proc.stdout.splitlines()
    original, widened = {}, {}
    for row, fields in zip(rows, results, strict=True):
        original[row], widened[row] = fields.split("|")
    return set(adjectives.split()), set(stock.split()), original, widened


class FinalForms(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.positive = examples()
        cls.negative = dict(refusals())
        cls.rows = cls.positive | cls.negative
        cls.base = browser(BASE, cls.rows)
        cls.current = browser(CURRENT, cls.rows)

    def test_closed_position(self):
        for short in self.negative:
            self.assertEqual(self.base[short], "-", short)
            self.assertEqual(self.current[short], "-", short)
        for text in ("и ки нар", "и ки ви", "а ал", "ии лик", "ааа ки лик",
                     "и ки ваа", "и ки то", "и ки наа", "и ки тисэк", "и тисэк"):
            self.assertEqual(self.current[text], "-", text)
        self.assertEqual(self.current["и ки ло нар"], "и ки ло нару")
        self.assertEqual(self.current["имэ ки лик"], "имэ ки лику")
        self.assertEqual(self.current["авэ лик"], "авэ ри лик")

    def test_inventory_boundary(self):
        self.assertEqual(set(CURRENT) - set(BASE), set(standard.vocabulary()))
        self.assertEqual(ACTIVE - set(BASE), {"вэн"})
        self.assertNotIn("вэну", CURRENT)
        self.assertEqual(self.base["и вэн"], "-")
        self.assertEqual(self.current["и вэн"], "и ри вэн")
        self.assertEqual(self.current["и ки вэн"], "-")
        for who, adj in product(PEOPLE, ADJECTIVES - ACTIVE):
            self.assertEqual(self.current[f"{who} {adj}"], "-")
            for move, time in product(MOTIONS, TIMES):
                text = " ".join(filter(None, (who, move, time, adj)))
                self.assertEqual(self.current[text], "-", text)

    def test_new_seams(self):
        # лэ ма can now be segmented as лэм а. For лэ мэли there are
        # two new splits, лэм эли and лэмэ ли, even before sound loss.
        def splits(text, stock):
            return {(text[:i], text[i:]) for i in range(1, len(text))
                    if text[:i] in stock and text[i:] in stock}

        self.assertEqual(splits("лэма", CURRENT) - splits("лэма", BASE), {("лэм", "а")})
        self.assertEqual(splits("лэмэли", CURRENT) - splits("лэмэли", BASE),
                         {("лэм", "эли"), ("лэмэ", "ли")})
        old = {s for s, full in self.base.items() if full != "-"}
        new = {s for s, full in self.current.items() if full != "-"}
        self.assertEqual(old - new, {f"{who} {move} лэ {adj}" for who, move, adj in
                                    product(CLEAR.values(), MOTIONS, ("ма", "мэли"))})
        self.assertEqual(new - old, {f"{who} вэн" for who in CLEAR.values()})
        self.assertEqual(sum(len(s.split()) == 2 for s in old), 144)
        self.assertEqual(sum(len(s.split()) > 2 for s in old), 1521)

    @unittest.skipUnless(all((BUILT / f"{m}.olean").is_file() for m in ("PlainState", "FinalManner")),
                         "Build PlainState and FinalManner first")
    def test_lean_readers(self):
        adjectives, stock, original, widened = lean(self.rows)
        self.assertEqual(stock, set(BASE))
        self.assertEqual(adjectives, ADJECTIVES & set(BASE))
        for text in self.rows:
            self.assertEqual(self.base[text], original[text], text)
            self.assertEqual(self.current[text], widened[text], text)


if __name__ == "__main__":
    unittest.main()
