"""Check bounded noun phrases and the isolated possessive against the live Atlas."""
from collections import Counter
from itertools import product
import json
import re
import subprocess
import unittest

import core_input
import standard


ROOT = standard.ROOT
WORDS = json.loads(standard.atlas().decode().removeprefix("window.LAIU = ").strip().removesuffix(";"))["words"]
NOUN_SUFFIXES = {"-ам", "-ур", "-ас", "-ив", "-ри", "-ум", "-эвэ", "-ал"}
NOUNS = {w for w, d in WORDS.items() if d["group"] == "Существительные" or d.get("op") in NOUN_SUFFIXES}
ROOTS = {d["base"] for d in WORDS.values() if d.get("op") == "-ун"}
NOUNS.update(ROOTS)
OLD = sorted(ROOTS | {w for w, d in WORDS.items() if d.get("op") == "-ам" and d["base"] in ROOTS})
ADDED = sorted(NOUNS.intersection(standard.everyday() | standard.practical() | standard.friendly() | standard.company() | standard.moments() | standard.living() | standard.daily() | standard.scenes() | standard.together() | standard.discovery() | standard.kindness() | standard.cozy() | standard.cuddly() | standard.nearby() | standard.picnic() | standard.meadow() | standard.ripple() | standard.bloom() | standard.lantern() | standard.orchard() | standard.mochi() | standard.nest() | standard.stroll()))

# Group should read exactly the requested slice, with no reference to the surrounding words.
# The separate read path goes through the actual tokeniser, including errors and punctuation.
NODE = """
const {stock,texts,pools} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
const assert = require('node:assert/strict');
globalThis.window = {};
for (const name of ['short_seams','input_check','input_numbers','input_nominal'])
  require('./Письмо/' + name + '.js');
const check = window.inputCheck.prepare(stock);
const {read,group} = window.inputNominal.prepare(stock);
const tokens = text => Object.freeze(check(text).map(Object.freeze));
for (const args of [[null], [[]], [['ир'],1,1], [['ир'],0,2], [['ир'],-1,1], [['ир'],0,0.5],
                    [['constructor']], [[{}]], [Array(4097).fill('ви')]])
  assert.equal(group(...args), null);
for (const bad of [null, [], [null], [{word:'ир',source:'PUD'}], [{word:'ир',source:'Атлас',error:'!'}],
                   [{word:'ир',source:'Атлас',end:4097}]])
  assert.equal(read(bad), null);
function spans(row, left, right, text) {
  for (const [label,i,j] of row.parts) {
    assert.ok(typeof label === 'string' && label.length,text);
    assert.equal(i,left,text);
    assert.ok(Number.isInteger(j) && i <= j && j < right,text);
    left=j+1;
  }
  assert.equal(left,right,text);
  assert.ok(row.notes.every(n => typeof n === 'string' && n.length),text);
}
const rows = texts.map(text => {
  const ts = tokens(text);
  const result = read(ts);
  const end = ts.length - Number(['.','?'].includes(ts.at(-1)?.raw));
  const body = ts.slice(0,ts.at(-1)?.raw === '?' ? ts.length : end).map(t => t.word || t.raw);
  const bounded = group(Object.freeze(['и','пи',...body,'си','а']),2,body.length+2);
  if (result !== null) {
    assert.equal(result.kind,'group',text);
    spans(result,0,end,text);
  }
  if (bounded !== null) {
    spans(bounded,2,end+2,text);
    assert.ok(body.includes(bounded.head),text);
    assert.equal(typeof bounded.plural,'boolean',text);
    assert.ok(result,text);
    assert.deepEqual(bounded.parts,result.parts.map(([l,i,j])=>[l,i+2,j+2]),text);
    assert.deepEqual(bounded.notes,result.notes,text);
  }
  return [result,bounded && [bounded.head,bounded.plural]];
});
const pairs = pools.map(pool => {
  const t = pool.map(word => tokens(word)[0]);
  return t.map(x => t.map(y => {
    assert.equal(group([x.word,y.word]),null);
    return Number(read([x,y]) !== null);
  }).join('')).join('');
});
process.stdout.write(JSON.stringify({rows,pairs}));
"""

GOOD = {
    "лэпо кити тасон": ("тасон", True), "морэ тасон": ("тасон", True),
    "Том ти.": ("ти", True), "том тиам": ("тиам", True), "вом ви тив": ("тив", True),
    "то мабан вэмаур": ("вэмаур", False), "во тэлонив": ("тэлонив", False),
    "ув лик эн там ир": ("ир", False), "ов лик эн а ур": ("ур", False),
    "ув сим тив": ("тив", False), "нал ва тив там": ("там", False),
    "ваа на сим тив": ("тив", False), "лиик ин ии ир": ("ир", False),
    "там си тэ и на о эт": ("там", False), "там си ир си а": ("там", False),
    "тасон си мабэр сула": ("тасон", False), "тулэ сулила": ("тулэ", False),
    "мапик си вакуба": ("мапик", False), "бипо си вэмаур": ("бипо", False),
    "мон си ируам": ("мон", False), "мон си ну": ("мон", False),
    "кити ви тасон": ("тасон", True), "кати ви там": ("там", False),
    "нэ ти": ("ти", False), "ит катим кати ти": ("ти", False),
    "кати па нэ па кити ти": ("ти", True), "кити тэл оти вакуба": ("вакуба", False),
    "ит кити лурэ тумо": ("тумо", False), "пиурам": ("пиурам", True),
}
ISOLATED = ("ит эмки ти?", "мон ир", "мон ируам", "там си и на о", "тулэ сули на имэ",
            "ам ти", "иам ви тасон")
BAD = (
    "лэпо тасон", "морэ кити тасон", "морэ тиам", "лэпо кити тиам", "лэпо",
    "", ".", "?", "«ир»", "там. ти", "там, ир", "там?", "и", "эмки", "ил а", "ил\u200b а",
    "ви", "тив ви", "ув", "ув ви", "нал ва тив", "нал ва эн о тив", "ув лик эн там",
    "ув лик эн ки ир", "ув ваа тив", "на ви тив", "ваа на тив", "ваа на на сим тив",
    "том", "том ри тиам", "то тиам", "тоу тив", "том кити ти", "кити том ти",
    "мон мон", "мон ну", "мон ир а", "мон ир си а", "там си", "там си сули", "там сул",
    "там си и на", "там си и си а", "там сули си а", "там си тэ и на о",
    "там си тэ и на и эт", "там си тэ имэ на ии эт", "там си тэ и на ки эт",
    "там си тэ и на о эт си а", "там си тэ и о эт", "вэмаур си тисэку", "ит эмки ти",
    "ит эмки тиам?", "ит эмки ви?", "ит нэ ти", "кати тэл нэ ти", "кити ви тиам",
    "кати кити ти", "кити па ти", "ит кати тэл кити ти", "китивэ ти", "кити тисэку",
    "ам тиам", "иам ви тивам", "ам кити ти", "иам том ти", "ам и", "там на о",
)


def reduced(word):
    return re.sub(r"(.)\1+", r"\1", word)


POOL = Counter(map(reduced, WORDS))
AVOID = {"каки", "кака", "сука", "писун", "пута", "путо", "мэко", "мэку",
         "паки", "пэки", "какка", "куло", "попо", "поппо", "бака", "кусо"}


def isolated_link(left, right):
    """Enumerate competing two-word splits as in Lean ActionPair.seam, including overlap."""
    a, b = reduced(left), reduced(right)
    sound = a + b
    if left == right or POOL[a] != 1 or POOL[b] != 1 or a[-1] == b[0] or sound in POOL:
        return False
    if any(re.sub(r"([аиоуэ])\1+", r"\1", w) in AVOID for w in (left, right, left + right)):
        return False
    for i in range(1, len(sound)):
        if sound[:i] in POOL:
            if i != len(a) and sound[i:] in POOL:
                return False
            if i > 1 and sound[i-1:] in POOL:
                return False
    return True


class InputNominal(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tests = set(GOOD) | set(ISOLATED) | set(BAD) | set(WORDS)
        tests.update(f"ви {w}" for w in WORDS)
        tests.update(f"{w} тасон" for w, d in WORDS.items() if d["group"] == "Прилагательные")
        tests.update(("ви " * 900 + "ти", "там си " * 500 + "ир", "там си " * 500))
        texts = sorted(tests)
        packet = {"stock": WORDS, "texts": texts, "pools": [OLD, ADDED]}
        run = subprocess.run(["node", "-e", NODE], cwd=ROOT, timeout=60, encoding="utf-8",
                             input=json.dumps(packet, ensure_ascii=False), stdout=subprocess.PIPE, check=True)
        out = json.loads(run.stdout)
        cls.rows = dict(zip(texts, out["rows"], strict=True))
        cls.pairs = out["pairs"]

    def test_examples_and_scope(self):
        for text, expected in GOOD.items():
            self.assertEqual(self.rows[text][1], list(expected), text)
        for text in ISOLATED:
            row, bounded = self.rows[text]
            self.assertIsNotNone(row, text)
            self.assertIsNone(bounded, text)
        for text in (*BAD, "там си " * 500):
            self.assertEqual(self.rows[text], [None, None], text)
        self.assertEqual(self.rows["ви " * 900 + "ти"][1], ["ти", False])
        self.assertEqual(self.rows["там си " * 500 + "ир"][1], ["там", False])
        self.assertEqual(self.rows["ув лик эн там ир"][0]["parts"][-2:], [
            ["Ориентир сравнения", 2, 3], ["Имя", 4, 4]])
        self.assertEqual(self.rows["лэпо кити тасон"][0]["parts"][0], ["Приблизительно", 0, 0])
        self.assertEqual(self.rows["лэпо кити тасон"][0]["parts"][1][1:], [1, 1])
        self.assertIn("2/4", " ".join(self.rows["кити тэл оти вакуба"][0]["notes"]))
        self.assertIn("100000000000002", self.rows["кати па нэ па кити ти"][0]["parts"][0][0])
        self.assertIn("си ила", " ".join(self.rows["тулэ сулила"][0]["notes"]))

    def test_owner_boundaries_and_pronouns(self):
        joint = self.rows["там си тэ и на о эт"][0]
        separate = self.rows["там си и на о"][0]
        self.assertEqual(joint["parts"][-1], ["Совместные владельцы", 1, 6])
        self.assertEqual(separate["parts"][-3:], [
            ["Владелец", 1, 2], ["Союз", 3, 3], ["Отдельный участник", 4, 4]])
        self.assertIn("Владелец обозначен местоимением «о» (она).", joint["notes"])
        self.assertNotIn("Владелец обозначен местоимением «о» (она).", separate["notes"])
        self.assertIn("«о» означает «она».", separate["notes"])
        self.assertIn("Ясная запись местоимения «ии» (мы без уточнения).", self.rows["тулэ сули на имэ"][0]["notes"])
        self.assertIn("Охват группы — все без исключения.", self.rows["ам ти"][0]["notes"])
        self.assertIn("Охват группы — хотя бы один. Возможно, все.", self.rows["иам ви тасон"][0]["notes"])

    def test_all_atlas_categories(self):
        self.assertEqual(len(ADDED), 1015)
        for word, entry in WORDS.items():
            for text in (word, "ви " + word):
                row, bounded = self.rows[text]
                if word not in NOUNS:
                    self.assertEqual([row, bounded], [None, None], text)
                    continue
                self.assertEqual(bounded, [word, entry.get("op") == "-ам"], text)
                notes = " ".join(row["notes"])
                if entry.get("op") in NOUN_SUFFIXES:
                    self.assertIn(entry["base"], notes, text)
                    self.assertIn(entry["op"], notes, text)
            if entry["group"] == "Прилагательные":
                self.assertEqual(self.rows[word + " тасон"][1], ["тасон", False])
        self.assertIn("деятель", " ".join(self.rows["пиурам"][0]["notes"]))

    def test_omission_in_isolation_only(self):
        self.assertEqual(len(OLD), 66)
        for pool, answers in zip((OLD, ADDED), self.pairs, strict=True):
            for (a, b), answer in zip(product(pool, repeat=2), answers, strict=True):
                self.assertEqual(answer == "1", isolated_link(a, b), (a, b))

    def test_new_labels_are_translatable(self):
        body = (ROOT / "Письмо/input_nominal.js").read_text(encoding="utf-8")
        labels, _ = json.JSONDecoder().raw_decode(body.split("const labels = ", 1)[1])
        english = json.loads(core_input._english().removeprefix("window.laiuEnglish = ").strip().removesuffix(";"))
        used = set()
        for row, _ in self.rows.values():
            if row:
                used.update(label.split(" · ")[0] for label, _, _ in row["parts"])
                used.update(row["notes"])
        self.assertFalse(labels.keys() - used)
        # Numeric values and noun/owner templates are described separately by the shared reader.
        static = {text for text in used if not text.startswith(("«-", "Доля ", "«")) and not text[0].isdigit()}
        self.assertFalse(static - english.keys())
        for value in labels.values():
            self.assertRegex(value, "[a-zA-Z]")
            self.assertNotRegex(value, "[А-Яа-яЁё]")


if __name__ == "__main__":
    unittest.main()
