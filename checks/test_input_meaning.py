"""Compare the offline token reader to the two independent Python grammars."""
from dataclasses import asdict
from itertools import permutations, product
import json
import subprocess
import unittest

import core_guide
import expression
from expression_persons import CLEAR
from expression_trial import CARDS
import precision_speech
import standard
import test_precision_speech as precision_cases


DRIVER = r"""
const assert = require('node:assert/strict');
const {stock,texts} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
globalThis.window = {};
require('./Письмо/expr-gallery.js');
delete window.exprGallery.pairs;
Object.freeze(window.exprGallery);
require('./Письмо/expr-reader.js');
require('./Письмо/input_check.js');
require('./Письмо/input_meaning.js');
const check = window.inputCheck.prepare(stock,{});
const read = window.inputMeaning.prepare(stock);
const labels = window.inputMeaning.labels;
const translated = text => Object.hasOwn(labels,text) ||
  ['Полная запись — ', 'Краткая запись — ', 'Год · '].some(p=>text.startsWith(p) && labels[p+'{0}']);
const outputs = texts.map(text => {
  const tokens = Object.freeze(check(text).map(Object.freeze));
  const result = read(tokens);
  if (!result) return null;
  assert.equal(result.kind,'statement');
  assert.ok(result.notes.every(translated),text+' '+result.notes);
  let at=0;
  for (const [label,lo,hi] of result.parts) {
    assert.ok(translated(label),label);
    assert.equal(lo,at,text);
    assert.ok(Number.isInteger(hi) && hi>=lo && hi<tokens.length,text);
    at=hi+1;
  }
  assert.equal(at,tokens.length-Number(tokens.at(-1)?.raw==='.'),text);
  return [result.graph,result.precision,result.full,result.short];
});
const clean = check('и мэло тэ а ки эт.');
for (const override of [{source:'вне Атласа'},{error:'невозможно'}])
  assert.equal(read(clean.map((t,i)=>i===1?{...t,...override}:t)),null);
process.stdout.write(JSON.stringify(outputs));
"""


def parse_all(texts):
    atlas = standard.atlas().decode().removeprefix("window.LAIU = ").strip().removesuffix(";")
    payload = {"stock": json.loads(atlas)["words"], "texts": texts}
    run = subprocess.run(["node", "-e", DRIVER], cwd=standard.ROOT, timeout=60, encoding="utf-8",
                         input=json.dumps(payload, ensure_ascii=False), stdout=subprocess.PIPE, check=True)
    return json.loads(run.stdout)


class Meaning(unittest.TestCase):
    def check_graph(self, texts):
        texts = sorted(set(texts))
        for line, actual in zip(texts, parse_all(texts), strict=True):
            try:
                root = expression.parse(line.lower().removesuffix("."))
            except ValueError:
                if precision_speech.parse(line) is None:
                    self.assertIsNone(actual, line)
                continue
            self.assertIsNotNone(actual, line)
            graph, _, full, short = actual
            self.assertEqual(graph, json.loads(json.dumps(expression.graph(root))), line)
            self.assertEqual(full, expression.say(root), line)
            self.assertEqual(short, expression.say(root, True), line)
            self.assertEqual(expression.parse(short), root, line)

    def test_ten_thoughts_and_substitutions(self):
        texts = []
        for pair in CARDS:
            for text in pair:
                root = expression.parse(text)
                for form in (expression.say(root), expression.say(root, True)):
                    texts.extend((form, form.capitalize() + "."))
                    tokens = form.split()
                    for i in range(len(tokens)):
                        texts.append(" ".join(tokens[:i] + tokens[i+1:]))
                    for person, clock in product(CLEAR.values(), expression.CLOCKS):
                        texts.append(" ".join(person if w == "и" else clock if w == "ло" else w
                                              for w in tokens))
        self.check_graph(texts)

    def test_other_subjects_and_shared_content(self):
        texts = [f"{who} лэ {a} на {b} тэ авэ ли ру {t} эт"
                 for who, (a, b), t in product(CLEAR.values(), permutations(expression.JOINT, 2),
                                                expression.CLOCKS)]
        for v, t, u, a, b in product(("нэм", "мэу", "та"), expression.CLOCKS, expression.CLOCKS,
                                     expression.STRENGTH, expression.STRENGTH):
            texts.append(f"имэ {v} {t} {a} на {u} {b} тэ о ки лу эт")
        for head in ("лэлэ ", ""):
            for right in ("о нэм лэ тэ а ки лу эт", "и нэм ло тэ а ки лу эт", "и нэм лэ тэ а ли ки лу эт",
                          "и ли нэм лэ тэ а ки лу эт", "и нэм лэ тэ а ки ло эт", "и нэм лэ тэ у ки лу эт"):
                texts.append(head + "и мэу лэ тэ а ки лу эт на " + right)
        texts.extend(("и мэло тэ а ки эт.", "и ми тэ и ми тэ и ки эт эт.", "о ру нал сиу эн тэ и но эт",
                      "о лэлэ ро на тим тэ у ли нэпо эт", "тэ и но на а ру эт эна о ки лу",
                      "у мэти эн ло тэ о мэло лэ тэ то лури ри лу ри эт эт"))
        self.check_graph(texts)

    def test_closed_frames_and_expansion_limits(self):
        texts = ["и лэ мэу на мэу тэ а ки эт", "и мэло тэ а ки", "тэ эт", "о лэ ми на та тэ а но эт",
                 "и мэти эн тэ а но эт", "и мэло эн лу тэ а но эт", "и ру нал сиу эн тэ нэпо эт",
                 "о лэром роум то тэвин", "лэмир", "мэн у тэ о мит лу эт", "‹Name› ки", "о ки?",
                 "и мэло тэ а ки эт эт", "о ки эт.", "и но.", "и но..", "и но!"]
        for n in (1, 4, 5, 6, 8, 16, 17, 40):
            for head in ("и ми тэ ", "и лэ мэу на нэм тэ "):
                texts.append(head * n + "и но" + " эт" * n)
        self.check_graph(texts)

    def test_precision_including_unresolved_years(self):
        texts = {line for line, *_ in core_guide.precision_examples()}
        texts.update(line for line, _ in precision_cases.independent_forms())
        texts.update(precision_cases.combinations())
        texts.update(precision_cases.REJECT)
        texts.update(("им а ки, мэн тэпоум, эли и тил лу киран киран ин во тумо.",
                      "умэ мит лу ин ит атик атими атим ати тумо.", "и мит ин ит кати тумо."))
        texts = sorted(texts)
        for line, actual in zip(texts, parse_all(texts), strict=True):
            msg = precision_speech.parse(line)
            if msg is None:
                self.assertIsNone(actual, line)
                continue
            self.assertIsNotNone(actual, line)
            self.assertEqual(actual[1], asdict(msg), line)
            self.assertEqual(actual[2], msg.render().removesuffix("."), line)
