"""Verify the dialogue and storytelling vocabulary against the previous 1,122 forms."""
from collections import Counter, defaultdict
import json
import re
import subprocess
import unittest

import course
import interface
import precision
import pronunciation
import pud_handout
import pud_sounds
import standard
import study
import trial_lexicon
from test_core_standard import LOCAL, cuts, heard
from test_everyday import atlas, family
from test_friendly import SEAMS


EXTRA_SEAMS = """
const {before,after} = JSON.parse(require("node:fs").readFileSync(0,"utf8"));
globalThis.window = {};
require("./Письмо/short_seams.js");
require("./Письмо/input_numbers.js");
require("./Письмо/input_check.js");
require("./Письмо/input_brief.js");
const old = window.shortSeams.prepare(before), current = window.shortSeams.prepare(after);
const forms = Object.keys(before);
const people = forms.filter(w=>['Местоимения','Ясные формы'].includes(before[w].group));
const qualities = forms.filter(w=>before[w].group==='Прилагательные');
const verbs = forms.filter(w=>before[w].group==='Глаголы');
const nouns = forms.filter(w=>window.inputNumbers.noun(before,w));
const losses = [];
for (const w of forms)
  if (old.afterEli(w) && !current.afterEli(w)) losses.push(['afterEli',w]);
for (const [mode,left,right] of [['goal',nouns,people],['nounLink',verbs,qualities],
                                 ['goal',people,qualities]]) {
  for (const a of left) for (const b of right)
    if (old[mode](a,b) && !current[mode](a,b)) losses.push([mode,a,b]);
}
// A purely phonetic alternative splits рувэ ви as ру вэви. The first
// verb is outside the motion construction in both versions.
const assert = require("node:assert/strict");
assert.equal(current.reduced('рувэ'+'ви'),current.reduced('ру'+'вэви'));
for (const stock of [before,after]) {
  const check=window.inputCheck.prepare(stock), read=window.inputBrief.prepare(stock);
  assert.equal(read(check('и рувэ ви.')),null);
  assert.equal(read(check('и ру вэви.')),null);
  assert.equal(read(check('и ки лик.')).restored,'и ки лику.');
}
process.stdout.write(JSON.stringify(losses));
"""


class CompanyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.words = standard.company()
        cls.old = atlas(True, practical=True, friendly=True)
        cls.new = atlas(True, practical=True, friendly=True, company=True)
        cls.protected = set(cls.old["words"]).union(LOCAL, course.SHORT, {"вэну"})
        cls.trial = trial_lexicon.build()["entries"]
        cls.origins = defaultdict(list)
        for word, (group, _, _, base) in cls.words.items():
            if not base:
                for form in family(word, group):
                    cls.origins[form].append(word)

    def test_dictionary_translations_and_audio(self):
        self.assertEqual(len(self.old["words"]), 1122)
        self.assertEqual(len(self.words), 57)
        self.assertEqual(standard.vocabulary(moments=False), standard.vocabulary(company=False) | self.words)
        for key in ("words", "en"):
            self.assertEqual(self.new[key].keys() - self.old[key].keys(), self.words.keys())
            self.assertEqual({w: d for w, d in self.new[key].items() if w not in self.words}, self.old[key])
        clips = pronunciation.read_bank("trials")
        english = interface.hints({w: self.trial[w]["senses"][0]["gloss"] for w in self.words})
        _, book = study.build(core=True)
        labels = interface.atlas() | study.core_english(book)
        known = set(self.old["words"])
        glosses = {d["d"] for d in self.old["words"].values()}
        for w, (group, ru, en, base) in self.words.items():
            with self.subTest(word=w):
                case = self.trial[w]
                self.assertEqual({s["gloss"] for s in case["senses"]}, {ru})
                self.assertFalse({"gloss", "compare", "loss", "warning", "archive", "question", "held"}
                                 .intersection(case["flags"]))
                self.assertEqual(case.get("root", ""), base)
                self.assertTrue(clips[w])
                self.assertNotIn(ru, glosses)
                glosses.add(ru)
                self.assertRegex(en, "[A-Za-z]")
                self.assertNotRegex(en, "[А-яЁё]")
                self.assertEqual(book["words"][w], [ru, group, base, ""])
                entry = self.new["words"][w]
                self.assertEqual((entry["group"], entry["d"], self.new["en"][w]), (group, ru, en))
                self.assertEqual(labels[ru], en)
                self.assertIs(entry["lexicalOnly"], True)
                self.assertEqual(entry.get("base", ""), base)
                suffix = ""
                if base:
                    self.assertIn(base, known)
                    self.assertIn(w, family(base, self.new["words"][base]["group"]))
                    op = w.removeprefix(base)
                    self.assertEqual(entry["parts"], [base, "-" + op])
                    self.assertEqual(entry["op"], "-" + op)
                    suffix = f" ({base} + {op})"
                    self.assertTrue(ru.endswith(suffix))
                self.assertEqual(english[ru], en + suffix)
            known.add(w)

    def test_reading_coverage(self):
        cards = precision.prepare()[0]
        glossary = pud_handout.meanings(cards)
        before = standard.reading_scope(glossary, company=False)
        after = standard.reading_scope(glossary, moments=False)
        changed = {w for w in glossary if before[w] != after[w]}
        self.assertEqual(changed, glossary.keys() & self.words.keys())
        self.assertEqual(len(changed), 49)
        self.assertEqual(sum(w in changed for card in cards for w in card.words), 167)
        for w in changed:
            self.assertEqual((before[w], after[w]), ("local", "standard"), w)
            self.assertEqual(glossary[w], self.words[w][1])
        for w in self.words.keys() - changed:
            self.assertTrue(self.trial[w].get("example") or self.trial[w].get("usage"), w)

    def test_productive_families(self):
        occupied = self.protected.copy()
        for w, (group, *_) in standard.vocabulary(company=False).items():
            occupied.update(family(w, group))
        self.assertEqual(len(self.origins), 205)
        outside = self.trial.keys() - self.origins.keys()
        self.assertTrue(set(map(heard, self.origins)).isdisjoint(map(heard, occupied | outside)))
        self.assertTrue(set(self.words).isdisjoint(map(heard, self.protected)))
        self.assertTrue(all(w == heard(w) for w in self.words))
        profiles = defaultdict(set)
        for form, roots in self.origins.items():
            self.assertEqual(len(roots), 1, (form, roots))
            self.assertTrue(pud_sounds.spellable(form), form)
            profiles[heard(form)].add(form)
            if form != roots[0] and form in self.trial:
                self.assertEqual(self.trial[form].get("root"), roots[0], form)
        # A long final у also marks the derived adverb for four of these roots.
        degrees = {}
        for w, (group, *_) in self.words.items():
            if group == "Прилагательные":
                degrees[w] = {w, re.sub("[аэиоу]", lambda m: m[0] * 2, w, count=1)}
                if w.endswith("у"):
                    degrees[w].add(w + "у")
                self.assertEqual(degrees[w] & self.new["words"].keys(), {w})
        self.assertEqual({k: fs for k, fs in profiles.items() if len(fs) > 1}, degrees)

    def test_boundaries(self):
        pool = self.protected.union(self.words)
        exact = cuts(pool, self.words, loss=False)
        self.assertEqual(exact, {w: {(base, w.removeprefix(base))}
                                 for w, (_, _, _, base) in self.words.items() if base and w != "бипунум"})
        reduced = cuts(pool, self.words, loss=True)
        self.assertEqual(set(reduced), set(exact) | {"бипунум"})
        self.assertEqual(reduced["бипунум"], {("бипун", "нум")})
        self.assertEqual(sum(map(len, reduced.values())), 51)
        for loss in (False, True):
            self.assertEqual(cuts(pool, self.protected, loss=loss),
                             cuts(self.protected, self.protected, loss=loss))
        self.assertEqual(cuts(pool | {"бивосум"}, ["бивосум"], loss=False),
                         {"бивосум": {("би", "во", "сум")}})

    def test_prior_shortcuts(self):
        data = {"before": self.old["words"], "after": self.new["words"]}
        for script, expected in ((SEAMS, {"losses": [], "accepted": 353734, "phases": [],
                                          "groups": [], "degree": True}),
                                 (EXTRA_SEAMS, [["nounLink", "рувэ", "ви"]])):
            run = subprocess.run(["node", "-e", script], cwd=standard.ROOT, timeout=60, encoding="utf-8",
                                 input=json.dumps(data, ensure_ascii=False), capture_output=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(json.loads(run.stdout), expected)

    def test_lean_inventory(self):
        probe = """import Laiu.Company
open Laiu.Company
#eval entries.map (fun e => [e.word, e.group, e.base])
#eval productive
"""
        run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=standard.ROOT / "Lean",
                             input=probe, capture_output=True, encoding="utf-8", timeout=180)
        self.assertEqual(run.returncode, 0, run.stderr + run.stdout[-1200:])
        result = run.stdout.strip()
        entries, end = json.JSONDecoder().raw_decode(result)
        self.assertEqual(entries, [[w, g, b] for w, (g, _, _, b) in self.words.items()])
        self.assertCountEqual(json.loads(result[end:]), self.origins)
        self.assertEqual(Counter(sum(ch in "аэиоу" for ch in w) for w in self.words), {2: 30, 3: 27})


if __name__ == "__main__":
    unittest.main()
