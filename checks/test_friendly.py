"""Verify the spoken forms for home, friends and music against the prior course."""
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


# Exercise the actual seam predicates on their former domains. In the high
# degree construction both edges must have been eligible to form a phrase.
SEAMS = """
const {before,after} = JSON.parse(require("node:fs").readFileSync(0,"utf8"));
globalThis.window = {};
require("./Письмо/short_seams.js");
require("./Письмо/input_numbers.js");
const old = window.shortSeams.prepare(before), current = window.shortSeams.prepare(after);
const forms = Object.keys(before);
const people = forms.filter(w=>['Местоимения','Ясные формы'].includes(before[w].group));
const verbs = 'кэ ко ву нум пи би бис сум мил тим ро мэло рэл нэм та но ки ру роки'.split(' ');
const qualities = forms.filter(w=>before[w].group==='Прилагательные' && !before[w].lexicalOnly);
const nouns = forms.filter(w=>window.inputNumbers.noun(before,w));
const roots = new Set(forms.filter(w=>before[w].op==='-ун').map(w=>before[w].base));
const simple = nouns.filter(w=>roots.has(w)||before[w].op==='-ам'&&roots.has(before[w].base));
const travel = ['ки','ру','роки'], times=['ло','лэ','лу'], places=['ти','тив','там','сок','или'];
const codes = [...old.phases.keys()].filter(w=>travel.includes(old.phases.get(w)[1]));
const losses = [];
function compare(mode,left,right){
 for(const a of left)for(const b of right) {
  if(!old[mode](a,b))continue;
  if(!current[mode](a,b))losses.push([mode,a,b]);
 }
}
compare('phase',[...people,'ли'],codes);
compare('phase',codes,[...times,'ка','куа','ин','эн','эм']);
compare('goal',[...travel,...times,'ка'],places);
compare('goal',places,['эм','лам','лим']);
compare('goal',people,qualities);
compare('degree',people,qualities.filter(a=>old.degree(a,'мав')));
compare('degree',qualities,['мав']);
compare('degree',['мав'],simple);
compare('inside',[...old.groups.keys()],simple);
compare('owner',simple,[...verbs,'тиа','нэо']);
compare('owner',['нат'],people);
compare('owner',['ран'],[...verbs,'ли','тиа','нэо']);
compare('nounLink',[...travel,...times],[...qualities,...travel]);
const ambiguous = new Set(), seen = new Set();
for(const w of forms){
  const key = old.reduced(w);
  if(seen.has(key)) ambiguous.add(key);
  seen.add(key);
}
const unavailable = forms.filter(w=>ambiguous.has(old.reduced(w)));
let accepted=0;
for(const a of nouns)for(const b of nouns){
 if(a===b||unavailable.includes(a)||unavailable.includes(b)||!old.nounLink(a,b))continue;
 accepted++;
 if(!current.nounLink(a,b))losses.push(['noun link',a,b]);
}
process.stdout.write(JSON.stringify({losses,accepted,phases:codes.filter(w=>!current.phases.has(w)),
    groups:[...old.groups.keys()].filter(w=>!current.groups.has(w)),degree:current.degreeEligible}));
"""


class FriendlyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.words = standard.friendly()
        cls.old = atlas(True, practical=True)
        cls.new = atlas(True, practical=True, friendly=True)
        cls.protected = set(cls.old["words"]).union(LOCAL, course.SHORT, {"вэну"})
        cls.trial = trial_lexicon.build()["entries"]
        cls.origins = defaultdict(list)
        for word, (group, _, _, base) in cls.words.items():
            if not base:
                for form in family(word, group):
                    cls.origins[form].append(word)

    def test_dictionary_translations_and_audio(self):
        glossary = pud_handout.meanings(precision.prepare()[0])
        clips = pronunciation.read_bank("trials")
        # A trial form may have a recorded use without occurring in PUD.
        # Compare *all* its glosses, including a shared Стол/PUD entry.
        readings = {w: self.trial[w]["senses"][0]["gloss"] for w in self.words}
        english = interface.hints(readings)
        _, book = study.build(core=True)
        labels = interface.atlas() | study.core_english(book)
        self.assertEqual(len(self.old["words"]), 1059)
        self.assertEqual(len(self.words), 63)
        self.assertEqual(len(glossary.keys() & self.words.keys()), 50)
        self.assertEqual(standard.vocabulary(company=False), standard.vocabulary(friendly=False) | self.words)
        self.assertEqual(self.new["words"], self.old["words"] |
                         {w: self.new["words"][w] for w in self.words})
        self.assertEqual(self.new["words"].keys() - self.old["words"].keys(), self.words.keys())
        known = set(self.old["words"])
        glosses = {d["d"] for d in self.old["words"].values()}
        for w, (group, ru, en, base) in self.words.items():
            with self.subTest(word=w):
                case = self.trial[w]
                self.assertEqual({s["gloss"] for s in case["senses"]}, {ru})
                self.assertFalse({"gloss", "compare", "loss", "warning", "archive", "question", "held"}
                                 .intersection(case["flags"]))
                if w in glossary:
                    self.assertEqual(glossary[w], ru)
                else:
                    self.assertTrue(case.get("example") or case.get("usage"))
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
                self.assertEqual(case.get("root", ""), base)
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

    def test_productive_families(self):
        occupied = self.protected.copy()
        for w, (g, *_) in standard.vocabulary(friendly=False).items():
            occupied.update(family(w, g))
        self.assertEqual(len(self.origins), 231)
        outside = self.trial.keys() - self.origins.keys()
        self.assertTrue(set(map(heard, self.origins)).isdisjoint(map(heard, occupied | outside)))
        self.assertTrue(set(map(heard, self.words)).isdisjoint(map(heard, self.protected)))
        self.assertEqual(len(set(map(heard, self.words))), len(self.words))
        profiles = defaultdict(set)
        for form, roots in self.origins.items():
            self.assertEqual(len(roots), 1, (form, roots))
            self.assertTrue(pud_sounds.spellable(form), form)
            profiles[heard(form)].add(form)
            if form != roots[0] and form in self.trial:
                self.assertEqual(self.trial[form].get("root"), roots[0], form)
        degrees = {w: {w, re.sub("[аэиоу]", lambda m: m[0] * 2, w, count=1)}
                   for w, (g, *_) in self.words.items() if g == "Прилагательные"}
        self.assertEqual({k: fs for k, fs in profiles.items() if len(fs) > 1}, degrees)
        self.assertEqual({w for w in self.words if w != heard(w)}, {"мэпуум", "бакэрри"})

    def test_boundaries(self):
        pool = self.protected.union(self.words)
        exact = cuts(pool, self.words, loss=False)
        self.assertEqual(exact, {w: {(base, w.removeprefix(base))}
                                 for w, (_, _, _, base) in self.words.items() if base and w != "мэпуум"})
        reduced = cuts(pool, self.words, loss=True)
        self.assertEqual(set(reduced), set(exact) | {"нувэ", "вавэ"})
        self.assertEqual(sum(map(len, reduced.values())), 58)
        for w, readings in reduced.items():
            self.assertTrue(exact.get(w, set()) <= readings)
            self.assertTrue(all(heard("".join(parts)) == heard(w) for parts in readings))
        for loss in (False, True):
            self.assertEqual(cuts(pool, self.protected, loss=loss),
                             cuts(self.protected, self.protected, loss=loss))
        # FOOD-01. The other proposed name for the same piece of furniture
        # would split an established verb and noun and obscure a question.
        self.assertNotIn("тул", pool)
        self.assertEqual(cuts(pool | {"тул"}, {"тули", "тулэ"}, loss=False),
                         {"тули": {("тул", "и")}, "тулэ": {("тул", "э")}})
        self.assertEqual(heard("торитулэм"), heard("торитулээм"))
        self.assertNotEqual(heard("торисэпатуэм"), heard("торитулээм"))

    def test_prior_shortcuts(self):
        data = {"before": self.old["words"], "after": self.new["words"]}
        run = subprocess.run(["node", "-e", SEAMS], cwd=standard.ROOT, timeout=60, encoding="utf-8",
                             input=json.dumps(data, ensure_ascii=False), capture_output=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(json.loads(run.stdout),
                         {"losses": [], "accepted": 302469, "phases": [], "groups": [], "degree": True})

    def test_lean_inventory(self):
        probe = """import Laiu.Friendly
open Laiu.Friendly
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
        self.assertEqual(Counter(sum(ch in "аэиоу" for ch in w) for w in self.words), {1: 2, 2: 45, 3: 16})


if __name__ == "__main__":
    unittest.main()
