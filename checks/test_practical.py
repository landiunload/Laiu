"""Cross-check the second vocabulary set against the reader, audio and Lean."""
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


class PracticalTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.words = standard.practical()
        cls.old = atlas(True, practical=False)
        cls.new = atlas(True, practical=True)
        cls.protected = set(cls.old["words"]).union(LOCAL, course.SHORT, {"вэну"})
        cls.trial = trial_lexicon.build()["entries"]
        cls.origins = defaultdict(list)
        for word, (group, _, _, base) in cls.words.items():
            if not base:
                for form in family(word, group):
                    cls.origins[form].append(word)

    def test_dictionary_translations_and_audio(self):
        glossary = pud_handout.meanings(precision.prepare()[0])
        english = interface.hints(glossary)
        clips = pronunciation.read_bank("trials")
        _, book = study.build(core=True)
        labels = interface.atlas() | study.core_english(book)
        self.assertEqual(len(self.words), 100)
        self.assertEqual(len(self.old["words"]), 959)
        self.assertEqual(self.new["words"], self.old["words"] |
                         {w: self.new["words"][w] for w in self.words})
        self.assertEqual(self.new["words"].keys() - self.old["words"].keys(), self.words.keys())
        self.assertEqual(standard.vocabulary(friendly=False), standard.vocabulary(practical=False) | self.words)
        seen = set(self.old["words"])
        blocked = {"gloss", "compare", "loss", "warning", "archive", "question"}
        for w, (group, ru, en, base) in self.words.items():
            with self.subTest(word=w):
                self.assertIn(w, clips)
                self.assertEqual(ru, glossary[w])
                self.assertNotRegex(en, "[А-яЁё]")
                self.assertRegex(en, "[a-zA-Z]")
                self.assertEqual(book["words"][w], [ru, group, base, ""])
                self.assertEqual(labels[ru], en)
                entry = self.new["words"][w]
                self.assertEqual((entry["group"], entry["d"], self.new["en"][w]), (group, ru, en))
                self.assertIs(entry["lexicalOnly"], True)
                self.assertEqual(entry.get("base", ""), base)
                self.assertEqual(self.trial[w].get("root", ""), base)
                self.assertFalse(blocked.intersection(self.trial[w]["flags"]))
                suffix = ""
                if base:
                    self.assertIn(base, seen)
                    self.assertIn(w, family(base, self.new["words"][base]["group"]))
                    op = w.removeprefix(base)
                    self.assertEqual(entry["op"], "-" + op)
                    self.assertEqual(entry["parts"], [base, "-" + op])
                    suffix = f" ({base} + {op})"
                    self.assertTrue(ru.endswith(suffix))
                self.assertEqual(en + suffix, english[ru])
            seen.add(w)

    def test_productive_families(self):
        occupied = self.protected.copy()
        for w, (g, *_) in standard.vocabulary(practical=False).items():
            occupied.update(family(w, g))
        self.assertEqual(len(self.origins), 462)
        self.assertFalse(set(self.origins) & occupied)
        self.assertFalse(set(map(heard, self.origins)) & set(map(heard, occupied)))
        outside = self.trial.keys() - self.origins.keys()
        self.assertFalse(set(map(heard, self.origins)) & set(map(heard, outside)))
        self.assertFalse(set(map(heard, self.words)) & set(map(heard, self.protected)))
        self.assertEqual(len(set(map(heard, self.words))), 100)
        profiles = defaultdict(set)
        for form, roots in self.origins.items():
            self.assertEqual(len(roots), 1, (form, roots))
            self.assertTrue(pud_sounds.spellable(form), form)
            profiles[heard(form)].add(form)
            if form != roots[0] and form in self.trial:
                self.assertEqual(self.trial[form].get("root"), roots[0], form)
        # Within these families only the superlative loses its distinction.
        expected = {w: {w, re.sub("[аэиоу]", lambda m: m[0] * 2, w, count=1)}
                    for w, (g, *_) in self.words.items() if g == "Прилагательные"}
        self.assertEqual({k: fs for k, fs in profiles.items() if len(fs) > 1}, expected)

    def test_boundaries(self):
        pool = self.protected.union(self.words)
        exact = cuts(pool, self.words, loss=False)
        self.assertEqual(exact, {
            "вэварам": {("вэвар", "ам")}, "мабанал": {("мабан", "ал"), ("ма", "ба", "нал")},
            "вэмаур": {("вэма", "ур")}, "тувэлри": {("тувэл", "ри")},
            "тисэку": {("тисэк", "у")}, "мэпонам": {("мэпон", "ам")},
            "кипосам": {("кипос", "ам")}, "туваам": {("тува", "ам")},
            "вуконри": {("вукон", "ри")}, "кэнанри": {("кэнан", "ри")},
            "рувэри": {("рувэ", "ри"), ("ру", "вэри")}, "нэкусам": {("нэкус", "ам")},
        })
        reduced = cuts(pool, self.words, loss=True)
        self.assertEqual(set(reduced), set(exact) | {"савэ", "варэ", "лурэ", "комэ"})
        self.assertEqual(sum(map(len, reduced.values())), 68)
        for word, readings in reduced.items():
            self.assertTrue(exact.get(word, set()) <= readings)
            for reading in readings:
                self.assertEqual(heard("".join(reading)), heard(word))
        for loss in (False, True):
            self.assertEqual(cuts(pool, self.protected, loss=loss),
                             cuts(self.protected, self.protected, loss=loss))

    def test_lean_inventory(self):
        probe = """import Laiu.Practical
open Laiu.Practical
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
        self.assertEqual(Counter(sum(ch in "аэиоу" for ch in w) for w in self.words), {2: 79, 3: 21})


if __name__ == "__main__":
    unittest.main()
