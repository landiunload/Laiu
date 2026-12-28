"""Independent checks for the 100 words brought into the everyday vocabulary."""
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
import trial_lexicon
from test_core_standard import LOCAL, cuts, heard


def atlas(extended, *, practical=False, friendly=False, company=False, moments=False, living=False, daily=False, scenes=False, together=False, discovery=False, kindness=False):
    data = standard.atlas(extended=extended, practical=practical, friendly=friendly, company=company, moments=moments, living=living, daily=daily, scenes=scenes, together=together, discovery=discovery, kindness=kindness).decode("utf-8")
    return json.loads(data.removeprefix("window.LAIU = ").strip().removesuffix(";"))


def family(word, group):
    """The productive forms from Morphology, including the stem itself."""
    yield word
    if group == "Глаголы":
        for suffix in ("ри", "ур", "ас", "ив", "ум", "эвэ"):
            yield word + suffix
            yield word + suffix + "ам"
    elif group == "Существительные":
        yield word + "ам"
        yield word + ("лун" if word[-1] in "аэиоу" else "ун")
    elif group == "Прилагательные":
        yield word + "ал"
        yield word + "алам"
        yield word + "у"
        yield re.sub("[аэиоу]", lambda m: m[0] * 2, word, count=1)


class EverydayTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.words = standard.everyday()
        cls.old = atlas(False)
        cls.new = atlas(True)
        cls.reserved = set(cls.old["words"]).union(LOCAL, course.SHORT, {"вэну"})
        cls.trial = trial_lexicon.build()["entries"]

    def test_published_readings_and_audio(self):
        glossary = pud_handout.meanings(precision.prepare()[0])
        english = interface.hints(glossary)
        clips = pronunciation.read_bank("trials")
        self.assertEqual(len(self.words), 100)
        self.assertEqual(len(self.new["words"]), 959)
        self.assertEqual(self.new["words"].keys() - self.old["words"].keys(), self.words.keys())
        self.assertEqual(standard.vocabulary(practical=False), standard.vocabulary(extended=False) | self.words)
        seen = set(self.old["words"])
        for word, (group, ru, en, base) in self.words.items():
            with self.subTest(word=word):
                self.assertIn(word, clips)
                self.assertEqual(ru, glossary[word])
                self.assertNotRegex(en, "[А-яЁё]")
                self.assertRegex(en, "[a-zA-Z]")
                entry = self.new["words"][word]
                self.assertEqual((entry["group"], entry["d"], self.new["en"][word]), (group, ru, en))
                self.assertIs(entry['lexicalOnly'], True)
                self.assertEqual(entry.get("base", ""), base)
                self.assertEqual(self.trial[word].get("root", ""), base)
                blocked = {"gloss", "compare", "loss", "warning", "archive", "question"}
                self.assertFalse(blocked.intersection(self.trial[word]["flags"]))
                suffix = ""
                if base:
                    self.assertIn(base, seen)
                    op = word.removeprefix(base)
                    self.assertIn(op, ("ам", "ри", "ум"))
                    self.assertEqual(entry["parts"], [base, "-" + op])
                    self.assertIn(word, family(base, self.new["words"][base]["group"]))
                    suffix = f" ({base} + {op})"
                    self.assertTrue(ru.endswith(suffix))
                self.assertEqual(en + suffix, english[ru])
            seen.add(word)

    def test_collision_free_stems_and_productive_forms(self):
        old = self.reserved.copy()
        for word, (group, *_) in standard.vocabulary(extended=False).items():
            old.update(family(word, group))
        fresh = defaultdict(list)
        for word, (group, _, _, base) in self.words.items():
            if not base:
                for form in family(word, group):
                    fresh[form].append(word)
        self.assertEqual(len(fresh), 540)
        self.assertFalse(set(fresh) & old)
        self.assertFalse(set(map(heard, fresh)) & set(map(heard, old)))
        self.assertFalse(set(map(heard, self.words)) & set(map(heard, self.reserved)))
        self.assertEqual(len(set(map(heard, self.words))), 100)
        outside = set(self.trial) - fresh.keys()
        self.assertFalse(set(map(heard, fresh)) & set(map(heard, outside)))
        profiles = defaultdict(set)
        for form, roots in fresh.items():
            self.assertEqual(len(roots), 1, (form, roots))
            self.assertTrue(pud_sounds.spellable(form), form)
            profiles[heard(form)].add(form)
            if form in self.trial and form != roots[0]:
                # The older table gives a gloss but no explicit parse for кумоам.
                if form == "кумоам":
                    self.assertEqual(self.trial[form]["senses"][0]["gloss"], "группы")
                else:
                    self.assertEqual(self.trial[form].get("root"), roots[0], form)
        # All eight superlatives lose the degree marker. The manner suffix
        # also disappears after the final у of току.
        expected = {w: {w, re.sub("[аэиоу]", lambda m: m[0] * 2, w, count=1)}
                    for w, (g, *_) in self.words.items() if g == "Прилагательные"}
        expected["току"].add("токуу")
        self.assertEqual({key: forms for key, forms in profiles.items() if len(forms) > 1}, expected)

    def test_word_boundaries(self):
        pool = self.reserved.union(self.words)
        exact = cuts(pool, self.words, loss=False)
        self.assertEqual(exact, {
            "тумо": {("тум", "о")}, "туми": {("тум", "и")}, "мэсо": {("мэс", "о")},
            "токума": {("току", "ма")}, "вэрири": {("вэри", "ри")},
            "киранри": {("киран", "ри")}, "тумоам": {("тумо", "ам"), ("тум", "о", "ам")},
            "бэпорам": {("бэпор", "ам")}, "тэнусум": {("тэ", "ну", "сум")},
        })
        reduced = cuts(pool, self.words, loss=True)
        self.assertEqual(set(reduced), set(exact) | {"лирэ", "моту", "кавэ", "лувэ", "морэ"})
        self.assertEqual(sum(map(len, reduced.values())), 54)
        for word, readings in reduced.items():
            self.assertTrue(exact.get(word, set()) <= readings)
            for reading in readings:
                self.assertEqual(heard("".join(reading)), heard(word))
        for loss in (False, True):
            self.assertEqual(cuts(pool, self.reserved, loss=loss),
                             cuts(self.reserved, self.reserved, loss=loss))

    def test_lean_matches_current_vocabulary(self):
        probe = """import Laiu.Everyday
open Laiu.Everyday
#eval entries.map (fun e => [e.word, e.group, e.base])
#eval productive
"""
        run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=standard.ROOT / "Lean",
                             input=probe, capture_output=True, encoding="utf-8", timeout=180)
        self.assertEqual(run.returncode, 0, run.stderr + run.stdout[-1200:])
        result = run.stdout.strip()
        entries, end = json.JSONDecoder().raw_decode(result)
        self.assertEqual(entries, [[w, g, b] for w, (g, _, _, b) in self.words.items()])
        self.assertEqual(Counter(json.loads(result[end:])),
                         Counter(f for w, (g, _, _, b) in self.words.items()
                                 if not b for f in family(w, g)))


if __name__ == "__main__":
    unittest.main()
