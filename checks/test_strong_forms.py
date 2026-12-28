"""Contrast the new standalone interjections with ordinary and affectionate forms."""
from itertools import combinations
import json
import subprocess
import unittest

import course
import endearments
import standard
import trial_lexicon
from test_core_standard import LOCAL, cuts, heard
from test_everyday import family
from test_together import inventory


VOWELS = "иэаоу"
PHONES = VOWELS + "пбтквсмнрл"
ACTS = {
    "mild": {"annoyance", "obstacle", "clumsiness"},
    "rough": {"refusal", "rebuff", "silence", "abandon"},
    "taboo": {"pain", "admiration", "astonishment", "dismissal", "exasperation", "protest",
              "lost_chance"},
}


def variants(word):
    """At most one missed, changed, added or transposed sound."""
    yield word
    for i in range(len(word)):
        yield word[:i] + word[i+1:]
        if i+1 < len(word):
            yield word[:i] + word[i+1] + word[i] + word[i+2:]
        for c in PHONES:
            yield word[:i] + c + word[i+1:]
    for i in range(len(word)+1):
        for c in PHONES:
            yield word[:i] + c + word[i:]


class StrongForms(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.words = standard.expletives()
        cls.old = inventory(strong=False)
        cls.new = inventory()
        cls.nicknames = endearments.names()
        cls.pool = set(cls.old["words"]).union(LOCAL, course.SHORT, {"вэну"}, cls.nicknames,
                                               trial_lexicon.build()["entries"])
        cls.pool.update(form for w, entry in cls.old["words"].items()
                        for form in family(w, entry["group"]))

    def test_interjections_are_not_nouns(self):
        self.assertEqual(len(self.words), 14)
        self.assertEqual({level: {act for _, _, mark, act in self.words.values() if mark == level}
                          for level in standard.LEVELS}, ACTS)
        for key in ("words", "en"):
            before, after = self.old[key], self.new[key]
            added = self.words.keys() | ({standard.STRONG} if key == "en" else set())
            self.assertEqual(after.keys() - before.keys(), added)
            self.assertEqual(before, {k: v for k, v in after.items() if k not in added})
        self.assertEqual(self.new["en"][standard.STRONG], "Expletives")
        for word in ("кэс", "вэкта", "савак", "тусар", "пэкат"):
            self.assertEqual(self.new["words"][word]["group"], "Обсценная лексика")
        stems = {stem for stem, _, _ in self.nicknames.values()}
        self.assertTrue({"вим", "ну", "вэви"}.issubset(stems))
        self.assertTrue(stems.isdisjoint(self.words))
        for w, (ru, en, level, act) in self.words.items():
            entry = self.new["words"][w]
            self.assertEqual(entry["group"], "Бранные междометия")
            self.assertEqual((entry["register"], entry["act"]), (level, act))
            self.assertIs(entry["lexicalOnly"], True)
            self.assertNotIn("op", entry)
            self.assertNotIn("base", entry)
            self.assertEqual(entry["d"], ru + " · " + standard.LEVELS[level][0])
            self.assertEqual(self.new["en"][w], en + " · " + standard.LEVELS[level][1])
            self.assertRegex(w, r"^[пбтквсмнрл]?[иэаоу][пбтквсмнрл]{2}[иэаоу]$")
            self.assertEqual(heard(w), w)

    def test_sound_errors(self):
        # This is a finite test of sound strings, not a listening score.
        known = set(map(heard, self.pool))
        profiles = {w: set(map(heard, variants(w))) for w in self.words}
        for word, readings in profiles.items():
            self.assertFalse(known & readings, word)
        for a, b in combinations(profiles, 2):
            self.assertFalse(profiles[a] & profiles[b], (a, b))
        self.assertIn("кэса", set(variants("кэс")))
        self.assertIn("кэс", set(variants("кэса")))
        self.assertIn("кэс", set(variants("кас")))
        self.assertIn("кэс", set(variants("ксэ")))

    def test_disappearing_boundaries(self):
        enlarged = self.pool.union(self.words)
        for loss in (False, True):
            with self.subTest(loss=loss):
                self.assertEqual(cuts(enlarged, self.words, loss=loss), {})
                # Adding a shout cannot introduce a second reading of a
                # familiar word, either, even as one part of a longer split.
                self.assertEqual(cuts(enlarged, self.pool, loss=loss),
                                 cuts(self.pool, self.pool, loss=loss))

    def test_lean_meanings(self):
        probe = """import Laiu.Strong
open Laiu.Strong
def describe (m : Reading) := [match m.level with
  | .mild => "mild"
  | .rough => "rough"
  | .taboo => "taboo", m.act]
#eval forms.map fun w => w :: ((parse [w]).map describe).getD []
"""
        # Reuse the canonical multilingual resemblance filter. Check the
        # exact edits as well as their profiles without long sounds.
        edited = {v for w in self.words for v in variants(w)}
        samples = " ".join(sorted(edited | set(map(heard, edited))))
        probe += ('#guard (' + json.dumps(samples, ensure_ascii=False) + '.splitOn " ").all '
                  'fun w => (Laiu.Phonology.unwantedResemblance [w]).isNone\n')
        out = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                             cwd=standard.ROOT / "Lean", input=probe, capture_output=True,
                             encoding="utf-8", timeout=90)
        self.assertEqual(out.returncode, 0, out.stderr + out.stdout[-800:])
        self.assertEqual(json.loads(out.stdout),
                         [[w, level, act] for w, (_, _, level, act) in self.words.items()])


if __name__ == "__main__":
    unittest.main()
