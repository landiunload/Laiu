import re
import unittest

from preference_profiles import analyse, deck, profile


class PreferenceProfiles(unittest.TestCase):
    def test_different_vowels_and_long_vowel(self):
        value = profile("ии боа.")
        self.assertEqual((value.beats, value.nuclei, value.joins, value.hiatus), (4, 3, 1, 0))

    def test_explicit_break_and_restart(self):
        a, b = profile("пи и."), profile("пи · и.")
        self.assertEqual((a.beats, a.restart, a.joins, a.marked_joins), (2, 1, 1, 1))
        self.assertEqual((b.beats, b.restart, b.joins, b.marked_joins), (2, 0, 0, 0))
        self.assertEqual((a.breaks, b.breaks), (1, 2))

    def test_consonant_boundary_distinctions(self):
        value = profile("ар ри, эм та. эмкуа.")
        self.assertEqual((value.geminate, value.cluster, value.internal_cc), (1, 1, 1))
        self.assertEqual(value.marked_joins, 2)

    def test_unexpected_letters_not_silently_removed(self):
        for phrase in ("пи hello", "пи 3", "пи / и"):
            with self.subTest(phrase=phrase), self.assertRaises(ValueError):
                profile(phrase)

    def test_independent_regex_profile_on_real_preference_deck(self):
        # Independent overlapping lookahead counts directly on text;
        # equal vowel nuclei collapse only within a written word.
        vowel, consonant = "[аэиоу]", "[пбтквсмнрл]"
        for _, key, _, phrases in deck():
            for phrase in phrases:
                with self.subTest(key=key, phrase=phrase):
                    p = profile(phrase)
                    vv = re.findall(r"(?=([аэиоу])\s+([аэиоу]))", phrase)
                    cc = re.findall(r"(?=([пбтквсмнрл])\s+([пбтквсмнрл]))", phrase)
                    self.assertEqual(p.restart, sum(a == b for a, b in vv))
                    self.assertEqual(p.hiatus, sum(a != b for a, b in vv))
                    self.assertEqual(p.geminate, sum(a == b for a, b in cc))
                    self.assertEqual(p.cluster, sum(a != b for a, b in cc))
                    self.assertEqual(p.beats, len(re.findall(vowel, phrase)))
                    self.assertEqual(p.nuclei, len(re.findall(vowel, re.sub(r"([аэиоу])\1+", r"\1", phrase))))
                    self.assertEqual(p.internal_cc, len(re.findall(rf"(?={consonant}{consonant})", phrase)))
                    self.assertEqual(p.joins, len(re.findall(r"(?=[аэиоупбтквсмнрл]\s+[аэиоупбтквсмнрл])", phrase)))

    def test_pair_accounting(self):
        stats, tradeoffs, equal = analyse()
        self.assertEqual(stats["versions"], 2 * stats["pairs"])
        self.assertEqual(stats["equal_beats"] + stats["different_beats"], stats["pairs"])
        self.assertEqual(sum(stats[k] for k in ("shorter_more_joins", "shorter_same_joins",
                                                "shorter_fewer_joins")), stats["different_beats"])
        self.assertEqual(len(tradeoffs), stats["shorter_more_joins"])
        self.assertEqual(len(equal), stats["equal_beats_different_joins"])
        self.assertGreater(stats["pairs"], 0)


if __name__ == "__main__":
    unittest.main()
