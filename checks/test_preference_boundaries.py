from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product, islice
import unittest

from preference_boundaries import (
    Plan, assess, count_paths, deck, groups, minimum_marks, split_witness,
)
from sense_frequency import inventory


def brute_plan(words, lexicon):
    """Independent recursion enumerating actual lexical paths then all
    subsets of intended word cuts, rather than shortest-path graph edges."""
    if any(w not in lexicon for w in words):
        return Plan("outside")
    prefixes = defaultdict(list)
    for w in sorted(lexicon):
        prefixes[w[0]].append(w)

    def decodings(text):
        if not text:
            yield ()
        else:
            for w in prefixes[text[0]]:
                if text.startswith(w):
                    for rest in decodings(text[len(w):]):
                        yield (w, *rest)

    @lru_cache(maxsize=None)
    def unique(text):
        return len(list(islice(decodings(text), 2))) == 1

    if not unique("".join(words)) and any(not unique(w) for w in words):
        return Plan("unresolved")
    for size in range(len(words)):
        for marks in combinations(range(1, len(words)), size):
            cuts = (0, *marks, len(words))
            if all(unique("".join(words[a:b])) for a, b in zip(cuts, cuts[1:])):
                return Plan("marked" if marks else "unique", marks)
    return Plan("unique") if not words else Plan("unresolved")


class PreferenceBoundaries(unittest.TestCase):
    def test_force_cut_without_merging_letters(self):
        lex = {"пи", "ур", "пиур"}
        self.assertEqual(minimum_marks(("пи", "ур"), lex), Plan("marked", (1,)))
        self.assertEqual(minimum_marks(("пиур",), lex), Plan("unresolved"))
        self.assertEqual(split_witness("пиур", lex), ("пи", "ур"))

    def test_outside_and_exact_long_vowel(self):
        self.assertEqual(minimum_marks(("ии",), {"и", "ии"}), Plan("unresolved"))
        self.assertEqual(count_paths("ии", {"и", "ии"}), 2)
        self.assertEqual(count_paths("ии", {"и"}), 1)
        self.assertEqual(minimum_marks(("и", "ру"), {"и", "иру"}), Plan("outside"))

    def test_pauses_do_not_create_cross_group_candidates(self):
        self.assertEqual(list(groups("пи · ур, лэ. ")), [("пи",), ("ур",), ("лэ",)])
        self.assertEqual(minimum_marks(("пи",), {"пи", "ур", "пиур"}), Plan("unique"))

    def test_independent_exhaustion_small_lexicons(self):
        entries = ("а", "и", "аи", "аа")
        for size in range(1, len(entries)+1):
            for lex in combinations(entries, size):
                lexicon = set(lex)
                for n in range(1, 4):
                    for words in product(lex, repeat=n):
                        self.assertEqual(minimum_marks(words, lexicon), brute_plan(words, lexicon))

    def test_independent_all_actual_groups(self):
        actual = [g for *_, phrases in deck() for p in phrases for g in groups(p)]
        atlas = set(inventory())
        augmented = atlas | {w for g in actual for w in g}
        for lexicon in (atlas, augmented):
            for group in actual:
                with self.subTest(group=group, vocabulary=len(lexicon)):
                    self.assertEqual(minimum_marks(group, lexicon), brute_plan(group, lexicon))
                    for word in group:
                        witness = split_witness(word, lexicon)
                        if witness:
                            self.assertGreater(len(witness), 1)
                            self.assertEqual("".join(witness), word)
                            self.assertTrue(set(witness) <= lexicon)

    def test_accounting(self):
        summaries, _, _ = assess()
        for stats in summaries.values():
            self.assertEqual(stats["groups"], sum(stats[k] for k in ("unique", "marked", "unresolved", "outside")))
            self.assertEqual(stats["presentations"], sum(stats[k+"_presentations"] for k in ("unique", "marked", "unresolved", "outside")))
        self.assertEqual(summaries["atlas_plus_stimuli"]["outside"], 0)


if __name__ == "__main__":
    unittest.main()
