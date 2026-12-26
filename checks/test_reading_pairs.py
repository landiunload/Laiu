"""Verify the offline reading stimuli against the live sources and default grammar."""
from collections import Counter
from itertools import chain
import unittest

from one_vowel_duration import changed_fields, trial_cases
from preference_grammar import dialogue_rows, inspect, presentation_rows
from preference_profiles import VOWELS, profile
from reading_pairs import pairs
from sense_frequency import inventory


class ReadingPairs(unittest.TestCase):
    def test_four_matched_blocks_no_repeated_lines(self):
        deck = pairs()
        self.assertEqual(len(deck), 16)
        self.assertEqual(len(set(chain.from_iterable(deck))), 32)
        for start in range(0, len(deck), 4):
            block = deck[start:start + 4]
            lengths = [len(short) for short, _ in block]
            beats = [profile(short).beats for short, _ in block]
            self.assertLessEqual(max(lengths), 20)
            self.assertLessEqual(max(lengths) - min(lengths), 2)
            self.assertLessEqual(max(beats) - min(beats), 2)

    def test_source_and_one_extra_vowel_beat_only(self):
        rows = chain(presentation_rows(), dialogue_rows())
        _, cases = trial_cases(rows, set(inventory()))
        candidates = {(case[3], case[-1]) for case in cases}
        for short, long in pairs():
            with self.subTest(short=short):
                self.assertIn((short, long), candidates)
                # Check raw text independently, including spaces and punctuation.
                self.assertTrue(any(
                    c in VOWELS and short[:i] + c + short[i:] == long
                    for i, c in enumerate(short)
                ))

    def test_distinct_readings_without_extra_modes(self):
        deck = pairs()
        lines = list(chain.from_iterable(deck))
        readings = dict(zip(lines, inspect(lines), strict=True))
        changes = Counter()
        for short, long in deck:
            with self.subTest(short=short):
                a, b = readings[short], readings[long]
                self.assertEqual((a["status"], b["status"]), ("ok", "ok"))
                differences = tuple(changed_fields(a["signature"], b["signature"]))
                self.assertTrue(differences)
                changes[differences] += 1
        # A shared actor changes both clauses in «и ми но». The other two
        # child subjects change inside the frame without changing its parent.
        self.assertEqual(changes, Counter({
            (".main.who",): 5, (".child.who",): 2, (".child.who", ".main.who"): 1,
            (".main.object",): 2, (".main.role",): 1, (".main.holder",): 2,
            (".main.property",): 2, (".main.quality",): 1,
        }))


if __name__ == "__main__":
    unittest.main()
