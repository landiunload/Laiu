"""Ordinary coordinated clauses versus a list of independent objects."""
from itertools import permutations, product
from pathlib import Path
import re
import unittest

import compact_speech as cs
from expression_persons import CLEAR, PEOPLE, _profile
from preference_profiles import profile


class CompactSpeech(unittest.TestCase):
    def test_ordered_roles(self):
        full = "имэ мэло ло там на имэ мэло ло тив на имэ мэло ло ти."
        short = "имэ мэло ло там на тив на ти."
        meaning = tuple(cs.Clause("ии", "мэло", "ло", obj) for obj in ("там", "тив", "ти"))
        self.assertEqual(cs.parse_full(full), meaning)
        self.assertEqual(cs.parse_short(short), meaning)
        self.assertEqual(cs.shorten(full), short)
        self.assertEqual(cs.expand(short), full)
        self.assertIsNone(cs.parse_full(short))
        self.assertIsNone(cs.parse_short(full))
        self.assertNotEqual(cs.parse_short("имэ мэло ло ти на тив на там."), meaning)
        self.assertEqual(cs.shorten("ии мэло ло там на мэло ло тив"), "имэ мэло ло там на тив")

    def test_scope_and_changes(self):
        for text in (
            "ила пи там на инэ пи тив", "ила пи там на ро тив",
            "ила пи ло там на пи тив", "ила пи ло там на пи лу тив",
            "ила ли мил там на ли мил тив", "ила мил там на ли мил тив",
            "ила мил там на мил там", "ила мил там на мил ила",
        ):
            self.assertIsNotNone(cs.parse_full(text), text)
            self.assertIsNone(cs.shorten(text), text)
        for text in (
            "ила ми там на ми тив", "ила кэ там на кэ тив", "ила мил там эу мил тив",
            "ила мил там на мил тив бу", "ила мил там на мил тив эм?",
            "ила мил там. на мил тив.", "ила мил там на мил куа тив",
            "ила мил там на мил тив на", "ила мил там на мил тив на ти",
            "ила мил там на мил тив!", "ила мил там на мил тив" + " " * 160,
        ):
            self.assertIsNone(cs.shorten(text), text)
        for text in ("ила ли пи там на тив", "ила мил там на", "ила мил там на там",
                     "ила мил там на тив бу", "ила мил там на тив на ти на ну на ар",
                     "ила тэ мил на ро эт там", "и мил и на а", "ила мил там на авиа"):
            self.assertIsNone(cs.parse_short(text), text)

    def test_hearing(self):
        # The listener has no access to the intended words or to the sender's choice.
        text = "и мил там на тив"
        self.assertEqual({row[0].who for row in cs.readings(_profile(text))}, {"и", "ии"})
        self.assertIsNone(cs.shorten("и мил там на мил тив"))
        self.assertEqual(cs.shorten("и мил там на мил тив", clear_only=True), text)
        self.assertEqual(cs.shorten("ааа пи там на пи тив"), "авэ пи там на тив")
        self.assertEqual({row[1].obj for row in cs.readings(_profile("ила мил там на а"))},
                         {"а", "аа", "ааа"})
        for full in ("ила мэло о на мэло там", "ила мил там на мил ар",
                     "ила ро мон на ро тив", "ила рэл у на рэл а"):
            self.assertIsNone(cs.shorten(full, clear_only=True), full)
        first = "ила пи там на пи тив"
        second = "ила пи там на а пи тив"
        self.assertEqual(_profile(first), _profile(second))
        for text in (first, second):
            self.assertIn(cs.parse_full(text), cs.readings(_profile(text), clear_only=True))

    def test_loss_of_time_with_clear_pronouns(self):
        now = "авэ рэл умэ на омэ"
        later = "авэ рэл лу умэ на омэ"
        self.assertEqual(_profile(now), _profile(later))
        self.assertEqual(cs.readings(_profile(now), clear_only=True),
                         {cs.parse_short(now), cs.parse_short(later)})
        for text in (now, later):
            self.assertIsNone(cs.shorten(cs.expand(text), clear_only=True))

    def test_four_targets_and_savings(self):
        full = "омэ ро ар на ро ну на ро тив на ро там"
        short = "омэ ро ар на ну на тив на там"
        self.assertEqual(cs.shorten(full), short)
        self.assertEqual(cs.parse_full(full), cs.parse_short(short))
        self.assertIsNone(cs.shorten(full + " на ро ти"))
        # A two-beat frame would be longer than the old subject-only rule.
        self.assertGreater(profile("ила мил тэ там на тив эт").beats,
                           profile("ила мил там на мил тив").beats)

    def test_speech_can_cost_an_extra_letter(self):
        source = "ии пи уу на пи оо"
        spoken = cs.shorten(source)
        written = "ии пи уу на оо"
        self.assertEqual(spoken, "имэ пи умэ на омэ")
        self.assertEqual(cs.parse_short(written), cs.parse_full(source))
        self.assertGreater(len(cs.readings(_profile(written))), 1)
        self.assertEqual([(len(text.replace(" ", "")), profile(text).beats)
                          for text in (source, spoken, written)], [(12, 9), (13, 8), (10, 8)])

    def test_contrasts(self):
        for p, verb, t, (a, b) in product(PEOPLE, cs.VERBS, cs.TIMES,
                                          permutations(("там", "тив", "ну", "омэ"), 2)):
            full = " на ".join(" ".join(filter(None, (p, verb, t, obj))) for obj in (a, b))
            result = cs.shorten(full)
            meaning = cs.parse_full(full)
            self.assertIsNotNone(meaning)
            if result is not None:
                self.assertEqual(cs.parse_short(result), meaning)
                self.assertEqual(cs.readings(_profile(result)), {meaning})
                self.assertLess(profile(result).beats, profile(full).beats)
                self.assertEqual(result.split()[0], CLEAR[p])
        for p, alias, verb, t, neg in product(("и", "ии", "имэ"), ("а", "аа", "авэ"),
                                              ("пи", "мэло"), cs.TIMES, ("", "ли")):
            full = " ".join(filter(None, (p, neg, verb, t, "там", "на", alias, verb, t, "тив")))
            self.assertIn(cs.parse_full(full), cs.readings(_profile(full)), full)

    def test_examples(self):
        path = Path(__file__).resolve().parents[1] / "Корпус" / "Краткая речь.md"
        rows = re.findall(r"^\| `([^`]+\.)` \| `([^`]+\.)` \| ([^|]+) \| ([^|]+) \|$",
                          path.read_text(encoding="utf-8"), flags=re.M)
        self.assertGreaterEqual(len(rows), 4)
        for full, short, ru, en in rows:
            self.assertEqual(cs.shorten(full), short)
            self.assertEqual(cs.parse_full(full), cs.parse_short(short))
            self.assertRegex(ru, "[а-я]")
            self.assertRegex(en, "[a-z]")

    def test_audit(self):
        self.assertEqual(cs.compare(), (20384, 6472, 70552, 57608, 45512))
        self.assertEqual(cs.compare(clear_only=True), (20384, 10517, 106557, 89568, 69912))


if __name__ == "__main__":
    unittest.main()
