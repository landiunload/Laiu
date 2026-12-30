"""Verify the bedtime story with the course dictionary and offline reader."""
import re
import unittest

from test_core_standard import cuts, heard
from test_input_echo import stock
from test_input_talk import browser
from week_story import LINES, QUIZ, TITLE


class WeekStory(unittest.TestCase):
    def test_story_and_question(self):
        words = stock()
        self.assertEqual(len(LINES), 9)
        self.assertEqual(len(QUIZ), 3)
        for ru, en in [TITLE, *QUIZ, *(row[1:] for row in LINES)]:
            self.assertRegex(ru, "[а-яё]")
            self.assertRegex(en, "[a-z]")
            self.assertNotRegex(en, "[а-яёА-ЯЁ]")
        lines = [text for text, _, _ in LINES]
        for text in lines:
            self.assertRegex(text, r"^[аэиоупбтквсмнрл ]+\.$")
            self.assertLessEqual(len(re.findall("[аэиоу]", text)), 10)
            self.assertLessEqual(set(text[:-1].split()), words.keys())
        # Also check every sentence as part of one narrative, without a
        # dialogue partner supplying an implicit subject or object.
        prefixes = [" ".join(lines[:stop]) for stop in range(1, len(lines) + 1)]
        for text, row in zip(prefixes, browser([[s, False] for s in prefixes]), strict=True):
            self.assertEqual(row[:2], ["ok", None], text)
        self.assertEqual(lines[-1], "ариам пунар вумипо.")
        self.assertEqual(QUIZ[1], ["Котёнка.", "The kitten."])
        self.assertEqual(QUIZ[2], ["Луну.", "The moon."])

    def test_keep_length(self):
        # Remove spaces within each audio cue. A match here concerns the
        # supported parser only, with each word contributing a new sound.
        words = stock()
        lines = [text for text, _, _ in LINES]
        compact = [text[:-1].replace(" ", "") for text in lines]
        for loss in (False, True):
            splits = cuts(words, compact, loss=loss)
            candidates = [" ".join(parts) + "." for signal in compact for parts in sorted(splits[signal])]
            results = browser([[s, False] for s in candidates])
            accepted = {s for s, row in zip(candidates, results, strict=True) if row[0] == "ok"}
            if not loss:
                self.assertEqual(accepted, set(lines))
            else:
                # The moon in a pond can become a moon identified as a pond.
                other = "ну ри нувупу."
                self.assertEqual(heard(compact[0]), heard(other[:-1].replace(" ", "")))
                self.assertLessEqual(set(lines) | {other}, accepted)
                self.assertEqual((len(candidates), len(accepted)), (466, 20))
