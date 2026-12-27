"""The offline dictation bank uses the same reviewed forms and feedback as the book."""
from html import unescape
import json
import re
import unittest

import core_dialogues
import core_ear as ear
import course
import study


class Listening(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.book, cls.data = study.build(core=True)
        cls.page = ear.render()
        cls.decks = json.loads(re.search(
            '<script id="tasks" type="application/json">(.*?)</script>', cls.page, re.S)[1])

    def test_scoped_glosses(self):
        self.assertEqual(list(self.decks), ["words", "course", "dialogues", "transfer"])
        # Short forms with restricted positions do not stand alone.
        words = {row["lines"][0][0] for row in self.decks["words"]}
        self.assertEqual(words, self.data["words"].keys() - course.SHORT.keys())
        samples = {row["lines"][0][0] for row in self.decks["course"]}
        talked = set(re.findall('<p class="talk">.*?<code>(.*?)</code>', self.book))
        keys = {k for k, _ in self.data["keys"].values() if not k.isdecimal()}
        self.assertEqual(samples, talked | keys)
        for group, deck in self.decks.items():
            spoken = set()
            count = 1 if group in ("words", "course") else 2
            for row in deck:
                self.assertEqual(len(row["lines"]), count)
                spoken.add(tuple(t[0] for t in row["lines"]))
                for form, ru, en in row["lines"]:
                    self.assertRegex(form, r"^[аэиоупбтквсмнрл ,.!?]+$")
                    self.assertTrue(ru and en)
                    self.assertEqual(unescape(ru), ru)
                    self.assertNotRegex(en, "[а-яёА-ЯЁ]")
            self.assertEqual(len(spoken), len(deck))
        ids = [row["id"] for deck in self.decks.values() for row in deck]
        self.assertEqual(len(set(ids)), len(ids))

    def test_all_dialogues_in_order(self):
        rows = self.decks["dialogues"] + self.decks["transfer"]
        expected = [f"D{i:03}" for i in range(1, 101)] + [f"T{i:03}" for i in core_dialogues.NUMBERS]
        self.assertEqual([row["id"] for row in rows], expected)
        for row, scene in zip(rows, self.data["scenes"], strict=True):
            self.assertEqual([turn[:2] for turn in row["lines"]], [t[:2] for t in scene])

    def test_clip_coverage_requires_both_turns(self):
        available = {form for deck in self.decks.values() for row in deck for form, *_ in row["lines"]}
        ear.check_coverage(available)
        for deck in self.decks.values():
            form = deck[-1]["lines"][-1][0]
            with self.subTest(form=form), self.assertRaises(ValueError):
                ear.check_coverage(available - {form})

    def test_page(self):
        self.assertIn('data-reader="core_ear" data-home="index.html"', self.page)
        for path in ["Звучание/words.js", "Звучание/course.js", "voice.js"]:
            self.assertEqual(self.page.count(f'src="{path}"'), 1)
        self.assertIn("media-src data:", self.page)
        for leak in ("Звучание/trials.js", "data-utterance", "getUserMedia", "speechSynthesis", "fetch("):
            self.assertNotIn(leak, self.page)
        self.assertIn("playBlind", self.page)
