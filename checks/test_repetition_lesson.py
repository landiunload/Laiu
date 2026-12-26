from collections import Counter
import io
import unittest
from unittest.mock import Mock

import preference_grammar as grammar
import repetition_lesson as lesson


class RepetitionLesson(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cards = lesson.archive()
        cls.control = lesson.source(cls.cards, "control")
        cls.taught = lesson.source(cls.cards, "taught")

    def test_exact_reconstruction_of_four_original_files(self):
        self.assertEqual(len(self.cards), 23)
        output = lesson.compare(self.cards, io.StringIO(self.control), io.StringIO(self.taught))
        self.assertEqual(output, lesson.ARCHIVE.read_text(encoding="utf-8-sig"))
        self.assertEqual(len(set(c.code for c in self.cards)), 23)
        for key in lesson.FILES:
            text = lesson.source(self.cards, key)
            self.assertEqual(lesson.pinned(key, text), text)
            with self.assertRaises(ValueError):
                lesson.pinned(key, text + " ")

    def test_archive_rejects_revised_answers_forms_and_order(self):
        lines = lesson.ARCHIVE.read_text(encoding="utf-8-sig").splitlines()
        for bad in ([*lines[:-1], lines[-1] + "!"], [lines[0], lines[2], lines[1], *lines[3:]],
                    [*lines[:-1], lines[-2]], lines[:-1], [lines[0], lines[1].replace("мэра", "ну"), *lines[2:]]):
            path = Mock()
            path.open.return_value = io.StringIO("\n".join(bad))
            with self.assertRaises(ValueError):
                lesson.archive(path)

    def test_new_readings_need_exact_stimuli_but_may_disagree(self):
        new = self.control.replace(self.cards[0].control, "неясно")
        result = lesson.compare(self.cards, io.StringIO(new), io.StringIO(self.taught))
        self.assertIn("\tнеясно\t" + self.cards[0].taught, result)
        rows = self.taught.splitlines()
        for bad in (rows[:-1], [*rows, rows[-1]], [*rows[:-1], rows[-2]],
                    [rows[0], rows[2], rows[1], *rows[3:]],
                    [rows[0], rows[1].replace(self.cards[0].phrase, "а но."), *rows[2:]],
                    [rows[0], rows[1].replace(self.cards[0].taught, ""), *rows[2:]]):
            with self.assertRaises(ValueError):
                lesson.compare(self.cards, io.StringIO(self.control), io.StringIO("\n".join(bad)))
        with self.assertRaises(ValueError):
            lesson.compare(self.cards, io.StringIO(self.control + self.control), io.StringIO(self.taught))

    def test_blind_inputs_hide_answers_and_share_lexicon(self):
        forms, lex, control, taught = [lesson.blind(self.cards, key) for key in lesson.FILES]
        self.assertEqual(taught, control + "\n" + lesson.lesson() + "\n")
        self.assertNotIn("продолжение", control)
        self.assertEqual(len(lex.splitlines()), 27)
        self.assertIn("но\tспать\n", lex)
        self.assertIn("мэра\tсказка\n", lex)
        self.assertIn("лэм\tна тему\n", lex)
        self.assertTrue(all(row.endswith("\t") for row in forms.splitlines()[1:]))
        self.assertFalse(any("но" in c.phrase.split() for c in self.cards))
        for card in self.cards:
            for answer in card[2:]:
                self.assertNotIn(answer, forms + lex + control + taught)

    def test_no_repetition_across_boundaries_or_from_unrelated_tokens(self):
        stock = lesson.base.inventory()
        for text in ("и ки на ки.", "и ми тэ ми эт.", "и ми тэ и ми эт.", "а ролу но.",
                     "и ки. ки.", "и ки эм?", "а ри лу тоу эм?", "ну ну.", "и ло ло.", "и ки лу пи."):
            self.assertEqual(list(lesson.repetitions(text, stock)), [], text)
        for text in ("а но но.", "а но лэ но.", "и но лу но.", "у но ло но."):
            self.assertEqual(list(lesson.repetitions(text, stock)), ["но"])

    def test_transfer_cost_and_posthoc_judgments(self):
        targets, scenes = lesson.targets_and_scenes(self.cards)
        self.assertEqual(Counter(targets.values()), Counter(("пи", "ки", "ми", "мит", "ри", "ри")))
        self.assertEqual({scenes[t] for t in targets if t in scenes}, {"007Б", "009А", "098А"})
        marks = lesson.grades(targets)
        self.assertEqual(Counter(m[0] for m in marks.values()), Counter({"неясно": 5, "сдвиг": 1}))
        self.assertEqual(Counter(m[1] for m in marks.values()), Counter({"явно": 5, "близко": 1}))
        near, = (t for t in marks if marks[t][1] == "близко")
        self.assertEqual(scenes[near], "098А")
        moon, = (c for c in self.cards if scenes.get(c.phrase) == "094Б")
        self.assertEqual(moon.control, moon.taught)
        self.assertNotIn(moon.phrase, marks)
        self.assertEqual(len(lesson.lesson()), 298)
        self.assertEqual(lesson.cost(lesson.examples()), (10, 11, 19))
        self.assertEqual(lesson.cost(c.phrase for c in self.cards), (150, 170, 310))
        self.assertEqual(lesson.cost(targets), (26, 28, 50))
        self.assertEqual(lesson.cost(targets.values()), (6, 6, 13))
        intruder = self.cards[0]._replace(phrase="а но но.")
        with self.assertRaises(ValueError):
            lesson.targets_and_scenes([*self.cards, intruder])

    def test_browser_distinguishes_continuation_from_another_occurrence(self):
        targets, _ = lesson.targets_and_scenes(self.cards)
        examples = lesson.examples()
        texts = examples + [c.phrase for c in self.cards]
        results = dict(zip(texts, grammar.inspect(texts), strict=True))
        self.assertEqual(results["и ми ми."]["status"], "outside")
        for text in targets.keys() - {"и ми ми."}:
            main = results[text]["signature"]["main"]
            self.assertEqual(main["continuing"], targets[text])
            self.assertIsNone(main["again"])
        for text in examples[:2]:
            self.assertEqual(results[text]["signature"]["main"]["continuing"], "но")
        for text in (examples[2], "и ролу ки.", "а мо ролу мит."):
            main = results[text]["signature"]["main"]
            self.assertEqual(main["again"], "ролу")
            self.assertIsNone(main["continuing"])


if __name__ == "__main__":
    unittest.main()
