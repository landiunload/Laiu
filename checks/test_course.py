"""6б · Verify lesson inputs, compare keys with independent derived forms."""
import re
import unittest

from course import BOOK, ROOT, Course, Exercise, lean_check, read_course

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu.olean"


class TestCourse(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = BOOK.read_text(encoding="utf-8-sig")
        cls.book = read_course(cls.text)

    def test_book(self):
        self.assertEqual(len(self.book.exercises), 32)
        self.assertTrue({"ирман", "нонки", "рунки", "мав"} <= self.book.words)
        self.assertEqual({e.label[:-1] for e in self.book.exercises}, set("123456789"))
        self.assertTrue({"мэу", "ки", "тиам", "нэм", "роки", "ааа"} <= self.book.words)

    def test_rejects_bad_spans_and_missing_keys(self):
        for text in (
            self.text.replace("`мали.`", "`малэ.`", 1),  # trial form
            self.text.replace("`мали.`", "мали.", 1),
            self.text.replace("`мали.`", "`мали.", 1),
            self.text.replace("`мали.`", "`мaли.`", 1),  # Latin a
            self.text.replace("**1б.**", "**1а.**", 1),
            self.text.replace("**7в.** 425", "425", 1),
            self.text + "\n**9в.** `и ки.` — Я иду.",
        ):
            with self.assertRaises(ValueError):
                read_course(text)

    @unittest.skipUnless(BUILT.is_file(), "Build Lean first (lake build)")
    def test_real_keys_and_new_inputs(self):
        # New examples rule out solving the exercise by label or source lookup.
        extra = [
            Exercise("а", "Запиши словами", "104", "катими оти"),
            Exercise("б", "Ответь полным предложением про сад", "эмкуа а ки лу?", "и ки лу куа тив."),
            Exercise("в", "Скажи «я боюсь» об этом событии", "а роки лу.", "и нэм тэ а роки лу эт."),
            Exercise("г", "Восстанови полную запись", "ила мо ки сок.", "ила мо ки куа сок."),
            Exercise("д", "Восстанови полную запись", "и ли рунки лу эм?", "и ли ролу ки лу эм?"),
            Exercise("е", "Восстанови полную запись", "ирман тивам", "ирам ин тивам"),
            Exercise("ж", "Восстанови полную запись", "ва мав мон", "ааму ва мон"),
        ]
        forms = self.book.forms | {e.answer for e in extra} | {e.source for e in extra[1:]}
        words = {w for form in forms for w in form.rstrip(".?").split()}
        lean_check(Course(forms, words, self.book.exercises + extra))

    @unittest.skipUnless(BUILT.is_file(), "Build Lean first (lake build)")
    def test_rejects_wrong_keys_and_forms_even_with_known_words(self):
        forms = {
            "и ки ти.", "и рунки.", "мав", "ирман там.", "ирман ну", "у нонки ло?",
            "и ал мав?", "и ми тэ ми эт?", "ва мав ну.", "у нонки тив.",
            "мон сул", "о мил мон сул эм?", "о мил мон сул ин там.", "ирам мил са сул.",
            "и ки лу ло.", "кити ви тиам", "и та тэ а ки лу.",
            "катим китим", "а пи ти эм.", "и ки?",
        }
        mistakes = {
            "3г": "а ки тив эм?", "3д": "у ролу ки ло.", "5г": "и ал.", "7д": "ирам эн там",
            "2б": "и ки.", "3в": "и ки куа тив.", "4б": "тив сули", "5б": "а ли лип ки.",
            "6б": "а му лу ил бу куа и.", "7в": "452", "9а": "и та тэ а ки лу эт эм?",
        }
        wrong = [
            Exercise(e.label, e.task, e.source, mistakes[e.label])
            for e in self.book.exercises if e.label in mistakes
        ]
        with self.assertRaises(ValueError) as caught:
            lean_check(Course(forms, self.book.words, wrong))
        log = str(caught.exception)
        for example in forms:
            self.assertIn(f'exampleOK "{example}"', log)
        for key in mistakes.values():
            self.assertRegex(log, rf'==\s*some\s+"{re.escape(key)}"')


if __name__ == "__main__":
    unittest.main()
