import unittest

from expression import parse, say
from expression_persons import CLEAR, PEOPLE, matrix, normalize_word, person_word
from expression_trial import flat


class ExpressionPersonsTest(unittest.TestCase):
    def test_loss_across_both_positions(self):
        # Outer plurality and embedded politeness are independent.
        one = "и лэ мэу на нэм тэ а роки лу эт"
        many = "ии лэ мэу на нэм тэ ааа роки лу эт"
        self.assertNotEqual(parse(one), parse(many))
        self.assertEqual(flat(one), flat(many))
        for outer in ("ии", "имэ"):
            for inner in ("ааа", "авэ"):
                form = f"{outer} лэ мэу на нэм тэ {inner} роки лу эт"
                self.assertEqual(parse(form), parse(many))
                self.assertEqual(say(parse(form), True), many)
        self.assertNotEqual(flat(one), flat(form))

    def test_adaptive_choice(self):
        for who in PEOPLE:
            self.assertEqual(normalize_word(CLEAR[who]), who)
            self.assertEqual(person_word(who), who)
            self.assertEqual(person_word(who, loss=True), CLEAR[who])
            self.assertEqual(person_word(who, loss=True, alternatives=[who]), who)
        self.assertEqual(person_word("аа", loss=True, alternatives=["аа", "оо"]), "аа")
        self.assertEqual(person_word("аа", loss=True, alternatives=["аа", "ааа"]), "амэ")
        self.assertEqual(person_word("ааа", loss=True, alternatives=["аа", "ааа"]), "авэ")
        for alternatives in ([], ["а"], ["аа", "имяя"]):
            with self.assertRaises(ValueError):
                person_word("аа", loss=True, alternatives=alternatives)
        with self.assertRaises(ValueError):
            person_word("мы")

    def test_person_matrix(self):
        self.assertEqual(matrix(), (121680, 35280, 121680))
