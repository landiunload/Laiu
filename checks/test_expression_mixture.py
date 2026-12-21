import unittest
from dataclasses import replace

from expression import costs, parse as prior
from expression_mixture import Feeling, Pair, matrix, objects, parse, profile, timing


class MixtureTest(unittest.TestCase):
    short = "и лэ мэу ааму на нэм ооу тэ а роки лу эт"
    full = "лэлэ и мэу лэ ааму тэ а роки лу эт на и нэм лэ ооу тэ а роки лу эт"
    event = prior("а роки лу")
    hope = Feeling("и", "мэу", "лэ", degree="ааму", target=event)
    fear = Feeling("и", "нэм", "лэ", degree="ооу", target=event)

    def test_explicit_and_compact(self):
        pair = Pair("лэлэ", self.hope, self.fear)
        self.assertEqual(parse(self.full), pair)
        self.assertEqual(parse(self.short), pair)
        self.assertEqual(parse(self.short.replace(" лэ ", " лэлэ ")), pair)
        self.assertEqual((pair.full(), pair.short()), (self.full, self.short))
        self.assertEqual((costs(self.full), costs(self.short)), ((28, 47), (18, 29)))
        ungraded = parse(self.short.replace(" ааму", "").replace(" ооу", ""))
        self.assertEqual(prior(ungraded.full()), prior(ungraded.short()))
        self.assertNotEqual(pair, ungraded)
        self.assertNotEqual(parse(self.short.replace(" ооу", "")), pair)
        self.assertNotEqual(parse(self.short.replace("ааму на нэм ооу", "ооу на нэм ааму")), pair)

    def test_change_does_not_assert_order_or_interpolate(self):
        for text in ("и нэм ло ааму на лэ ооу тэ а роки лу эт",
                     "а мэу лу ооу на ло ааму тэ и ли но ло эт"):
            pair = parse(text)
            self.assertEqual(pair.short(), text)
            self.assertEqual(prior(pair.full()), prior(text))
            self.assertIsNone(timing(pair, (1, 3), (2, 4)))
        long = parse("о нэм ло ааму на лэ ооу тэ а ки лу эт")
        self.assertEqual(long.left.who, "о")
        self.assertIsNone(long.short())

    def test_independent_observations(self):
        after = parse("оту тэ и нэм ло эт, и нэм ло")
        self.assertEqual(after.left, after.right)
        self.assertEqual(parse(after.full()), after)
        joint = parse(self.short)
        for a, b, order, overlap in [
                ((0, 3), (3, 5), True, False), ((1, 3), (2, 4), False, True),
                ((5, 6), (0, 2), False, False), ((0, 2), None, None, None)]:
            self.assertIs(timing(after, a, b), order)
            self.assertIs(timing(joint, a, b), overlap)
        for bad in ((-1, 2), (True, 4), (0, 0), (1,), ("a", "b")):
            with self.assertRaises(ValueError):
                timing(joint, None, bad)
        nested = "оту тэ о мэу ло ооу тэ и но лу эт эт, а нэм ло ааму тэ и ли но лу эт"
        self.assertEqual(parse(nested).full(), nested)

    def test_correction_and_scope(self):
        pair = parse(self.short)
        for kwargs in (dict(who="о"), dict(negative=True), dict(target=prior("а ли роки лу")),
                       dict(target=prior("о роки лу")), dict(target="у"), dict(target=None)):
            new = replace(self.fear, **kwargs)
            fixed = pair.correct(self.fear, new)
            self.assertEqual(fixed, Pair("лэлэ", self.hope, new))
            self.assertIsNone(fixed.short())
            self.assertEqual(parse(fixed.full()), fixed)
        for expected, value in ((self.hope, self.fear), (self.fear, replace(self.fear, time="ло"))):
            with self.assertRaises(ValueError):
                pair.correct(expected, value)
        mood = parse("и нэм лэ ааму эна и нэм лэ тэ а ли роки лу эт")
        self.assertIsNone(mood.left.target)
        self.assertEqual(mood.right.target, prior("а ли роки лу"))
        self.assertEqual(mood.link, "эна")
        self.assertIsNone(mood.short())
        self.assertNotEqual(mood, parse(mood.full().replace("эна", "на")))

    def test_nominal_target_and_loss(self):
        directed = "лэлэ и нэм лэ а ааму на о нэм лэ у ооу"
        marked = directed.replace("лэ а ", "лэ ас а ")
        bare = directed.replace("лэ а ", "лэ ")
        pair = parse(directed)
        self.assertEqual((pair.left.target, pair.right.target), ("а", "у"))
        self.assertEqual(pair, parse(marked))
        self.assertNotEqual(pair, parse(bare))
        self.assertEqual(profile(bare), profile(directed))
        self.assertNotEqual(profile(bare), profile(marked))
        self.assertIsNone(pair.short())
        self.assertEqual(objects(), ([19, 24, 34, 39, 39], 5))

    def test_matrix(self):
        self.assertEqual(matrix(), (3042, 18))

    def test_malformed_and_unsupported(self):
        for text in ("и мэу лэ а на и нэм лэ", "и нэм лэ и на а мэу лэ",
                     "и нэм лэ ас ааму на а нэм лэ", "оту тэ и нэм лу эт, о мэу ло",
                     "оту тэ и нэм ло эт и мэу ло", "лэлэ и мэу лэ на о нэм ло",
                     "и нэм ло ааму на ло ооу тэ а ки лу эт", "и мэу лэ на нэм лэ",
                     self.short.replace(" лэ ", " "), self.short.replace("на", "эна"),
                     self.short.replace("нэм", "мэу"), self.short.replace("ооу", "оу"),
                     self.short.replace(" лу", ""), self.short[:-3], self.short + " эт",
                     self.short.replace("тэ", "тэ тэ") + " эт",
                     self.short.replace("роки", "вэри"), self.short + " те" * 27):
            with self.subTest(text=text), self.assertRaises(ValueError):
                parse(text)


if __name__ == "__main__":
    unittest.main()
