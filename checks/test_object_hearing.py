"""Independent counterexamples and regression on the published stimulus space."""
import unittest
from itertools import product

from expression_persons import _profile
import object_hearing as oh


class Hearing(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reader = oh.Listener()

    def hear(self, s):
        return self.reader.readings(_profile(s))

    def test_pass42_and_neutral(self):
        self.assertEqual(oh.baseline(), (285272, 213954, 7798, 4839, 432, 9984))
        self.assertEqual(oh.baseline(True, True, False), (53400, 40050, 2489, 1245, 74, 2000))
        self.assertEqual(oh.baseline(True, True), (213080, 159810, 8894, 3893, 222, 8000))

    def test_free_spelling(self):
        for scopes, expected in [(False, (40050, 2746, 903, 1767, 1633, 390)),
                                 (True, (159810, 9069, 2628, 6133, 5674, 1170))]:
            counts, _ = oh.compare(scopes)
            keys = ("meanings", "ambiguous", "single_time", "single_marker",
                    "single_boundary", "unresolved")
            self.assertEqual(tuple(counts[k] for k in keys), expected)
            self.assertEqual(counts["without_object"], counts["unresolved"])

    def test_unsignaled_breaks(self):
        # The listener is not told whether the pause follows the verb or the object.
        self.assertEqual({m.obj for m in self.hear("и та|э эм")}, {"а", "э"})
        self.assertEqual({m.obj for m in self.hear("и тим|эм")}, {"", "э"})
        self.assertEqual({m.obj for m in self.hear("и тим э|эм")}, {"э"})
        self.assertEqual({m.obj for m in self.hear("и бис ас а эм")}, {"а", "са"})
        self.assertEqual({m.obj for m in self.hear("и бис|а эм")}, {"а"})
        readings = self.hear("и бис а эм")
        self.assertEqual({(m.verb, m.obj) for m in readings},
                         {("би", "са"), ("бис", "а"), ("бис", "са")})
        for m in readings:
            self.assertEqual(self.reader.readings(m.signal(explicit=True)), {m})

    def test_all_breaks_in_minimal_pairs(self):
        for v, obj, t, f in product(("та", "би", "бис", "тим"), ("", "о", "у", "а", "са", "э"),
                                   oh.TIMES[1:], ("none", "subject", "action", "object")):
            if not oh.allowed("и", v, obj) or not obj and f == "object":
                continue
            m = oh.Meaning("и", v, t, False, obj, f)
            for e, marker in product(range(1 + (t == "лэ")), range(1 + bool(obj))):
                head, tail = m.parts(e, marker)
                for signal in (m.signal(e, marker), *oh.paused(head + tail)):
                    self.assertIn(m, self.reader.readings(signal), (m, signal))

    def test_valency(self):
        for phrase in ("бис эм", "и рис а эм", "а пи а эм",
                       "и бу би у бу эм", "и|би|а эм", "и би а"):
            self.assertFalse(self.hear(phrase), phrase)
        # Rejection of the written parse does not imply silence on the channel.
        for phrase in ("а бис эм", "и пи и эм", "и тим ас эм"):
            self.assertEqual({m.obj for m in self.hear(phrase)}, {"э"})
        self.assertTrue(self.hear("у бис у эм"))
        self.assertTrue(self.hear("и тим мэли ир эм"))
