"""Only fill the day in a compatible question; never replace the tense."""
from itertools import product
import unittest

from test_input_talk import browser


class DayReplies(unittest.TestCase):
    def test_calendar_and_tense(self):
        cases, expected = [], []
        for v, tense, day in product(("ки", "ру", "роки", "пунат"),
                                     ("ло", "лэ", "лу"), ("тумло", "тумлэ", "тумлу")):
            same_day = day == "тумлэ"
            compatible = same_day or day == "тум" + tense
            q = f"эмлу а {v} {tense}?"
            full = f"{day} и {v} {tense}."
            cases.append([q + "\n" + day + "."])
            expected.append(full if compatible else None)
        for q in ("эмлу а ки лу? эмлу а роки лу?", "эмкуа а ки лу?", "а ки лу эм?"):
            cases.append([q + "\nтумлу."])
            expected.append(None)
        for case, want, result in zip(cases, expected, browser(cases), strict=True):
            with self.subTest(case=case):
                self.assertEqual(result[1], want)
                if want:
                    self.assertEqual(result[0], "ok")
