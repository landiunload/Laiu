"""Compare direct calendar replies, sending only the two turns to Lean."""
from itertools import product
import subprocess
import unittest

from test_input_talk import BUILT, LEAN, browser


class WeekDayLean(unittest.TestCase):
    @unittest.skipUnless((BUILT / "DialogueTrial.olean").is_file(), "Requires lake build Laiu.DialogueTrial")
    def test_motion_day(self):
        pairs = [(f"эмлу а {v} {t}", d) for v, t, d in product(
            ("ки", "ру", "роки", "пунат"), ("ло", "лэ", "лу"), ("тумло", "тумлэ", "тумлу"))]
        run = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../checks/week_day.lean"],
            cwd=LEAN, input="".join(f"{q}|{a}\n" for q, a in pairs), encoding="utf-8",
            stdout=subprocess.PIPE, timeout=90, check=True)
        readings = run.stdout.splitlines()
        self.assertEqual((len(readings), readings.count("-")), (36, 16))
        turns = [[f"{q}?\n{a}."] for q, a in pairs]
        for pair, words, actual in zip(pairs, readings, browser(turns), strict=True):
            expected = ["context", None] if words == "-" else ["ok", words + "."]
            self.assertEqual(actual[:2], expected, pair)

    def test_do_not_guess_the_question(self):
        # A conflicting day cannot silently select the other open prompt.
        turns = [[f"эмлу а ки лу? эмлу а {other}?\n{day}."]
                 for other, day in product(("ки лу", "ру ло", "роки"), ("тумло", "тумлэ", "тумлу"))]
        for turn, actual in zip(turns, browser(turns), strict=True):
            self.assertEqual(actual[:2], ["context", None], turn)
