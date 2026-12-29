"""Two reciprocal predicates share one audible «наа», never a new participant."""
from itertools import permutations, product
import re
import unittest

from test_core_standard import cuts, heard
from test_input_brief import BUILT, lean_readings, run
from test_input_reply import phrase, speech
from test_input_talk import browser
from test_input_echo import stock


VERBS = ("пи", "би", "бис", "мил")
TIMES = ("", "ло", "лэ", "лу")


def pairs():
    for (a, b), t, u in product(permutations(VERBS, 2), TIMES, TIMES):
        yield phrase("ила", a, t, b, u, "наа"), phrase("ила", a, t, "наа на", b, u, "наа")


class Mutual(unittest.TestCase):
    def test_examples(self):
        examples = [
            ("ила пи би наа.", "ила пи наа на би наа."),
            ("арун, ила бис мил наа!", "арун, ила бис наа на мил наа!"),
            ("ила би ло пи лу наа.", "ила би ло наа на пи лу наа."),
            ("ила би бис наа.", "ила би наа на бис наа."),
            ("ила пи ло би наа, вимун!", "ила пи ло наа на би наа, вимун!"),
            ("ила пи лу би лу наа.", "ила пи лу наа на би лу наа."),
            ("ила бис ло би лу наа.", "ила бис ло наа на би лу наа."),
            ("ила пи лэ бис наа.", "ила пи лэ наа на бис наа."),
        ]
        for mode in (False, True):
            results = browser([[full, mode, True] for _, full in examples])
            for (short, full), row in zip(examples, results, strict=True):
                self.assertEqual(row, ["ok", None, short, full], full)
        self.assertEqual([sum(len(re.findall("[аиоуэ]", pair[i])) for pair in examples)
                          for i in (0, 1)], [60, 84])

    def test_boundaries(self):
        blocked = [
            "ила пи би на.", "ила пи би наа?", "ила пи би наа эм?", "ила пи би наа бу.",
            "ила пи би сии.", "ила пи би а.", "и пи би наа.", "ии пи би наа.",
            "ила пи пи наа.", "ила пи би бис наа.", "ила пи ли би наа.", "ила ли пи би наа.",
            "ила пи мо би наа.", "ила пи на би наа.", "ила пи эу би наа.", "ила пи эла би наа.",
            "ила пи наа эу би наа.", "ила пи наа на ила би наа.", "ила пи наа на а би и.",
            "ила тэ пи би эт наа.", "о би на бис мэли мон.", "ила пи ка би наа.",
            "ила мил бис наа.", "ила пи лэ мил наа.", "ила пи би лэ наа.", "ила пи мил ло наа.",
            "ила пи би наа на а ки.", "ила пи би на а ки.", "ила пи би наа и ки.",
        ]
        for text, (read, offers) in zip(blocked, run([[s] for s in blocked]), strict=True):
            self.assertIsNone(read, text)
            self.assertEqual(offers, [], text)

    def test_dialogue(self):
        full = "Mia → Lia: ила пи наа на би наа."
        short = "Mia → Lia: ила пи би наа."
        following = ["Lia → Mia: мали.", "Lia → Mia: ила мил наа.", "Rin → Lia: и би а.",
                     "Lia → Mia: эмлу ила пи наа?", "Lia → Mia: наа.", "Lia → Mia: на."]
        scenes = [(first + "\n" + next_turn, "group") for next_turn in following for first in (full, short)]
        rows = speech(scenes)
        for (text, _), original, replay in zip(scenes[::2], rows[::2], rows[1::2], strict=True):
            self.assertEqual(original[0][:3], ["ok", None, "ила пи би наа."], text)
            self.assertEqual(replay[0][:2], ["ok", "ила пи наа на би наа."], text)
            self.assertEqual(original[1:], replay[1:], text)

    @unittest.skipUnless((BUILT / "MutualActions.olean").is_file(), "Requires lake build Laiu.MutualActions")
    def test_matrix(self):
        short, full = zip(*pairs())
        self.assertEqual(len(short), 192)
        expected = lean_readings(short)
        self.assertEqual(sum(bool(x) for x in expected), 81)
        brief = run([[s + "."] for s in short])
        replies = browser([[s + ".", True, True] for s in full])
        before = after = 0
        for s, f, reading, (direct, _), row in zip(short, full, expected, brief, replies, strict=True):
            before += len(re.findall("[аиоуэ]", f))
            after += len(re.findall("[аиоуэ]", row[2] or f))
            self.assertEqual(direct and direct["restored"], reading and reading + ".", s)
            if reading:
                self.assertEqual(reading, f)
                self.assertEqual(row, ["ok", None, s + ".", f + "."], f)
            else:
                self.assertEqual(row, ["ok", None, None, None], f)
        self.assertEqual((before, after), (2016, 1773))

    def test_competing_words(self):
        accepted = {short for (short, _), (reading, _) in
                    zip(pairs(), run([[s + "."] for s, _ in pairs()]), strict=True) if reading}
        self.assertEqual(len(accepted), 81)
        joined = [s.replace(" ", "") for s in accepted]
        self.assertEqual(len(set(map(heard, joined))), len(accepted))
        # Retain actual Atlas spellings. Losing duration allows a word boundary
        # to reuse one sound, including the final «наа» becoming «на».
        forms = cuts(stock(), joined, loss=True)
        alternatives = sorted({" ".join(seq) for readings in forms.values() for seq in readings} - accepted)
        self.assertIn("ила пи би на", alternatives)
        self.assertEqual(len(alternatives), 30695)
        for s, rows in zip(alternatives, speech([(s + ".",) for s in alternatives]), strict=True):
            self.assertNotEqual(rows[-1][0], "ok", s)

        # If the pause between speakers is lost, «наа. А мил и.» may
        # sound like «на а мил и» or «на мил и». Don't license a third action.
        joined_turns = [s.removesuffix("наа") + ending for s in sorted(accepted)
                        for ending in ("наа а мил и.", "на а мил и.", "на мил и.")]
        for s, rows in zip(joined_turns, speech([(s,) for s in joined_turns]), strict=True):
            self.assertNotEqual(rows[-1][0], "ok", s)


if __name__ == "__main__":
    unittest.main()
