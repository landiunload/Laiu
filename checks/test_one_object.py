"""A single expressed object belongs to both actions in the framed source."""
from itertools import permutations, product
import re
import subprocess
import unittest

from test_core_standard import cuts, heard
from test_input_echo import ROOT, stock
from test_input_talk import browser

VERBS = ("пи", "би", "бис", "мил", "ро", "мэло")
EXAMPLES = (
    ("и", "пи", "би", "мэлуми вумипо"),
    ("о", "би", "бис", "мэли мон"),
    ("ила", "пи", "мил", "мэмуни там"),
    ("и", "би", "ро", "бусипо бэмусу"),
    ("и", "пи", "ро", "нибопо булуку"),
    ("ила", "ро", "мэло", "тив"),
    ("и", "пи", "би", "бинопо"),
    ("и", "пи", "мэло", "ну"),
)


def forms(actor, first, second, target):
    return f"{actor} тэ {first} на {second} эт {target}.", f"{actor} {first} {second} {target}."


def readings(samples):
    return browser([[text, True, True] for text in samples])


class OneObject(unittest.TestCase):
    def test_examples(self):
        full, short = zip(*(forms(*row) for row in EXAMPLES))
        for f, s, offer, restored in zip(full, short, readings(full), readings(short), strict=True):
            self.assertEqual(offer, ["ok", None, s, f], f)
            self.assertEqual(restored, ["ok", f, None, None], s)
            self.assertEqual(len(re.findall("[аиоуэ]", f)), len(re.findall("[аиоуэ]", s)) + 3)

    def test_repeated_object_is_a_separate_baseline(self):
        import concise

        # Known identity comes from the speaker. Never offer the shared
        # reading for separate mentions merely because they sound alike.
        def beats(text):
            return len(re.findall("[аиоуэ]", text))

        repeated = [f"{p} {a} {np} на {b} {np}." for p, a, b, np in EXAMPLES]
        totals = [0, 0, 0]
        for row, clip, text, reading in zip(EXAMPLES, concise.one_object(), repeated,
                                            readings(repeated), strict=True):
            self.assertEqual((clip["full"], clip["short"]), forms(*row))
            self.assertEqual(reading, ["ok", None, None, None], text)
            full, short = clip["costs"]
            totals[0] += full
            totals[1] += min(full, beats(text))
            totals[2] += short
        self.assertEqual(totals, [82, 80, 58])

    def test_refusals(self):
        # Repeated words may refer to two different cats. Never infer identity
        # from a second object or distribute a lone connector over two verbs.
        blocked = [
            "и пи вумипо на би вумипо.", "и пи вумипо на и би вумипо.",
            "и тэ пи эу би эт вумипо.", "и тэ пи эла би эт вумипо.",
            "и тэ пи на ли би эт мон.", "и тэ би ло на бис эт мэли мон.",
            "и тэ би на бис на мил эт мон.", "о би на бис мэли мон.",
            "и пи би а.", "и пи би.", "и пи пи мэлуми вумипо.",
            "и пи ли би мэлуми вумипо.", "и пи би мэлуми вумипо?",
            "и пи би мэлуми вумипо бу.", "и пи би мэлуми вумипо",
            "и пи би вумипо.", "и пи би витупу.", "и пи би ну.",
            "и пи би ир.", "и пи би ло мон.", "и пи би мон на ну.",
            "и тэ пи на би эт вумипо.", "и тэ пи на би эт витупу.",
        ]
        for text, row in zip(blocked, readings(blocked), strict=True):
            self.assertIsNone(row[1], text)
            self.assertIsNone(row[2], text)

    @unittest.skipUnless((ROOT / "Lean/.lake/build/lib/lean/Laiu/OneObject.olean").is_file(),
                         "Requires lake build Laiu.OneObject")
    def test_compare(self):
        actors = [w for w, d in stock().items() if d['group'] in ('Местоимения', 'Ясные формы')]
        objects = ['мон', 'вумипо', 'мэли мон', 'мэлуми вумипо', 'бусипо бэмусу',
                   'тив', 'папон', 'мэбини нэлопо']
        self.assertEqual(len(actors), 19)
        self.compare([forms(p, a, b, obj) for p, (a, b), obj in
                      product(actors, permutations(VERBS, 2), objects)], (4560, 2883, 48440, 39791))
        self.compare([forms('и', 'пи', 'би', w) for w, d in stock().items()
                      if d['group'] == 'Существительные'] +
                     [forms('о', 'би', 'бис', w + ' мон') for w, d in stock().items()
                      if d['group'] == 'Прилагательные'], (916, 659, 7748, 5771))

    def compare(self, pairs, expected):
        full, short = zip(*pairs)
        # Supply only the sound inventory and the short input. The original
        # words, meanings, verbs and role boundaries are not sent as hints.
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                                 "../checks/oneobject.lean"], cwd=ROOT / "Lean", timeout=150,
                                input=" ".join(stock()) + "\n" + "\n".join(s[:-1] for s in short) + "\n",
                                encoding="utf-8", capture_output=True, check=True)
        accepted = before = after = 0
        for line, f, s, rev, offer in zip(result.stdout.splitlines(), full, short,
                                          readings(short), readings(full), strict=True):
            if line == '-':
                self.assertIsNone(rev[1], s)
                self.assertEqual(offer, ["ok", None, None, None], f)
            else:
                self.assertEqual(line + '.', f)
                self.assertEqual(rev, ["ok", f, None, None], s)
                self.assertEqual(offer, ["ok", None, s, f], f)
                accepted += 1
            before += len(re.findall('[аэиоу]', f))
            after += len(re.findall('[аэиоу]', offer[2] or f))
        self.assertEqual((len(full), accepted, before, after), expected)

    def test_audible_boundaries(self):
        from test_input_reply import speech
        # Check all word divisions. When all length is lost, the pronoun
        # is still ambiguous exactly where it was in the unshortened frame.
        total = 0
        for row in EXAMPLES:
            s = forms(*row)[1]
            joined = s[:-1].replace(' ', '')
            lines = sorted(" ".join(t) + '.' for t in cuts(stock(), [joined], loss=True)[joined])
            total += len(lines)
            accepted = {text for text, turns in zip(lines, speech([(l,) for l in lines]), strict=True)
                        if turns[-1][0] == 'ok'}
            expected = {forms(w, *row[1:])[1] for w, d in stock().items()
                        if d['group'] == 'Местоимения' and heard(w) == heard(row[0])}
            self.assertEqual(accepted, expected)
        self.assertEqual(total, 3634)


if __name__ == "__main__":
    unittest.main()
