"""An affirmative answer can say the same quality about two distinct nouns."""
from itertools import permutations
import re
import unittest

import concise
from test_core_standard import cuts, heard
from test_experience import S, Q
from test_input_echo import stock
from test_input_reply import BUILT, formal, speech, surface
from test_input_talk import browser

# Compare all ordered pairs in each theme, including unsafe boundaries.
SETS = [
    ("сим", ("ну", "ариам", "вакипо", "бонапо")),
    ("мэлуми", ("вумипо", "витупу", "пипу", "вэкупу")),
    ("момос", ("пува", "мипуло", "пулика", "вупису")),
    ("пувими", ("нэпу", "пувир", "ил", "пува")),
    ("мэбини", ("пипу", "вумипо", "витупу", "мувэр")),
]


def exchange(x, y, p):
    return f"{x} ри {p} эм?", f"ла. {x} {p} {y} {p}.", f"ла. {x} ри {p} на {y} ри {p}."


def inventory():
    for word, entry in stock().items():
        if entry["group"] == "Существительные" or entry.get("op") == "-ам":
            if word != "ну":
                yield exchange("ну", word, "сим")
            if word != "пува":
                yield exchange(word, "пува", "мэли")
        if entry["group"] == "Прилагательные":
            yield exchange("вумипо", "витупу", word)


def beats(text):
    return len(re.findall("[аиоуэ]", text))


class PairedQuality(unittest.TestCase):
    def compare(self, entries, expected):
        cases = [(q, short, False) for q, short, _ in entries]
        oracle = formal(cases)
        fragments = surface(cases)
        proposed = browser([[q + "\n" + full, True, True] for q, _, full in entries])
        replay = browser([[q + "\n" + short] for q, short, _ in entries])
        before = after = n = 0
        for triple, lean, actual, offer, restored in zip(
                entries, oracle, fragments, proposed, replay, strict=True):
            q, short, full = triple
            before += beats(q + full)
            self.assertEqual(actual, [lean, None, 0], triple)
            if lean is None:
                self.assertEqual(offer, ["ok", None, None, None], triple)
                self.assertNotEqual(restored[0], "ok", triple)
                after += beats(q + full)
            else:
                self.assertEqual(lean, full, triple)
                self.assertEqual(offer, ["ok", None, short[4:], full[4:]], triple)
                self.assertEqual(restored, ["ok", full[4:], None, None], triple)
                after += beats(q + short)
                n += 1
        self.assertEqual((len(entries), n, before, after), expected)
        self.assertEqual(before - after, 3 * n)

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.PairedQuality")
    def test_examples(self):
        self.compare([exchange(x, y, p) for p, nouns in SETS for x, y in permutations(nouns, 2)],
                     (60, 54, 1233, 1071))

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.PairedQuality")
    def test_recorded_exchanges(self):
        self.compare([exchange(x, y, p) for x, p, y, *_ in concise.QUALITY], (10, 10, 215, 185))

    @unittest.skipUnless(BUILT.is_file(), "Requires lake build Laiu.PairedQuality")
    def test_active_vocabulary(self):
        self.compare(list(inventory()), (2543, 1834, 42588, 37086))

    def test_other_readings(self):
        # The answer boundary after «ла» is still audible. Inside the second
        # sentence erase spaces and length, allowing one sound to be shared.
        words = stock()
        singles = {heard(w) for w in words}
        counts = (6304, 50437, 6, 1, 406, 1, 1, 957, 5, 462)
        for (x, p, y, *_), clip, count in zip(concise.QUALITY, concise.quality(), counts, strict=True):
            q, short, full = exchange(x, y, p)
            self.assertEqual((clip["ask"], clip["short"], clip["full"]), (q, short, full))
            joined = x + p + y + p
            self.assertNotIn(heard(joined), singles)
            readings = sorted(cuts(words, [joined], loss=True)[joined])
            self.assertEqual(len(readings), count)
            supported = []
            for start in range(0, len(readings), 8000):
                lines = ["ла. " + " ".join(seq) + "." for seq in readings[start:start + 8000]]
                for text, rows in zip(lines, speech([(q + "\n" + line,) for line in lines]), strict=True):
                    self.assertNotEqual(rows[-1][3], "group", text)
                    if rows[-1][0] == "ok":
                        supported.append((text, rows[-1][1]))
            self.assertEqual(supported, [(short, full[4:])])

    def test_context_and_address(self):
        q, short, full = exchange("ну", "ариам", "сим")
        valid = [(S + q + "\n" + Q + short, "group"),
                 (q + "\nла. арун, " + short[4:],), (q + "\n" + short[:-1] + ", арун.",)]
        for rows, expected in zip(speech(valid), [full[4:], "арун, " + full[4:], full[4:-1] + ", арун."],
                                  strict=True):
            self.assertEqual(rows[-2][:2], ["ok", "ну ри сим."])
            self.assertEqual(rows[-1][:2], ["ok", expected])
        for answer in (short, full):
            blocked = [(S + q + "\n" + S + answer, "group"),
                       (S + q + "\nRin → Mia: " + answer, "group"),
                       (S + "там ри сим эм?\n" + S + q + "\n" + Q + answer, "group"),
                       (q + "\n\n" + answer,), (q + "\n" + answer, False)]
            for case, rows in zip(blocked, speech(blocked), strict=True):
                self.assertEqual(rows[-1][1:3], [None, None], case)

    def test_unsafe_shortcuts(self):
        q, short, _ = exchange("ну", "ариам", "сим")
        cases = [(q, reply) for reply in (
            "ла. ну ариам сим.", "ла. ну на ариам сим.", "ла. ну сим ариам.",
            "ла. ну сим сим ариам.", "ла. ну сим ариам сиим.", "ла. ну сим ариам мэли.",
            "ла. ну сим ну сим.", "ла. ну сим арун сим.", "ла. ну сим, ариам сим.",
            "ли. ну сим ариам сим.", "ла, ну сим ариам сим.", "ну сим ариам сим.",
            "ла. ну сим ариам сим эм?", "ла. ну сим ариам сим бу.", "ла. ну сим ариам сим на ар сим.",
            "ла. ну сим ариам сим. ла.", "ла. ну ри сим на ариам ри сиим.",
            "ла. ну ри сим эла ариам ри сим.", "ла. ну ри ло сим на ариам ри сим.",
            "ла. ну ри сим на ариам ли ри сим.", "ла. ну ри сим на ну ри сим.",
            "ла. ну ри сим на ариам ри мэли.")]
        cases.extend((other, short) for other in (
            "там ри сим эм?", "ну ри мэли эм?", "ну ри сим лам?", "ну ли ри сим эм?",
            "ну ри ло сим эм?", "ну ри сим.", "ну ри сим эм? ну ри сим эм?", "пи ну эм?"))
        for x, y, p in (("ариам", "ну", "сим"), ("нэпу", "ил", "пувими")):
            prompt, brief, whole = exchange(x, y, p)
            cases.extend([(prompt, brief), (prompt, whole)])
        for pair, row in zip(cases, surface(cases), strict=True):
            self.assertEqual(row, [None, None, 0], pair)


if __name__ == "__main__":
    unittest.main()
