"""Cross the two hidden facts and verify meaning before crediting shorter speech."""
from itertools import product
import re
import unittest

import object_hearing
from test_input_echo import stock
from test_input_talk import browser
import week


class Week(unittest.TestCase):
    def test_prompts(self):
        self.assertEqual(len(week.SCENES), 12)
        self.assertEqual({d for d, *_ in week.SCENES}, set(range(1, 8)))
        self.assertEqual(len({(a, b) for *_, a, b in week.SCENES}), 12)
        self.assertEqual({x for *_, a, b in week.SCENES for x in (a, b)}, week.SLOTS.keys())
        self.assertEqual(len(week.clips()), 91)
        self.assertLessEqual({w for phrase in week.clips() for w in re.findall("[а-я]+", phrase)}, stock().keys())
        situations = 0
        for day, ru, en, a, b in week.SCENES:
            self.assertTrue(ru and en)
            choices = [week.SLOTS[k]["rows"] for k in (a, b)]
            for lang in (0, 1):
                plans = {(x["meaning"][lang], y["meaning"][lang]) for x, y in product(*choices)}
                self.assertEqual(len(plans), len(choices[0]) * len(choices[1]))
            situations += len(plans)
        self.assertEqual(situations, 92)

    def test_expand_every_reply(self):
        pairs = [(slot["ask"], row) for slot in week.SLOTS.values() for row in slot["rows"]]
        self.assertEqual(len(pairs), 40)
        cases = [[q + "\n" + row[k]] for q, row in pairs for k in ("short", "full")]
        output = browser(cases)
        counts = [0, 0]
        for (q, row), short, full in zip(pairs, output[::2], output[1::2], strict=True):
            with self.subTest(q=q, answer=row["short"]):
                self.assertEqual(short[:2], ["ok", row["full"]])
                self.assertEqual(full[:2], ["ok", None])
                for i, key in enumerate(("full", "short")):
                    measured = len(re.findall("[аиоуэ]", q + row[key]))
                    self.assertEqual(row["beats"][i], measured)
                    counts[i] += measured
        self.assertEqual(counts, [372, 260])

    def test_keep_as(self):
        reader = object_hearing.Listener()
        pair = [object_hearing.Meaning("а", "пи", "лэ", False, who, "none") for who in ("и", "э")]
        for marked, i in product((False, True), range(2)):
            m = pair[i]
            text = " ".join(w for part in m.parts(marked=marked) for w in part)
            self.assertEqual(text + "?", week.CONTRAST[2 * marked + i])
            self.assertEqual(reader.readings(m.signal(marked=marked)), {m} if marked else set(pair))
