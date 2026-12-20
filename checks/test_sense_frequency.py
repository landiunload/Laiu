import re
import unittest

from frequency import load
from sense_frequency import (
    DIALOGUES,
    REPORT,
    Token,
    build,
    dialogues,
    inventory,
    matches,
    role,
    syllables,
    target_role,
    usage,
)


class Senses(unittest.TestCase):
    def test_inventory(self):
        stock = inventory()
        probes = {row["laiu"]: row for row in load()}
        turns = list(dialogues(DIALOGUES.read_text(encoding="utf-8-sig")))
        self.assertEqual(len(turns), 200)
        counts, roles, pairs = usage(turns)
        self.assertEqual(roles["ответ"] + roles["отрицание"], counts["ли"])
        self.assertEqual(roles["ответ"], 16)
        self.assertEqual(roles["отрицание"], 9)
        self.assertEqual(pairs["эмас", "а"], 8)
        self.assertEqual(
            [roles[k] for k in ("движение", "адресат", "без глагола")], [4, 4, 2]
        )
        self.assertNotIn(("ли", "и"), pairs)
        groups = build(stock, probes, counts, {})
        rows = {
            w: (hits, bg) for group in groups.values() for w, _, hits, bg, _, _ in group
        }
        self.assertEqual(rows.keys(), stock.keys())
        printed = re.findall(
            r"^> \| `([а-я]+)` \|", REPORT.read_text(encoding="utf8"), re.MULTILINE
        )
        self.assertCountEqual(printed, stock.keys())
        self.assertEqual(rows["ил"][0], 15)
        self.assertEqual(rows["илам"], (0, "—"))
        self.assertEqual(rows["милри"][1], "проверить")
        self.assertEqual(
            [syllables(w) for w in ("ии", "ила", "тоу", "ааму")], [1, 2, 2, 2]
        )

    def test_roles(self):
        a, b, p = usage([["ли", ",", "и", "ли", "ки"], ["и", "ри", "ло", "ка", "лик"]])
        self.assertEqual(
            (a["ли"], b["ответ"], b["отрицание"], b["переход"]), (2, 1, 1, 1)
        )
        self.assertNotIn(("ки", "и"), p)
        when = Token("when", "when", "ADV", "advmod", frozenset())
        self.assertTrue(role("луа", when, False, "advcl"))
        self.assertFalse(role("эмлу", when, True, "advcl"))
        self.assertTrue(role("эмлу", when, True, "root"))
        self.assertFalse(role("луа", when, True, "root"))
        cop = Token("is", "be", "AUX", "cop", frozenset())
        passive = Token("is", "be", "AUX", "aux:pass", frozenset())
        self.assertTrue(role("ри", cop, False))
        self.assertFalse(role("сэ", cop, False))
        self.assertTrue(role("сэ", passive, False))
        self.assertFalse(role("ри", passive, False))
        self.assertFalse(
            role("сум", Token("has", "have", "AUX", "aux", frozenset()), False)
        )

    def test_preposition_is_not_the_role(self):
        prep = Token("to", "to", "ADP", "case", frozenset(), 2, 1)
        obj = Token("home", "home", "NOUN", "obl", frozenset(), 3, 2)
        for word, pos, expected in [
            ("go", "VERB", "движение"),
            ("give", "VERB", "адресат"),
            ("access", "NOUN", None),
            ("lead", "VERB", None),
        ]:
            head = Token(word, word, pos, "root", frozenset(), 0, 3)
            self.assertEqual(target_role(prep, {2: obj, 3: head}), expected)

    def test_number(self):
        d = inventory()["ир"]
        t = Token("people", "person", "NOUN", "obj", frozenset({"Number=Plur"}))
        self.assertFalse(matches("ир", d, t, False))
        self.assertTrue(matches("ир", d, t, False, plural=True))
        self.assertFalse(
            matches(
                "ир", d, Token("person", "person", "NOUN", "obj", frozenset()), False
            )
        )

    def test_incomplete(self):
        with self.assertRaises(ValueError):
            list(dialogues(""))
        with self.assertRaises(ValueError):
            build(inventory(), {"unregistered": {}}, {}, {})
