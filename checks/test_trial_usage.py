"""Испытание словаря независимо от строк и пересказов PUD."""
import hashlib
from collections import Counter
import io
from pathlib import Path
import tempfile
import unittest

import pud_laiu as pud
import pud_sounds as sound
import trial_lexicon as lex
import trial_usage as use


class UsageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entries = lex.build()["entries"]
        cls.stock = pud.inventory()
        cls.rows = list(use.read_usage(cls.entries, cls.stock))
        cls.cards = [c for _, _, c, *_ in cls.rows if c]

    def test_minimal_pairs(self):
        examples = use.comparisons(self.entries, self.stock)
        self.assertEqual(len(examples), 10)
        forms = {s for _, a, b, _, _ in examples for s in (a, b)}
        self.assertEqual(len(forms), 17)
        self.assertFalse(forms & {c.form for c in self.cards})
        compared = {word for keys, *_ in examples for word in keys}
        self.assertEqual(len(compared), 15)
        self.assertEqual(len({w for w in compared if "held" in self.entries[w]["flags"]}), 10)
        for _, left, right, ru, en in examples:
            if left.endswith("вимок.") or right.endswith("вимок."):
                self.assertEqual((left, right), ("и пи ло вимок.", "и пи ло ринус."))
                self.assertLess(ru.index("вене"), ru.index("нерве"))
                self.assertLess(en.index("vein"), en.index("nerve"))
        self.assertEqual({s for s in forms if s.endswith(("мирэк.", "мурак."))},
                         {f"и мукос ло{ka} {item}." for ka in ("", " ка") for item in ("мирэк", "мурак")})
        self.assertTrue({"у ри лобат.", "у ри бэпор."} <= forms)
        self.assertFalse({"у лобат.", "у бэпор."} & forms)
        source = use.PAIRS.read_text(encoding="utf-8-sig")
        for old, new in (("мирэк мукос |", "вимок мукос |"), ("у ри лобат.", "у лобат."),
                         ("и мукос ло ка мирэк.", "и мукос ка ло мирэк."),
                         ("и пи ло вимок.", "и пи ло ринус."), ("вэвэл.", "вэвэлц.")):
            self.assertIn(old, source)
            with self.subTest(old=old), self.assertRaises(ValueError):
                use.comparisons(self.entries, self.stock, source.replace(old, new))

    def test_exact_coverage(self):
        missing = {w for w, e in self.entries.items() if "missing" in e["flags"]}
        self.assertEqual({w for w, *_ in self.rows}, missing)
        self.assertEqual(len(self.rows), 185)
        self.assertEqual(len(self.cards), 117)
        digest = hashlib.sha256(use.TABLE.read_text(encoding="utf-8").encode()).hexdigest()
        self.assertEqual(digest, "bd8e839d5e4fea11d31e87767e94e7e140dab96e3d7891e4ba85ab32dfb4905c")
        for w, source, card, meaning, note, line in self.rows:
            entry = self.entries[w]
            self.assertIn("trial" if card else "held", entry["flags"])
            self.assertNotIn("example", entry)
            expected = {"source": source, "note": note, "ref": f"Корпус/trial-usage.tsv:{line}"}
            if card:
                expected.update(text=card.form, meaning=meaning, result=entry["usage"]["result"])
            self.assertEqual(expected, entry["usage"])
        self.assertIn("counter", self.entries["пумэвэ"]["flags"])
        self.assertEqual(self.entries["пумэвэ"]["usage"]["result"], "потеря")
        self.assertNotIn("usage", lex.build(historical=True)["entries"]["пумэвэ"])

    def test_packets_reproduce_the_exact_prompts(self):
        cards = use.packets(self.rows)
        self.assertCountEqual([c for g in cards.values() for c in g], self.cards)
        hashes = {
            "A": "cf1e93fc75966381e502dbc8073f4b52ef59678deaa3e06015e1211ebe6b0418",
            "B": "4d45a2405fe449881303ef35277d692413dcca26786a1c4d731aeb98fad702ce",
            "C": "2b5141ca91ad65eec883f260e705ec707a097a902c79a9284789aa01833843e3",
        }
        for name, digest in hashes.items():
            text = use.guide(cards[name], self.entries, self.stock)
            self.assertEqual(hashlib.sha256(text.encode()).hexdigest(), digest)
        hints = use.hints(self.cards, self.entries, self.stock)
        self.assertIn("устало", hints["вэну"])
        self.assertNotIn("возраст", hints["вэну"])
        self.assertEqual(set(hints), {w for c in self.cards for w in c.words})
        blind = io.StringIO()
        pud.blind(self.cards, blind)
        self.assertEqual(blind.getvalue().count("\n"), 118)
        self.assertFalse(any(m in blind.getvalue() for _, _, c, m, *_ in self.rows if c))

    def test_every_reading_has_its_exact_form_and_glosses(self):
        digest = hashlib.sha256(use.BACK.read_text(encoding="utf-8").encode()).hexdigest()
        self.assertEqual(digest, "0dc6c1612222ae94bab3bfa58d0707453ba9d92e59c1cb5f99c61c3bcde8e1c5")
        deck = {c.sid: c for c in self.cards}
        reviews = list(pud.reviews(deck, use.BACK, require_all=True))
        self.assertEqual(Counter(r for _, _, r, _ in reviews), {"ядро": 82, "риск": 34, "потеря": 1})
        for card, _, result, _ in reviews:
            self.assertEqual(self.entries[card.sid]["usage"]["result"], result)
        altered = dict(deck)
        altered["вэну"] = pud.card(deck["вэну"].position, "вэну", deck["вэну"].form,
                                 {"вэну": "возраст"}, self.stock)
        with self.assertRaisesRegex(ValueError, "Нужен новый пересказ"):
            list(pud.reviews(altered, use.BACK, require_all=True))

    def test_reject_malformed_or_withdrawn_trials(self):
        head = use.HEADER.replace(" ", "\t") + "\n"
        valid = "вэну TALK проба о_мит_ло_вэну. Перевод Пометка"
        for row in (valid + "\n" + valid, valid.replace("TALK", "PUD"),
                    valid.replace("проба", "отложить"), valid.replace("_вэну", ""),
                    valid.replace("вэну.", "вэну._и_ки."), valid.replace("вэну.", "вэну"),
                    valid.replace("Пометка", "-"), valid.replace("Перевод", "-")):
            with self.subTest(row=row), tempfile.TemporaryDirectory() as work:
                path = Path(work) / "usage.tsv"
                path.write_text(head + row.replace(" ", "\t").replace("_", " ") + "\n", encoding="utf-8")
                with self.assertRaises(ValueError):
                    list(use.read_usage(self.entries, self.stock, path))

    def test_forms_and_seams(self):
        avoided = sound.avoided()
        for c in self.cards:
            for run in sound.groups(c.form):
                for i, word in enumerate(run):
                    self.assertTrue(sound.spellable(word), word)
                    for n in range(1, min(4, len(run) - i) + 1):
                        self.assertNotIn(sound.flat("".join(run[i:i+n])), avoided, c.sid)
