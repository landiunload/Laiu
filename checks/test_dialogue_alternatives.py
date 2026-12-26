import io
import unittest
from dataclasses import replace
from unittest.mock import Mock, patch

import dialogue_alternatives as study
import dialogue_practice as practice
import dialogue_release as base
import preference_grammar as grammar
from preference_profiles import profile


class DialogueAlternatives(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = study.read()
        cls.original, cls.cards = study.build(cls.table)
        cls.by_id = {p.number: p for p in cls.cards}
        results = grammar.inspect([item.text for item in cls.table.values()])
        cls.parses = {key: result["signature"] for key, result in zip(cls.table, results, strict=True)
                      if result["status"] == "ok"}

    def test_exact_sides_and_original_issues_stay_open(self):
        self.assertEqual((len(self.cards), len(self.table)), (17, 21))
        self.assertEqual({k for k, v in self.table.items() if v.mode == "карта"}, {"002Б", "028Б"})
        self.assertEqual({k for k, v in self.table.items() if v.mode == "контроль"},
                         {"018А", "059А", "059Б", "078А", "094Б", "097А", "100А", "100Б"})
        self.assertEqual({k for k, v in self.table.items() if v.mode == "выбор"}, {"013Б", "038А"})
        stock = base.inventory()
        for old, new in zip(self.original, self.cards, strict=True):
            self.assertEqual(replace(new, a=old.a, b=old.b), old)
            for side, before, after in (("А", old.a, new.a), ("Б", old.b, new.b)):
                self.assertEqual(before != after, side in old.pending)
                self.assertFalse(base._outside(after, stock))
        self.assertEqual(base.fingerprint(self.original), study.BASELINE)

    def test_bad_rows_scope_and_stale_baseline(self):
        text = study.DOCUMENT.read_text(encoding="utf-8-sig")
        row = next(s for s in text.splitlines() if s.startswith("| 059А "))
        for bad in (text + "\n" + row, text.replace("контроль |", "канон |", 1),
                    text.replace(self.table["059А"].limit, "—")):
            with self.assertRaises(ValueError):
                study.read(bad)
        with self.assertRaises(ValueError):
            study.build({key: v for key, v in self.table.items() if key != "059А"})
        with self.assertRaises(ValueError):
            study.build({**self.table, "001А": self.table["059А"]})
        for key, changes in (("059А", dict(text="и тал вэл а эм?")),
                             ("038А", dict(text="эмас а пи?")), ("013Б", dict(mode="часть"))):
            with self.assertRaises(ValueError):
                study.build({**self.table, key: replace(self.table[key], **changes)})
        with patch.object(study, "BASELINE", "invalid"):
            with self.assertRaises(ValueError):
                study.build(self.table)

    def test_role_reversal_and_permission_are_specific_to_movement(self):
        offer, permission = self.parses["059А"], self.parses["059Б"]
        self.assertEqual((offer["kind"], permission["kind"], permission["preface"]),
                         ("question", "statement", "ла"))
        for result, actor, goal in ((offer, "и", "а"), (permission, "а", "и")):
            main, child = result["main"], result["child"]
            self.assertEqual((main["who"], main["verb"]), (actor, "тал"))
            self.assertTrue(child["shared"])
            self.assertEqual((child["who"], child["verb"], child["role"]),
                             (actor, "ру", ["goal", goal, None]))
        card = self.by_id[59]
        self.assertEqual(base.polar(card.a, card.b), card.b.split(". ", 1)[1])
        self.assertIsNone(base.polar(card.a, card.b, intact=False))
        self.assertIsNone(base.polar(card.a + " " + card.a, card.b))
        move = self.parses["097А"]["main"]
        self.assertEqual((move["who"], move["directive"], move["verb"], move["role"]),
                         ("а", "мо", "ру", ["goal", "и", None]))
        self.assertIsNone(base.polar(self.by_id[97].a, self.by_id[97].b))

    def test_lost_distinctions_are_visible_in_actual_browser_parses(self):
        self.assertEqual(self.parses["007А"]["main"]["time"], "лэ")
        for key in ("009А", "098А"):
            clause = self.parses[key]["main"]
            self.assertEqual((clause["continuing"], clause["role"]), ("ри", ["location", "тоу", None]))
            self.assertIsNone(clause["moment"])
        self.assertEqual(self.parses["018А"]["main"]["object"], "ликал")
        self.assertEqual(self.parses["029А"]["child"]["who"], "и")
        self.assertEqual(self.parses["047А"]["main"]["again"], "ролу")
        when, night = self.parses["068А"], self.parses["068Б"]
        self.assertEqual((when["kind"], when["gap"]), ("open", "when"))
        self.assertIsNone(night["preface"])
        self.assertEqual((night["main"]["time"], night["main"]["moment"]), ("лу", "нуу"))
        mutual = self.parses["078А"]
        self.assertEqual((mutual["kind"], mutual["main"]["who"], mutual["main"]["link"]),
                         ("question", "ила", "наа"))
        self.assertIsNone(self.parses["089А"]["main"]["role"])
        moon = self.parses["094Б"]
        self.assertEqual((moon["kind"], moon["main"]["verb"], moon["child"]["verb"],
                          moon["child"]["object"]), ("question", "мит", "пи", "ну"))
        first, second = self.parses["100А"], self.parses["100Б"]
        self.assertEqual(first["address"], "арун")
        self.assertEqual({**first, "address": None}, second)
        self.assertEqual((first["main"]["verb"], first["child"]["who"], first["child"]["object"]),
                         ("мэу", "а", "нори"))

    def test_individual_sentences_are_not_a_full_turn(self):
        self.assertEqual(set(self.table) - self.parses.keys(), {"002Б", "013Б", "028Б", "038А", "094А"})
        counts, details = grammar.assess(study.sentences(self.table))
        self.assertEqual((counts["presentations"], counts["paths"], counts["covered_lexically_multiple"]),
                         (28, 142, 21))
        self.assertEqual((counts["path_ok"], counts["path_check"], counts["path_outside"]), (28, 1, 113))
        self.assertTrue(all(d[-1] == [d[3]] for d in details))
        near = self.table["068Б"].text.replace("нуу.", "ну у.")
        self.assertIn(near, grammar.alternatives(self.table["068Б"].text, set(base.inventory())))
        self.assertEqual(grammar.inspect([near])[0]["status"], "check")
        for deck, costs, joins, covered in ((self.original, (155, 198, 376), 28, 13),
                                            (self.cards, (178, 219, 402), 22, 26)):
            texts = [t for pair in deck for t in (pair.a, pair.b)]
            self.assertEqual(practice.costs(deck), costs)
            self.assertEqual(sum(profile(t).marked_joins for t in texts), joins)
            self.assertEqual(sum(r["status"] == "ok" for r in grammar.inspect(texts)), covered)

    def test_blind_replay_requires_original_text_and_both_readings(self):
        one, two, lex = (practice.blind(self.cards, k) for k in ("alone", "pairs", "lex"))
        self.assertEqual([len(s.splitlines()) for s in (one, two, lex)], [35, 18, 55])
        self.assertNotIn("Обнять", one + two + lex)
        self.assertNotIn("059А", one + two + lex)
        alone = one.replace("\t\n", "\tнеясно\n") + "неясно"
        joint = two.replace("\t\t", "\tпервый\tвторой")
        result = practice.collect(self.cards, io.StringIO(alone), io.StringIO(joint))
        self.assertEqual(len(result.splitlines()), 35)
        self.assertEqual(result.count("\tнеясно\tпервый"), 17)
        self.assertEqual(result.count("\tнеясно\tвторой"), 17)
        for a, b in ((one, joint), (alone, two), (alone, joint.rsplit("\n", 1)[0]),
                     (alone, joint.replace("\tпервый", "\t\tпервый")),
                     (alone.replace(self.by_id[59].a, self.by_id[59].b), joint),
                     (alone, joint.replace(self.by_id[59].a, self.by_id[59].b))):
            with self.assertRaises(ValueError):
                practice.collect(self.cards, io.StringIO(a), io.StringIO(b))

    def test_archive_preserves_actual_answers_and_turn_pairings(self):
        readings = study.archive(self.cards)
        same = {key for key, (one, two) in readings.items() if one == two}
        self.assertEqual((len(readings), len(same), len(same & self.table.keys())), (34, 11, 6))
        for key in ("007Б", "009А", "098А"):
            self.assertTrue(all("неясн" in text.lower() or "не понимаю" in text.lower()
                                for text in readings[key]))
        rows = study.ARCHIVE.read_text(encoding="utf-8-sig").splitlines()
        for bad in (rows[:-1], [*rows, rows[-1]], [*rows[:-1], rows[1]],
                    [*rows[:-1], rows[-1] + "!"], [rows[0], rows[1] + "?", *rows[2:]]):
            path = Mock()
            path.open.return_value = io.StringIO("\n".join(bad))
            with self.assertRaises(ValueError):
                study.archive(self.cards, path)
        changed = [replace(self.cards[0], a="а пи ну эм?"), *self.cards[1:]]
        with self.assertRaises(ValueError):
            study.archive(changed)


if __name__ == "__main__":
    unittest.main()
