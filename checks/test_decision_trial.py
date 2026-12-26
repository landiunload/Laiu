"""Эксперимент с решением и доступом. Граница доказанного фрагмента фиксирована."""
import re
import unittest

from decision_trial import (
    ACCESS, BAN, BASE, DECLINE, DENIED, DIALOGUES, NO_ACCESS, PAST, PERMIT, QUERY,
    REJECT, SCENES, TICKET, UNRESOLVED, counts, decisions, facts, observation,
    parse, remaining, verify_lean,
)
from expression_persons import _profile
from pud_laiu import glossary
from sense_frequency import ROOT, VOWELS, inventory

BUILT = ROOT / "Lean/.lake/build/lib/lean/Laiu/DecisionTrial.olean"
NOTE = ROOT / "Корпус/Возможность и выбор.md"


class DecisionTrial(unittest.TestCase):
    def test_trial_dictionary_and_original_examples(self):
        terms, stock = glossary(), inventory()
        self.assertTrue({"пуриум", "бокул", "кэнис", "тукин"} <= terms.keys() - stock.keys())
        for s in [*facts(), *(x for x, _ in decisions())]:
            self.assertFalse(set(s.split()) - stock.keys() - terms.keys())
        parts = re.findall(r"^\| [^|]+ \| `([^`]+)` \| \d+ \| \d+ \|$",
                           NOTE.read_text(encoding="utf-8"), flags=re.M)
        self.assertEqual(len(parts), 4)
        self.assertEqual([parse(x).signature() for x in parts[:3]], [".001", ".010", ".100"])
        self.assertEqual(observation(parts[-1]), ("тив", "past", False))

    def test_scope_and_roles(self):
        take = parse("и тукин ло ка тэ а ки лу куа тив эт")
        refuse = parse("а тукин ло ка тэ а ли ки лу куа тив эт")
        self.assertEqual((take.maker, take.actor, take.signature()), ("и", "а", ".001"))
        self.assertEqual((refuse.maker, refuse.actor, refuse.signature()), ("а", "а", ".010"))
        self.assertEqual(parse(DECLINE).compatible_answers(), {False})
        self.assertEqual(parse(DENIED).compatible_answers(), {None, False})
        self.assertEqual(parse(UNRESOLVED).compatible_answers(), {None})
        self.assertEqual(UNRESOLVED.replace(" эм эт", " эт"), DENIED)
        self.assertEqual(parse(UNRESOLVED.replace(" эм эт", " эт эм")).signature(), "?110")
        self.assertEqual(parse(QUERY).signature(), "?001")
        self.assertIsNone(remaining([QUERY]))
        self.assertIsNone(remaining([take.render()], who="а"))
        self.assertIsNone(remaining(["и тукин ло ка тэ и ки лу куа тив эт"]))

    def test_mixed_and_clear(self):
        seen = set()
        for text, expected in decisions():
            self.assertEqual(parse(text), expected)
            self.assertEqual(parse(expected.render()), expected)
            self.assertEqual(parse(expected.render(True)), expected)
            seen.add(text)
        self.assertEqual(len(seen), 23104)
        self.assertEqual(counts(False), (10816, 3136, 171808, 326560))
        self.assertEqual(counts(True), (10816, 10816, 170144, 334880))
        self.assertEqual(_profile(DECLINE), _profile("и" + DECLINE))
        self.assertNotEqual(parse(DECLINE), parse("и" + DECLINE))

    def test_access_and_intention(self):
        self.assertEqual(len({tuple(s.items()) for s in SCENES}), 1152)
        self.assertEqual(remaining([]), set(range(1152)))
        self.assertEqual((sum(c in VOWELS for s in BASE for c in s),
                          sum(len(s.replace(" ", "")) for s in BASE)), (43, 90))
        initial = remaining(BASE)
        self.assertEqual(len(initial), 8)
        self.assertEqual({SCENES[i]["chosen"] for i in initial}, {False})
        self.assertEqual({SCENES[i]["wants"] for i in initial}, {True})
        self.assertEqual({SCENES[i]["route"] for i in initial}, {False, True})
        self.assertEqual(len(remaining([DENIED])), 768)
        self.assertEqual(len(remaining([UNRESOLVED])), 384)
        for extra, sizes in [(ACCESS, (7, 6, 4)), (NO_ACCESS, (5, 2, 4))]:
            either, physical, legal = (remaining((*BASE, extra), mode)
                                       for mode in (None, "route", "right"))
            self.assertEqual(tuple(map(len, (either, physical, legal))), sizes)
            self.assertEqual(either, physical | legal)
            self.assertEqual({SCENES[i]["route"] for i in legal}, {False, True})
            self.assertEqual({SCENES[i]["route"] for i in physical}, {extra == ACCESS})
        # Калитка не единственный путь, разрешение не гарантирует открытого прохода.
        for lines in [(PAST, TICKET, PERMIT), (ACCESS, BAN)]:
            candidates = remaining(lines, "route")
            self.assertEqual({SCENES[i]["gate"] for i in candidates}, {False, True})
        self.assertTrue(remaining([DECLINE, DENIED]))
        self.assertEqual(remaining([DECLINE, UNRESOLVED]), set())

    def test_no_guessing(self):
        for text in REJECT:
            self.assertIsNone(parse(text), text)
            self.assertIsNone(observation(text), text)
            self.assertIsNone(remaining([text]), text)
        self.assertEqual(remaining([ACCESS, NO_ACCESS]), set())
        self.assertEqual(remaining([PERMIT, BAN]), set())
        self.assertIsNone(remaining([PERMIT, "а тал лэ ки ин тив"]))
        self.assertIsNone(remaining([ACCESS], "unregistered"))

    @unittest.skipUnless(BUILT.is_file(), "Сначала lake build Laiu.DecisionTrial")
    def test_lean(self):
        self.assertEqual((len(REJECT), len(DIALOGUES)), (33, 25))
        self.assertEqual(verify_lean(), 23442)


if __name__ == "__main__":
    unittest.main()
