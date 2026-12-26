"""Сверка записей опыта со словарём, корпусом и звуковой моделью."""
from collections import defaultdict
from itertools import product
import re
import unittest

from expression_persons import _profile
from pud_laiu import ROOT, build, glossary, reviews
from sense_frequency import VOWELS, inventory


class ModalChoice(unittest.TestCase):
    def test_pud_evidence(self):
        # Для новых переводов сохраняется именно первоначальная точка сравнения.
        checks = {
            63: ("n01026016", "тукин ло ка куболумам", "ядро"),
            66: ("n01027041", "тим ло тэ эмри эли ирам му ас туран", "потеря"),
            268: ("n01109012", "лип минок лэпо икими уким", "риск"),
        }
        seen = set()
        for card, _, result, _ in reviews(build()):
            if card.position in checks:
                sid, fragment, verdict = checks[card.position]
                self.assertEqual((card.sid, result), (sid, verdict))
                self.assertIn(fragment, card.form)
                seen.add(card.position)
        self.assertEqual(seen, set(checks))

    def test_cost_of_complete_lines(self):
        stock, terms = inventory(), glossary()
        self.assertTrue({"тукин", "кэнис"} <= terms.keys() - stock.keys())
        self.assertTrue({"ми", "лип", "тал", "эли"} <= stock.keys())
        note = (ROOT / "Корпус" / "Возможность и выбор.md").read_text(encoding="utf-8")
        rows = 0
        for line in note.splitlines():
            if not re.search(r"\| \d+ \| \d+ \|$", line):
                continue
            _, _, turns, beats, letters, _ = line.split("|")
            words = re.findall("[а-яё]+", turns)
            self.assertTrue(words, line)
            self.assertFalse(set(words) - terms.keys() - stock.keys(), line)
            text = "".join(words)
            self.assertEqual((sum(c in VOWELS for c in text), len(text)),
                             (int(beats), int(letters)), line)
            rows += 1
        self.assertEqual(rows, 11)

    def test_wider_hearing_set(self):
        actions = ["ки", "ки ка куа тив", "кэ ил", "пи тив"]
        direct = {}
        modal = {}
        for who, action, inner in product(["и", "а"], actions, ["", "ли "]):
            plain = f"{who} {inner}{action} эм"
            direct[plain] = _profile(plain)
            for op, outer in product(["ми", "лип", "тал"], ["", "ли "]):
                text = f"{who} {outer}{op} {inner}{action} эм"
                modal[text] = _profile(text)
        self.assertEqual((len(modal), len(set(modal.values()))), (96, 96))
        groups = defaultdict(list)
        for text, key in (modal | direct).items():
            groups[key].append(text)
        self.assertEqual(len(groups), 110)
        self.assertEqual(sorted(g for g in groups.values() if len(g) > 1),
                         [[f"{p} лип пи тив эм", f"{p} ли пи тив эм"] for p in ["а", "и"]])
        clarified = [text.replace("лип ", "лип лэ ") if key in direct.values() else text
                     for text, key in modal.items()]
        self.assertEqual(len(set(map(_profile, clarified)) | set(direct.values())), 112)


if __name__ == "__main__":
    unittest.main()
