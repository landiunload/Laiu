"""Проверка предъявленного материала и измерений. Смысл пересказа оценивается вручную."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import re
import unittest

import dialogue_practice as practice
from dialogue_release import TOKEN, costs, inventory
from expression_persons import _profile, CLEAR, PEOPLE
from preference_profiles import profile

ROOT = Path(__file__).resolve().parents[1] / "Корпус"


class StoryQuestion(unittest.TestCase):
    def test_blind_material(self):
        path = ROOT / "story-question.tsv"
        with path.open(encoding="utf-8-sig") as src:
            rows = list(practice.rows(src, practice.SINGLE))
        self.assertEqual(len(rows), 15)
        self.assertEqual([code for code, _, _ in rows],
                         sorted({sha256(form.encode()).hexdigest()[:16] for _, form, _ in rows}))
        stock = inventory()
        words = {w for _, text, _ in rows for w in TOKEN.findall(text) if w.isalpha()}
        self.assertEqual(len(words), 23)
        self.assertEqual(words - stock.keys(), {"мэра", "лэм"})
        lex = ["Слово\tЗначение", *(w + "\t" + (stock[w]["d"] if w in stock else practice.TRIALS[w])
                                      for w in sorted(words))]
        prompt = [practice.SINGLE, *(f"{k}\t{text}\t" for k, text, _ in rows)]
        self.assertEqual(sha256(("\n".join(lex)+"\n").encode()).hexdigest(),
                         "96ee9ed88d1e616cdf6e5b9e80d19fdb2834ef2a39f327f9ca64eb8a9c4fa112")
        self.assertEqual(sha256(("\n".join(prompt)+"\n").encode()).hexdigest(),
                         "3a7414ac72560f8b7807637abd55f87a65de648b9a4292b4f1399610af01ace5")
        self.assertEqual(sha256(path.read_text(encoding="utf-8-sig").encode()).hexdigest(),
                         "54015d29ca536440811be54d03c637bf812149f5be8f83523d0c60da08361ae5")
        note = (ROOT / "Как предложить сказку.md").read_text(encoding="utf-8-sig")
        examples = re.findall(r"^\| `([^`]+)` \| [^|]+ \| (\d+) \| (\d+) \|$", note, re.M)
        self.assertEqual(len(examples), 3)
        for text, beats, letters in examples:
            self.assertIn(text, {x for _, x, _ in rows})
            self.assertEqual(costs([TOKEN.findall(text)])[1:], (int(beats), int(letters)))
            self.assertEqual(profile(text).marked_joins, 3)

    def test_roles_and_length_loss(self):
        for clear, expected in ((False, 343), (True, 2197)):
            people = [CLEAR[p] if clear else p for p in PEOPLE]
            keys = {_profile(f"{h} ми тэ {t} мит мэра куа {r} лэм ну эт эм")
                    for h, t, r in product(people, repeat=3)}
            self.assertEqual(len(keys), expected)
