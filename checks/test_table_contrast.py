"""Regression cases for the two provisional names of a table."""
import unittest

import pud_laiu as pud
import pud_sounds as sound
import table_contrast as tables


class TableContrast(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.variants, cls.words = tables.stimuli()

    def test_only_the_name_changes(self):
        self.assertEqual(len(self.words), 2507)
        self.assertEqual(set(self.variants), {"тул", "сэпату"})
        short, long = self.variants["тул"], self.variants["сэпату"]
        self.assertEqual(len(short), 9)
        self.assertEqual(tuple(map(sum, zip(*map(tables.cost, short)))), (61, 140))
        self.assertEqual(tuple(map(sum, zip(*map(tables.cost, long)))), (79, 167))
        self.assertIn("пулэ ри ба тул.", short)
        self.assertIn("вом тулам ри ва.", short)
        self.assertIn("мэвату ри ни сэпату.", long)
        self.assertEqual(pud.inventory()["ни"]["d"], "ниже ориентира")
        for a, b in zip(short, long, strict=True):
            left, right = pud.tokenize(a)[0], pud.tokenize(b)[0]
            self.assertEqual([("тул", "сэпату")] if "тул" in left else [("тулам", "сэпатуам")],
                             [(x, y) for x, y in zip(left, right, strict=True) if x != y])
            self.assertEqual(tables.cost(b), tuple(x + y for x, y in zip(tables.cost(a), (2, 3))))
            self.assertTrue(set(left + right) <= self.words)
        self.assertEqual(tables.cost("ба тул."), (2, 5))
        self.assertEqual(tables.cost("эмбо пулэ ри? ба тул."), (7, 15))

    def test_boundaries_and_witnesses(self):
        for loss in (False, True):
            profile = sound._profile if loss else str
            cases, stress = tables.compare(self.variants, self.words, loss)
            self.assertEqual({w: len(hits) for w, hits in stress.items()},
                             {"тул": 378, "тулам": 77, "сэпату": 31, "сэпатуам": 65} if loss else
                             {"тул": 138, "тулам": 19, "сэпату": 2, "сэпатуам": 1})
            self.assertIn("тули", stress["тул"]["тул и"])
            self.assertEqual("тул эм" in stress["тул"], loss)
            self.assertEqual("ри сэпату" in stress["сэпату"], loss)
            if loss:
                self.assertIn("тул лэм", stress["тул"]["тул эм"])
                self.assertIn("рис сэпату", stress["сэпату"]["ри сэпату"])
            for name in self.variants:
                self.assertEqual(len(cases[name]), len(self.variants[name]))
                self.assertEqual([i for i, row in enumerate(cases[name]) if row], [5] if loss else [])
            for table, rows in stress.items():
                for pair, rivals in rows.items():
                    self.assertIn(table, pair.split())
                    for rival in rivals:
                        self.assertEqual(profile(pair.replace(" ", "")), profile(rival.replace(" ", "")))
                        self.assertNotEqual(list(map(profile, pair.split())), list(map(profile, rival.split())))
                        self.assertTrue(set(rival.split()) <= self.words)

    def test_letter_or_table(self):
        self.assertEqual(pud.glossary()["тулэ"], "письмо, послание")
        for loss in (False, True):
            forms = tables.dialogues(self.words, loss)
            self.assertEqual(forms["тул"][0], ["тул", "тулэ"] if loss else ["тул"])
            self.assertEqual(forms["тулэ"][0], ["тул", "тулэ"] if loss else ["тулэ"])
            self.assertEqual(forms["сэпату"][0], ["сэпату"])
            for name, (_, reply) in forms.items():
                self.assertEqual(reply, [name])
        self.assertEqual(tables.cost("то ри тул эм? ла, то ри тул."), (8, 18))
        self.assertEqual(tables.cost("то ри сэпату эм? ла."), (7, 14))

    def test_morphology_and_sound(self):
        for name in self.variants:
            for loss in (False, True):
                lex = sound.index(self.words, sound._profile if loss else str)
                self.assertIsNone(sound.segmentation(name, lex, loss))
                self.assertEqual(sound.segmentation(name + "ам", lex, loss), (name, "ам"))
            for table in (name, name + "ам"):
                self.assertTrue(sound.spellable(table))
                self.assertNotIn(sound.flat(table), sound.avoided())
        self.assertEqual(sound.neighbours("сэпату", self.words), set())
        self.assertIn("сул", sound.neighbours("тул", self.words))
