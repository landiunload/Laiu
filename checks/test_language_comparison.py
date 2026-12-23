"""Pin the hand-checked source examples and the scope of the comparison."""
import hashlib
import unittest
import unicodedata

import language_comparison as c


class Comparison(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = c.SOURCE.read_text(encoding="utf-8-sig")
        cls.data = c.series(cls.text)

    def test_examples(self):
        forms = "\n".join(f for items in self.data.values() for f in items)
        self.assertEqual(hashlib.sha256(forms.encode()).hexdigest(),
                         "c715a13105bd5a1564b16821ce29c5cd7f0b0e9227e39a52a3e121c2ddb65d74")
        for lang in c.LANGUAGES:
            self.assertEqual(len(self.data[lang]), 3)
        self.assertEqual(list(map(c.signs, self.data["New Ithkuil"])), [23, 24, 24, 24, 24, 24])
        self.assertEqual(list(map(c.signs, self.data["Laiu-N"])), [21, 32, 32, 43, 22, 25])
        with self.assertRaises(ValueError):
            c.syllables("New Ithkuil", self.data["New Ithkuil"][0])

    def test_totals_and_context(self):
        rows = list(c.summaries(self.data))
        self.assertEqual(len(rows), 5)
        for row in rows:
            self.assertIn(row, self.text.splitlines())
        self.assertEqual(c.syllables("Lojban", ".au mi sipna"), 4)
        self.assertEqual(c.signs(".au mi sipna"), c.letters(".au mi sipna") + 1)
        for prompt, beats, length in [(c.PROMPT, 13, 32), (c.WALK, 11, 26), (c.REQUEST, 7, 19)]:
            self.assertIn(prompt, self.text)
            self.assertEqual((c.syllables("Русский", prompt), c.signs(prompt)), (beats, length))

    def test_loss_only_in_a_fixed_domain(self):
        pairs = c.variants(self.data)
        self.assertEqual(len(pairs), 14)
        for words, distinct, letters, beats in zip(zip(*pairs), (3, 14), (83, 94), (61, 57), strict=True):
            self.assertEqual(len(set(words)), 14)
            self.assertEqual(len(set(map(c._profile, words))), distinct)
            self.assertEqual(sum(map(c.letters, words)), letters)
            self.assertEqual(sum(ch in c.VOWELS for w in words for ch in w), beats)

    def test_sheet(self):
        for forms in self.data.values():
            rows = list(c.blind(forms))
            self.assertEqual(rows[0], "code\tform\treading")
            self.assertEqual({row.split("\t")[1] for row in rows[1:]}, set(forms))
            self.assertTrue(all(row.count("\t") == 2 and row.endswith("\t") for row in rows[1:]))
        with self.assertRaises(ValueError):
            list(c.blind(["и пи а"] * 2))

    def test_malformed(self):
        for bad in [self.text.replace("и мил а", "и мил нэпу", 1),
                    self.text.replace("| A1 |", "| A2 |"),
                    self.text.replace("`I see you`", "I see you"),
                    unicodedata.normalize("NFD", self.text)]:
            with self.assertRaises(ValueError):
                c.series(bad)


if __name__ == "__main__":
    unittest.main()
