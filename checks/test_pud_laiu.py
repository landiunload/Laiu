import hashlib
from io import StringIO
from pathlib import Path
import tempfile
import unittest

import pud_laiu as pud


class Pilot(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.terms = pud.glossary()
        cls.deck = pud.build()
        cls.pilot = list(cls.deck.values())[:20]

    def temp(self, text):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        path = Path(tmp.name) / "rows.tsv"
        path.write_text(text, encoding="utf-8")
        return path

    def test_archived_first_reading(self):
        rows = list(pud.reviews(self.deck))
        pilot = rows[:20]
        self.assertEqual([x[0] for x in pilot], self.pilot)
        self.assertEqual([c.position for c in self.pilot], list(pud.PILOT_POSITIONS))
        self.assertEqual([sum(r[2] == s for r in pilot) for s in ("ядро", "риск", "потеря")],
                         [11, 7, 2])
        archive = pud.REVIEWS.read_text(encoding="utf-8-sig").splitlines()[:21]
        digest = hashlib.sha256(("\n".join(archive) + "\n").encode()).hexdigest()
        self.assertEqual(digest, "8e3963fe678eba5a431e262c5eadfdef166ac28400148f3e065a87a4c3b66a05")

    def test_cost(self):
        self.assertEqual(sum(c.labels for c in self.pilot), 36)
        self.assertEqual(sum(c.beats for c in self.pilot), 673)
        self.assertEqual(sum(len(c.words) for c in self.pilot), 421)
        self.assertEqual(sum(pud.written_counts(c.form)["orthographic_codepoints_nonspace"]
                             for c in self.pilot), 1779)
        self.assertEqual(self.pilot[2].beats, 27)

    def test_invalid_or_stale(self):
        source = pud.FORMS.read_text(encoding="utf-8-sig")
        for a, b in [("51\t", "3\t"), ("n01001011", "n01022016"), ("мури", "мурипапа"),
                     ("‹USD›", "USD"), ("‹USD›", "‹подсказка›"), ("‹USD›", "‹USD"),
                     ("си ‹Obama›", "си‹Obama›"), ("тэ лэсу", "лэсу"), ("эт бу", "бу")]:
            with self.subTest(a=a, b=b), self.assertRaises(ValueError):
                pud.build(self.temp(source.replace(a, b, 1)))
        for deck in [pud.build(terms={**self.terms, "мури": "смена"}),
                     pud.build(self.temp(source.replace("ли сум", "сум", 1)))]:
            with self.assertRaisesRegex(ValueError, "новый пересказ"):
                list(pud.reviews(deck))
        for line in ("сум\tвладеть", "лэпу\tшагать", "тятя\tбуква"):
            with self.assertRaises(ValueError):
                pud.glossary(self.temp(pud.TERMS.read_text(encoding="utf-8") + line + "\n"))

    def test_position_and_id_match(self):
        fake = [{"sent_id": ""}] * 1000
        with self.assertRaisesRegex(ValueError, "Расхождение ID"):
            pud.build(aligned={k: fake for k in pud.LANGUAGE_ORDER})
        self.assertEqual(sorted(pud.ORDER), list(range(1, 1001)))
        self.assertEqual(pud.ORDER[20:23], (2, 3, 4))

    def test_hide_and_restore_codes(self):
        out = StringIO()
        cards = self.pilot[:2]
        pud.blind(cards, out)
        text = out.getvalue()
        self.assertNotIn(cards[0].sid, text)
        self.assertNotIn("ядро", text)
        self.assertNotIn("передача", text)
        filled = text.replace("\t\n", "\tОтвет\n")
        self.assertEqual(pud.collect(cards, self.temp(filled)), [(c, "Ответ") for c in cards])
        for bad in (text, filled.replace("ли сум", "сум"), filled + filled.splitlines()[1],
                    "\n".join(filled.splitlines()[:-1])):
            with self.assertRaises(ValueError):
                pud.collect(cards, self.temp(bad))
