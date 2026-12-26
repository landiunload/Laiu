"""Third renderings keep the first two trials addressable by their original digests."""
from collections import Counter
from hashlib import sha256
import unittest

import pud_laiu as pud


FORMS = pud.CORPUS / "pud-third.tsv"
BACK = pud.CORPUS / "pud-back-third.tsv"
CONTRAST = pud.CORPUS / "pud-contrast.tsv"
FOLLOW_UP = pud.CORPUS / "pud-back-contrast.tsv"
POLARITY = pud.CORPUS / "pud-polarity.tsv"


class ThirdTrial(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.first = pud.build()
        cls.second = pud.revisions(cls.first)
        cls.third = pud.revisions(cls.second, FORMS)
        cls.contrast = pud.revisions(cls.first, CONTRAST)

    def test_ten_additional_losses(self):
        trial = self.contrast
        self.assertEqual([c.position for c in trial.values()], [118, 180, 333, 655, 750, 757, 793, 796, 913, 987])
        self.assertTrue(trial.keys().isdisjoint(self.second))
        original = {c.sid: status for c, _, status, _ in pud.reviews(self.first)}
        self.assertEqual({original[sid] for sid in trial}, {"потеря"})
        with self.assertRaises(ValueError):
            list(pud.reviews(self.first, FOLLOW_UP))
        for sid, code, digest, *_ in pud.read(FOLLOW_UP, pud.BACK_HEADER):
            self.assertEqual(code, digest[:16])
            self.assertEqual(digest, trial[sid].digest)
        for deck, totals in [(self.first, (398, 18, 246, 1302)), (trial, (470, 20, 293, 1532))]:
            rows = [deck[sid] for sid in trial]
            self.assertEqual((sum(c.beats for c in rows), sum(c.labels for c in rows),
                              sum(len(c.words) for c in rows), sum(len(c.form) for c in rows)), totals)
        lost = [c.position for c, _, status, _ in pud.reviews(trial, FOLLOW_UP) if status == "потеря"]
        self.assertEqual(lost, [750])

    def test_independent_polarity_readings(self):
        # Pin the reviewed prose. No attempt to infer polarity from Russian substrings.
        self.assertEqual(sha256(POLARITY.read_text(encoding="utf-8").encode()).hexdigest(),
                         "51828dbca9ffa5e24fe68ff8be4f9541f0c149c8f5583d355e810fd5a6d88ad7")
        deck = self.first | self.contrast
        terms, stock = pud.glossary(), pud.inventory()
        header = "sent_id sentence whole_digest fragment_digest whole_reading fragment_reading whole_sign fragment_sign"
        full, isolated = [], []
        for sid, n, whole, part, reading, single, a, b in pud.read(POLARITY, header):
            c = deck[sid]
            self.assertEqual(whole, c.digest)
            self.assertEqual(int(n), 3 if c.position == 750 else 2)
            text = c.form.split(". ")[int(n) - 1].removesuffix(".") + "."
            excerpt = pud.card(c.position, sid, text, terms, stock)
            self.assertEqual(part, excerpt.digest)
            self.assertNotEqual(reading, single)
            expected = "отрицание" if "ли" in excerpt.words else "утверждение"
            self.assertEqual((a, b), (expected, expected))
            full.append(c)
            isolated.append(excerpt)
        self.assertEqual([c.position for c in full], [750, 176, 872, 948, 401, 13, 134, 219])
        for rows, cost in [(full, (426, 17, 1354, 131)), (isolated, (158, 2, 461, 68))]:
            self.assertEqual((sum(c.beats for c in rows), sum(c.labels for c in rows),
                              sum(len(c.form) for c in rows), len(set().union(*(c.words for c in rows)))), cost)

    def test_no_skipped_versions(self):
        self.assertEqual([c.position for c in self.third.values()], [264, 524, 555, 775, 819, 912])
        with self.assertRaises(ValueError):
            pud.revisions(self.first, FORMS)
        with self.assertRaises(ValueError):
            list(pud.reviews(self.second, BACK))
        for sid, code, digest, *_ in pud.read(BACK, pud.BACK_HEADER):
            self.assertEqual(code, digest[:16])
            self.assertEqual(digest, self.third[sid].digest)
            self.assertEqual(len({d[sid].digest for d in [self.first, self.second, self.third]}), 3)

    def test_cost_and_external_titling(self):
        for deck, totals in zip((self.first, self.second, self.third),
                                [(258, 5, 156, 745), (266, 5, 162, 768), (350, 7, 217, 1020)], strict=True):
            rows = [deck[sid] for sid in self.third]
            self.assertEqual((sum(c.beats for c in rows), sum(c.labels for c in rows),
                              sum(len(c.words) for c in rows), sum(len(c.form) for c in rows)), totals)
        for sid, c in self.third.items():
            self.assertEqual(c.labels - self.second[sid].labels, 2 if c.position == 912 else 0)

    def test_apply_every_edit_without_picking_winners(self):
        latest = {}
        for deck, answers, counts in [(self.first, pud.REVIEWS, (530, 374, 96)),
                                       (self.second, pud.RETEST, (550, 377, 73)),
                                       (self.third, BACK, (552, 377, 71)),
                                       (self.contrast, FOLLOW_UP, (556, 382, 62))]:
            latest.update({c.sid: status for c, _, status, _ in pud.reviews(deck, answers, require_all=True)})
            self.assertEqual(len(latest), 1000)
            self.assertEqual(Counter(latest.values()), dict(zip(("ядро", "риск", "потеря"), counts)))
