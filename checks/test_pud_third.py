"""Third renderings keep the first two trials addressable by their original digests."""
from collections import Counter
import unittest

import pud_laiu as pud


FORMS = pud.CORPUS / "pud-third.tsv"
BACK = pud.CORPUS / "pud-back-third.tsv"


class ThirdTrial(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.first = pud.build()
        cls.second = pud.revisions(cls.first)
        cls.third = pud.revisions(cls.second, FORMS)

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
                                       (self.third, BACK, (552, 377, 71))]:
            latest.update({c.sid: status for c, _, status, _ in pud.reviews(deck, answers, require_all=True)})
            self.assertEqual(len(latest), 1000)
            self.assertEqual(Counter(latest.values()), dict(zip(("ядро", "риск", "потеря"), counts)))
