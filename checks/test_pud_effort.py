"""A shorter line is not evidence that the recipient recovered its meaning."""
from dataclasses import replace
import unittest

import pud_effort as effort


class Effort(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = effort.sample(359)
        cls.terms = effort.pud.glossary()

    def test_delivery(self):
        for size, expected in [(1, (2391, 53601)), (20, (1942, 44961)), (0, (912, 22488))]:
            data = list(effort.delivery(self.rows, self.terms, size))
            self.assertEqual((sum(len(d.words) for d in data), sum(d.notes for d in data)), expected)
            self.assertEqual(sum(d.labels for d in data), 411)
            self.assertEqual(sum(d.text for d in data), 30487)
            self.assertEqual(sum(d.total for d in data), 30487 + expected[1])
            self.assertEqual([sum(d.outcome == k for d in data) for k in effort.OUTCOMES], [167,148,44])
        reverse = list(effort.delivery(self.rows[::-1], self.terms))
        self.assertEqual(sum(d.total for d in reverse), 52975)
        self.assertNotEqual(data[0].words, reverse[-1].words)
        self.assertEqual(effort.signs("и\u0306 — й"), 3)
        with self.assertRaises(ValueError):
            list(effort.delivery(self.rows, self.terms, -1))
        with self.assertRaises(ValueError):
            effort.sample(0)

    def test_context_and_repeats(self):
        c = self.rows[0].original
        self.assertTrue(set(c.words) & self.terms.keys())
        notes = [d.notes for d in effort.delivery([self.rows[0]]*3, self.terms, 2)]
        self.assertGreater(notes[0], 0)
        self.assertEqual(notes, [notes[0],0,notes[0]])
        # A rephrasing introduces exactly one gloss. Repeating the word in
        # the same message must not double its delivery cost.
        word = next(w for w in self.terms if w not in c.words)
        revision = replace(c, form=word+" "+word+".", words=(word,word), labels=0)
        row = replace(self.rows[0], replacement=revision, reviewed="риск")
        (first, second, total), = effort.repair([row], self.terms)
        self.assertEqual(second.words,(word,))
        self.assertEqual(second.notes, effort.signs(word+" — "+self.terms[word]))
        self.assertEqual(total, first.total+12+second.total)
        self.assertEqual(second.outcome, "риск")

    def test_actual_revisions(self):
        initial_ids = {c.sid for c in list(effort.pud.revisions(effort.pud.build()).values())[:15]}
        pairs = list(effort.repair([r for r in self.rows if r.original.sid in initial_ids], self.terms))
        self.assertEqual(len(pairs), 15)
        self.assertEqual(sum(n for a,b,n in pairs), 4804)
        self.assertEqual(sum(a.notes+b.notes for a,b,n in pairs), 1971)
        self.assertEqual(sum(a.outcome == "потеря" and b.outcome == "риск" for a,b,_ in pairs), 2)
        for a,b,_ in pairs:
            self.assertTrue(set(a.words).isdisjoint(b.words))
            self.assertEqual(a.card.sid, b.card.sid)

    def test_revision_cutoff(self):
        baseline = effort.sample(359, retests=0)
        self.assertEqual(list(effort.repair(baseline, self.terms)), [])
        early = effort.sample(359, retests=15)
        pairs = list(effort.repair(early, self.terms))
        self.assertEqual((len(pairs), sum(n for _,_,n in pairs)), (15, 4804))
        self.assertEqual(sum(d.text for d in effort.delivery(early, self.terms, revised=True)), 30548)
        for n in (-1, 1001):
            with self.assertRaises(ValueError):
                effort.sample(359, retests=n)

    def test_thousand_messages_and_45_retests(self):
        rows = effort.sample(1000, retests=45)
        pairs = list(effort.repair(rows, self.terms))
        self.assertEqual((len(pairs), sum(n for _, _, n in pairs)), (45, 15812))
        self.assertEqual(sum(a.notes + b.notes for a, b, _ in pairs), 7201)
        self.assertEqual(sum(a.text for a, _, _ in pairs), 3891)
        self.assertEqual(sum(b.text for _, b, _ in pairs), 4180)
        for revised, text, sizes, counts, genres in (
            (False, 92969, [156769, 127714, 37780], [530, 374, 96],
             [(42087, 26291, 576), (50882, 25104, 974)]),
            (True, 93258, [156990, 127956, 37759], [550, 377, 73],
             [(42204, 26301, 576), (51054, 25101, 978)]),
        ):
            for reset, expected in zip((1, 20, 0), sizes, strict=True):
                group = list(effort.delivery(rows, self.terms, reset, revised))
                self.assertEqual(sum(x.text for x in group), text)
                self.assertEqual(sum(x.notes for x in group), expected)
                self.assertEqual([sum(x.outcome == k for x in group) for k in effort.OUTCOMES], counts)
            for prefix, expected in zip("nw", genres, strict=True):
                cohort = [r for r in rows if r.original.sid.startswith(prefix)]
                data = list(effort.delivery(cohort, self.terms, revised=revised))
                self.assertEqual(len(data), 500)
                self.assertEqual((sum(x.text for x in data), sum(x.notes for x in data),
                                  sum(x.labels for x in data)), expected)

    def test_refuse_unaligned(self):
        d, = effort.delivery(self.rows[:1], self.terms)
        ref = dict(sent_id=d.card.sid)
        group = {"en": [ref]}
        for width in (0,-1):
            ref[effort.METRIC] = width
            with self.assertRaises(ValueError):
                effort.compare([d], group, "en")
        ref[effort.METRIC] = d.text + 1
        self.assertEqual(effort.compare([d], group, "en")[:4], (d.text+1, 1, 0, 0))
        ref[effort.METRIC] = d.text
        self.assertEqual(effort.compare([d], group, "en")[:4], (d.text, 0, 1, 0))
        ref["sent_id"] = "other"
        with self.assertRaises(ValueError):
            effort.compare([d], group, "en")


if __name__ == "__main__":
    unittest.main()
