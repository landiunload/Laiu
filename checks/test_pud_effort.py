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

    def test_latest_agrees_with_full_review_sequence(self):
        rows = effort.sample(latest=True)
        expected = effort.pud.latest_reviews(effort.pud.build())
        self.assertEqual([r.version(True) for r in rows], [(c, result) for c, _, result, _ in expected])
        self.assertEqual(len(rows), 1000)
        changed = [r for r in rows if r.replacement is not None]
        self.assertEqual(len(changed), 118)
        self.assertEqual(sum(len(r.intermediate) for r in changed), 18)
        self.assertEqual(effort.sample(20, latest=True), rows[:20])
        for reset, expected in [(1, (7124, 158899)), (20, (5611, 129855)), (0, (1471, 37687))]:
            sent = list(effort.delivery(rows, self.terms, reset, revised=True))
            self.assertEqual((sum(len(d.words) for d in sent), sum(d.notes for d in sent)), expected)
            self.assertEqual(sum(d.text for d in sent), 94429)
            self.assertEqual(sum(d.labels for d in sent), 1562)
            self.assertEqual(sum(d.card.beats for d in sent), 36377)
            self.assertEqual([sum(d.outcome == k for d in sent) for k in effort.OUTCOMES], [587, 413, 0])
        direct = effort.delivery(changed, self.terms, reset=1, revised=True)
        self.assertEqual(sum(d.total for d in direct), 33929)
        chains = list(effort.exchanges(changed, self.terms))
        self.assertEqual([sum(len(s) == n for s, _ in chains) for n in (2, 3, 4)], [103, 12, 3])
        self.assertEqual(sum(len(s)-1 for s, _ in chains), 136)
        self.assertEqual(sum(total for _, total in chains), 52652)
        self.assertEqual(sum(s[0].text for s, _ in chains), 11094)
        self.assertEqual(sum(d.text for s, _ in chains for d in s[1:]), 14674)
        self.assertEqual(sum(d.notes for s, _ in chains for d in s), 25252)
        unchanged = [(s, n) for s, n in chains if s[0].card.position not in (84, 260)]
        self.assertEqual(len(unchanged), 116)
        self.assertEqual(sum(total for _, total in unchanged), 51536)
        for group, _ in chains:
            if group[0].card.position in (84, 260):
                first, second = group
                self.assertEqual((first.text, first.card.beats), (second.text, second.card.beats))
                self.assertEqual(second.notes, 0)
        border, = [(s, n) for s, n in chains if s[0].card.position == 715]
        self.assertEqual(border[1], 1052)
        self.assertEqual([d.text for d in border[0]], [146, 155, 176, 180])
        self.assertEqual([d.notes for d in border[0]], [228, 49, 35, 47])
        self.assertEqual([d.outcome for d in border[0]], ["потеря"] * 3 + ["риск"])
        shared = list(effort.exchanges(rows, self.terms, shared=True))
        self.assertEqual(sum(d.notes for s, _ in shared for d in s), 37850)
        self.assertEqual(sum(total for _, total in shared), 147125)
        with self.assertRaises(ValueError):
            effort.sample(latest=True, retests=0)

    def test_long_exchange(self):
        row = self.rows[0]
        a = replace(row.original, form="ива.", words=("ива",))
        b = replace(row.original, form="ива ила.", words=("ива", "ила"))
        c = replace(row.original, form="ила.", words=("ила",))
        story = effort.Message(a, "потеря", c, "риск", ((b, "ядро"),))
        terms = {"ива": "а", "ила": "б"}
        (sent, total), = effort.exchanges([story], terms)
        self.assertEqual([d.card for d in sent], [a, b, c])
        self.assertEqual([d.outcome for d in sent], ["потеря", "ядро", "риск"])
        self.assertEqual([d.words for d in sent], [("ива",), ("ила",), ()])
        self.assertEqual(total, 4 + 7 + 4 + 2 * 12 + 5 + 5)
        twice = list(effort.exchanges([story, story], terms))
        self.assertEqual(twice[1][1], total)
        twice = list(effort.exchanges([story, story], terms, shared=True))
        self.assertEqual(twice[1][1], total - 10)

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
