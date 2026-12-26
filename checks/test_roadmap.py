"""Опубликованная сводка отражает последнюю редакцию и явные допуски."""
from dataclasses import replace
import unittest

import roadmap


class Roadmap(unittest.TestCase):
    def test_published(self):
        text = roadmap.ROADMAP.read_text(encoding="utf-8")
        table = roadmap.overview()
        roadmap.check(text, table)
        for changed in (text.replace(roadmap.TITLE, ""), text + "\n" + roadmap.TITLE,
                        text.replace(table, table.split("\n", 1)[1])):
            with self.assertRaises(ValueError):
                roadmap.check(changed, table)

    def test_current_permits_not_initial_flags(self):
        base = roadmap.practice.base.build()
        practice = roadmap.practice.build(base, roadmap.practice.edits())
        self.assertIn("005Б", [f"{p.number:03d}{p.trials}" for p in base])
        self.assertNotIn("005Б", roadmap.unsettled(practice))
        self.assertIn("094АБ", roadmap.unsettled(practice))
        self.assertIn("013Б", roadmap.unsettled(practice))

    def test_pilot_count_requires_unique_positions(self):
        pud = roadmap.pud
        reviews = pud.latest_reviews(pud.build())
        totals, needs_review = roadmap.corpus_counts(reviews)
        self.assertEqual(sum(totals.values()), len(pud.ORDER))
        self.assertEqual(needs_review, [151, 751, 901])
        card, *rest = reviews[0]
        duplicate = [(replace(card, position=reviews[1][0].position), *rest)] + reviews[1:]
        for changed in (reviews[:-1], duplicate, [*reviews, reviews[0]]):
            with self.assertRaises(ValueError):
                roadmap.corpus_counts(changed)
