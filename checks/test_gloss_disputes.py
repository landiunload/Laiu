"""Regression checks for the public glossary review, including negative controls."""
import unittest

import gloss_disputes as audit


class GlossReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.index = audit.lex.build()
        cls.words = audit.disputes(cls.index)
        cls.original, cls.fixed, cls.current = audit.series()
        cls.hits = audit.collect(cls.fixed, cls.words)
        cls.text = audit.NOTE.read_text(encoding="utf-8-sig")

    def test_sources(self):
        audit.verify(self.text, self.words, self.fixed)
        self.assertEqual(len(self.words), 15)
        self.assertNotIn("вэну", self.words)
        self.assertIn("вэну", self.original[751][0].words)
        self.assertNotIn("вэну", self.fixed[751][0].words)
        canon = {w for w, senses in self.words.items() if any(s["status"] == "канон" for s in senses)}
        self.assertEqual(canon, {"коасам", "мури"})

    def test_vote_transfer_and_trial_hints(self):
        readings = [i for i, (card, *_) in self.current.items()
                    if " мури си туран " in " " + " ".join(card.words) + " "]
        self.assertEqual(sorted(readings), [139, 157, 317, 323, 872])
        self.assertIn(", ".join(map(str, sorted(readings))), self.text)
        section = self.text.split("## Что можно уточнить без новых слов", 1)[1].split("## ", 1)[0]
        labels = [line.split("|")[1].strip() for line in section.splitlines() if line.startswith("| ")][2:]
        self.assertCountEqual(labels, "пум лэм рэв тунри тумам вэмари сулсии тэпу".split())
        self.assertTrue(set(labels) <= self.words.keys())
        self.assertTrue(all(s["status"] != "канон" for key in labels for s in self.words[key]))

    def test_separate_units(self):
        self.assertEqual(self.hits[868], {"тун": 2})
        self.assertEqual(self.hits[655], {"мури": 1, "пумри": 1})
        self.assertNotIn("пум", self.hits[655])
        self.assertEqual(set(self.hits[750]), {"лэм", "лэром", "сулсии"})
        self.assertEqual(audit.totals(self.fixed, self.hits),
                         (287, 337, 369, {"ядро": 146, "риск": 117, "потеря": 24}))

    def test_edits_do_not_regrade_the_archive(self):
        old = audit.collect(self.original, self.words)
        self.assertEqual(len(self.original), 1000)
        self.assertEqual(audit.totals(self.original, old),
                         (285, 334, 366, {"ядро": 143, "риск": 112, "потеря": 30}))
        self.assertEqual(self.hits.keys() - old.keys(), {151, 234})
        self.assertNotIn("тунри", old[264])
        self.assertIn("тунри", self.hits[264])
        self.assertEqual((self.original[471][2], self.fixed[471][2]), ("потеря", "ядро"))
        self.assertEqual({i for i in old if self.original[i][2] == "потеря"
                          and self.fixed[i][2] != "потеря"}, {117, 362, 471, 587, 819, 912})

    def test_against_live_index(self):
        hits = audit.collect(self.current, self.words)
        for word in self.words:
            refs = self.index["entries"][word]["refs"]
            rows = [self.index["rows"][n] for n in refs]
            self.assertCountEqual(
                [(r["position"], r["result"]) for r in rows if r["version"] != "архив"],
                [(i, self.current[i][2]) for i in hits if word in hits[i]])

    def test_latest_all_rounds_and_membership(self):
        hits = audit.collect(self.current, self.words)
        self.assertEqual(len(self.current), 1000)
        self.assertEqual(audit.totals(self.current, hits),
                         (289, 337, 369, {"ядро": 159, "риск": 130}))
        self.assertEqual(hits.keys() - self.hits.keys(), {113, 227, 257, 293, 368, 397, 524, 573, 649, 810, 867})
        self.assertEqual(self.hits.keys() - hits.keys(), {133, 180, 333, 757, 796, 819, 821, 912, 913})
        self.assertEqual(hits[750], {"лэром": 1, "сулсии": 1})
        self.assertEqual(hits[264], {"лэм": 1})
        self.assertEqual(hits[738], {"лэм": 1})
        self.assertEqual(self.current[738][2], "ядро")
        # Follow even those old losses that no longer contain a disputed form.
        old_losses = {i for i in self.hits if self.fixed[i][2] == "потеря"}
        self.assertEqual(len(old_losses & hits.keys()), 17)
        self.assertEqual(sum(self.current[i][2] == "ядро" for i in old_losses), 12)
        self.assertEqual(sum(self.current[i][2] == "риск" for i in old_losses), 12)
        self.assertEqual(sum(self.current[i][2] == "риск" for i in self.current.keys() - hits.keys()), 283)

    def test_latest_quotations(self):
        audit.verify_current(self.text, self.words, self.current)
        row = next(line for line in self.text.splitlines() if line.startswith("| 106 `"))
        for old, new in [(row, ""), (row, row + "\n" + row), ("106 `кити тумо", "333 `кити тумо"),
                         ("50/21", "50/22"), ("289 | 337", "287 | 337"),
                         ("118 `вулус лупу вэмаас` | `вэмаас` | 1/0 | ядро", "118 `вулус лупу вэмаас` | `вэмаас` | 1/0 | риск")]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                self.assertIn(old, self.text)
                audit.verify_current(self.text.replace(old, new), self.words, self.current)

    def test_reject_stale_examples(self):
        row = next(line for line in self.text.splitlines() if line.startswith("| `лэром`"))
        for old, new in [(row, ""), (row, row + "\n" + row), ("24/4", "24/3"),
                         ("180, 757, 913", "180, 180, 913"),
                         ("EXPR 45 / 263", "EXPR 45 / 264"), ("180 `лип", "913 `лип"),
                         ("лип лэром мири", "лип лэром мир"), ("нуку тунри", "нуку тун")]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                audit.verify(self.text.replace(old, new), self.words, self.fixed)


if __name__ == "__main__":
    unittest.main()
