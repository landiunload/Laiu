"""Перенос точных форм. Числа фиксируют срез после 1 000 переводов."""
import re
import unittest
from unittest.mock import patch

import lexicon_transfer as transfer
import pud_laiu as pud


class TransferTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.news, cls.wiki, cls.talk = transfer.load()

    def test_source_only_rank_and_repetitions(self):
        source = transfer.Sample({"1": ("мэс", "мэс", "рэв"), "2": ("рэв", "лан")})
        target = transfer.Sample({"1": ("лан", "лан"), "2": ("рэв", "тун"), "3": ()})
        # A tie in rows is broken by spelling, never by target frequency.
        self.assertEqual(source.ranked, ["рэв", "лан", "мэс"])
        self.assertEqual(target.coverage(source.ranked[:1]), (1, 1, 1))
        self.assertEqual(target.coverage(source.ranked), (2, 3, 2))
        self.assertEqual(target.coverage([]), (0, 0, 1))

    def test_current_rows_and_genres(self):
        original = pud.build()
        changes = pud.revisions(original)
        self.assertEqual(len(changes), 45)
        cards = original | changes
        self.assertEqual(len(cards), 1000)
        self.assertEqual(sum((c.position <= 500) != c.sid.startswith("n")
                             for c in cards.values()), 250)
        stock = pud.inventory()
        self.assertEqual(len(stock), 830)
        for group, prefix in ((self.news, "n"), (self.wiki, "w")):
            expected = {str(c.position): tuple(w for w in c.words if w not in stock)
                        for c in cards.values() if c.sid.startswith(prefix)}
            self.assertEqual(len(expected), 500)
            self.assertEqual(group.rows, expected)
            self.assertEqual(group.coverage([]), (0, 0, 1))
        self.assertNotIn("вэну", self.news.ranked)
        self.assertIn("пур", self.news.rows["751"])
        self.assertIn("500", self.wiki.rows)
        self.assertNotIn("мури", self.news.ranked)
        self.assertNotIn("коасам", self.news.ranked)
        self.assertEqual(self.news.counts["тун"], 5)
        self.assertEqual(self.news.rows["868"].count("тун"), 2)

    def test_missing_retest_cannot_inherit_archived_answer(self):
        index = transfer.lex.build()
        updated = next(row for row in index["rows"] if row["version"] == "редакция")
        updated["result"] = "ждёт"
        with patch.object(transfer.lex, "build", return_value=index):
            with self.assertRaisesRegex(ValueError, "с пересказами"):
                transfer.load()

    def test_both_directions(self):
        for source, target, total, top, all_words in (
            (self.news, self.wiki, 1051, (9, 573, 1), (570, 3212, 125)),
            (self.wiki, self.news, 990, (9, 409, 1), (570, 2754, 133)),
        ):
            self.assertEqual(len(source.ranked), total)
            self.assertEqual(target.coverage(source.ranked[:9]), top)
            self.assertEqual(target.coverage(source.ranked), all_words)
            self.assertEqual(self.talk.coverage(source.ranked[:9]), (2, 3, 183))
        self.assertEqual(self.talk.coverage(self.news.ranked), (9, 10, 189))
        self.assertEqual(self.talk.coverage(self.wiki.ranked), (6, 7, 186))

    def test_dialogue_filter(self):
        self.assertEqual(len(self.talk.rows), 200)
        self.assertEqual(self.talk.coverage([]), (0, 0, 182))
        self.assertEqual(self.talk.coverage(self.talk.ranked), (16, 21, 200))
        self.assertEqual(self.talk.rows["098А"], ("лан", "рэв", "пур"))
        selected = transfer.candidates(self.news, self.wiki, self.talk)
        self.assertEqual(selected, "лан лэм рэв мэс пум тумлэ тун пур вэн".split())
        self.assertEqual(self.talk.coverage(selected), (9, 10, 189))
        self.assertEqual(set(self.talk.ranked) - set(selected),
                         set("вэл мэра малэ мэмиам лав нэн тумлу".split()))

    def test_report_and_quoted_evidence(self):
        note = (pud.CORPUS / "Перенос слов.md").read_text(encoding="utf-8-sig")
        tables = "\n".join(transfer.tables(self.news, self.wiki, self.talk))
        for table in tables.split("\n\n"):
            self.assertIn(table, note)
        cards = pud.build()
        by_number = {c.position: c.form for c in (cards | pud.revisions(cards)).values()}
        deck = transfer.dialogues()
        quoted = re.findall(r"^\| `(\w+)` \| (\d{3}[АБ]) `([^`]+)` [^|]+\| (\d+) `([^`]+)` ", note, re.M)
        self.assertCountEqual([row[0] for row in quoted],
                              transfer.candidates(self.news, self.wiki, self.talk))
        for word, label, turn, number, phrase in quoted:
            self.assertEqual(turn, deck[label])
            self.assertIn(word, self.talk.rows[label])
            self.assertIn(word, phrase.split())
            self.assertRegex(by_number[int(number)], rf"(?<!\w){re.escape(phrase)}(?!\w)")


if __name__ == "__main__":
    unittest.main()
