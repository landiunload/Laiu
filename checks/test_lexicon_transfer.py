"""Перенос точных форм. Отдельно проверяем срез после 45 правок и текущую тысячу."""
from collections import Counter
import re
import unittest
from unittest.mock import patch

import lexicon_transfer as transfer
import pud_laiu as pud


class TransferTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.news, cls.wiki, cls.talk = transfer.load(historical=True)

    def test_source_only_rank_and_repetitions(self):
        source = transfer.Sample({"1": ("мэс", "мэс", "рэв"), "2": ("рэв", "лан")})
        target = transfer.Sample({"1": ("лан", "лан"), "2": ("рэв", "тун"), "3": ()})
        # A tie in rows is broken by spelling, never by target frequency.
        self.assertEqual(source.ranked, ["рэв", "лан", "мэс"])
        self.assertEqual(target.coverage(source.ranked[:1]), (1, 1, 1))
        self.assertEqual(target.coverage(source.ranked), (2, 3, 2))
        self.assertEqual(target.coverage([]), (0, 0, 1))

    def test_historical_rows_and_genres(self):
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


class LatestTransferTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.news, cls.wiki, cls.talk = transfer.load()
        cls.deck = pud.build()
        cls.latest = {c.position: (c, result) for c, _, result, _ in pud.latest_reviews(cls.deck)}

    def test_active_cards_and_directions(self):
        stock = pud.inventory()
        self.assertEqual(len(self.latest), 1000)
        self.assertEqual(sum(self.deck[c.sid] != c for c, _ in self.latest.values()), 118)
        for prefix, source, target, total, top, all_words, complete in (
            ("n", self.news, self.wiki, 1059, (9, 573, 1), (580, 3263, 124), (88, 36)),
            ("w", self.wiki, self.news, 990, (9, 435, 2), (580, 2804, 133), (72, 61)),
        ):
            expected = {str(i): tuple(w for w in c.words if w not in stock)
                        for i, (c, _) in self.latest.items() if c.sid.startswith(prefix)}
            self.assertEqual(source.rows, expected)
            self.assertEqual(source.results, {k: self.latest[int(k)][1] for k in expected})
            self.assertEqual(len(source.ranked), total)
            self.assertEqual(target.coverage(source.ranked[:9]), top)
            self.assertEqual(target.coverage(source.ranked), all_words)
            self.assertEqual(target.coverage([]), (0, 0, 1))
            self.assertEqual(self.talk.coverage(source.ranked[:9]), (2, 3, 183))
            self.assertEqual(target.outcomes(source.ranked, complete=True),
                             {"ядро": complete[0], "риск": complete[1]})
        self.assertEqual(self.news.rows["115"], ("мэту",))
        self.assertEqual(self.news.results["115"], "риск")
        self.assertNotIn("тун", self.news.rows["796"])
        self.assertIn("тэпо", self.news.rows["796"])
        self.assertEqual(self.news.results["187"], "ядро")
        self.assertEqual(self.talk.coverage(self.news.ranked), (9, 10, 189))
        self.assertEqual(self.talk.coverage(self.wiki.ranked), (6, 7, 186))

    def test_only_one_vote_per_sentence(self):
        selected = transfer.candidates(self.news, self.wiki, self.talk)
        self.assertEqual(selected, "лан лэм рэв пум мэс тумлэ пур тун вэн".split())
        self.assertEqual(self.talk.coverage(selected), (9, 10, 189))
        for group, occurrences, votes, core, risk in (
            (self.news, 199, 178, 69, 84), (self.wiki, 180, 163, 86, 61)
        ):
            self.assertEqual(sum(group.tokens[w] for w in selected), occurrences)
            self.assertEqual(sum(group.counts[w] for w in selected), votes)
            self.assertEqual(group.outcomes(selected, complete=False), {"ядро": core, "риск": risk})
        # Compare matched IDs. New words enter and old ones disappear after rewrites.
        old = {c.position: state for c, _, state, _ in pud.reviews(self.deck)}
        changes = pud.revisions(self.deck)
        old.update({c.position: state for c, _, state, _ in pud.reviews(changes, pud.RETEST, require_all=True)})
        seen = {c.position for c in (self.deck | changes).values() if set(selected).intersection(c.words)}
        now = {i for i, (c, _) in self.latest.items() if set(selected).intersection(c.words)}
        self.assertEqual((len(seen), len(now), len(seen & now)), (295, 300, 288))
        transitions = Counter((old[i], self.latest[i][1]) for i in seen & now)
        self.assertEqual(transitions, {("ядро", "ядро"): 145, ("риск", "риск"): 129,
                                       ("потеря", "ядро"): 8, ("потеря", "риск"): 6})

    def test_current_tables_and_quotations(self):
        note = (pud.CORPUS / "Перенос слов.md").read_text(encoding="utf-8-sig")
        for table in "\n".join(transfer.tables(self.news, self.wiki, self.talk)).split("\n\n"):
            self.assertIn(table, note)
        for number, phrase in re.findall(r"^\| `\w+` \| \d{3}[АБ] [^|]+\| (\d+) `([^`]+)` ", note, re.M):
            self.assertRegex(self.latest[int(number)][0].form, rf"(?<!\w){re.escape(phrase)}(?!\w)")


if __name__ == "__main__":
    unittest.main()
