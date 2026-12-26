from dataclasses import replace
from io import StringIO
from pathlib import Path
import re
import tempfile
import unittest

import check_docs
import dialogue_practice as p


class PracticeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.deck = p.base.build()
        cls.notes = p.edits()
        cls.lesson = p.build(cls.deck, cls.notes)
        cls.pointing = p.build(cls.deck, cls.notes, one_visible=True)
        cls.cards = p.selection(cls.deck, cls.notes)

    def temp(self, text):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        path = Path(folder.name) / "copies.tsv"
        path.write_text(text, encoding="utf-8")
        return path

    def test_lesson_is_reachable(self):
        # The global note check only traverses the root, not Корпус.
        path = p.EDITS.with_name("Практика разговоров.md")
        text = path.read_text(encoding="utf-8-sig").replace(r"\|", "|")
        for wiki, matcher in [(True, check_docs.WIKILINK), (False, check_docs.MARKDOWN_LINK)]:
            for target in matcher.findall(text):
                self.assertFalse(check_docs.missing_target(path, target, wiki=wiki), target)
        for option in ("--all", "--scene", "--one-visible", "--archive", "--cost"):
            self.assertIn(option, text)

    def test_decisions_cover_the_prior_review_and_all_original_trials(self):
        review = p.EDITS.with_name("Сверка диалогов.md").read_text(encoding="utf-8-sig")
        labels = re.findall(r"^\| (?:Контекст|Род|Разрешение|Риск сдвига) \| \d+ \| ([0-9АБ ]+) \|$",
                            review, re.M)
        caveats = set(" ".join(labels).split())
        trials = {f"{x.number:03d}{s}" for x in self.deck for s in x.trials}
        self.assertEqual((len(caveats), len(trials)), (25, 24))
        self.assertEqual(set(self.notes), caveats | trials | {"007Б", "024А", "030Б", "040А"})
        self.assertEqual(len(self.cards), 38)

    def test_all_versions(self):
        for version, count, pending, costs, digest in [
                (self.lesson, 17, 21, (741, 905, 1745),
                 "a17fbf438539eb589bccf5779a54492b2f8e7dcddfe617d2820a5c0cd4eada06"),
                (self.pointing, 15, 19, (748, 911, 1758),
                 "c306c74a32e3b25a1d49c087525f2fec5e8bad7f538d41f9c0b0a161e78aa7c2")]:
            self.assertEqual([x.number for x in version], list(range(1, 101)))
            self.assertEqual(sum(bool(x.pending) for x in version), count)
            self.assertEqual(sum(len(x.pending) for x in version), pending)
            self.assertEqual(sum(bool(p.base.polar(x.a, x.b)) for x in version), 47)
            self.assertEqual(p.costs(version), costs)
            self.assertEqual(p.base.fingerprint(version), digest)
        self.assertEqual(p.costs(self.cards), (350, 425, 808))
        self.assertEqual(p.costs([self.deck[x.number-1] for x in self.cards]), (329, 403, 767))

    def test_one_visible_choice_is_not_a_free_replacement(self):
        self.assertEqual([x.number for x, y in zip(self.lesson, self.pointing) if x != y], [13, 38])
        for number in [13, 38]:
            self.assertEqual(self.lesson[number-1], self.deck[number-1])
            self.assertIn("+", self.lesson[number-1].permits)
            self.assertFalse(self.pointing[number-1].pending)
            self.assertIn("эмас а", p.show(self.pointing[number-1], self.notes))
        for n, delta in [(13, 5), (38, 1)]:
            self.assertEqual(p.costs([self.pointing[n-1]])[1] - p.costs([self.lesson[n-1]])[1], delta)
        self.assertIn("пар ил. во ри нар ил.", self.pointing[12].b)
        self.assertTrue(self.pointing[37].a.startswith("вом ри ариам."))
        self.assertEqual(self.pointing[77].permits, ("+", "—"))

    def test_whole_exchange_including_repair(self):
        for n in (24, 30):
            short = next(x for x in self.cards if x.number == n)
            full = self.lesson[n-1]
            self.assertEqual(full.a.replace("куа ", ""), short.a)
            self.assertEqual([p.costs([v])[1] for v in (short, full)], [9, 11])
            repaired = (short.a, "мо ролу мит то.", full.a, full.b)
            self.assertEqual(p.base.costs(p.base.TOKEN.findall(x) for x in repaired)[1], 21)

    def test_readback_requires_one_clear_anchor(self):
        question = self.lesson[58].a
        answer = self.lesson[58].b
        self.assertEqual(p.base.polar(question, answer), "а тал вэл и.")
        self.assertIsNone(p.base.polar(question, answer, intact=False))
        self.assertIsNone(p.base.polar(question, "малэ."))
        self.assertIsNone(p.base.polar("и тал ки эм? " + question, answer))
        for n, result in [(2, "и ли ри ин там сули."), (75, "и ли му ло ил куа а."),
                          (76, "а му лу ил бу куа и."), (89, "и пум лу а.")]:
            pair = self.lesson[n-1]
            self.assertEqual(p.base.polar(pair.a, pair.b), result)

    def test_altered_decisions(self):
        text = p.EDITS.read_text(encoding="utf-8")
        for change in (text.replace("002А", "101Б"), text + text.splitlines()[1] + "\n",
                       text.replace("\tцель\t", "\t?\t"), text.replace("\tвода\t", "\tзвёзды\t"),
                       text.replace("ла, малэ.", "ла, вэн."), text.replace("то ри пар", "мэмиам ри пар"),
                       text.replace("\tвода\t", "\t—\t"), text.replace("эмбо ар?", "эмбо #?")):
            with self.assertRaises(ValueError):
                p.build(self.deck, p.edits(self.temp(change)))
        with self.assertRaises(ValueError):
            p.build(self.deck, {k: v for k, v in self.notes.items() if k != "059А"})

    def test_original_blind_material(self):
        for name, count, digest in [
                ("lex", 93, "df4763bc1ea7d663dcea1f3ab3ca8314549d1bc7b5d8676527319fce505aa64c"),
                ("alone", 76, "4408fcdf84725b23a604f9415f4783882978a1e496083ab3399918fc0b4d5003"),
                ("pairs", 38, "a5a76e333bef804436db0a0873ef6d2b961ce83e4f39957b1b4ff115fa149ad4")]:
            sheet = p.blind(self.cards, name) + "\n"
            self.assertEqual(len(sheet.splitlines()), count + 1)
            self.assertEqual(p.sha256(sheet.encode()).hexdigest(), digest)
            self.assertNotIn("Ты дома?", sheet)
            self.assertNotIn("002А", sheet)

    def test_complete_readings_and_failures_retained(self):
        text = p.ARCHIVE.read_text(encoding="utf-8")
        answers = p.archive(self.cards)
        self.assertEqual(len(answers), 76)
        self.assertEqual(answers["075Б"], ("Нет, ты взял воду у меня.", "Нет, я взял воду у тебя."))
        self.assertIn("только тебе", answers["076А"][1])
        self.assertTrue(all("не боюсь" in s for s in answers["060Б"]))
        self.assertIn("неясен", answers["007Б"][1])
        for invalid in (text.replace("Ты у себя дома?", "Ты в доме?"),
                        text.replace("002А", "003Б"), text.replace("70e8f2b9db93", "000000000000"),
                        "\n".join(text.splitlines()[:-1]), text + text.splitlines()[1]):
            with self.assertRaises(ValueError):
                p.archive(self.cards, self.temp(invalid))
        with self.assertRaises(ValueError):
            p.archive([replace(self.cards[0], b="ла."), *self.cards[1:]])

    def test_independent_sheets_bind_by_content_not_by_order(self):
        answers = p.archive(self.cards)
        singles = {code: answers[label][0] for code, (_, label, _) in p.singles(self.cards).items()}
        alone = p.blind(self.cards, "alone").splitlines()
        single = [alone[0], *(line + singles[line.split("\t")[0]] for line in reversed(alone[1:]))]
        paired = [p.base.COLUMNS]
        for pair in reversed(self.cards):
            a, b = [answers[f"{pair.number:03d}{s}"][1] for s in p.base.SIDES]
            paired.append("\t".join((pair.code, pair.a, pair.b, a, b)))

        def run(a, b):
            return p.collect(self.cards, StringIO("\n".join(a)), StringIO("\n".join(b)))

        self.assertEqual(run(single, paired) + "\n", p.ARCHIVE.read_text(encoding="utf-8"))
        for bad in (alone, single[:-1], single + [single[1]],
                    [single[0], single[1].replace("\t", "\tи ", 1), *single[2:]]):
            with self.assertRaises(ValueError):
                run(bad, paired)
        for bad in (paired[:-1], paired + [paired[1]], paired[1:]):
            with self.assertRaises(ValueError):
                run(single, bad)
