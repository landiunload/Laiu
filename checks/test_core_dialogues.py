"""Audit core lessons and distinguish transfer exercises from source translations."""
from hashlib import sha256
from io import StringIO
import re
import unittest

import core_dialogues as core
import dialogue_practice as practice
import interface
import preference_grammar
import study


class CoreDialogues(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pairs = practice.build(practice.base.build(), practice.edits())
        cls.before = study.review(cls.pairs)
        cls.scenes, cls.questions, cls.glosses = core.build()
        cls.changed = [p for p in cls.pairs if p.pending]
        cls.source = core.SOURCE.read_text(encoding="utf-8-sig")

    def test_exact_coverage(self):
        self.assertEqual(len(self.scenes), 100)
        self.assertEqual(len(self.questions), 100)
        self.assertEqual(len({(a[0], b[0]) for a, b in self.scenes}), 100)
        self.assertEqual([p.number for p in self.changed],
                         [2, 7, 9, 13, 18, 28, 29, 38, 47, 59, 68, 78, 89, 94, 97, 98, 100])
        inventory = practice.base.inventory()
        book = interface.english("study")
        for label in book.keys() & self.glosses.keys():
            self.assertEqual(self.glosses[label], book[label])
        en = book | self.glosses
        self.assertEqual(set(self.glosses), {
            label for n in core.NUMBERS
            for label in (self.scenes[n-1][0][1], self.scenes[n-1][1][1], *self.questions[n-1])
        })
        for p, scene, lesson, (a, b, q) in zip(self.pairs, self.scenes, self.questions, self.before, strict=True):
            with self.subTest(scene=p.number):
                self.assertEqual(len(scene), 2)
                self.assertEqual(len(lesson), 4)
                for side, (text, ru, flag, note) in zip("АБ", scene, strict=True):
                    self.assertIs(flag, False)
                    self.assertEqual(note, "")
                    self.assertFalse(practice.base._outside(text, inventory))
                    if side in p.pending:
                        self.assertNotEqual(text, p.a if side == "А" else p.b)
                if not p.pending:
                    self.assertEqual(scene, [[p.a, a, False, ""], [p.b, b, False, ""]])
                    self.assertEqual(lesson, q)
                for label in [scene[0][1], scene[1][1], *lesson]:
                    self.assertTrue(en[label])
                    self.assertNotRegex(label.lower(), r"пробн|в этой пробе|эксперимент|лайе")
                    if p.pending:
                        self.assertNotRegex(en[label], r"[а-яёА-ЯЁ]")
                self.assertNotEqual(en[lesson[1]], en[lesson[2]])

    def test_reject_stale_foreign_and_experimental(self):
        rows = self.source.splitlines()
        for bad in (rows[:-1], [rows[0], rows[2], rows[1], *rows[3:]], rows + rows[1:2]):
            with self.assertRaises(ValueError):
                core.build(StringIO("\n".join(bad)))
        for old, new in (("002\t", "003\t"), (self.pairs[1].code, "000000000000"),
                         ("и ки куа или.", "и ри лав или."), ("и ки куа или.", "и ки куа или"),
                         ("и ки куа или.", "i ki kua ili."), ("а мо ри ри тоу.", "а мо ри лан и рэв пур."),
                         ("аруу а роки лу эм?", "а роки лу аруу эм?"),
                         ("Ты вернёшься днём?", "Ты вернёшься завтра?"),
                         ("No. I’ll come back at night.", "No. I’ll come back tonight."),
                         ("А может приблизиться к Б.", "А может обнять Б.")):
            self.assertIn(old, self.source)
            with self.subTest(old=old), self.assertRaises(ValueError):
                core.build(StringIO(self.source.replace(old, new, 1)))

    def test_bad_rows_even_with_new_checksum(self):
        for field, value in (("b", "и ри лав или."), ("b", "и ки куа или"), ("b", "i ki kua ili."),
                             ("ru_question", "Где река."), ("en_b", "Нет, я иду к реке."),
                             ("en_foil", "B is walking towards it."), ("scope", "")):
            rows = self.source.splitlines()
            cols = rows[1].split("\t")
            cols[rows[0].split("\t").index(field)] = value
            cols[2] = sha256("\t".join(cols[:2] + cols[3:]).encode()).hexdigest()[:16]
            rows[1] = "\t".join(cols)
            with self.subTest(field=field), self.assertRaises(ValueError):
                core.build(StringIO("\n".join(rows)))

    def test_transfer_contrasts(self):
        # A formally grammatical turn can still answer the wrong question.
        contrasts = {
            2: ("Б идёт к реке.", "Б уже на берегу."),
            7: ("Б продолжает идти.", "Б точно ещё не здесь."),
            9: ("Б будет здесь.", "Б будет ждать А до встречи."),
            13: ("Хочет ли А холодной воды.", "Сколько воды нужно А."),
            59: ("А может приблизиться к Б.", "А может обнять Б."),
            68: ("Время суток.", "Календарную дату."),
            97: ("Б идёт к А.", "А идёт к Б."),
            98: ("Б здесь сейчас.", "Б обещает остаться до утра."),
            100: ("На то, что А поспит.", "На то, что Б поспит."),
        }
        for n, answers in contrasts.items():
            self.assertEqual(tuple(self.questions[n-1][1:3]), answers, n)
        self.assertEqual(self.glosses["Нет. Я вернусь ночью."], "No. I’ll come back at night.")
        self.assertEqual(self.glosses["А может приблизиться к Б."], "A may come closer to B.")
        self.assertEqual(self.glosses["А может обнять Б."], "A may hug B.")

    def test_spoken_forms_and_alternative_boundaries(self):
        # Run the actual checker on one sentence at a time. This does not
        # model reference across sentences, translation or human listening.
        items = [("core", f"{p.number:03}", side, clause)
                 for p in self.changed
                 for side, turn in enumerate(self.scenes[p.number-1], 1)
                 for clause in re.split(r"(?<=[.!?]) ", turn[0])]
        counts, _ = preference_grammar.assess(items)
        self.assertEqual(counts["original_ok"], 42)
        self.assertEqual(counts["covered_only_original_accepted"], len(items))
        self.assertGreater(counts["paths"], len(items))
        self.assertEqual(counts["covered_alternative_check"], 7)

    def test_role_time_and_scope(self):
        # Last sentence after an optional standalone answer such as "ла."
        turns = {(n, side): re.split(r"(?<=[.!?]) ", turn[0])[-1]
                 for n in core.NUMBERS for side, turn in zip("AB", self.scenes[n-1], strict=True)}
        parsed = {key: record["signature"]
                  for key, record in zip(turns, preference_grammar.inspect(list(turns.values())), strict=True)}

        def check(n, side, *, root=None, child=None, **main):
            with self.subTest(scene=n, turn=side):
                sign = parsed[n, side]
                for actual, expected in ((sign, root), (sign["main"], main), (sign["child"], child)):
                    for key, value in (expected or {}).items():
                        self.assertEqual(actual[key], value, key)

        check(2, "A", role=["place", "там", "сула"])
        check(2, "B", root={"preface": "ли"}, role=["goal", "или", None])
        check(7, "A", time="лэ", role=["location", "тоу", None])
        check(7, "B", continuing="ки", role=None)
        for side in "AB":
            check(9, side, time="лу", role=["location", "тоу", None])
        for n in (13, 89):
            check(n, "A", verb="му", object="ил", role=["recipient", "и", None])
        check(13, "B", verb="ми", quality="нар", object="ил")
        check(18, "A", child={"verb": "но", "who": "а"})
        check(18, "B", child={"verb": "ру", "role": ["goal", "там", "сули"]})
        check(28, "A", who="там", holder="сула")
        check(28, "B", who="там", holder="сули", role=["place", "тив", None])
        check(29, "A", verb="тал", child={"who": "и", "verb": "ки"})
        check(29, "B", who="ила", directive="мо")
        check(38, "A", who="то", object="ари")
        check(38, "B", root={"preface": "ли"}, who="то", object="ну")
        check(47, "A", again="ролу", directive="мо")
        check(47, "B", again="ролу", time="лу")
        for side, actor, target in (("A", "и", "а"), ("B", "а", "и")):
            check(59, side, verb="тал", child={"who": actor, "verb": "ру", "role": ["goal", target, None]})
        check(68, "A", moment="аруу", time="лу")
        check(68, "B", moment="нуу", time="лу")
        check(78, "A", who="а", object="и")
        check(78, "B", who="ила", link="наа")
        check(89, "B", root={"gap": "place"}, who="ил")
        check(94, "B", root={"kind": "question"}, child={"verb": "пи", "who": "и", "object": "ну"})
        check(97, "A", role=["goal", "и", None])
        check(97, "B", role=["goal", "а", None])
        check(98, "A", root={"kind": "directive"}, continuing="ри")
        check(98, "B", root={"kind": "statement"}, continuing=None)
        for side in "AB":
            check(100, side, verb="мэу", child={"who": "а", "verb": "но", "time": "лу"})
