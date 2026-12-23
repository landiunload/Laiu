import itertools
import json
import unittest

from expression import (Node, parse, say, define, transfer, graph, unfold, costs,
                        echo, confirm, patch)
from expression_trial import CARDS, dictionary_cuts, sweep, deletions


class ExpressionTest(unittest.TestCase):
    def equivalent(self, short, full):
        a = parse(short)
        self.assertEqual(a, parse(full))
        self.assertEqual(say(a), full)
        self.assertEqual(say(a, compact=True), short)
        self.assertEqual(unfold(graph(a)), a)

    def test_return(self):
        self.equivalent("и лэ мэу на нэм тэ а роки лу эт",
                        "лэлэ и мэу лэ тэ а роки лу эт на и нэм лэ тэ а роки лу эт")
        self.assertEqual(costs("и лэ мэу на нэм тэ а роки лу эт")[0], 12)

    def test_changed_scope(self):
        prefix = "и мэу лэ тэ а роки лу эт на "
        for right in ("о нэм лэ тэ а роки лу эт", "и нэм ло тэ а роки лу эт",
                      "и нэм лэ тэ а ли роки лу эт", "и ли нэм лэ тэ а роки лу эт",
                      "и нэм лэ тэ а роки ло эт", "и нэм лэ тэ у роки лу эт"):
            self.assertEqual(say(parse(prefix + right), compact=True), prefix + right)

    def test_unseen(self):
        for who, time, pair, neg, event in itertools.product(
                ("а", "у", "о"), ("ло", "лэ", "лу"),
                (("ро", "та"), ("тим", "ра"), ("нэм", "мэу")),
                ("", "ли "), ("ки", "но", "ру")):
            x, y = pair
            child = f"тэ и {neg}{event} {time} эт"
            self.equivalent(f"{who} лэ {x} на {y} {child}",
                            f"лэлэ {who} {x} лэ {child} на {who} {y} лэ {child}")

    def test_reject(self):
        for bad in ("и лэ мэу на нэм тэ а роки лу", "и лэ мэу на мэу тэ а ки эт",
                    "и лэ ми на нэм тэ а но эт", "и мэу тэ а эт", "и ки ло эт",
                    "и ми тэ ми эт эт", "и ми ми тэ и но эт на", "и мэло тэ эт",
                    "лэмир", "и ми тэ " * 40 + "и но" + " эт" * 40):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                parse(bad)

    def test_grouped_name(self):
        names = define("лэмир ри тэ и лэ мэу на нэм тэ а роки лу эт эт")
        original = parse("лэмир на и но", names)
        self.assertEqual(parse(say(original)), original)
        self.assertEqual(parse(say(original, True)), original)
        self.assertEqual(unfold(graph(original)), original)
        names = define("лэрин ри тэ а ро тэ лэмир эт эт", names)
        self.assertEqual(parse("лэрин", names).children, (original.children[0],))
        for bad in ("лэмир ри тэ о но эт", "лэрин ри тэ а но эт"):
            with self.assertRaises(ValueError):
                define(bad, names)
        with self.assertRaises(ValueError):
            define("лэмир ри тэ лэмир эт")

    def test_cards(self):
        for text, foil in CARDS:
            self.assertNotEqual(parse(text), parse(foil))
            for form in (text, foil):
                root = parse(form)
                self.assertEqual(root, parse(say(root)))
                self.assertEqual(root, parse(say(root, True)))
                self.assertEqual(root, unfold(json.loads(json.dumps(graph(root)))))
                self.assertEqual(echo(echo(root)), root)

    def test_independent_readings(self):
        now, profile, danger, desire, memory = (parse(t) for t, _ in CARDS[1:6])
        self.assertEqual(now.children, (Node("ongoing", ("лэ",)),))
        self.assertEqual(profile.children, (Node("profile", ("и", "ло", "а")),))
        understand, sense = danger.children
        self.assertEqual((danger.kind, understand.fields[2], sense.fields[4]), ("эна", "тим", "рис"))
        self.assertEqual(understand.children[0], Node("not", (), sense.children))
        inner = desire.children[0]
        self.assertEqual((desire.fields[2], inner.fields[2], inner.children[0].kind),
                         ("ми", "ми", "like"))
        change, keep = memory.children[0].children
        self.assertEqual((change.fields[2], keep.fields[2]), ("рувэ", "лэром"))
        self.assertEqual(change.children[0], Node("trace", (), keep.children))
        self.assertEqual(keep.children, (Node("event"),))

    def test_edit_by_path(self):
        root = parse(CARDS[0][0])
        event = parse("а роки лу")
        modified = patch(root, (1, 0), event, parse("а ли роки лу"))
        self.assertEqual(modified, parse("лэлэ " + CARDS[0][1]))
        self.assertEqual(modified.children[0], root.children[0])
        self.assertEqual(root.children[1].children, (event,))
        with self.assertRaises(ValueError):
            patch(modified, (1, 0), event, parse("а ки лу"))
        with self.assertRaises(ValueError):
            unfold([("на", (), (0, 0))])

    def test_transfer(self):
        base = parse("о ки ло")
        self.assertEqual(transfer(base, "у", "ру", "лу", "сиу"), parse(CARDS[9][0]))
        with self.assertRaises(ValueError):
            transfer(base, "у", "ру", "лу", "то")

    def test_repair(self):
        root = parse(CARDS[0][0])
        question = "а лэ мэу на нэм тэ и роки лу эт эм"
        self.assertTrue(confirm(root, question, same_scene=True))
        self.assertFalse(confirm(root, question.replace(" лу", ""), same_scene=True))
        self.assertFalse(confirm(root, CARDS[0][0] + " эм", same_scene=True))
        with self.assertRaises(ValueError):
            confirm(root, question, same_scene=False)
        self.assertEqual(list(deletions(CARDS[0][0])), [(9, "лу")])

    def test_finite_probe(self):
        self.assertFalse(any(dictionary_cuts()[1].values()))
        self.assertEqual(sweep(), ([60000, 109440, 31920, 59040], 2880, []))


    def test_overlap_is_not_inferred(self):
        full = say(parse(CARDS[0][0]))
        plain = full.removeprefix("лэлэ ")
        self.assertNotEqual(parse(plain), parse(full))
        self.assertEqual(say(parse(plain), True), plain)
        changed = "лэлэ " + CARDS[0][1]
        self.assertEqual(say(parse(changed), True), changed)


    def test_change_in_strength(self):
        short = "о нэм ло ааму на лэ ооу тэ а ки лу эт"
        self.equivalent(short, CARDS[8][0])
        for bad in (short.replace("на лэ", "на ло"), short.replace(" ааму", ""),
                    short.replace("нэм", "та"), short.replace("о нэм", "о ли нэм")):
            with self.assertRaises(ValueError):
                parse(bad)
        for word, edit in (("о нэм лэ", "у нэм лэ"), ("о нэм лэ", "о мэу лэ"),
                           ("о нэм лэ", "о нэм ло"), ("лэ ооу", "лэ ааму")):
            different = CARDS[8][0].replace(word, edit)
            self.assertEqual(say(parse(different), True), different)

    def test_strength_matrix(self):
        for who, verb, times, strengths, action in itertools.product(
                ("и", "о", "у", "а"), ("мэу", "нэм"),
                itertools.permutations(("ло", "лэ", "лу"), 2),
                itertools.permutations(("ааму", "ооу")), ("но", "ки", "ру")):
            t, u = times
            a, b = strengths
            frame = f"тэ и ли {action} лу эт"
            self.equivalent(f"{who} {verb} {t} {a} на {u} {b} {frame}",
                            f"{who} {verb} {t} {a} {frame} на {who} {verb} {u} {b} {frame}")
