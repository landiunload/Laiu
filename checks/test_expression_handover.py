from dataclasses import replace
import unittest

from expression import NAMES, Scene, define, echo, parse, say, transfer_turn
from expression_handover import plans, readback, receive, total

HERE = Scene("сад", "первый день", "Света", "Алиса")
BACK = replace(HERE, speaker=HERE.listener, listener=HERE.speaker)


class Handover(unittest.TestCase):
    def test_equal_bodies_cannot_choose_a_name(self):
        names = define("лэмир ри тэ и но эт", scene=HERE)
        names = define("лэрин ри тэ и но эт", names, scene=HERE)
        for key in NAMES:
            with self.assertRaises(ValueError):
                transfer_turn(key, names, BACK, "а но эм", "ла")
            explicit = f"{key} ри тэ а но эт эм"
            restored = transfer_turn(key, names, BACK, explicit, "ла")
            self.assertEqual(parse(key, restored, scene=BACK), parse("а но"))
            other, = set(NAMES) - {key}
            with self.assertRaises(ValueError):
                transfer_turn(other, names, BACK, explicit, "ла")

    def test_receive(self):
        names = define("лэмир ри тэ а ли ру лу эт", scene=HERE)
        names = define("лэрин ри тэ а ра тэ лэмир эт эт", names, scene=HERE)
        turns = [(readback(names, name), "ла") for name in NAMES]
        received = receive(names, BACK, turns[::-1])
        for key in NAMES:
            value = parse(key, received, scene=BACK)
            self.assertEqual(value, echo(parse(key, names, scene=HERE)))
            self.assertEqual(parse(say(value)), value)
        for bad in ([], [turns[0]] * 2, [turns[0], (turns[1][0], "ли")],
                    [("лэрин ри тэ и ра тэ лэмир эт эт эм", "ла")],
                    [(turns[0][0].replace(" ли ", " "), "ла")],
                    [(turns[1][0].replace("лэрин", "лэмир"), "ла")]):
            with self.assertRaises(ValueError):
                receive(names, BACK, bad)
        with self.assertRaises(ValueError):
            receive(names, replace(BACK, instant="второй день"), turns)

    def test_cost(self):
        plain, one, two = plans()
        self.assertEqual([total(x.preparation) for x in (plain, one, two)], [(0, 0), (31, 59), (70, 137)])
        self.assertEqual([total(x.messages) for x in (plain, one, two)], [(28, 51), (8, 17), (4, 10)])
        self.assertEqual([one.threshold(plain), two.threshold(plain), two.threshold(one)], [2, 4, 12])
        for body in ("о ли ки лу", "а ми тэ и но эт", "и но"):
            baseline, a, b = plans(body, wrapper="и та тэ {} эт")
            for candidate in (a, b):
                threshold = candidate.threshold(baseline)
                for k in range(1, 21):
                    better = all(x < y for x, y in zip(candidate.cost(k), baseline.cost(k)))
                    self.assertEqual(better, threshold is not None and k >= threshold)
