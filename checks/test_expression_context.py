import unittest
from dataclasses import replace

from expression import (Scene, confirm, define, echo, parse, say, transfer_turn,
                        joint_status, say_clear)

ONE = "и лэ мэу на нэм тэ а роки лу эт"
BOTH = "лэлэ и мэу лэ тэ а роки лу эт на и нэм лэ тэ а роки лу эт"
HERE = Scene("сад", "утро", "Анна", "Май")
REVERSE = replace(HERE, speaker="Май", listener="Анна")


class ContextTest(unittest.TestCase):
    def test_explicit_marker(self):
        for text in (ONE, ONE.replace("лэ", "лэлэ"), BOTH):
            node = parse(text)
            self.assertEqual(node, parse(ONE))
            self.assertEqual(say(node), BOTH)
            self.assertTrue(joint_status(node, (2, 4), (1, 5)))
            self.assertFalse(joint_status(node, (1, 2), (2, 3)))
            self.assertIsNone(joint_status(node, None, (2, 3)))
            with self.assertRaises(ValueError):
                joint_status(node, (2, 2), (0, 3))
        with self.assertRaises(ValueError):
            parse(ONE.replace("лэ ", ""))
        with self.assertRaises(ValueError):
            joint_status(parse(BOTH.removeprefix("лэлэ ")), (1, 2), (1, 2))

    def test_local(self):
        names = define(f"лэмир ри тэ {ONE} эт", scene=HERE)
        names = define("лэрин ри тэ а ро тэ лэмир эт эт", names, scene=HERE)
        self.assertEqual(parse("лэмир", names, scene=HERE), parse(ONE))
        for other in (REVERSE, replace(HERE, place="дом"), replace(HERE, instant="вечер"),
                      replace(HERE, speaker="Нина"), replace(HERE, listener="Нина"), None):
            with self.assertRaises(ValueError):
                parse("лэрин", names, scene=other)
            with self.assertRaises(ValueError):
                define("лэрин ри тэ лэмир эт", names, scene=other)
        with self.assertRaises(ValueError):
            parse("лэмир", define(f"лэмир ри тэ {ONE} эт"), scene=HERE)

    def test_turn_requires_explicit_readback(self):
        name = "лэмир"
        names = define(f"{name} ри тэ {ONE} эт", scene=HERE)
        reply = "а лэ мэу на нэм тэ и роки лу эт эм"
        shifted = transfer_turn(name, names, REVERSE, reply, "ла")
        self.assertEqual(parse(name, shifted, scene=REVERSE), echo(parse(ONE)))
        self.assertEqual(parse(name, names, scene=HERE), parse(ONE))
        for answer in ("", "ли", "ла ли"):
            with self.assertRaises(ValueError):
                transfer_turn(name, names, REVERSE, reply, answer)
        for bad in (ONE + " эм", reply.replace("лу ", ""), "лэмир эм"):
            with self.assertRaises(ValueError):
                transfer_turn(name, names, REVERSE, bad, "ла")
        for other in (replace(REVERSE, place="дом"), replace(REVERSE, instant="завтра"),
                      replace(REVERSE, speaker="Нина"), replace(REVERSE, listener="Нина")):
            with self.assertRaises(ValueError):
                transfer_turn(name, names, other, reply, "ла")

    def test_groups_do_not_switch_automatically(self):
        for p in ("ии", "ила", "инэ", "аа", "ааа", "имэ", "авэ"):
            with self.assertRaises(ValueError):
                confirm(parse(f"{p} но"), f"{p} но эм", same_scene=True)
        for bad in (("", "now", "x", "y"), ("a", "t", "x", "x")):
            with self.assertRaises(ValueError):
                Scene(*bad)

    def test_clear_readback(self):
        original = parse("ии лэ мэу на нэм тэ ааа роки лу эт")
        self.assertEqual(say_clear(original), "имэ лэ мэу на нэм тэ авэ роки лу эт")
        self.assertEqual(parse(say_clear(original)), original)
        self.assertEqual(say(original, True), "ии лэ мэу на нэм тэ ааа роки лу эт")


    def test_expansion_depth(self):
        middle = "и лэ мэу на нэм тэ а ки эт эна и но"
        safe = "и ми тэ " * 14 + middle + " эт" * 14
        self.assertEqual(parse(say(parse(safe))), parse(safe))
        with self.assertRaises(ValueError):
            parse("и ми тэ " + safe + " эт")

    def test_invalid_binding(self):
        from expression import LocalNames, Node
        pair = ("лэмир", parse(ONE))
        with self.assertRaises(ValueError):
            LocalNames(None, (pair,))
        with self.assertRaises(ValueError):
            LocalNames(HERE, (pair, pair))
        with self.assertRaises(ValueError):
            Scene("сад", "утро", "Анна", " Анна")
        with self.assertRaises(ValueError):
            joint_status(Node("joint"), (0, 1), (0, 1))
