import itertools
import unittest
from dataclasses import replace

from expression import ACTIONS, CLOCKS, Scene, echo, parse, say
from origin_expression import SurfaceMap
from origin_semantics import Atom, Claim, Relation

RELATIONS = tuple((word, Relation(f"r{i}", 1)) for i, word in enumerate(ACTIONS))
SCOPES = tuple((word, f"s{i}") for i, word in enumerate(CLOCKS))


def contexts():
    for first, second in itertools.permutations(("x", "y", "z"), 2):
        yield SurfaceMap(Scene("place", "instant", first, second), RELATIONS, SCOPES)


def utterances():
    for who, verb, clock, negation in itertools.product(("и", "а"), ACTIONS, CLOCKS, ("", "ли")):
        yield who, verb, clock, negation, " ".join(filter(None, (who, negation, verb, clock)))


class OriginTest(unittest.TestCase):
    def test_generic_relation_and_truth(self):
        relation = Relation("rel", 2)
        forward = Atom(relation, ("x", "y"), "s")
        backward = Atom(relation, ("y", "x"), "s")
        other_scope = Atom(relation, ("x", "y"), "s2")
        self.assertNotEqual(forward, backward)
        self.assertNotEqual(forward, other_scope)
        model = {forward: True, backward: False}
        for atom, expected in ((forward, True), (backward, False), (other_scope, None)):
            self.assertIs(Claim(atom).truth(model), expected)
            self.assertIs(Claim(atom, True).truth(model), None if expected is None else not expected)
        with self.assertRaises(ValueError):
            Atom(relation, ("x",), "s")
        with self.assertRaises(ValueError):
            Atom(relation, ("x", "y"), "")
        with self.assertRaises(ValueError):
            Relation("rel", -1)

    def test_actual_expression_roundtrip_and_perspective(self):
        count = 0
        for context, (who, verb, clock, negation, text) in itertools.product(contexts(), utterances()):
            original = parse(text)
            entity = context.scene.speaker if who == "и" else context.scene.listener
            expected = Claim(Atom(dict(RELATIONS)[verb], (entity,), dict(SCOPES)[clock]),
                             bool(negation))
            self.assertEqual(context.read(text), expected)
            self.assertEqual(context.lift(expected), original)
            self.assertEqual(parse(context.write(expected)), original)
            reverse = replace(context, scene=Scene(context.scene.place, context.scene.instant,
                                                   context.scene.listener, context.scene.speaker))
            self.assertEqual(reverse.read(say(echo(original))), expected)
            self.assertNotEqual(reverse.read(text), expected)
            for value in (True, False, None):
                model = {expected.atom: value}
                reference = None if value is None else value != bool(negation)
                self.assertIs(context.read(text).truth(model), reference)
                self.assertIs(reverse.read(say(echo(original))).truth(model), reference)
            count += 1
        self.assertEqual(count, 360)

    def test_scope_and_relation_do_not_come_from_surface(self):
        context = next(contexts())
        text = "и ки лу"
        original = context.read(text)
        other_scope = replace(context, scopes=(("лу", "unrelated-scope"),))
        other_relation = replace(context, relations=(("ки", Relation("another", 1)),))
        self.assertNotEqual(other_scope.read(text), original)
        self.assertNotEqual(other_relation.read(text), original)
        # Different surface scene labels do not change a fully resolved claim.
        renamed_scene = replace(context, scene=Scene("other-place", "other-instant",
                                                    context.scene.speaker, context.scene.listener))
        self.assertEqual(renamed_scene.read(text), original)

    def test_fail_closed_and_ambiguous_inverse(self):
        context = next(contexts())
        for text in ("и ки", "у ки лэ", "ии но лэ", "и мэу тэ а роки лу эт",
                     "и ки лэ на а но лэ"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                context.read(text)
        with self.assertRaises(ValueError):
            replace(context, relations=(("но", Relation("r", 1)),)).read("и ки лу")
        with self.assertRaises(ValueError):
            replace(context, scopes=(("ло", "s"),)).read("и ки лу")
        claim = context.read("и ки лу")
        with self.assertRaises(ValueError):
            replace(context, relations=(("ки", claim.atom.relation), ("но", claim.atom.relation)))
        with self.assertRaises(ValueError):
            replace(context, scopes=(("лэ", "s"), ("лу", "s")))
        for atom in (Atom(Relation("two", 2), ("x", "y"), "s"),
                     replace(claim.atom, arguments=("unbound",)),
                     replace(claim.atom, scope="unbound")):
            with self.assertRaises(ValueError):
                context.write(Claim(atom))
        with self.assertRaises(ValueError):
            replace(context, relations=(("ки", Relation("r", 2)),))
