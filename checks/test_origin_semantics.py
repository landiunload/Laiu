import itertools
import unittest
from dataclasses import replace

from expression import ACTIONS, CLOCKS, Scene, echo, parse, say
from origin_expression import ResolvedScopes, SurfaceMap
from origin_semantics import Atom, Claim, Relation

RELATIONS = tuple((word, Relation(f"r{i}", 1)) for i, word in enumerate(ACTIONS))
SCOPES = tuple((word, f"s{i}") for i, word in enumerate(CLOCKS))
REFERENCE = "reference"


def contexts():
    for first, second in itertools.permutations(("x", "y", "z"), 2):
        yield SurfaceMap(Scene("place", "instant", first, second), RELATIONS,
                         ResolvedScopes(REFERENCE, "instant", SCOPES), REFERENCE)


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
        other_scope = replace(context, scopes=replace(context.scopes, entries=(("лу", "unrelated-scope"),)))
        other_relation = replace(context, relations=(("ки", Relation("another", 1)),))
        self.assertNotEqual(other_scope.read(text), original)
        self.assertNotEqual(other_relation.read(text), original)
        # Different labels preserve a claim only with explicitly re-resolved
        # correspondence to the same actual interval.
        renamed_scene = replace(context, scene=Scene("other-place", "other-instant",
                                                    context.scene.speaker, context.scene.listener),
                                scopes=replace(context.scopes, instant="other-instant"))
        self.assertEqual(renamed_scene.read(text), original)

    def test_actual_anchors_and_independent_references(self):
        # Same words do not resolve the actual interval. A stale mapping cannot
        # cross to the new instant or reference system by changing Scene alone.
        context = next(contexts())
        text = "и ки лэ"
        initial = replace(context, scopes=ResolvedScopes.local(
            REFERENCE, "instant", (("лэ", "i1"),)))
        first = initial.read(text)
        later_scene = replace(initial.scene, instant="later")
        with self.assertRaises(ValueError):
            replace(initial, scene=later_scene)
        with self.assertRaises(ValueError):
            replace(initial, reference="another-reference")
        later = replace(initial, scene=later_scene, scopes=ResolvedScopes.local(
            REFERENCE, "later", (("лэ", "i2"),)))
        second = later.read(text)
        self.assertNotEqual(first, second)
        self.assertIsNone(second.truth({first.atom: True}))
        with self.assertRaises(ValueError):
            later.write(first)
        # Equal labels in independent systems still do not identify their
        # intervals. Without alignment, projection is unsupported.
        other = replace(initial, reference="another-reference", scopes=ResolvedScopes.local(
            "another-reference", "instant", (("лэ", "i1"),)))
        third = other.read(text)
        self.assertNotEqual(first, third)
        self.assertIsNone(third.truth({first.atom: True}))
        with self.assertRaises(ValueError):
            other.write(first)
        # An actual cross-reference correspondence can instead be supplied
        # explicitly; the relative word alone never supplies it.
        aligned = replace(other, scopes=ResolvedScopes(
            other.reference, other.scene.instant, initial.scopes.entries))
        self.assertEqual(aligned.read(text), first)
        self.assertEqual(aligned.write(first), text)
        # Distinct anchors can still refer to the same explicit local interval.
        overlapping = replace(initial, scene=later_scene, scopes=ResolvedScopes.local(
            REFERENCE, "later", (("лэ", "i1"),)))
        self.assertEqual(overlapping.read(text), first)
        # Length-tagged namespaces do not collide even with separators in IDs.
        left = ResolvedScopes.local("a:b", "t", (("лэ", "c"),))
        right = ResolvedScopes.local("a", "t", (("лэ", "b:c"),))
        self.assertNotEqual(left.entries, right.entries)
        labels = ("a", "b:c", "a:b", "c", "я:α")
        namespaced = [ResolvedScopes.local(reference, "anchor", (("лэ", interval),)).entries[0][1]
                      for reference, interval in itertools.product(labels, repeat=2)]
        self.assertEqual(len(namespaced), 25)
        self.assertEqual(len(set(namespaced)), 25)

    def test_fail_closed_and_ambiguous_inverse(self):
        context = next(contexts())
        for text in ("и ки", "у ки лэ", "ии но лэ", "и мэу тэ а роки лу эт",
                     "и ки лэ на а но лэ"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                context.read(text)
        with self.assertRaises(ValueError):
            replace(context, relations=(("но", Relation("r", 1)),)).read("и ки лу")
        with self.assertRaises(ValueError):
            replace(context, scopes=replace(context.scopes, entries=(("ло", "s"),))).read("и ки лу")
        claim = context.read("и ки лу")
        with self.assertRaises(ValueError):
            replace(context, relations=(("ки", claim.atom.relation), ("но", claim.atom.relation)))
        with self.assertRaises(ValueError):
            replace(context, scopes=replace(context.scopes, entries=(("лэ", "s"), ("лу", "s"))))
        for atom in (Atom(Relation("two", 2), ("x", "y"), "s"),
                     replace(claim.atom, arguments=("unbound",)),
                     replace(claim.atom, scope="unbound")):
            with self.assertRaises(ValueError):
                context.write(Claim(atom))
        with self.assertRaises(ValueError):
            replace(context, relations=(("ки", Relation("r", 2)),))
