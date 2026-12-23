import itertools
import unittest
from dataclasses import replace

from expression import ACTIONS, CLOCKS, Scene, echo, parse, say
from origin_expression import FramedSurfaceMap, ResolvedScopes, SurfaceMap
from origin_semantics import Atom, Claim, FramedClaim, Relation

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


class FramedOriginTest(unittest.TestCase):
    def test_generic_frame_does_not_assert_content(self):
        content = Claim(Atom(Relation('event', 1), ('x',), 'later'), True)
        desire = Atom(Relation('attitude', 1), ('y',), 'now')
        framed = FramedClaim(desire, content)
        other = replace(framed, content=replace(content, negative=False))
        self.assertNotEqual(framed, other)
        self.assertIs(content.truth({content.atom: False}), True)
        self.assertIsNone(framed.truth({}))
        self.assertIsNone(replace(framed, negative=True).truth({}))
        for value in (True, False, None):
            model = {(framed.frame, framed.content): value}
            self.assertIs(framed.truth(model), value)
            self.assertIs(replace(framed, negative=True).truth(model),
                          None if value is None else not value)
            self.assertIsNone(other.truth(model))
        with self.assertRaises(ValueError):
            framed.truth({(desire, content): 1})

    def test_actual_frame_roundtrip_scope_and_polarity(self):
        ops = (('ми', Relation('want', 1)), ('мит', Relation('say', 1)))
        count = 0
        for actions, (who, verb, clock, negation, child), outer, operator, outerclock, outerneg in itertools.product(
                contexts(), utterances(), ('и', 'а'), ('ми', 'мит'), CLOCKS, ('', 'ли')):
            context = FramedSurfaceMap(actions, ops)
            text = ' '.join(filter(None, (outer, outerneg, operator, outerclock, 'тэ', child, 'эт')))
            entity = actions.scene.speaker if outer == 'и' else actions.scene.listener
            expected = FramedClaim(Atom(dict(ops)[operator], (entity,), dict(SCOPES)[outerclock]),
                                   actions.read(child), bool(outerneg))
            parsed = parse(text)
            self.assertEqual(context.read(text), expected)
            self.assertEqual(context.lift(expected), parsed)
            self.assertEqual(parse(context.write(expected)), parsed)
            reverse = replace(actions, scene=replace(actions.scene, speaker=actions.scene.listener,
                                                     listener=actions.scene.speaker))
            self.assertEqual(FramedSurfaceMap(reverse, ops).read(say(echo(parsed))), expected)
            self.assertNotEqual(FramedSurfaceMap(reverse, ops).read(text), expected)
            for value in (True, False, None):
                model = {(expected.frame, expected.content): value}
                reference = None if value is None else value != bool(outerneg)
                self.assertIs(context.read(text).truth(model), reference)
            count += 1
        self.assertEqual(count, 8640)

    def test_frame_refuses_guessing_and_unexpressible_content(self):
        actions = next(contexts())
        ops = (('ми', Relation('want', 1)), ('мит', Relation('say', 1)))
        context = FramedSurfaceMap(actions, ops)
        for text in ('и ми тэ а ки лу эт', 'у ми лэ тэ а ки лу эт',
                     'и ми лэ тэ а ки эт', 'и ми лэ тэ а ми лу тэ и ки лэ эт эт',
                     'и мэу лэ тэ а ки лу эт', 'и ми лэ ми тэ а ки лу эт',
                     'и ми лэ ааму тэ а ки лу эт', 'мо ли ки лу'):
            with self.subTest(text=text), self.assertRaises(ValueError):
                context.read(text)
        # An explicitly aligned outer interval alone is not alignment of the
        # enclosed proposition. No framed truth is borrowed between them.
        independent = replace(actions, reference='other-reference', scopes=ResolvedScopes.local(
            'other-reference', actions.scene.instant, SCOPES))
        text = 'и ми лэ тэ а ли ки лу эт'
        original = context.read(text)
        remote = FramedSurfaceMap(independent, ops).read(text)
        self.assertNotEqual(remote.frame.scope, original.frame.scope)
        self.assertNotEqual(remote.content.atom.scope, original.content.atom.scope)
        aligned_outer = replace(independent, scopes=replace(independent.scopes, entries=tuple(
            (word, original.frame.scope if word == 'лэ' else scope)
            for word, scope in independent.scopes.entries)))
        partial = FramedSurfaceMap(aligned_outer, ops).read(text)
        self.assertEqual(partial.frame, original.frame)
        self.assertNotEqual(partial.content, original.content)
        self.assertIsNone(partial.truth({(original.frame, original.content): True}))
        claim = context.read('и ми лэ тэ а ли ки лу эт')
        with self.assertRaises(ValueError):
            replace(context, operators=(('ми', Relation('want', 1)), ('мит', Relation('want', 1))))
        with self.assertRaises(ValueError):
            context.write(replace(claim, frame=replace(claim.frame, scope='unresolved')))
        with self.assertRaises(ValueError):
            context.write(replace(claim, content=replace(claim.content,
                atom=replace(claim.content.atom, arguments=('unknown',)))))
