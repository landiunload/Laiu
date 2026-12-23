"""Partial adapter from existing EXPR speech to experimental ORIGIN-01.

No guessed referents, clock scopes, lexical denotations, or inverse choices.
Only single action clauses with explicit clocks and singular speaker/listener.
Resolution is valid only for the supplied reference system and scene instant.
"""
from dataclasses import dataclass

from expression import ACTIONS, CLOCKS, Node, Scene, parse, say
from origin_semantics import Atom, Claim, Relation, identifier


def _pairs(entries, allowed, valid):
    if (type(entries) is not tuple or not entries or
            not all(type(pair) is tuple and len(pair) == 2 and pair[0] in allowed
                    and valid(pair[1]) for pair in entries) or
            len(dict(entries)) != len(entries) or
            len({value for _, value in entries}) != len(entries)):
        raise ValueError("Invalid surface mapping")


def _one(entries, value):
    matches = [word for word, mapped in entries if mapped == value]
    if len(matches) != 1:
        raise ValueError("No unique surface expression for the supplied meaning")
    return matches[0]


@dataclass(frozen=True)
class ResolvedScopes:
    """Explicit scope correspondence, bound to a reference and scene instant.

    ``entries`` may reuse canonical scope IDs across references only when the
    caller explicitly establishes that correspondence. No ordering is inferred.
    """
    reference: str
    instant: str
    entries: tuple[tuple[str, str], ...]

    def __post_init__(self):
        if not identifier(self.reference) or not identifier(self.instant):
            raise ValueError("Explicit reference and instant required")
        _pairs(self.entries, CLOCKS, identifier)

    @classmethod
    def local(cls, reference: str, instant: str, intervals: tuple[tuple[str, str], ...]):
        """Namespace independently resolved local interval IDs by reference.

        Distinct reference systems do not acquire a common scope merely from
        equal labels or interval IDs. Establishing an alignment is separate.
        """
        if not identifier(reference) or not identifier(instant):
            raise ValueError("Explicit reference and instant required")
        _pairs(intervals, CLOCKS, identifier)
        return cls(reference, instant, tuple(
            (word, f"{len(reference)}:{reference}:{interval}") for word, interval in intervals))


@dataclass(frozen=True)
class SurfaceMap:
    scene: Scene
    relations: tuple[tuple[str, Relation], ...]
    scopes: ResolvedScopes
    reference: str

    def __post_init__(self):
        if not isinstance(self.scene, Scene):
            raise ValueError("Explicit scene required")
        _pairs(self.relations, ACTIONS, lambda rel: isinstance(rel, Relation) and rel.arity == 1)
        if (not isinstance(self.scopes, ResolvedScopes) or not identifier(self.reference)
                or (self.scopes.reference, self.scopes.instant) !=
                (self.reference, self.scene.instant)):
            raise ValueError("Stale or unrelated scope resolution")

    def lower(self, node: Node) -> Claim:
        if (not isinstance(node, Node) or node.kind != "action" or node.children != ()
                or type(node.fields) is not tuple or len(node.fields) != 4
                or not all(isinstance(field, str) for field in node.fields)):
            raise ValueError("Outside ORIGIN-01 action fragment")
        who, negation, verb, clock = node.fields
        referents = {"и": self.scene.speaker, "а": self.scene.listener}
        relations, scopes = dict(self.relations), dict(self.scopes.entries)
        if (who not in referents or negation not in ("", "ли")
                or verb not in relations or clock not in scopes):
            raise ValueError("Unresolved participant, relation, polarity or scope")
        return Claim(Atom(relations[verb], (referents[who],), scopes[clock]), negation == "ли")

    def lift(self, claim: Claim) -> Node:
        if not isinstance(claim, Claim) or claim.atom.relation.arity != 1:
            raise ValueError("Outside ORIGIN-01 action fragment")
        who = _one((("и", self.scene.speaker), ("а", self.scene.listener)),
                   claim.atom.arguments[0])
        verb = _one(self.relations, claim.atom.relation)
        clock = _one(self.scopes.entries, claim.atom.scope)
        return Node("action", (who, "ли" if claim.negative else "", verb, clock))

    def read(self, text: str) -> Claim:
        return self.lower(parse(text, scene=self.scene))

    def write(self, claim: Claim) -> str:
        return say(self.lift(claim))
