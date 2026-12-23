"""ORIGIN-01 experiment: relational claims with opaque identifiers.

The representation does not prescribe a vocabulary, sensory modality,
participant roles, time system, writing system or transport.
"""
from dataclasses import dataclass
from typing import Mapping


def identifier(value):
    return isinstance(value, str) and bool(value) and value.strip() == value


@dataclass(frozen=True)
class Relation:
    key: str
    arity: int

    def __post_init__(self):
        if not identifier(self.key) or type(self.arity) is not int or self.arity < 0:
            raise ValueError("Invalid relation signature")


@dataclass(frozen=True)
class Atom:
    relation: Relation
    arguments: tuple[str, ...]
    scope: str

    def __post_init__(self):
        if (not isinstance(self.relation, Relation) or type(self.arguments) is not tuple
                or len(self.arguments) != self.relation.arity
                or not all(identifier(argument) for argument in self.arguments)
                or not identifier(self.scope)):
            raise ValueError("Invalid relational atom")


@dataclass(frozen=True)
class Claim:
    atom: Atom
    negative: bool = False

    def __post_init__(self):
        if not isinstance(self.atom, Atom) or type(self.negative) is not bool:
            raise ValueError("Invalid claim")

    def truth(self, model: Mapping[Atom, bool | None]) -> bool | None:
        """Unknown is not false, including under negation."""
        value = model.get(self.atom)
        if value is None:
            return None
        if type(value) is not bool:
            raise ValueError("Expected a truth value or unknown")
        return not value if self.negative else value


@dataclass(frozen=True)
class FramedClaim:
    """A relation to a claim, with independent outer scope and polarity.

    Truth of the argument claim is not truth of this relation to it.
    """
    frame: Atom
    content: Claim
    negative: bool = False

    def __post_init__(self):
        if (not isinstance(self.frame, Atom) or not isinstance(self.content, Claim)
                or type(self.negative) is not bool):
            raise ValueError("Invalid framed claim")

    def truth(self, model: Mapping[tuple[Atom, Claim], bool | None]) -> bool | None:
        value = model.get((self.frame, self.content))
        if value is None:
            return None
        if type(value) is not bool:
            raise ValueError("Expected a truth value or unknown")
        return not value if self.negative else value
