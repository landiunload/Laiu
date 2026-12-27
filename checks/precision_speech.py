"""Read the condition, source, possibility, continuation and year separately.

The field vocabulary is shared with the existing readers. Only the canonical
one-to-four digit years of the common calendar are in this speech exercise.
"""
from dataclasses import dataclass, replace

from expression_persons import PEOPLE, normalize_word
from sense_frequency import inventory


ACTIONS = ("ки", "мит", "киран")
MODALS = ("ми", "лип", "тал", "тил", "мэру")
TIMES = ("", "ло", "лэ", "лу")
NUMBERS = {w: int(v["d"].split()[1]) for w, v in inventory().items()
           if v["d"].startswith("число ")}
DIGITS = {n: w for w, n in NUMBERS.items()}


def _year(n):
    return type(n) is int and 1 <= n <= 9999


def _ordinal(n):
    if not _year(n):
        raise ValueError(n)
    return ["ит", *(DIGITS[part] for rank in (1000, 100, 10, 1)
                    if (part := n // rank % 10 * rank))]


def _read_anchor(words):
    if len(words) < 3 or words[-1] != "тумо":
        raise ValueError("Incomplete year")
    if len(words) == 3 and words[1] in ("то", "во"):
        return words[1]
    if words[1] != "ит" or not 4 <= len(words) <= 7:
        raise ValueError("Expected ordinal")
    n = sum(NUMBERS.get(w, 0) for w in words[2:-1])
    if _ordinal(n) != words[1:-1]:
        raise ValueError("Noncanonical year")
    return n


@dataclass(frozen=True)
class Context:
    near: frozenset[int] = frozenset()
    far: frozenset[int] = frozenset()

    def __post_init__(self):
        if not all(map(_year, self.near | self.far)):
            raise ValueError("Year outside the exercise")

    def unique(self, point):
        if point not in ("то", "во"):
            raise ValueError(point)
        candidates = self.near if point == "то" else self.far
        return next(iter(candidates)) if len(candidates) == 1 else None


@dataclass(frozen=True)
class Clause:
    who: str
    verb: str
    tense: str = ""
    mode: str = ""
    continuation: str = "plain"

    def __post_init__(self):
        if (self.who not in PEOPLE or self.verb not in ACTIONS or self.tense not in TIMES
                or self.mode and self.mode not in MODALS
                or self.continuation not in ("plain", "modal", "action")
                or not self.mode and self.continuation != "plain"):
            raise ValueError(self)

    def words(self):
        words = [self.who, self.mode or self.verb]
        if self.tense:
            words.append(self.tense)
        if self.mode:
            if self.continuation == "modal":
                words.append(self.mode)
            words.append(self.verb)
            if self.continuation == "action":
                words.append(self.verb)
        return words


def _clause(words):
    if len(words) < 2:
        raise ValueError("Incomplete clause")
    person, head, *rest = words
    person = normalize_word(person)
    tense = rest.pop(0) if rest and rest[0] in TIMES else ""
    if not rest:
        return Clause(person, head, tense)
    if head not in MODALS:
        raise ValueError("Unexpected complement")
    if len(rest) == 1:
        return Clause(person, rest[0], tense, head)
    if len(rest) == 2 and rest[0] in (head, rest[1]):
        return Clause(person, rest[1], tense, head, "modal" if rest[0] == head else "action")
    raise ValueError("Broken continuation")


@dataclass(frozen=True)
class Message:
    claim: Clause
    condition: Clause | None = None
    estimate: bool = False
    possible: bool = False
    year: int | str | None = None

    def __post_init__(self):
        if self.year not in (None, "то", "во") and not _year(self.year):
            raise ValueError(self.year)

    def render(self):
        words = []
        if self.condition:
            words.extend(["им", *self.condition.words(), ","])
        if self.estimate:
            words.extend(["мэн", "тэпоум", ","])
        if self.possible:
            words.append("эли")
        words.extend(self.claim.words())
        if self.year is not None:
            marker = [self.year] if isinstance(self.year, str) else _ordinal(self.year)
            words.extend(["ин", *marker, "тумо"])
        return " ".join(words).replace(" ,", ",") + "."

    def expand(self, context):
        if not isinstance(self.year, str):
            return self
        year = context.unique(self.year)
        return replace(self, year=year) if year is not None else None

    def refer(self, context, point):
        """Shorten an explicit year only when the listener can restore it."""
        if not _year(self.year):
            raise ValueError("Name the intended year first")
        return replace(self, year=point) if context.unique(point) == self.year else self

    def asserted_action(self):
        """Is the event itself directly asserted? This never verifies its truth."""
        if self.condition or self.estimate or self.possible or self.claim.mode:
            return None
        return self.claim, self.year


def parse(text):
    """Read one statement, leaving unresolved demonstratives intact."""
    words = text.strip().removesuffix(".").replace(",", " , ").split()
    try:
        condition = None
        if words[:1] == ["им"]:
            boundary = words.index(",")
            condition = _clause(words[1:boundary])
            words = words[boundary + 1:]
        estimate = words[:3] == ["мэн", "тэпоум", ","]
        if estimate:
            words = words[3:]
        possible = words[:1] == ["эли"]
        if possible:
            words = words[1:]
        year = None
        if "ин" in words:
            start = words.index("ин")
            year = _read_anchor(words[start:])
            words = words[:start]
        return Message(_clause(words), condition, estimate, possible, year)
    except ValueError:
        return None
