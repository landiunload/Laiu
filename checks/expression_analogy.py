"""2ж. Independent, optional stricter reading of EXPR analogies."""
from dataclasses import dataclass
from functools import cache
from itertools import product, pairwise
import re

from expression import ACTIONS, CLOCKS, Reader, Scene, costs, parse as prior, require, words
from expression_persons import CLEAR, PEOPLE
from pud_sounds import avoided

MOTION = ("ки", "ру", "роки")
ROLES = ("куа", "эн", "ин")
PLACES = ("там", "тив", "ти")
SPEED = ("ов", "нал", "ув")
BASES = ((True, ""), *((False, op) for op in SPEED), *((True, op) for op in SPEED))


@dataclass(frozen=True)
class Event:
    who: str
    verb: str
    time: str = ""
    path: tuple[str, str] | None = None

    def __post_init__(self):
        require(self.who in PEOPLE and self.verb in ACTIONS and self.time in ("", *CLOCKS))
        if self.path is not None:
            require(self.verb in MOTION and type(self.path) is tuple and len(self.path) == 2
                    and self.path[0] in ROLES and self.path[1] in PLACES)

    def text(self):
        return words(self.who, self.verb, self.time, *(self.path or ()))


@dataclass(frozen=True)
class Mapping:
    who: str
    verb: str
    time: str
    landmark: str | None


@dataclass(frozen=True)
class Claim:
    target: Event
    source: Event
    manner: bool
    speed: str

    def __post_init__(self):
        require(type(self.manner) is bool and (self.manner, self.speed) in BASES)
        if self.target.verb not in MOTION or self.source.verb not in MOTION:
            require(self.target.verb == self.source.verb and not self.speed)

    def full(self):
        def atom(ground):
            return words(self.target.text(), ground, "эн тэ", self.source.text(), "эт")
        grounds = (["нал тэпу"] if self.manner else []) + ([self.speed + " сиу"] if self.speed else [])
        return " на ".join(map(atom, grounds))

    def short(self):
        if not (self.manner and self.speed):
            return self.full()
        return words(self.target.text(), "тэ нал тэпу на", self.speed, "сиу эт эн тэ",
                     self.source.text(), "эт")

    def mapping(self):
        t, s = self.target, self.source
        if t.verb not in MOTION or (t.path and t.path[0]) != (s.path and s.path[0]):
            return None
        return Mapping(t.who, t.verb, t.time, t.path and t.path[1])


def transfer(base, change, manner, speed):
    """The place can change, its relation cannot be invented or reversed."""
    require(base.verb in MOTION and change.verb in MOTION)
    require((base.path is None) == (change.landmark is None))
    path = (base.path[0], change.landmark) if base.path else None
    return Claim(Event(change.who, change.verb, change.time, path), base, manner, speed)


def _event(r):
    who, verb = r.take(*PEOPLE), r.take(*ACTIONS)
    time = r.take(*CLOCKS, optional=True)
    role = r.take(*ROLES, optional=True)
    return Event(who, verb, time, (role, r.take(*PLACES)) if role else None)


def _source(r):
    r.take("эн")
    r.take("тэ")
    source = _event(r)
    r.take("эт")
    return source


def _full(r, target):
    op, feature = r.take(*SPEED), r.take("тэпу", "сиу")
    require(op == "нал" or feature == "сиу")
    source = _source(r)
    if not r.take("на", optional=True):
        return Claim(target, source, feature == "тэпу", op if feature == "сиу" else "")
    require(feature == "тэпу" and _event(r) == target)
    order = r.take(*SPEED)
    r.take("сиу")
    require(_source(r) == source)
    return Claim(target, source, True, order)


def _short(r, target):
    for w in ("тэ", "нал", "тэпу", "на"):
        r.take(w)
    order = r.take(*SPEED)
    r.take("сиу")
    r.take("эт")
    return Claim(target, _source(r), True, order)


def _read(text, mode):
    require(isinstance(text, str))
    r = Reader(text, {})
    target = _event(r)
    if mode is None:
        mode = _short if r.words[r.pos:r.pos+1] == ["тэ"] else _full
    claim = mode(r, target)
    require(r.pos == len(r.words))
    return claim


def parse(text):
    return _read(text, None)


def read_full(text):
    return _read(text, _full)


def read_short(text):
    return _read(text, _short)


@dataclass(frozen=True)
class Facts:
    occurs: bool
    manner: str | None = None
    speed: int | None = None

    def __post_init__(self):
        require(type(self.occurs) is bool and (self.manner is None or isinstance(self.manner, str)))
        require(self.speed is None or type(self.speed) is int and self.speed >= 0)


def evaluate(c, scene):
    """Check both known absences before returning unknown. Ground values
    are observations of a common scale, not degrees inferred from verbs."""
    x, y = scene.get(c.target), scene.get(c.source)
    if any(f is not None and not f.occurs for f in (x, y)):
        return False
    if x is None or y is None:
        return None
    tests = []
    if c.manner:
        tests.append(None if None in (x.manner, y.manner) else x.manner == y.manner)
    if c.speed:
        if None in (x.speed, y.speed):
            tests.append(None)
        else:
            order = "ов" if x.speed < y.speed else "ув" if x.speed > y.speed else "нал"
            tests.append(order == c.speed)
    return False if False in tests else None if None in tests else True


def _seams(text, vowels):
    return sum(a[-1] == b[0] and (b[0] in "аэиоу") == vowels for a, b in pairwise(text.split()))


@cache
def _avoided():
    return frozenset(avoided())


def _clear(text):
    ws = text.split()
    return all(re.sub(r"([аэиоу])\1+", r"\1", "".join(ws[i:j])) not in _avoided()
               for i in range(len(ws)) for j in range(i+1, min(i+4, len(ws))+1))


def compact(text, first, second):
    if not isinstance(first, Scene) or first != second:
        return text
    try:
        c = read_full(text)
    except ValueError:
        return text
    shorter = c.short()
    if (text == c.full() and costs(shorter)[0] < costs(text)[0] and read_short(shorter) == c
            and all(_seams(shorter, v) <= _seams(text, v) for v in (False, True))
            and _clear(shorter)):
        return shorter
    return text


def matrix():
    """Match the two finite Lean input domains, with independent stimuli."""
    matched = rejected = paired = 0
    scope = Scene("1", "2", "3", "4")
    for p, q, a, b, feature in product(PEOPLE, PEOPLE, ACTIONS, ACTIONS, ("тэпу", "сиу")):
        text = f"{p} {a} лу нал {feature} эн тэ {q} {b} ло эт"
        old = prior(text)
        if not (a in MOTION and b in MOTION or a == b and feature == "тэпу"):
            try:
                parse(text)
            except ValueError:
                rejected += 1
                continue
            raise ValueError(text)
        c = parse(text)
        require(c.full() == text and old.kind == "like" and old.fields == (feature,)
                and tuple(child.fields for child in old.children) == (
                    (p, "", a, "лу"), (q, "", b, "ло")))
        matched += 1
    for p, q, role, order in product(PEOPLE, PEOPLE, ("", *ROLES), SPEED):
        t = Event(p, "ру", "лу", (role, "там") if role else None)
        s = Event(q, "роки", "ло", (role, "тив") if role else None)
        m = Mapping(p, "ру", "лу", "там" if role else None)
        c = Claim(t, s, True, order)
        require(transfer(s, m, True, order) == c and c.mapping() == m)
        for text, reader in ((c.full(), read_full), (c.short(), read_short)):
            require(reader(text) == reader(" ".join(CLEAR.get(w, w) for w in text.split())) == c)
        require(compact(c.full(), scope, scope) == c.short())
        paired += 1
    return matched, rejected, paired


def outcomes():
    """Seven bases × eight target states × eight source states. The ternary
    number records all 64 results in order, including leading unknowns."""
    states = (None, Facts(False), Facts(True), Facts(True, "пешком", 3), Facts(True, "пешком", 5),
              Facts(True, "на лодке", 3), Facts(True, speed=3), Facts(True, "пешком"))
    t, s = Event("а", "ру", "лу", ("куа", "там")), Event("и", "роки", "ло", ("куа", "тив"))
    rows = []
    for manner, speed in BASES:
        c = Claim(t, s, manner, speed)
        reverse = Claim(s, t, manner, {"ув": "ов", "ов": "ув"}.get(speed, speed))
        cells = []
        signature = 0
        for first, second in product(states, repeat=2):
            scene = {t: first, s: second}
            result = evaluate(c, scene)
            require(evaluate(reverse, scene) is result and evaluate(parse(c.full()), scene) is result
                    and evaluate(parse(c.short()), scene) is result)
            cells.append(result)
            signature = signature * 3 + {None: 0, False: 1, True: 2}[result]
        rows.append((cells.count(True), cells.count(False), cells.count(None), signature))
    return rows


if __name__ == "__main__":
    print("Сохранено, отклонено, проверено пар", matrix())
    for basis, row in zip(BASES, outcomes(), strict=True):
        print(basis, "истина, ложь, неизвестно", row[:3])
