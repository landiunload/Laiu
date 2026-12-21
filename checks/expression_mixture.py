"""EXPR-01/04 experiment. Local intensities and independent observation slots."""
from dataclasses import dataclass, replace
from itertools import product

from expression import (CLOCKS, STRENGTH, Node, Reader, attitude, changing, costs,
                        parse as prior, require, say, words)
from expression_persons import CLEAR, PEOPLE, _profile as profile

FEELINGS = ("мэу", "нэм")
LEVELS = ("", *STRENGTH)
DIRECT = ("и", "а")


@dataclass(frozen=True)
class Feeling:
    who: str
    verb: str
    time: str
    negative: bool = False
    degree: str = ""
    target: Node | str | None = None  # proposition, person, or no stated object

    def __post_init__(self):
        require(self.who in PEOPLE and self.verb in FEELINGS and self.time in CLOCKS)
        require(type(self.negative) is bool and self.degree in LEVELS)
        t = self.target
        if isinstance(t, Node):
            require(t.kind == "action" and not t.children and len(t.fields) == 4)
            who, neg, verb, time = t.fields
            require(who in PEOPLE and neg in ("", "ли") and
                    verb in ("ки", "роки", "но", "ру") and time in CLOCKS)
        elif t is not None:
            require(self.verb == "нэм" and t in PEOPLE and not (self.who == t and t in DIRECT))

    def text(self, mark=False, clear=False):
        who = CLEAR[self.who] if clear else self.who
        head = words(who, "ли" if self.negative else "", self.verb, self.time)
        if isinstance(self.target, Node):
            actor, *rest = self.target.fields
            return words(head, self.degree, "тэ", CLEAR[actor] if clear else actor, *rest, "эт")
        obj = CLEAR[self.target] if clear and self.target else self.target
        return words(head, "ас" if mark and obj else "", obj, self.degree)

    def stance(self):
        require(isinstance(self.target, Node))
        return attitude(self.who, self.verb, self.target, self.time,
                        "ли" if self.negative else "", degree=self.degree)


@dataclass(frozen=True)
class Pair:
    link: str
    left: Feeling
    right: Feeling

    def __post_init__(self):
        require(isinstance(self.left, Feeling) and isinstance(self.right, Feeling))
        require(self.link in ("на", "эна", "лэлэ", "оту"))
        if self.link == "лэлэ":
            require(self.left.time == self.right.time == "лэ")
        if self.link == "оту":
            require(CLOCKS.index(self.left.time) <= CLOCKS.index(self.right.time))

    def full(self, clear=False):
        a, b = self.left.text(clear=clear), self.right.text(clear=clear)
        if self.link == "оту":
            return f"оту тэ {a} эт, {b}"
        if self.link == "лэлэ":
            return f"лэлэ {a} на {b}"
        return words(a, self.link, b)

    def short(self):
        """Only shorten one uninterrupted turn, with unambiguous I/you."""
        a, b = self.left, self.right
        if (a.who != b.who or a.who not in DIRECT or a.negative or b.negative or
                not isinstance(a.target, Node) or a.target != b.target or
                a.target.fields[0] not in DIRECT):
            return None
        if self.link == "лэлэ" and a.verb != b.verb:
            head = words(a.who, "лэ", a.verb, a.degree, "на", b.verb, b.degree)
        elif self.link == "на" and (form := changing(a.stance(), b.stance())):
            head = words(*form)
        else:
            return None
        result = words(head, "тэ", say(a.target), "эт")
        require(parse(result) == parse(self.full()) == self)
        return result

    def correct(self, expected, updated):
        require(self.right == expected)
        result = replace(self, right=updated)
        require(parse(result.full()) == result)
        return result


def _target(r):
    start = r.pos
    target = r.frame(0)
    require(target.kind == "action" and
            r.words[start:r.pos] == ["тэ", *say(target).split(), "эт"])
    return target


def _feeling(r):
    who = r.take(*PEOPLE)
    neg = bool(r.take("ли", optional=True))
    verb, time = r.take(*FEELINGS), r.take(*CLOCKS)
    mark = r.take("ас", optional=True)
    obj = r.take(*PEOPLE, optional=not mark)
    degree = r.take(*STRENGTH, optional=True)
    target = obj or None
    if not obj and r.words[r.pos:r.pos+1] == ["тэ"]:
        target = _target(r)
    return Feeling(who, verb, time, neg, degree, target)


def _joint(r):
    who = r.take(*PEOPLE)
    r.take("лэ", "лэлэ")
    x = r.take(*FEELINGS)
    dx = r.take(*STRENGTH, optional=True)
    r.take("на")
    y = r.take(*FEELINGS)
    require(x != y)
    dy = r.take(*STRENGTH, optional=True)
    child = _target(r)
    return Pair("лэлэ", Feeling(who, x, "лэ", degree=dx, target=child),
                Feeling(who, y, "лэ", degree=dy, target=child))


def _read(r):
    if r.take("оту", optional=True):
        r.take("тэ")
        anchor = _feeling(r)
        r.take("эт")
        r.take(",")
        return Pair("оту", anchor, _feeling(r))
    if r.take("лэлэ", optional=True):
        left = _feeling(r)
        r.take("на")
        return Pair("лэлэ", left, _feeling(r))
    if r.words[1:2] in (["лэ"], ["лэлэ"]):
        return _joint(r)
    left = _feeling(r)
    join = r.take("на", "эна")
    if join == "на" and r.pos < len(r.words) and r.words[r.pos] in CLOCKS:
        # EXPR-04 keeps the spoken order, even when the second time is earlier.
        require(left.target is None)
        time, level = r.take(*CLOCKS), r.take(*STRENGTH)
        left = replace(left, target=_target(r))
        right = replace(left, time=time, degree=level)
        require(changing(left.stance(), right.stance()))
        return Pair("на", left, right)
    return Pair(join, left, _feeling(r))


def parse(text):
    require(type(text) is str)
    r = Reader(text.replace(",", " , "), {})
    require(len(r.words) <= 26)
    result = _read(r)
    require(r.pos == len(r.words))
    return result


def timing(p, first, second):
    """Only the asserted temporal relation. None also covers an unasserted link."""
    for span in (first, second):
        if span is not None:
            require(type(span) is tuple and len(span) == 2 and
                    all(type(t) is int for t in span) and 0 <= span[0] < span[1])
    if first is None or second is None:
        return None
    if p.link == "оту":
        return first[1] <= second[0]
    if p.link == "лэлэ":
        return first[0] < second[1] and second[0] < first[1]
    return None


def matrix():
    count = compact = 0
    for p, q, x, y, neg in product(PEOPLE, PEOPLE, LEVELS, LEVELS, ("", "ли")):
        one = Feeling(p, "мэу", "лэ", degree=x, target=prior("а роки лу"))
        two = Feeling(q, "нэм", "лэ", degree=y, target=prior(words("а", neg, "роки лу")))
        pair = Pair("лэлэ", one, two)
        require(parse(pair.full()) == parse(pair.full(True)) == pair)
        require(prior(pair.full()) == Node("joint", (), (one.stance(), two.stance())))
        short = words(p, "лэ мэу", x, "на нэм", y, "тэ а роки лу эт")
        if p == q and not neg:
            require(parse(short) == pair)
        eligible = p == q and not neg and p in DIRECT
        require(pair.short() == (short if eligible else None))
        count += 1
        compact += eligible
    return count, compact


def objects():
    """Only the fixed frame 'и нэм лэ …'. Costs of selective marking are explicit."""
    profiles = [set() for _ in range(5)]
    extra = 0
    for obj, level in product((None, *(p for p in PEOPLE if p != "и")), LEVELS):
        bare = Feeling("и", "нэм", "лэ", degree=level)
        f = replace(bare, target=obj)
        mark = obj is not None and profile(f.text(clear=True)) == profile(bare.text())
        extra += mark
        variants = ((False, False), (True, False), (False, True), (True, True), (mark, True))
        for keys, (marker, clear) in zip(profiles, variants, strict=True):
            text = f.text(marker, clear)
            r = Reader(text, {})
            require(_feeling(r) == f and r.pos == len(r.words))
            keys.add(profile(text))
    return [len(keys) for keys in profiles], extra


if __name__ == "__main__":
    print("Сочетаний и автоматических сокращений", matrix())
    print("Профили и добавления ас", objects())
    for example in ("и лэ мэу ааму на нэм ооу тэ а роки лу эт",
                    "и нэм ло ааму на лэ ооу тэ а роки лу эт",
                    "оту тэ и нэм ло эт, и нэм ло",
                    "лэлэ и нэм лэ а ааму на о нэм лэ у ооу"):
        pair = parse(example)
        for label, text in (("Полная", pair.full()), ("Краткая", pair.short())):
            if text:
                print(label, costs(text.replace(",", "")), text)
