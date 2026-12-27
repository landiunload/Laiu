"""One affirmative relation to each target in a flat row of two to four.

Separate parsers for clauses and lists. The speech decoder sees only an
unsegmented string with runs collapsed, never a table of expected answers.
"""
from functools import lru_cache
from itertools import permutations, product
from typing import NamedTuple

from expression_persons import CLEAR, PEOPLE, _profile, normalize_word
from preference_profiles import profile

VERBS = ("мил", "рэл", "мэло", "тим", "ро", "нэм", "пи")
NOUNS = ("там", "тив", "ти", "ар", "ну", "мон", "ир", "ари")
TIMES = ("", "ло", "лэ", "лу")
MAX_ITEMS = 4


class Clause(NamedTuple):
    who: str
    verb: str
    time: str
    obj: str
    negative: bool = False

    def head(self, subject=True):
        return tuple(filter(None, (CLEAR[self.who] if subject else "",
                                   "ли" if self.negative else "", self.verb, self.time)))


def _groups(text):
    if not isinstance(text, str) or len(text) > 160:
        return None
    groups = [[]]
    for word in text.strip().lower().removesuffix(".").split():
        if word == "на":
            groups.append([])
        else:
            groups[-1].append(normalize_word(word))
    return groups if 2 <= len(groups) <= MAX_ITEMS and all(groups) else None


def _object(who, obj):
    return (obj in PEOPLE or obj in NOUNS) and not (who == obj and who in ("и", "а"))


def parse_full(text):
    """Only the previous subject may be inherited. Re-read each clock."""
    groups = _groups(text)
    if not groups:
        return None
    clauses = []
    who = None
    for words in groups:
        if words[0] in PEOPLE:
            who = words.pop(0)
        if not who or not words:
            return None
        negative = words[0] == "ли"
        if negative:
            words.pop(0)
        if len(words) not in (2, 3) or words[0] not in VERBS:
            return None
        t = words[1] if len(words) == 3 else ""
        if t not in TIMES or not _object(who, words[-1]):
            return None
        clauses.append(Clause(who, words[0], t, words[-1], negative))
    return tuple(clauses)


def parse_short(text):
    """A single head scopes over one bare object per list position."""
    groups = _groups(text)
    if not groups or len(groups[0]) not in (3, 4) or any(len(g) != 1 for g in groups[1:]):
        return None
    who, verb, *tail = groups[0]
    t = tail[0] if len(tail) == 2 else ""
    if who not in PEOPLE or verb not in VERBS or t not in TIMES:
        return None
    objects = [g[-1] for g in groups]
    if len(set(objects)) != len(objects) or who in objects or not all(_object(who, o) for o in objects):
        return None
    return tuple(Clause(who, verb, t, obj) for obj in objects)


def _render(clauses, shared=False):
    return " на ".join(" ".join((*c.head(not shared or i == 0), CLEAR.get(c.obj, c.obj)))
                       for i, c in enumerate(clauses))


def _period(text):
    return "." if text.rstrip().endswith(".") else ""


def expand(text):
    clauses = parse_short(text)
    return _render(clauses) + _period(text) if clauses else None


@lru_cache(maxsize=256)
def _sound(word):
    return _profile(word)


def readings(signal, *, clear_only=False):
    """Enumerate both grammars in a lossy channel, including switched actors.

    The first sound of a word may have merged with the preceding word.
    Every branch is bounded by the grammar, even when a vowel disappears.
    """
    if not signal or len(signal) > 160:
        return set()
    persons = tuple(CLEAR.values()) if clear_only else tuple(dict.fromkeys((*PEOPLE, *CLEAR.values())))
    objects = persons + NOUNS
    found = set()

    def take(pos, choices):
        for word in choices:
            key = _sound(word)
            if pos and key.startswith(signal[pos-1]):
                key = key[1:]
            if signal.startswith(key, pos):
                yield normalize_word(word), pos + len(key)

    def actions(start, prior):
        for actor, p in take(start, persons + (("",) if prior else ())):
            who = actor or prior
            for neg, q in take(p, ("", "ли")):
                for verb, r in take(q, VERBS):
                    for t, s in take(r, TIMES):
                        for obj, end in take(s, objects):
                            if _object(who, obj):
                                yield Clause(who, verb, t, obj, bool(neg)), end

    def more(row, pos, compact):
        if pos == len(signal) and len(row) >= 2:
            found.add(row)
        if len(row) >= MAX_ITEMS:
            return
        for _, start in take(pos, ("на",)):
            if compact:
                for obj, end in take(start, objects):
                    if obj != row[0].who and all(c.obj != obj for c in row):
                        more((*row, row[0]._replace(obj=obj)), end, True)
            else:
                for clause, end in actions(start, row[-1].who):
                    more((*row, clause), end, False)

    for first, pos in actions(0, None):
        more((first,), pos, False)
        if not first.negative and first.who != first.obj:
            more((first,), pos, True)
    return found


def shorten(text, *, clear_only=False):
    """Return a strictly shorter, independently recovered form, or None."""
    clauses = parse_full(text)
    if not clauses:
        return None
    objects = " на ".join(CLEAR.get(c.obj, c.obj) for c in clauses)
    short = " ".join((*clauses[0].head(), objects))
    if parse_short(short) != clauses:
        return None
    cost = profile(short)
    if cost.geminate or cost.restart:
        return None
    if cost.beats >= min(profile(text.lower()).beats, profile(_render(clauses, shared=True)).beats):
        return None
    if readings(_profile(short), clear_only=clear_only) != {clauses}:
        return None
    return short + _period(text)


def compare(*, clear_only=False):
    """Balanced sample. Count savings only on accepted inputs."""
    total = used = full = shared = compact = 0
    for who, verb, t, pair in product(PEOPLE, VERBS, TIMES, permutations(NOUNS, 2)):
        clauses = tuple(Clause(who, verb, t, obj) for obj in pair)
        original = _render(clauses)
        result = shorten(original, clear_only=clear_only)
        total += 1
        if result:
            used += 1
            full += profile(original).beats
            shared += profile(_render(clauses, shared=True)).beats
            compact += profile(result).beats
    return total, used, full, shared, compact


if __name__ == "__main__":
    print("Всего, сокращено, доли полной формы, без повтора лица, с рядом дополнений")
    print("Оба набора местоимений", compare())
    print("Только ясные формы", compare(clear_only=True))
