"""Direct objects grouped under one or more affirmative predicates.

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


def parse_actions(text):
    """A closed frame has one actor and one clock. A verb starts a new list."""
    groups = _groups(text)
    if not groups or len(groups) < 3 or len(groups[0]) < 4:
        return None
    who, marker, *first = groups[0]
    if who not in PEOPLE or marker != "тэ" or groups[-1][-1] != "эт":
        return None
    groups[0] = first
    groups[-1].pop()
    if len(first) not in (2, 3):
        return None
    time = first.pop(1) if len(first) == 3 else ""
    if time not in TIMES:
        return None
    seen = {who}
    row = []
    verb = None
    heads = 0
    for words in groups:
        if len(words) == 2 and words[0] in VERBS and words[0] != verb:
            verb = words.pop(0)
            heads += 1
        if len(words) != 1 or not verb or words[0] in seen or not _object(who, words[0]):
            return None
        seen.add(words[0])
        row.append(Clause(who, verb, time, words[0]))
    return tuple(row) if 1 < heads < len(row) else None


def expand_actions(text):
    row = parse_actions(text)
    return _render(row) + _period(text) if row else None


@lru_cache(maxsize=256)
def _sound(word):
    return _profile(word)


def readings(signal, *, clear_only=False):
    """Enumerate flat and framed grammars, including switched actors and times.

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

    def predicates(pos, who, prior_time=""):
        for neg, q in take(pos, ("", "ли")):
            for verb, r in take(q, VERBS):
                for t, s in take(r, TIMES):
                    for obj, end in take(s, objects):
                        if _object(who, obj):
                            yield Clause(who, verb, t or prior_time, obj, bool(neg)), end

    def actions(start, prior):
        for actor, p in take(start, persons + (("",) if prior else ())):
            yield from predicates(p, actor or prior)

    def framed(row, pos):
        # A listener must also consider a repeated or changed explicit time
        # and a local negation, even though neither is generated here.
        if len(row) >= 2 and any(end == len(signal) for _, end in take(pos, ("эт",))):
            found.add(row)
        if len(row) >= MAX_ITEMS:
            return
        prior = row[-1]
        for _, start in take(pos, ("на",)):
            for clause, end in predicates(start, prior.who, prior.time):
                framed((*row, clause), end)
            if not prior.negative:
                for obj, end in take(start, objects):
                    if obj != prior.who and obj != prior.obj:
                        framed((*row, prior._replace(obj=obj)), end)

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
    for who, pos in take(0, persons):
        for _, start in take(pos, ("тэ",)):
            for first, end in predicates(start, who):
                framed((first,), end)
    return found


def _checked(text, clauses, short, clear_only):
    cost = profile(short)
    if cost.geminate or cost.restart:
        return None
    if cost.beats >= min(profile(text.lower()).beats, profile(_render(clauses, shared=True)).beats):
        return None
    if readings(_profile(short), clear_only=clear_only) != {clauses}:
        return None
    return short + _period(text)


def shorten(text, *, clear_only=False):
    """Return a strictly shorter, independently recovered form, or None."""
    clauses = parse_full(text)
    if not clauses:
        return None
    objects = " на ".join(CLEAR.get(c.obj, c.obj) for c in clauses)
    short = " ".join((*clauses[0].head(), objects))
    if parse_short(short) != clauses:
        return None
    return _checked(text, clauses, short, clear_only)


def shorten_actions(text):
    """Preserve order. Merge only adjacent equal predicates inside one frame."""
    row = parse_full(text)
    if not row or len(row) < 3:
        return None
    words = [CLEAR[row[0].who], "тэ", *row[0].head(False)]
    for i, clause in enumerate(row):
        if i:
            words.append("на")
            if clause.verb != row[i-1].verb:
                words.append(clause.verb)
        words.append(CLEAR.get(clause.obj, clause.obj))
    short = " ".join((*words, "эт"))
    if parse_actions(short) != row:
        return None
    return _checked(text, row, short, False)


def _measure(rows, shorten_row, separate=None):
    """All baselines use exactly the same accepted inputs."""
    total = used = full = shared = split = compact = 0
    for clauses in rows:
        original = _render(clauses)
        result = shorten_row(original)
        total += 1
        if result:
            used += 1
            full += profile(original).beats
            shared += profile(_render(clauses, shared=True)).beats
            if separate:
                split += profile(separate(clauses)).beats
            compact += profile(result).beats
    if separate:
        return total, used, full, shared, split, compact
    return total, used, full, shared, compact


def compare(*, clear_only=False):
    """Balanced sample. Count savings only on accepted inputs."""
    pairs = product(PEOPLE, VERBS, TIMES, permutations(NOUNS, 2))
    rows = (tuple(Clause(who, verb, t, obj) for obj in pair) for who, verb, t, pair in pairs)
    return _measure(rows, lambda text: shorten(text, clear_only=clear_only))


def action_samples():
    """Three list shapes, each sampled with nouns and with a pronoun."""
    for who, (a, b), time, targets in product(
            PEOPLE, permutations(VERBS, 2), TIMES,
            (("ар", "ну", "там", "тив"), ("там", "тив", "оо", "ир"))):
        for verbs in ((a, a, b), (a, b, b), (a, a, b, b)):
            yield tuple(Clause(who, v, time, obj) for v, obj in zip(verbs, targets[:len(verbs)], strict=True))


def compare_actions():
    return _measure(action_samples(), shorten_actions)


def three_predicates():
    for who, (a, b, c), time in product(PEOPLE, permutations(VERBS, 3), TIMES):
        yield tuple(Clause(who, v, time, obj)
                    for v, obj in zip((a, a, b, c), ("ар", "ну", "тив", "там"), strict=True))


def compare_three():
    def separate(row):
        # Give the first standalone sentence its shortest object list
        # without charging pauses or applying the acoustic filter to the baseline.
        pair = " ".join((*row[0].head(), row[0].obj, "на", row[1].obj))
        return ". ".join((pair, _render(row[2:3]), _render(row[3:])))

    return _measure(three_predicates(), shorten_actions, separate)


if __name__ == "__main__":
    print("Всего, сокращено, доли полной формы, без повтора лица, с рядом дополнений")
    print("Оба набора местоимений", compare())
    print("Только ясные формы", compare(clear_only=True))
    print("Несколько действий", compare_actions())
    print("Три глагола, перед итогом отдельно доли трёх реплик", compare_three())
