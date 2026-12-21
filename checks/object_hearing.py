"""SOUND-01. Decode a collapsed signal without a pre-assigned codebook."""
import argparse
from collections import Counter, defaultdict
from itertools import product
import json
from pathlib import Path
import re
from typing import NamedTuple

from expression_persons import _profile

AXES = Path(__file__).with_name("laiya_pass42.mjs").read_text(encoding="utf-8-sig")


def axis(name):
    [data] = re.findall(rf"^const {name}=(\[.*?\]);", AXES, re.M)
    return tuple(json.loads(data))


PEOPLE, VERBS, OBJECTS = map(axis, ("persons", "verbs", "objects"))
EMOTIONAL = {"тим", "ро", "мэло", "рэл", "нэм", "мэу"}
TRANSITIVE = {"би", "бис", "пи", "мил", "та", "ко"}
TIMES = ("", "лэ", "ло", "лу")


def allowed(p, v, obj):
    """Finite projection checked on all neutral questions in Laiu.ObjectHearing."""
    if p == obj and p in ("и", "а"):
        return False
    return v in EMOTIONAL or (v in TRANSITIVE and bool(obj) and " " not in obj)


def heads(p, v, t, neg, focus):
    return tuple(x for x in (p, "бу" if focus == "subject" else "",
                             "ли" if neg else "", v, t,
                             "бу" if focus == "action" else "") if x)


def tails(obj, focus, question):
    return tuple(obj.split()) + ("бу",) * (focus == "object") + ("эм",) * question


class Meaning(NamedTuple):
    actor: str
    verb: str
    time: str
    negative: bool
    obj: str
    focus: str

    def parts(self, explicit=False, marked=False, question=True):
        t = "" if self.time == "лэ" and not explicit else self.time
        head = heads(self.actor, self.verb, t, self.negative, self.focus)
        if marked and self.obj:
            head += ("ас",)
        return head, tails(self.obj, self.focus, question)

    def signal(self, explicit=False, marked=False, pause=False, question=True):
        h, t = self.parts(explicit, marked, question)
        return _profile("".join(h) + ("|" if pause and self.obj else "") + "".join(t))


def meanings(typed, focus=True):
    for p, v, o in product(PEOPLE, VERBS, OBJECTS):
        if not (allowed(p, v, o) if typed else p != o):
            continue
        scope = ["none"]
        if focus:
            scope.extend(["subject", "action"])
            if o:
                scope.append("object")
        for t, neg, f in product(TIMES[1:], (False, True), scope):
            yield Meaning(p, v, t, neg, o, f)


def baseline(typed=False, question=False, focus=True):
    """Reproduce pass 42 and then restrict its domain. Never read its answers."""
    def insert(table, key, m):
        if table.setdefault(key, m) != m:
            table[key] = None

    raw, marked, selective = {}, {}, {}
    total = count = 0

    def spellings():
        for m in meanings(typed, focus):
            for explicit in range(1 + (m.time == "лэ")):
                h, t = m.parts(explicit, question=question)
                left, right = "".join(h), "".join(t)
                simple = _profile(left + right)
                with_as = _profile(left + "ас" + right) if m.obj else simple
                yield m, simple, with_as

    for m, simple, with_as in spellings():
        insert(raw, simple, m)
        insert(marked, with_as, m)
        total += 1
    for m, simple, with_as in spellings():
        insert(selective, with_as if m.obj and raw[simple] is None else simple, m)
        count += int(bool(m.obj) and raw[simple] is None)
    return (total, sum(1 for _ in meanings(typed, focus)), count,
            *(sum(v is None for v in table.values()) for table in (raw, selective, marked)))


def paused(words):
    """Any audible word boundary is possible. Its grammatical role is unknown."""
    for i in range(1, len(words)):
        yield _profile("".join(words[:i]) + "|" + "".join(words[i:]))


class Listener:
    """Analyze both sides independently. No table of complete phrases or choices."""
    def __init__(self, focus=True):
        self.left = defaultdict(list)
        self.right = defaultdict(list)
        first = ["none", "subject", "action"] if focus else ["none"]
        for p, v, t, neg, f, mark in product(PEOPLE, VERBS, TIMES, (False, True), first, (False, True)):
            if v not in EMOTIONAL | TRANSITIVE:
                continue
            h = heads(p, v, t, neg, f) + ("ас",) * mark
            for key in (_profile("".join(h)), *paused(h)):
                self.left[key].append((p, v, t or "лэ", neg, f, mark))
        for obj in OBJECTS:
            for f in (["none", "object"] if focus and obj else ["none"]):
                t = tails(obj, f, True)
                for key in (_profile("".join(t)), *paused(t)):
                    self.right[key].append((obj, f))

    def readings(self, sound):
        result = set()
        if not sound or sound.count("|") > 1 or sound != _profile(sound):
            return result
        for i in range(1, len(sound)):
            left = self.left.get(sound[:i])
            if not left:
                continue
            # Adjacent sounds can share one letter, or a pause can separate them.
            # In "та а | эм" the shared а is also a complete word.
            starts = (i-1, i+1) if sound[i] == "|" else (i-1, i)
            for j in starts:
                for o, f2 in self.right.get(sound[j:], ()):
                    for p, v, t, neg, f1, mark in left:
                        if mark and not o or f1 != "none" and f2 != "none":
                            continue
                        if allowed(p, v, o):
                            result.add(Meaning(p, v, t, neg, o, f1 if f2 == "none" else f2))
        return result


def compare(focus=True):
    reader = Listener(focus)
    counts, witnesses = Counter(), {}

    def unique(m, **options):
        sound = m.signal(**options)
        answers = reader.readings(sound)
        if m not in answers:
            raise ValueError(f"Декодер потерял допустимое чтение {m} {sound}")
        return len(answers) == 1

    for m in meanings(True, focus):
        counts["meanings"] += 1
        if unique(m):
            continue
        counts["ambiguous"] += 1
        options = {
            "time": m.time == "лэ" and unique(m, explicit=True),
            "marker": bool(m.obj) and unique(m, marked=True),
            "boundary": bool(m.obj) and unique(m, pause=True),
        }
        for kind, ok in options.items():
            counts["single_" + kind] += int(ok)
        if not any(options.values()):
            if m.time == "лэ" and m.obj:
                options["time_marker"] = unique(m, explicit=True, marked=True)
                options["time_boundary"] = unique(m, explicit=True, pause=True)
            if m.obj:
                options["marker_boundary"] = unique(m, marked=True, pause=True)
        # A listener can hear the boundary but does not know which word it follows.
        # Allow every placement, including before the final question marker.
        if not any(options.values()):
            for explicit, marked in product(range(1 + (m.time == "лэ")), range(1 + bool(m.obj))):
                h, t = m.parts(explicit, marked)
                for signal in paused(h + t):
                    answers = reader.readings(signal)
                    if m not in answers:
                        raise ValueError(f"Граница потеряла смысл {m} {signal}")
                    if answers == {m}:
                        options["other_boundary"] = True
        choice = next((name for name, ok in options.items() if ok), "unresolved")
        if choice == "unresolved":
            counts["without_object"] += int(not m.obj)
        counts[choice] += 1
        witnesses.setdefault(choice, m)
    return dict(counts), witnesses


def coverage():
    """Every emitted variant must have at least its own interpretation."""
    reader = Listener()
    total = 0
    for m in meanings(True):
        for explicit, marker in product(range(1 + (m.time == "лэ")), range(1 + bool(m.obj))):
            h, t = m.parts(explicit, marker)
            for sound in (m.signal(explicit, marker), *paused(h + t)):
                if m not in reader.readings(sound):
                    raise ValueError(f"Декодер потерял допустимое чтение {m} {sound}")
                total += 1
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-cuts", action="store_true", help="проверить каждое место паузы")
    args = parser.parse_args()
    print("Записи, значения, выборочные ас, неоднозначные без ас, с выборочным, со сплошным")
    print("Проход 42", baseline())
    for scopes in (False, True):
        print("С ограничением" if scopes else "Нейтральные вопросы", baseline(True, True, scopes))
        print(compare(scopes))
    if args.all_cuts:
        print("Разборы со всеми местами паузы", coverage())
