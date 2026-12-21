"""EXPR-01 · explicit number and politeness in both subject positions."""
from itertools import groupby, permutations, product

# Same order as Syntax.Person.all. Only the six non-identity forms are overridden.
PEOPLE = ("и", "а", "у", "о", "э", "ии", "ила", "инэ", "аа", "ааа", "уу", "оо", "ээ")
CLEAR = dict(zip(PEOPLE, ("и", "а", "у", "о", "э", "имэ", "ила", "инэ",
                         "амэ", "авэ", "умэ", "омэ", "эмэ"), strict=True))
_STANDARD = {word: person for person, word in CLEAR.items()}


def normalize_word(word):
    return _STANDARD.get(word, word)


def _profile(text):
    """As in Phonology.withoutSoundLength, collapse after removing spaces."""
    return "".join(char for char, _ in groupby(text.replace(" ", "")))


def person_word(person, *, loss=False, alternatives=None):
    """Choose independently for one role. Only narrow a mutually known domain."""
    peers = PEOPLE if alternatives is None else tuple(alternatives)
    if person not in peers or any(q not in CLEAR for q in peers):
        raise ValueError("Ожидаются известные лица, включая выбранное")
    if loss and any(q != person and _profile(q) == _profile(person) for q in peers):
        return CLEAR[person]
    return person


def matrix():
    """Count complete spoken profiles, checking both parses before simulating loss."""
    from expression import CLOCKS, JOINT, parse, say

    ordinary, clear = set(), set()
    rows = 0
    forms = {p: person_word(p, loss=True) for p in PEOPLE}
    for p, q, (a, b), verb, time, neg in product(
            PEOPLE, PEOPLE, permutations(JOINT, 2), ("но", "ру", "ки", "роки"),
            CLOCKS, ("", "ли ")):
        header = f" лэ {a} на {b} тэ "
        tail = f" {neg}{verb} {time} эт"
        simple = p + header + q + tail
        explicit = forms[p] + header + forms[q] + tail
        thought = parse(simple)
        if say(thought, True) != simple or parse(explicit) != thought:
            raise ValueError((simple, explicit))
        ordinary.add(_profile(simple))
        clear.add(_profile(explicit))
        rows += 1
    return rows, len(ordinary), len(clear)


if __name__ == "__main__":
    print("Сочетаний, обычных и явных звуковых форм", matrix())
