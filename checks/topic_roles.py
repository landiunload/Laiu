"""TALK 094. Где куа и лэм попали в одно предложение и что следует из порядка."""
from collections import Counter

import pud_laiu as pud


def sentences(form):
    source = pud.TOKEN.findall(form)
    if "".join(source) != form:
        raise ValueError("Не все символы входят в запись корпуса")
    tokens = []
    for token in source:
        if token in (".", "?", "!"):
            if tokens:
                yield tuple(tokens)
                tokens.clear()
        elif token != " ":
            tokens.append(token)
    if tokens:
        yield tuple(tokens)


def order(sentence):
    positions = [t for t in sentence if t in {"куа", "лэм"}]
    if len(set(positions)) < 2:
        return None
    changes = sum(a != b for a, b in zip(positions, positions[1:]))
    if changes > 1:
        return "оба"
    return " → ".join((positions[0], positions[-1]))


def adjacent(sentence):
    return any(a == "куа" and c == "лэм" and (b.isalpha() or b.startswith("‹"))
               for a, b, c in zip(sentence, sentence[1:], sentence[2:]))


def samples():
    for card, _, result, _ in pud.latest_reviews(pud.build(), through=pud.REPEAT):
        if {"куа", "лэм"} <= set(card.words):
            yield card.position, result, [s for s in sentences(card.form) if order(s)]


def main():
    grouped = Counter()
    for pos, result, both in sorted(samples()):
        for sentence in both:
            grouped[order(sentence), result] += 1
            shape = " ".join(w for w in sentence if w in {"куа", "лэм"})
            print(f"{pos:03} · {shape} · {result}" + (" · куа X лэм" if adjacent(sentence) else ""))
    for (pattern, result), n in sorted(grouped.items()):
        print(f"{pattern} · {result} · {n}")


if __name__ == "__main__":
    main()
