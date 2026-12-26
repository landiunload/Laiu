"""Перенос пробных форм между двумя жанрами PUD и практикой ста разговоров."""
from collections import Counter
import re

import dialogue_practice as practice
import dialogue_release
import pud_laiu as pud
import trial_lexicon as lex


class Sample:
    """One current text per position or dialogue turn, Atlas words removed."""

    def __init__(self, rows):
        self.rows = rows
        self.counts = Counter(word for row in rows.values() for word in set(row))
        self.ranked = sorted(self.counts, key=lambda w: (-self.counts[w], w))
        self.tokens = Counter(word for row in rows.values() for word in row)

    def coverage(self, words):
        """Different forms, occurrences, rows without a remaining gap."""
        known = set(words)
        return (len(self.counts.keys() & known),
                sum(self.tokens[w] for w in known),
                sum(known.issuperset(row) for row in self.rows.values()))


def dialogues():
    pairs = practice.build(dialogue_release.build(), practice.edits())
    return {f"{pair.number:03d}{side}": text for pair in pairs
            for side, text in zip(dialogue_release.SIDES, (pair.a, pair.b), strict=True)}


def load():
    stock = pud.inventory()
    index = lex.build()
    deck = pud.build()
    cards = deck | pud.revisions(deck)
    current = [r for r in index["rows"] if r["version"] != "архив"]
    if (len(current) != 1000 or {r["sid"] for r in current} != cards.keys()
            or any(r["result"] == "ждёт" for r in current)):
        raise ValueError("Нужны 1 000 текущих текстов PUD с пересказами")

    def outside(words):
        return tuple(w for w in words if w not in stock)

    # Genre is in the ID. Positions 1–500 contain both genres, as do 501–1000.
    groups = {"n": {}, "w": {}}
    for card in cards.values():
        words = outside(card.words)
        if any(("PUD", word) in lex.ARCHIVE for word in words):
            raise ValueError(f"{card.sid} содержит снятое значение PUD")
        groups[card.sid[0]][str(card.position)] = words
    # Dialogue grammar allows final эт to be omitted (e.g. 057Б), unlike PUD.
    turns = {label: outside(re.findall(dialogue_release.WORD, text))
             for label, text in dialogues().items()}
    if (len(groups["n"]), len(groups["w"]), len(turns)) != (500, 500, 200):
        raise ValueError("Проверьте состав жанров и число реплик")
    if any(w not in index["entries"] for row in turns.values() for w in row):
        raise ValueError("Реплика содержит форму вне Атласа и словаря проб")
    return Sample(groups["n"]), Sample(groups["w"]), Sample(turns)


def candidates(news, wiki, talk):
    """Retrospective selection only. Never use the target to rank a source."""
    shared = talk.counts.keys() & (news.counts.keys() | wiki.counts.keys())
    return sorted(shared, key=lambda w: (-min(news.counts[w], wiki.counts[w]),
                                         -news.counts[w] - wiki.counts[w], w))


def tables(news, wiki, talk):
    yield "| Источник | Цель | Формы | Вхождения | Строки без неизвестных форм |"
    yield "| --- | --- | ---: | ---: | ---: |"
    for label, source, other, target in (
        ("Новости", news, "Энциклопедия", wiki),
        ("Энциклопедия", wiki, "Новости", news),
    ):
        for name, sample in ((other, target), ("Реплики", talk)):
            for words in (source.ranked[:9], source.ranked):
                types, hits, complete = sample.coverage(words)
                yield (f"| {label} · {len(words)} | {name} | {types}/{len(sample.counts)} "
                       f"| {hits}/{sample.tokens.total()} | {complete}/{len(sample.rows)} |")
    yield ""
    yield "| Форма | Новости | Энциклопедия | Реплики |"
    yield "| --- | ---: | ---: | ---: |"
    for w in candidates(news, wiki, talk):
        yield f"| `{w}` | {news.counts[w]} | {wiki.counts[w]} | {talk.counts[w]} |"


if __name__ == "__main__":
    print(*tables(*load()), sep="\n")
