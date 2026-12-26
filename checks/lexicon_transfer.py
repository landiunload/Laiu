"""Перенос пробных форм между двумя жанрами PUD и практикой ста разговоров."""
import argparse
from collections import Counter
import re

import dialogue_practice as practice
import dialogue_release
import pud_laiu as pud
import trial_lexicon as lex


class Sample:
    """One current text per position or dialogue turn, Atlas words removed."""

    def __init__(self, rows, results=None):
        self.rows = rows
        self.results = results
        self.counts = Counter(word for row in rows.values() for word in set(row))
        self.ranked = sorted(self.counts, key=lambda w: (-self.counts[w], w))
        self.tokens = Counter(word for row in rows.values() for word in row)

    def coverage(self, words):
        """Different forms, occurrences, rows without a remaining gap."""
        known = set(words)
        return (len(self.counts.keys() & known),
                sum(self.tokens[w] for w in known),
                sum(known.issuperset(row) for row in self.rows.values()))

    def outcomes(self, words, *, complete):
        """One reading per sentence with full coverage or at least one match."""
        if self.results is None:
            raise ValueError("Для реплик нет сопоставимой оценки целого сообщения")
        known = set(words)
        matches = known.issuperset if complete else known.intersection
        return Counter(self.results[k] for k, row in self.rows.items() if matches(row))


def dialogues():
    pairs = practice.build(dialogue_release.build(), practice.edits())
    return {f"{pair.number:03d}{side}": text for pair in pairs
            for side, text in zip(dialogue_release.SIDES, (pair.a, pair.b), strict=True)}


def load(*, historical=False):
    stock = pud.inventory()
    index = lex.build(historical=historical)
    deck = pud.build()
    if historical:
        updates = pud.revisions(deck)
        reviews = list(pud.reviews(deck, require_all=True))
        reviews.extend(pud.reviews(updates, pud.RETEST, require_all=True))
    else:
        reviews = pud.latest_reviews(deck)
    cards = {c.sid: (c, result) for c, _, result, _ in reviews}
    current = [r for r in index["rows"] if r["version"] != "архив"]
    if (len(current) != 1000 or len(cards) != 1000 or
            {r["sid"]: (r["position"], r["result"]) for r in current} !=
            {sid: (c.position, result) for sid, (c, result) in cards.items()}):
        raise ValueError("Нужны 1 000 текущих текстов PUD с пересказами")

    def outside(words):
        return tuple(w for w in words if w not in stock)

    # Genre is in the ID. Positions 1–500 contain both genres, as do 501–1000.
    groups = {"n": {}, "w": {}}
    results = {"n": {}, "w": {}}
    for card, result in cards.values():
        words = outside(card.words)
        if any(("PUD", word) in lex.ARCHIVE for word in words):
            raise ValueError(f"{card.sid} содержит снятое значение PUD")
        groups[card.sid[0]][str(card.position)] = words
        results[card.sid[0]][str(card.position)] = result
    # Dialogue grammar allows final эт to be omitted (e.g. 057Б), unlike PUD.
    turns = {label: outside(re.findall(dialogue_release.WORD, text))
             for label, text in dialogues().items()}
    if (len(groups["n"]), len(groups["w"]), len(turns)) != (500, 500, 200):
        raise ValueError("Проверьте состав жанров и число реплик")
    if any(w not in index["entries"] for row in turns.values() for w in row):
        raise ValueError("Реплика содержит форму вне Атласа и словаря проб")
    return Sample(groups["n"], results["n"]), Sample(groups["w"], results["w"]), Sample(turns)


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
    yield ""
    yield "| Строки PUD | Всего | Ядро | Риск | Потеря |"
    yield "| --- | ---: | ---: | ---: | ---: |"
    shared = candidates(news, wiki, talk)
    for name, target, source in (("Новости", news, wiki), ("Энциклопедия", wiki, news)):
        for label, words, complete in (("покрыты другим жанром", source.ranked, True),
                                       ("с кандидатами", shared, False)):
            scores = target.outcomes(words, complete=complete)
            yield (f"| {name} · {label} | {scores.total()} | {scores['ядро']} | "
                   f"{scores['риск']} | {scores['потеря']} |")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--historical", action="store_true", help="первые 45 редакций")
    print(*tables(*load(historical=parser.parse_args().historical)), sep="\n")
