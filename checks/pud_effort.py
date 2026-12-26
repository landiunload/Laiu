"""5б. Count complete written messages and explicit gloss delivery, never reading time."""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
from statistics import median

import pud_laiu as pud
from story_trial import REQUEST

METRIC = "orthographic_codepoints_nonspace"
OUTCOMES = ("ядро", "риск", "потеря")


def signs(text):
    return pud.written_counts(text)[METRIC]


@dataclass(frozen=True)
class Message:
    original: pud.Card
    initial: str
    replacement: pud.Card | None = None
    reviewed: str | None = None

    def version(self, revised):
        if revised and self.replacement:
            return self.replacement, self.reviewed
        return self.original, self.initial


def sample(limit=None, aligned=None, *, retests=None):
    deck = pud.build(aligned=aligned)
    if limit is None:
        limit = len(deck)
    if not 1 <= limit <= len(deck):
        raise ValueError(f"Допустимый размер от 1 до {len(deck)}")
    review = {c.sid: result for c, _, result, _ in pud.reviews(deck)}
    changes = pud.revisions(deck)
    later = {c.sid: result for c, _, result, _ in pud.reviews(changes, pud.RETEST, require_all=True)}
    if retests is not None:
        if not 0 <= retests <= len(changes):
            raise ValueError(f"Допустимо от 0 до {len(changes)} редакций")
        # The retest archive has its own chronological order, independent of the pilot.
        changes = dict(list(changes.items())[:retests])
        later = {sid: later[sid] for sid in changes}
    rows = []
    for sid, c in list(deck.items())[:limit]:
        if sid not in review:
            raise ValueError(f"Ещё нет пересказа {sid}")
        rows.append(Message(c, review[sid], changes.get(sid), later.get(sid)))
    return rows


@dataclass(frozen=True)
class Delivery:
    card: pud.Card
    outcome: str
    words: tuple[str, ...]
    labels: int
    text: int
    notes: int

    @property
    def total(self):
        return self.text + self.notes


def delivery(rows, terms, reset=0, revised=False):
    """Send only the form and gloss actually needed, once per lexical context."""
    if reset < 0:
        raise ValueError("Отрицательная длина набора")
    seen = set()
    for i, row in enumerate(rows):
        if reset and not i % reset:
            seen.clear()
        c, outcome = row.version(revised)
        yield send(c, outcome, terms, seen)


def send(card, outcome, terms, seen):
    needed = tuple(sorted(set(card.words).intersection(terms) - seen))
    seen.update(needed)
    # Each entry occupies a separate line. Neither newline nor space costs a sign.
    notes = sum(signs(w + " — " + terms[w]) for w in needed)
    return Delivery(card, outcome, needed, card.labels, signs(card.form), notes)


def repair(rows, terms):
    """Hypothetical exchanges. A fresh reader per pair, one glossary within a pair."""
    for row in rows:
        if row.replacement is None:
            continue
        seen = set()
        first = send(row.original, row.initial, terms, seen)
        second = send(row.replacement, row.reviewed, terms, seen)
        yield first, second, first.total + signs(REQUEST) + second.total


def compare(sent, aligned, lang):
    baseline, ties, shorter, helped = 0, 0, 0, 0
    ratios = []
    for trial in sent:
        ref = aligned[lang][trial.card.position-1]
        if trial.card.sid != ref["sent_id"] or ref[METRIC] <= 0:
            raise ValueError(f"Неверная пара для {lang}, {trial.card.sid}")
        value = ref[METRIC]
        baseline += value
        shorter += trial.text < value
        ties += trial.text == value
        helped += trial.total < value
        ratios.append(trial.text / value)
    return baseline, shorter, ties, helped, median(ratios)


def profile(rows, terms, aligned=None, revised=False):
    report = {}
    batches = {}
    for size in (1, 20, 0):
        batch = list(delivery(rows, terms, size, revised))
        batches[size] = batch
        text = sum(d.text for d in batch)
        notes = sum(d.notes for d in batch)
        report[size] = (sum(len(d.words) for d in batch), text, notes, text+notes)
    print("Редакции" if revised else "Исходные", len(rows), "формы, текст, глоссы, вместе", report)
    print("Именования", sum(x.labels for x in batch), "доли без именований", sum(x.card.beats for x in batch))
    once = Counter(w for d in batches[1] for w in d.words)
    print("Только в одной строке", sum(n == 1 for n in once.values()))
    for genre in ("n", "w"):
        # A reader starts each genre with the Atlas but no extra glosses.
        subset = [r for r in rows if r.original.sid.startswith(genre)]
        if subset:
            genre_batch = list(delivery(subset, terms, revised=revised))
            print(genre, len(genre_batch), "текст", sum(d.text for d in genre_batch),
                  "глоссы", sum(d.notes for d in genre_batch),
                  "имена", sum(d.labels for d in genre_batch),
                  dict(Counter(d.outcome for d in genre_batch)))
    print("Только текст, результат и знаки по группам")
    for result in OUTCOMES:
        items = [d for d in batch if d.outcome == result]
        if items:
            widths = [d.text for d in items]
            print(result, len(widths), sum(widths), median(widths), min(widths), max(widths))
    if aligned is not None:
        reverse = list(delivery(rows[::-1], terms, revised=revised))
        print("Язык, знаки, короче, равны, короче с глоссами на 1, 20, все, все в обратном порядке, "
              "медиана отношений без глосс, короче без глосс по группам")
        for lang in pud.LANGUAGE_ORDER:
            total, shorter, equal, shared, ratio = compare(batch, aligned, lang)
            contexts = [compare(group, aligned, lang)[3] for group in (batches[1], batches[20], reverse)]
            short = Counter(d.outcome for d in batch if d.text < aligned[lang][d.card.position-1][METRIC])
            print(lang, total, shorter, equal, *contexts[:2], shared, contexts[2],
                  f"{ratio:.1%}", *(short[k] for k in OUTCOMES))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, nargs="?")
    parser.add_argument("--limit", type=int, help="сколько строк от начала архива, включая пилот")
    parser.add_argument("--retests", type=int, help="сколько первых редакций учитывать до отбора строк")
    parser.add_argument("--row", type=int, help="позиция PUD для разбора одной передачи")
    args = parser.parse_args()
    aligned = pud.load_rows(args.source, json.loads(pud.LOCK.read_text(encoding="utf-8"))) if args.source else None
    terms = pud.glossary()
    try:
        rows = sample(args.limit, aligned, retests=args.retests)
    except ValueError as err:
        parser.error(str(err))
    if args.row is not None:
        rows = [r for r in rows if r.original.position == args.row]
        if not rows:
            parser.error("Такой позиции нет в проверяемой выборке")
        for d in delivery(rows, terms, revised=True):
            print(d.card.form)
            for w in d.words:
                print(w, "—", terms[w])
    for revised in (False, True):
        profile(rows, terms, aligned, revised)
    attempts = list(repair(rows, terms))
    print("Повторные версии", len(attempts), dict(Counter((a.outcome,b.outcome) for a,b,_ in attempts)))
    if attempts:
        totals = [n for _,_,n in attempts]
        print("Цена условного обмена", sum(totals), median(totals), min(totals), max(totals))
        print("В том числе запись, переспрос, новая запись, обе выдачи глосс",
              sum(a.text for a,_,_ in attempts), len(attempts) * signs(REQUEST),
              sum(b.text for _,b,_ in attempts), sum(a.notes+b.notes for a,b,_ in attempts))


if __name__ == "__main__":
    main()
