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
    intermediate: tuple[tuple[pud.Card, str], ...] = ()

    def version(self, revised):
        if revised and self.replacement:
            return self.replacement, self.reviewed
        return self.original, self.initial


def sample(limit=None, aligned=None, *, retests=None, latest=False):
    deck = pud.build(aligned=aligned)
    if limit is None:
        limit = len(deck)
    if not 1 <= limit <= len(deck):
        raise ValueError(f"Допустимый размер от 1 до {len(deck)}")
    if latest:
        if retests is not None:
            raise ValueError("Для исторического среза укажите только --retests")
        # Read all revisions before selecting pilot positions. Grouping by SID
        # preserves each chain even when successive files use different orders.
        versions = {sid: [] for sid in deck}
        for groups, back in pud.review_batches(deck):
            cards = {sid: c for _, batch in groups for sid, c in batch.items()}
            for c, _, result, _ in pud.reviews(cards, back, require_all=True):
                versions[c.sid].append((c, result))
        rows = []
        for sid in list(deck)[:limit]:
            history = versions[sid]
            final = history[-1] if len(history) > 1 else (None, None)
            rows.append(Message(*history[0], *final, tuple(history[1:-1])))
        return rows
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


def exchanges(rows, terms, *, shared=False):
    """Include every delivery, with a clarification request before each edit."""
    seen = set()
    for row in rows:
        if not shared:
            seen.clear()
        sent = [send(row.original, row.initial, terms, seen)]
        if row.replacement is not None:
            sent.extend(send(c, outcome, terms, seen) for c, outcome in row.intermediate)
            sent.append(send(row.replacement, row.reviewed, terms, seen))
        yield sent, sum(d.total for d in sent) + (len(sent) - 1) * signs(REQUEST)


def repair(rows, terms):
    """Legacy one-revision reports with a fresh reader per revised position."""
    changed = (r for r in rows if r.replacement is not None)
    for sent, total in exchanges(changed, terms):
        yield sent[0], sent[-1], total


def report_exchanges(rows, terms):
    changed = [r for r in rows if r.replacement is not None]
    dialog = list(exchanges(changed, terms))
    print("Число переспросов на позицию", dict(sorted(Counter(len(s)-1 for s, _ in dialog).items())))
    if dialog:
        costs = [n for _, n in dialog]
        transitions = Counter((a.outcome, b.outcome) for s, _ in dialog for a, b in zip(s, s[1:]))
        print("Переспросы", transitions.total(), dict(transitions))
        print("По читателю на изменённую позицию", len(dialog), sum(costs), median(costs), min(costs), max(costs))
        print("Начальные тексты, просьбы, все уточнения, глоссы",
              sum(s[0].text for s, _ in dialog), transitions.total() * signs(REQUEST),
              sum(d.text for s, _ in dialog for d in s[1:]), sum(d.notes for s, _ in dialog for d in s))
        print("Сразу конечные формы с глоссами на позицию",
              sum(d.total for d in delivery(changed, terms, reset=1, revised=True)))
    shared = list(exchanges(rows, terms, shared=True))
    print("Один читатель на все сообщения с уточнениями", sum(n for _, n in shared),
          "в том числе глоссы", sum(d.notes for s, _ in shared for d in s))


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
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--retests", type=int, help="сколько первых редакций учитывать до отбора строк")
    mode.add_argument("--latest", action="store_true", help="все проверенные редакции и все этапы переспроса")
    parser.add_argument("--row", type=int, help="позиция PUD для разбора одной передачи")
    args = parser.parse_args()
    aligned = pud.load_rows(args.source, json.loads(pud.LOCK.read_text(encoding="utf-8"))) if args.source else None
    terms = pud.glossary()
    try:
        rows = sample(args.limit, aligned, retests=args.retests, latest=args.latest)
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
    if args.latest:
        report_exchanges(rows, terms)
        return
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
