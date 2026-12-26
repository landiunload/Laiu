"""Check the examples behind the trial glossary review. No automatic sense votes."""
import argparse
from collections import Counter
import re

import pud_laiu as pud
import trial_lexicon as lex

NOTE = pud.CORPUS / "Расхождения глосс.md"
SNAPSHOT = 45  # First public edits, in pud-retest.tsv order. Later edits stay visible.


def disputes(index):
    return {w: [s for s in e["senses"] if s["status"] != "снято"]
            for w, e in index["entries"].items() if "compare" in e["flags"]}


def series():
    deck = pud.build()
    edits = pud.revisions(deck)
    original = {row[0].position: row for row in pud.reviews(deck, require_all=True)}
    repeated = {row[0].sid: row for row in pud.reviews(edits, pud.RETEST, require_all=True)}
    ordered = {c.position: repeated[c.sid] for c in edits.values()}
    if len(ordered) < SNAPSHOT:
        raise ValueError("Не хватает редакций для сверки заметки")
    return original, original | dict(list(ordered.items())[:SNAPSHOT]), original | ordered


def collect(rows, words):
    # A row, a distinct (form, row) pair and an occurrence are three units.
    return {i: hits for i, (card, *_) in sorted(rows.items())
            if (hits := Counter(w for w in card.words if w in words))}


def totals(rows, hits):
    return (len(hits), sum(map(len, hits.values())), sum(c.total() for c in hits.values()),
            Counter(rows[i][2] for i in hits))


def counts(rows, hits, word):
    positions = [i for i, found in hits.items() if word in found]
    return len(positions), sum(rows[i][2] == "потеря" for i in positions)


def source_label(s):
    if s["source"] == "Атлас":
        return "Атлас"
    return ("" if s["source"] == "PUD" else s["source"] + " ") + s["ref"].rsplit(":", 1)[-1]


def verify_losses(text, rows, hits):
    """The editorial prompts must cover each loss exactly once, including overlaps."""
    groups = re.findall(r"^\| [^|\n]+ \| ([0-9]+(?:, [0-9]+)*) \|$", text, re.MULTILINE)
    listed = Counter(int(i) for group in groups for i in group.split(", "))
    actual = Counter(i for i in hits if rows[i][2] == "потеря")
    if listed != actual:
        raise ValueError(f"Проверить номера потерь: пропуски {actual - listed}, лишние {listed - actual}")


def verify(text, words, rows):
    """Check all documented counts and contiguous, whole-word quotations."""
    hits = collect(rows, words)
    verify_losses(text, rows, hits)
    seen = set()
    for line in text.splitlines():
        if not line.startswith("| `"):
            continue
        match = re.fullmatch(rf"\| `({pud.WORD})` \| (\d+)/(\d+) \| (\d+) `([^`]+)` "
                             r"\| ([^.]+)\. [^|]+ \| [^|]+ \|", line)
        if not match:
            raise ValueError(f"Формат примера: {line}")
        word, n, lost, number, snippet, sources = match.groups()
        i = int(number)
        if word in seen or word not in words:
            raise ValueError(f"Повтор или лишнее слово: {word}")
        seen.add(word)
        if sources != " / ".join(map(source_label, words[word])):
            raise ValueError(f"Проверить источники для {word}")
        if counts(rows, hits, word) != (int(n), int(lost)):
            raise ValueError(f"Неверные числа для {word}")
        if (word not in snippet.split() or word not in hits.get(i, {})
                or not re.search(rf"(?<!\w){re.escape(snippet)}(?!\w)", rows[i][0].form)):
            raise ValueError(f"Проверить фрагмент {number} для {word}")
    if missing := words.keys() - seen:
        raise ValueError(f"Нет разбора: {sorted(missing)}")


def main():
    parser = argparse.ArgumentParser(description="Сверка спорных толкований и примеров PUD")
    parser.add_argument("--word", help="Все употребления одной спорной формы")
    parser.add_argument("--losses", action="store_true", help="Показать строки с потерей")
    args = parser.parse_args()
    words = disputes(lex.build())
    original, fixed, current = series()
    verify(NOTE.read_text(encoding="utf-8-sig"), words, fixed)
    if args.word:
        if args.word not in words:
            parser.error("Форма не входит в список расхождений")
        words = {args.word: words[args.word]}
    print("Срез · строки · пары · вхождения · оценка всей строки")
    hits = collect(current, words)
    for title, rows, selected in (("архив", original, collect(original, words)),
                                  (f"{SNAPSHOT} редакций", fixed, collect(fixed, words)),
                                  ("словарь", current, hits)):
        n, pairs, tokens, grades = totals(rows, selected)
        print(title, n, pairs, tokens, dict(grades))
    for w, senses in words.items():
        n, lost = counts(current, hits, w)
        print(f"{w} {n}/{lost}")
        for s in senses:
            print(f"  {s['source']} ({s['status']}) {s['gloss']} · {s['ref']}")
    if args.word or args.losses:
        for i, found in hits.items():
            card, reading, result, note = current[i]
            if not args.losses or result == "потеря":
                print(i, card.sid, result, dict(found))
                print(card.form, reading, note, sep="\n")


if __name__ == "__main__":
    main()
