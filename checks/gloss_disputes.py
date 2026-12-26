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
    latest = {row[0].position: row for row in pud.latest_reviews(deck)}
    return original, original | dict(list(ordered.items())[:SNAPSHOT]), latest


def collect(rows, words):
    # A row, a distinct (form, row) pair and an occurrence are three units.
    return {i: hits for i, (card, *_) in sorted(rows.items())
            if (hits := Counter(w for w in card.words if w in words))}


def totals(rows, hits):
    return (len(hits), sum(map(len, hits.values())), sum(c.total() for c in hits.values()),
            Counter(rows[i][2] for i in hits))


def counts(rows, hits, word, result="потеря"):
    positions = [i for i, found in hits.items() if word in found]
    return len(positions), sum(rows[i][2] == result for i in positions)


def check_quote(rows, hits, i, word, snippet):
    if (word not in snippet.split() or word not in hits.get(i, {})
            or not re.search(rf"(?<!\w){re.escape(snippet)}(?!\w)", rows[i][0].form)):
        raise ValueError(f"Проверить фрагмент {i} для {word}")


def verify_current(text, words, rows):
    """The latest examples have their own scope and grades, even for the same ID."""
    hits = collect(rows, words)
    n, pairs, tokens, grades = totals(rows, hits)
    summary = (f"| Последние редакции | {n} | {pairs} | {tokens} | "
               f"{grades['ядро']} | {grades['риск']} | {grades['потеря']} |")
    if [line for line in text.splitlines() if line.startswith("| Последние редакции |")] != [summary]:
        raise ValueError("Устарел итог последних редакций")
    seen = set()
    for line in text.splitlines():
        if not re.match(r"^\| \d+ `", line):
            continue
        match = re.fullmatch(rf"\| (\d+) `([^`]+)` \| `({pud.WORD})` \| (\d+)/(\d+) "
                             r"\| (ядро|риск|потеря) \| [^|]+ \|", line)
        if not match:
            raise ValueError(f"Формат текущего примера: {line}")
        number, snippet, word, count, risk, result = match.groups()
        if word in seen or word not in words:
            raise ValueError(f"Повтор или лишнее слово: {word}")
        seen.add(word)
        i = int(number)
        check_quote(rows, hits, i, word, snippet)
        if result != rows[i][2] or counts(rows, hits, word, "риск") != (int(count), int(risk)):
            raise ValueError(f"Устарели оценка или числа для {word}")
    if missing := words.keys() - seen:
        raise ValueError(f"Нет текущего примера: {sorted(missing)}")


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
        check_quote(rows, hits, i, word, snippet)
    if missing := words.keys() - seen:
        raise ValueError(f"Нет разбора: {sorted(missing)}")


def main():
    parser = argparse.ArgumentParser(description="Сверка спорных толкований и примеров PUD")
    parser.add_argument("--word", help="Все употребления одной спорной формы")
    report = parser.add_mutually_exclusive_group()
    report.add_argument("--losses", action="store_const", const="потеря", dest="grade", help="Строки с потерей")
    report.add_argument("--risks", action="store_const", const="риск", dest="grade", help="Строки с риском")
    parser.add_argument("--first-45", action="store_true", help="Подробности из архива первых 45 редакций")
    args = parser.parse_args()
    words = disputes(lex.build())
    original, fixed, current = series()
    text = NOTE.read_text(encoding="utf-8-sig")
    verify(text, words, fixed)
    verify_current(text, words, current)
    if args.word:
        if args.word not in words:
            parser.error("Форма не входит в список расхождений")
        words = {args.word: words[args.word]}
    print("Срез · строки · пары · вхождения · оценка всей строки")
    for title, rows in (("архив", original), (f"{SNAPSHOT} редакций", fixed), ("словарь", current)):
        n, pairs, tokens, grades = totals(rows, collect(rows, words))
        print(title, n, pairs, tokens, dict(grades))
    selected = fixed if args.first_45 else current
    print("Подробности ·", "первые 45" if args.first_45 else "словарь", "· строки / риск / потеря")
    hits = collect(selected, words)
    for w, senses in words.items():
        n, lost = counts(selected, hits, w)
        _, risks = counts(selected, hits, w, "риск")
        print(f"{w} {n}/{risks}/{lost}")
        for s in senses:
            print(f"  {s['source']} ({s['status']}) {s['gloss']} · {s['ref']}")
    if args.word or args.grade:
        for i, found in hits.items():
            card, reading, result, note = selected[i]
            if not args.grade or result == args.grade:
                print(i, card.sid, result, dict(found))
                print(card.form, reading, note, sep="\n")


if __name__ == "__main__":
    main()
