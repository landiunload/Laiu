"""Реплики для проверки словаря. Отдельно от живых употреблений и канона."""
import argparse
from collections import Counter
import sys
from pathlib import Path

from pud_handout import GUIDE
import pud_laiu as pud


TABLE = pud.CORPUS / "trial-usage.tsv"
BACK = pud.CORPUS / "trial-usage-back.tsv"
HEADER = "word source decision form meaning note"
PAIRS = pud.CORPUS / "Употребление проб.md"


def comparisons(entries, stock, text=None):
    """Keep contrastive teaching material out of the three blind test packets."""
    if text is None:
        text = PAIRS.read_text(encoding="utf-8-sig")
    glossary = dictionaries(entries)["PUD"]
    section = text.partition("## Что меняется в паре\n")[2].partition("\n## ")[0]
    rows = []
    seen = set()
    for line in section.splitlines():
        if not line.startswith("| ") or "`" not in line:
            continue
        names, left, right, ru, en = [s.strip() for s in line.strip("|").split("|")]
        keys = names.split()
        if not keys or len(set(keys)) != len(keys) or not ru or not en:
            raise ValueError(f"Неполная пара — {names}")
        pair = []
        for form in (left, right):
            if not (form.startswith("`") and form.endswith(".`")):
                raise ValueError(f"Разметка примера — {form}")
            card = pud.card(len(rows), names, form[1:-1], glossary, stock)
            tokens = card.words
            if card.labels or card.form != " ".join(tokens) + ".":
                raise ValueError(f"Нужна простая фраза — {form}")
            # Only the three frames in this exercise. Nouns require a copula.
            if tokens[:-1] not in {("у", "ри"), ("у", "пи", "ло"), ("и", "пи", "ло"),
                                   ("и", "пэсу", "ло"), ("и", "мукос", "ло"),
                                   ("и", "мукос", "ло", "ка")}:
                raise ValueError(f"Проверьте рамку — {form}")
            pair.append(card)
        a, b = pair
        words = set(a.words + b.words)
        if not set(keys) <= words & glossary.keys() or (a.form, b.form) in seen:
            raise ValueError(f"Повтор пары или чужая карточка — {names}")
        if len(a.words) == len(b.words):
            if sum(x != y for x, y in zip(a.words, b.words)) != 1:
                raise ValueError(f"Замените одно слово — {names}")
        elif b.words != a.words[:-1] + ("ка", a.words[-1]):
            raise ValueError(f"Добавьте только результат — {names}")
        seen.add((a.form, b.form))
        rows.append([keys, a.form, b.form, ru, en])
    if not rows:
        raise ValueError("Нет пар для сравнения")
    return rows


def dictionaries(entries):
    """One explicit glossary per source. Never pass the withdrawn PUD reading of вэну."""
    lookup = {group: {} for group in ("PUD", "TALK", "Стол", "Врач")}
    for word, entry in entries.items():
        for s in entry["senses"]:
            source = s["source"]
            if source not in lookup or s["status"] == "снято":
                continue
            gloss = s["gloss"]
            if s["status"] == "расчёт":
                gloss += " · " + " → ".join(entry["ops"])
            lookup[source][word] = gloss
    return lookup


def vocabulary(terms, source):
    return terms["TALK"] | terms["Стол"] if source in ("TALK", "Стол") else terms[source]


def read_usage(entries, stock, path=TABLE):
    terms = dictionaries(entries)
    seen = set()
    examples = set()
    for line, row in enumerate(pud.read(path, HEADER), 2):
        word, source, decision, text, meaning, note = row
        if word in seen or source not in terms or word not in terms[source]:
            raise ValueError(f"{word} — повтор или нет действующего значения в {source}")
        seen.add(word)
        if note == "-":
            raise ValueError(f"{word} — нужна причина или вопрос")
        if decision == "отложить":
            if text != "-" or meaning != "-":
                raise ValueError(f"{word} — для отложенной формы оставьте только причину")
            card = None
        elif decision == "проба" and text not in examples and meaning != "-":
            card = pud.card(line, word, text, vocabulary(terms, source), stock)
            if word not in card.words or card.labels or any(ch in text[:-1] for ch in ".?!"):
                raise ValueError(f"{word} — нужна одна реплика с точной формой")
            examples.add(text)
        else:
            raise ValueError(f"{word} — проверьте статус, перевод и повтор фразы")
        yield word, source, card, meaning, note, line


def attach(entries, stock):
    records = list(read_usage(entries, stock))
    deck = {word: c for word, _, c, *_ in records if c}
    results = {c.sid: r for c, _, r, _ in pud.reviews(deck, BACK, require_all=True)}
    for word, source, card, meaning, note, line in records:
        payload = {"source": source, "note": note, "ref": f"Корпус/{TABLE.name}:{line}"}
        if card is not None:
            payload.update(text=card.form, meaning=meaning, result=results[word])
            if results[word] == "потеря":
                entries[word]["flags"].append("counter")
        entries[word]["usage"] = payload
        entries[word]["flags"].append("trial" if card else "held")


def packets(records):
    """Recreate the three separate sheets issued for the first reading."""
    news = [c for _, source, c, *_ in records if c and source == "PUD"]
    daily = [c for _, source, c, *_ in records if c and source != "PUD"]
    return {"A": news[:37], "B": news[37:], "C": daily}


def hints(cards, entries, stock):
    terms = dictionaries(entries)
    # Match the word meanings used when computing the exact card digests.
    hints = {}
    for c in cards:
        source = entries[c.sid]["usage"]["source"]
        vocab = vocabulary(terms, source)
        for w in c.words:
            value = " / ".join(t for t in (stock.get(w, {}).get("d"), vocab.get(w)) if t)
            if not value or hints.setdefault(w, value) != value:
                raise ValueError(f"Разные подсказки для {w}. Разделите задания по источникам")
    return hints


def guide(cards, entries, stock):
    words = hints(cards, entries, stock)
    return GUIDE + "\n\n" + "".join(f"{w}\t{words[w]}\n" for w in sorted(words))


def main():
    import trial_lexicon
    parser = argparse.ArgumentParser(description=__doc__)
    subset = parser.add_mutually_exclusive_group()
    subset.add_argument("--source", choices=("TALK", "Стол", "Врач", "PUD"))
    subset.add_argument("--packet", choices=("A", "B", "C"))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--guide", action="store_true")
    mode.add_argument("--blind", action="store_true")
    mode.add_argument("--collect")
    mode.add_argument("--progress", help="проверить неполный файл с учебной страницы")
    args = parser.parse_args()
    stock = pud.inventory()
    entries = trial_lexicon.build()["entries"]
    records = [r for r in read_usage(entries, stock) if args.source is None or r[1] == args.source]
    cards = [c for _, _, c, *_ in records if c]
    if args.packet:
        cards = packets(records)[args.packet]
        records = [r for r in records if r[2] in cards]
    if args.guide:
        sys.stdout.write(guide(cards, entries, stock))
    elif args.blind:
        guide(cards, entries, stock)
        pud.blind(cards, sys.stdout)
    elif args.collect or args.progress:
        answers = pud.collect(cards, Path(args.collect or args.progress), partial=bool(args.progress))
        print("word\tdigest\treading")
        for card, text in answers:
            print(card.sid, card.digest, text, sep="\t")
    else:
        print(Counter((s, "проба" if c else "отложить") for _, s, c, *_ in records))
        print("Реплики, доли, буквы", len(cards), sum(c.beats for c in cards),
              sum(len(w) for c in cards for w in c.words))


if __name__ == "__main__":
    main()
