"""Experimental translations. Never infer semantic accuracy from a matching ID."""
import argparse
from collections import Counter
import csv
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
from statistics import median
import sys

from report_pud_baseline import LANGUAGE_ORDER, LOCK, PILOT_POSITIONS, ROOT, load_rows, written_counts
from sense_frequency import VOWELS, inventory

CORPUS = ROOT / "Корпус"
FORMS = CORPUS / "pud-laiu.tsv"
TERMS = CORPUS / "pud-terms.tsv"
REVIEWS = CORPUS / "pud-back.tsv"
EDITS = CORPUS / "pud-retest.tsv"
RETEST = CORPUS / "pud-back-retest.tsv"
THIRD = CORPUS / "pud-third.tsv"
THIRD_BACK = CORPUS / "pud-back-third.tsv"
CONTRAST = CORPUS / "pud-contrast.tsv"
FOLLOW_UP = CORPUS / "pud-back-contrast.tsv"
STANCE = CORPUS / "pud-stance.tsv"
SCOPE = CORPUS / "pud-scope.tsv"
PERSPECTIVE_BACK = CORPUS / "pud-back-perspective.tsv"
REPAIR = CORPUS / "pud-repair.tsv"
REPAIR_BACK = CORPUS / "pud-back-repair.tsv"
FOCUS = CORPUS / "pud-focus.tsv"
FOCUS_BACK = CORPUS / "pud-back-focus.tsv"
BINDING = CORPUS / "pud-binding.tsv"
BINDING_BACK = CORPUS / "pud-back-binding.tsv"
REPEAT = CORPUS / "pud-repeat.tsv"
REPEAT_BACK = CORPUS / "pud-back-repeat.tsv"
CHAIN = ((REPAIR, REPAIR_BACK), (FOCUS, FOCUS_BACK), (BINDING, BINDING_BACK), (REPEAT, REPEAT_BACK))
BACK_HEADER = "sent_id code digest reading result note"
ORDER = (*PILOT_POSITIONS, *(p for p in range(1, 1001) if p not in PILOT_POSITIONS))
WORD = r"[аэиоупбтквсмнрл]+"
NAME = r"‹[A-Z][A-Za-z0-9]*(?:[-' ][A-Za-z0-9]+)*›"
TOKEN = re.compile(rf"{NAME}|{WORD}|[ «».,()!?—]")
CLOSE = {"тэ": "эт", "«": "»", "(": ")"}
# Both of these existing senses are being tried in extended use.
EXTENSIONS = {"мури", "коасам"}


def read(path, header):
    with path.open(encoding="utf-8-sig", newline="") as src:
        rows = csv.reader(src, delimiter="\t", quoting=csv.QUOTE_NONE)
        fields = header.split()
        if next(rows, []) != fields:
            raise ValueError(f"{path.name}: заголовок")
        for i, row in enumerate(rows, 2):
            if len(row) != len(fields) or any(
                not s or len(s) > 4096 or s != s.strip() or not s.isprintable() for s in row
            ):
                raise ValueError(f"{path.name}:{i}: поля")
            yield row


def glossary(path=TERMS):
    terms = {}
    stock = inventory()
    for word, meaning in read(path, "форма значение"):
        if (not re.fullmatch(WORD, word) or word in terms
                or word in stock and word not in EXTENSIONS):
            raise ValueError(f"Занятая или некорректная форма {word}")
        terms[word] = meaning
    return terms


def tokenize(form):
    tokens = TOKEN.findall(form)
    if (not form or "".join(tokens) != form or "  " in form or form[-1] not in ".?!»"
            or re.search(r"[а-яё›]‹|›[а-яё]", form)):
        raise ValueError(f"Орфография {form}")
    stack = []
    words = []
    for token in tokens:
        if token in CLOSE:
            stack.append(CLOSE[token])
        elif token in CLOSE.values() and (not stack or stack.pop() != token):
            raise ValueError(f"Граница {token}")
        if token.isalpha():
            words.append(token)
    if stack or not words:
        raise ValueError("Неполная фраза")
    return words, re.findall(NAME, form)


@dataclass(frozen=True)
class Card:
    position: int
    sid: str
    form: str
    digest: str
    words: tuple[str, ...]
    labels: int

    @property
    def beats(self):
        return sum(c in VOWELS for word in self.words for c in word)


def card(pos, sid, form, terms, stock):
    words, labels = tokenize(form)
    missing = set(words) - terms.keys() - stock.keys()
    if missing:
        raise ValueError(f"{sid}: вне словаря {sorted(missing)}")
    meanings = [(w, stock.get(w, {}).get("d"), terms.get(w)) for w in sorted(set(words))]
    record = json.dumps([pos, sid, form, meanings], ensure_ascii=False, separators=(",", ":"))
    digest = hashlib.sha256(record.encode()).hexdigest()
    return Card(pos, sid, form, digest, tuple(words), len(labels))


def build(path=FORMS, terms=None, aligned=None):
    if terms is None:
        terms = glossary()
    stock = inventory()
    deck = {}
    for i, (position, sid, form) in enumerate(read(path, "position sent_id form")):
        if (i >= len(ORDER) or position != str(ORDER[i]) or sid in deck
                or not re.fullmatch(r"[nw][0-9]{8}", sid)):
            raise ValueError(f"Порядок или ID {position} {sid}")
        pos = ORDER[i]
        if aligned is not None and any(aligned[k][pos - 1]["sent_id"] != sid for k in LANGUAGE_ORDER):
            raise ValueError(f"Расхождение ID {pos} {sid}")
        item = card(pos, sid, form, terms, stock)
        if "вэну" in item.words and pos != 751:
            raise ValueError(f"{sid}: вэну занято производным от вэн")
        deck[sid] = item
    if len(deck) < len(PILOT_POSITIONS):
        raise ValueError("Неполный пилот")
    return deck


def revisions(deck, path=EDITS):
    terms, stock = glossary(), inventory()
    changed = {}
    for sid, original, form in read(path, "sent_id original form"):
        if sid not in deck or sid in changed or deck[sid].digest != original:
            raise ValueError(f"Исходная строка {sid} изменилась или повторяется")
        item = card(deck[sid].position, sid, form, terms, stock)
        if item.form == deck[sid].form or "вэну" in item.words:
            raise ValueError(f"{sid}: требуется новая формулировка")
        changed[sid] = item
    return changed


def reviews(deck, path=REVIEWS, *, require_all=False):
    seen = set()
    codes = set()
    for sid, code, digest, reading, result, note in read(path, BACK_HEADER):
        if (sid not in deck or sid in seen or code in codes
                or not re.fullmatch(r"[0-9a-f]{3,16}", code)):
            raise ValueError(f"Неизвестный или повторный ответ {sid} {code}")
        if digest != deck[sid].digest:
            raise ValueError(f"Нужен новый пересказ {sid}")
        if len(code) == 16 and code != digest[:16]:
            raise ValueError(f"Код не соответствует карточке {sid}")
        if result not in {"ядро", "риск", "потеря"}:
            raise ValueError(f"Нет оценки {sid}")
        seen.add(sid)
        codes.add(code)
        yield deck[sid], reading, result, note
    required = deck.keys() if require_all else list(deck)[:len(PILOT_POSITIONS)]
    if not set(required).issubset(seen):
        raise ValueError("Отсутствует обратная проверка")


def review_batches(deck, *, perspective=True, repair=True, through=None):
    """Source files in issue order. Two separate trials shared one return file."""
    if through is not None and (not perspective or not repair or through not in dict(CHAIN)):
        raise ValueError("Нет такого среза последующих редакций")
    second = revisions(deck)
    third = revisions(second, THIRD)
    contrast = revisions(deck, CONTRAST)
    trials = [([(FORMS, deck)], REVIEWS), ([(EDITS, second)], RETEST),
              ([(THIRD, third)], THIRD_BACK), ([(CONTRAST, contrast)], FOLLOW_UP)]
    independent = [second, contrast]
    if perspective:
        stance, scope = revisions(deck, STANCE), revisions(deck, SCOPE)
        independent.extend((stance, scope))
        trials.append(([(STANCE, stance), (SCOPE, scope)], PERSPECTIVE_BACK))
    if sum(map(len, independent)) != len(set().union(*independent)):
        raise ValueError("Две независимые редакции одной исходной строки")
    latest = {}
    for groups, answers in trials:
        for _, cards in groups:
            latest.update(cards)
        yield groups, answers
    if perspective and repair:
        # Some texts have already been revised. Check the digest against the
        # exact version seen by the previous reader, even if it scored worse.
        for forms, answers in CHAIN:
            changed = revisions(latest, forms)
            latest.update(changed)
            yield [(forms, changed)], answers
            if through == forms:
                break


def latest_reviews(deck, *, perspective=True, repair=True, through=None):
    """Keep the original order and use every revision, including regressions."""
    latest = {}
    for groups, answers in review_batches(deck, perspective=perspective, repair=repair, through=through):
        cards = {sid: c for _, group in groups for sid, c in group.items()}
        latest.update((r[0].sid, r) for r in reviews(cards, answers, require_all=True))
    return [latest[sid] for sid in deck]


def blind(cards, out):
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(("code", "form", "reading"))
    for item in sorted(cards, key=lambda x: x.digest):
        writer.writerow((item.digest[:16], item.form, ""))


def collect(cards, path, *, partial=False):
    remaining = {c.digest[:16]: c for c in cards}
    if len(remaining) != len(cards):
        raise ValueError("Повтор кода")
    results = []
    for code, form, reading in read(path, "code form reading"):
        item = remaining.pop(code, None)
        if not item or item.form != form:
            raise ValueError(f"Изменённый или повторный стимул {code}")
        # Partial files are for the offline page. Keep the historical full
        # corpus interface, which measured code points rather than UTF-16.
        if partial and (reading[0] in "=+@-" or "  " in reading
                        or len(reading.encode("utf-16-le")) > 2 * 4096):
            raise ValueError(f"Ответ не подходит для страницы пересказа {code}")
        results.append((item, reading))
    if remaining and not (partial and results):
        raise ValueError("Неполная выдача")
    return sorted(results, key=lambda row: row[0].position)


def lengths(cards, aligned):
    """Report the original selection, even where an interpretation failed."""
    for genre in ("n", "w", ""):
        items = [c for c in cards if c.sid.startswith(genre)]
        if not items:
            continue
        print(genre or "все", len(items))
        key = "orthographic_codepoints_nonspace"
        values = [written_counts(c.form)[key] for c in items]
        print("laiu", sum(values), median(values), min(values), max(values))
        for lang in LANGUAGE_ORDER:
            other = [aligned[lang][c.position-1][key] for c in items]
            ratios = [a / b for a, b in zip(values, other, strict=True)]
            print(lang, sum(other), median(other), min(other), max(other),
                  f"{median(ratios):.1%}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", type=Path)
    parser.add_argument("--latest", action="store_true",
                        help="вся тысяча с последними редакциями, также с --blind all и --collect")
    parser.add_argument("--reader", action="store_true",
                        help="проверить файл из учебного Пересказа вместе с --partial")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--blind", choices=("all", "pending", "pilot"))
    modes.add_argument("--collect", type=Path, help="сверить пересказы новых строк до ручной оценки")
    modes.add_argument("--partial", type=Path, help="сверить ответы --latest или --reader без изменения оценок")
    args = parser.parse_args()
    if args.reader and (args.latest or not args.partial):
        parser.error("--reader требует --partial и несовместим с --latest")
    if args.partial and not (args.latest or args.reader):
        parser.error("--partial требует --latest или --reader")
    aligned = load_rows(args.source, json.loads(LOCK.read_text(encoding="utf-8"))) if args.source else None
    deck = build(aligned=aligned)
    if args.latest or args.reader:
        if args.blind and args.blind != "all":
            parser.error("--latest работает с полной выдачей --blind all")
        rows = latest_reviews(deck)
        deck = {c.sid: c for c, *_ in rows}
    else:
        rows = list(reviews(deck))
        changed = revisions(deck)
        repeat = list(reviews(changed, RETEST, require_all=True))
    if args.blind or args.collect or args.partial:
        if args.reader:
            from precision import prepare
            batch, _ = prepare(reviews=rows)
        elif args.latest:
            batch = list(deck.values())
        elif args.blind in ("all", "pilot"):
            batch = [changed.get(c.sid, c) for c in deck.values()
                     if args.blind == "all" or c.position in PILOT_POSITIONS]
        else:
            done = {c.sid for c, *_ in rows}
            batch = [c for c in deck.values() if c.sid not in done]
        if args.collect or args.partial:
            print(*BACK_HEADER.split(), sep="\t")
            for c, reading in collect(batch, args.collect or args.partial, partial=args.partial is not None):
                print(c.sid, c.digest[:16], c.digest, reading, "", "", sep="\t")
        else:
            blind(batch, sys.stdout)
        return
    print("Переводы", len(deck), "пересказы модели", len(rows), dict(Counter(r[2] for r in rows)))
    if args.latest:
        print("Срез с последними редакциями, все позиции")
    else:
        print("Повторные версии отдельно", len(repeat), dict(Counter(r[2] for r in repeat)))
    print("Слова без меток", sum(len(c.words) for c in deck.values()),
          "метки", sum(c.labels for c in deck.values()),
          "доли без меток", sum(c.beats for c in deck.values()))
    if aligned:
        lengths(deck.values(), aligned)


if __name__ == "__main__":
    main()
