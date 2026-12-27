"""Local readings for the independent reader. The scored PUD deck stays immutable."""
from dataclasses import replace
import hashlib
import json
import re

import pud_laiu as pud


STARTS = (1, 222, 473, 761)
FILES = tuple(f"read-{n:03}.tsv" for n in STARTS)


def _revision(old, form, anchor, ru, en, terms, stock):
    card = pud.card(old.position, old.sid, form, terms, stock)
    if pud.tokenize(old.form)[1] != pud.tokenize(form)[1]:
        raise ValueError(f"{old.position}: изменены имена или обозначения")
    if "вэну" in card.words and old.position != 751:
        raise ValueError(f"{old.position}: вэну занято производным от вэн")
    # A name is a single token, even with spaces. Count overlapping matches too.
    starts = {m.start() for m in pud.TOKEN.finditer(form)}
    starts.add(len(form))
    hits = sum(form.startswith(anchor, i) and i + len(anchor) in starts for i in starts)
    if hits != 1 or not any(c.isalpha() for c in anchor) or anchor.rstrip(".?!") == form.rstrip(".?!"):
        raise ValueError(f"{old.position}: нужен один точный фрагмент сообщения")
    if (not re.search("[а-яё]", ru, re.I) or not re.search("[a-z]", en, re.I)
            or re.search("[а-яё]", en, re.I) or re.search("[<>]", ru + en)):
        raise ValueError(f"{old.position}: нужны русское и английское значения фрагмента")
    # card.digest already binds the position, ID, form and every word meaning.
    # A new reading of unchanged words must invalidate the old answer as well.
    record = json.dumps([card.digest, anchor, ru, en], ensure_ascii=False, separators=(",", ":"))
    return replace(card, digest=hashlib.sha256(record.encode()).hexdigest())


def prepare(*, folder=pud.CORPUS, reviews=None):
    """Return all 1,000 cards in PUD order and hints keyed by the new TSV codes."""
    if reviews is None:
        reviews = pud.latest_reviews(pud.build())
    cards = {c.position: c for c, *_ in reviews}
    targets = sorted(c.position for c, _, grade, _ in reviews if grade == "риск")
    if tuple(cards) != pud.ORDER or len(reviews) != 1000 or len(targets) != 413:
        raise ValueError("Проверьте состав исходной тысячи и 413 уточнений")
    used = {c.digest[:16] for c in cards.values()}
    hints = {}
    terms, stock = pud.glossary(), pud.inventory()
    for path, start, end in zip(FILES, STARTS, (*STARTS[1:], 1001), strict=True):
        expected = [n for n in targets if start <= n < end]
        rows = list(pud.read(folder / path, "position form anchor ru en"))
        if [row[0] for row in rows] != list(map(str, expected)):
            raise ValueError(f"{path}: проверьте состав и порядок уточнений")
        for n, form, anchor, ru, en in rows:
            card = _revision(cards[int(n)], form, anchor, ru, en, terms, stock)
            code = card.digest[:16]
            if code in used:
                raise ValueError(f"{path}: повтор кода сообщения {n}")
            used.add(code)
            cards[card.position] = card
            hints[code] = {"anchor": anchor, "ru": ru, "en": en}
    return list(cards.values()), hints
