"""Build the 100-scene core practice set, including 17 independent transfer tasks.

The source number associates an exercise with a topic, not a translation.
Each row binds both spoken turns, the bilingual cues and the scope of the
exercise to the current source pair. The checksum detects stale edits only.
"""
from hashlib import sha256
import re

import dialogue_practice as practice

SOURCE = practice.EDITS.with_name("dialogue-core.tsv")
NUMBERS = (2, 7, 9, 13, 18, 28, 29, 38, 47, 59, 68, 78, 89, 94, 97, 98, 100)
HEADER = ("scene\tsource\tcode\ta\tb\tru_a\tru_b\tru_question\tru_correct\tru_foil\tru_why"
          "\ten_a\ten_b\ten_question\ten_correct\ten_foil\ten_why\tscope")


def _transfer(pair, row, translations):
    number, source, code, a, b, *labels, scope = row
    if number != f"{pair.number:03d}" or source != pair.code:
        raise ValueError(f"{number} — проверьте соответствие исходной паре")
    reviewed = "\t".join([number, source, a, b, *labels, scope])
    if code != sha256(reviewed.encode()).hexdigest()[:16]:
        raise ValueError(f"{number} — сверьте обе реплики, переводы и задание")
    ru, en = labels[:6], labels[6:]
    for first, second, q, correct, other, why in (ru, en):
        if (not q.endswith("?") or correct.casefold() == other.casefold()
                or max(map(len, (q, correct, other))) > 110 or len(why) > 205
                or "-" in (first, second, correct, other, why)):
            raise ValueError(f"{number} — проверьте перевод и варианты ответа")
    for key, value in zip(ru, en, strict=True):
        if re.search("[а-яёА-ЯЁ]", value) or translations.setdefault(key, value) != value:
            raise ValueError(f"{number} — проверьте английский текст для «{key}»")
    return a, b, ru[0], ru[1], ru[2:]


def build(stream=None):
    """Return scenes, questions and the Russian-to-English labels for the extra tasks."""
    # The book also calls build(). Only its source reader is needed here.
    import study

    if stream is None:
        with SOURCE.open(encoding="utf-8-sig") as src:
            return build(src)
    pairs = practice.build(practice.base.build(), practice.edits())
    if tuple(p.number for p in pairs if p.pending) != NUMBERS:
        raise ValueError("Проверьте соответствие основных и дополнительных заданий")
    extra = dict(zip(NUMBERS, practice.rows(stream, HEADER), strict=True))
    stock = practice.base.inventory()
    scenes, questions, translations = [], [], {}
    for pair, (ru_a, ru_b, question) in zip(pairs, study.review(pairs), strict=True):
        a, b = pair.a, pair.b
        if pair.number in extra:
            a, b, ru_a, ru_b, question = _transfer(pair, extra[pair.number], translations)
        unknown = practice.base._outside(a, stock) | practice.base._outside(b, stock)
        if unknown:
            raise ValueError(f"{pair.number:03d} — слова вне Атласа {sorted(unknown)}")
        scenes.append([[a, ru_a, False, ""], [b, ru_b, False, ""]])
        questions.append(question)
    return scenes, questions, translations
