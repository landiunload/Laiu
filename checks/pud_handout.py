"""Blind text material, without original sentences, prior readings or grades."""
import argparse
from html import escape
import json
from pathlib import Path
import re

import independent
import interface
import lettering
from offline import save_html
import precision
import pud_laiu as pud
import standard

# Не менять выданные листы при уточнении памятки для нового читателя.
_RULES = "Порядок в обычном сообщении — участник, действие, время, дополнения. Определение перед именем. Участник может быть общим. «Тэ … эт» ограничивает вложенную часть, «тэр» отсылает к определяемому имени. «Си» ставит владельца или связанную группу справа. «Ли» отрицает то, что за ним. «Ло» после действия — прошлое, «лу» — будущее, «лэ» — настоящее. «Ка» указывает на результат, «сэ» — на пассивный залог. «Им» оставляет условие открытым, «ним» ставит его как противоречащее факту. «Мут» — побуждение другого к действию. «Ит» перед числом указывает на порядок."
GUIDE = _RULES + " Имена в ‹…› сохраняют исходное написание."
PAGE_GUIDE = _RULES + " В ‹…› стоит имя или обозначение. Его написание может отличаться от источника."


def meanings(cards):
    stock, terms = pud.inventory(), pud.glossary()
    words = sorted({w for c in cards for w in c.words})
    return {w: " / ".join(t for t in (stock.get(w, {}).get("d"), terms.get(w)) if t) for w in words}


def glossary_text(cards):
    return "".join(f"{word}\t{gloss}\n" for word, gloss in meanings(cards).items())


def data(cards, *, hints=None):
    items = sorted(cards, key=lambda c: c.digest)
    if not items or len(set(c.digest[:16] for c in items)) != len(items):
        raise ValueError("Нужны разные карточки")
    words = meanings(items) if hints is None else hints
    if set(words) != {w for c in items for w in c.words} or not all(words.values()):
        raise ValueError("Подсказки должны соответствовать словам в выдаче")
    return {"items": [[c.digest[:16], c.form] for c in items], "words": words}


def current():
    return [c for c, *_ in pud.latest_reviews(pud.build())]


def earlier(cards):
    """Carry over only unchanged answers from the immediately preceding full release."""
    if len(cards) != len(pud.ORDER):
        return []
    before = {c.sid: c for c, *_ in pud.latest_reviews(pud.build(), through=pud.BINDING)}
    by_id = {c.sid: c for c in cards}
    if by_id.keys() != before.keys():
        return []
    return [[c.digest[:16], c.form, by_id[sid].digest[:16]]
            for sid, c in before.items() if c != by_id[sid]]


def reader_data(cards, *, practice=False):
    """Keep unchanged TSV identifiers. Show the pilot first, blind within each set."""
    reviews = pud.latest_reviews(pud.build())
    reference = [c for c, *_ in reviews]
    if len(cards) != len(reference) or set(cards) != set(reference):
        raise ValueError("Для самостоятельного чтения нужны все текущие сообщения")
    cards, hints = precision.prepare(reviews=reviews)
    result = data(cards)
    pilot = {c.digest[:16] for c in cards if c.position in pud.PILOT_POSITIONS}
    if len(pilot) != 20 or len(cards) != 1000:
        raise ValueError("Проверьте состав первых четырёх пятёрок и продолжения")
    # data() already hides corpus order by sorting by digest. A stable partition
    # leaves both the 20-item and the 980-item groups in that order.
    result["items"].sort(key=lambda row: row[0] not in pilot)
    result["pilot"] = len(pilot)
    result["scope"] = standard.reading_scope(result["words"])
    result["hints"] = dict(sorted(hints.items()))
    if practice:
        result["independent"] = independent.assess(result["words"], result["scope"], cards, hints)
    # Older answer files predate the last two edits at positions 84 and 260.
    # Resolve both previous editions directly to the new code, never via a
    # second import. Both old answers are skipped even if the spelling matches.
    changed = sorted([old.digest[:16], old.form, new.digest[:16]]
                     for old, new in zip(reference, cards, strict=True) if old != new)
    transitions = {code: target for code, _, target in changed}
    result["previous"] = changed + [[code, form, transitions.get(target, target)]
                                    for code, form, target in earlier(reference)]
    return result


def render(cards, *, hints=None, kit=False, core=False):
    cards = list(cards)
    if core and hints is not None:
        raise ValueError("Подсказки для чтения привязаны к кодам сообщений")
    payload = reader_data(cards, practice=True) if core else data(cards, hints=hints)
    if core:
        old = payload.pop("previous")
        # Keep the original data contract, including all ten context glosses.
        practice = payload.pop("independent")
    else:
        old = [] if hints is not None else earlier(cards)
    template = Path(__file__).with_suffix(".html").read_text(encoding="utf-8-sig")
    template = re.sub(r"@@(core|legacy)@@(.*?)@@/\1@@",
                      lambda match: match[2] if (match[1] == "core") == core else "", template, flags=re.S)
    slots = {
        "FONTS": lettering.css(ink="body:has(#native:checked) :is(#sample button,#anchor,#numberLine)"), "FACES": lettering.selector(),
        "GUIDE": escape(PAGE_GUIDE),
        "OLDER": json.dumps(old, ensure_ascii=False).replace("<", "\\u003c"),
        "TITLE": "Своими словами" if hints is None else "Короткие реплики",
        "NAME": "answers" if hints is None else "usage",
        "CREDIT": "Материал адаптирован из" if hints is None else "Часть подсказок опирается на перевод слов из",
        "DATA": json.dumps(payload, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c"),
    }
    if core:
        from length_comparison import places
        slots["NUMERALS"] = interface.read("checks/numerals.js")
        slots["PLACES"] = json.dumps(places(), ensure_ascii=False, sort_keys=True)
        slots["INDEPENDENT"] = json.dumps(practice, ensure_ascii=False,
                                            sort_keys=True, separators=(",", ":")).replace("<", "\\u003c")
    if set(re.findall(r"@@([A-Z]+)@@", template)) != slots.keys():
        raise ValueError("Изменились поля выдачи")
    page = re.sub(r"@@([A-Z]+)@@", lambda m: slots[m[1]], template)
    english = None
    if core:
        english = {key: value for key, value in interface.english("pud_handout").items()
                   if not key.startswith(("Laiu · Письменная проба", "Вишно · Laiu. Экспериментальные",
                                          "Короткие реплики", "Прочитай сообщение и перескажи его по-русски. Если"))}
        english["413 с пояснениями"] = "413 with phrase notes"
        english.update(independent.ordinary_english())
        english["Значение фрагмента"] = "Phrase meaning"
        english["Скрыть подсказку"] = "Hide hint"
        english["Сравнить с записью цифрами"] = "Compare with digits"
        english["Прочитано ответов из файла — {0}. Изменено заданий — {1}. Прежние ответы оставлены в файле."] = (
            "Answers read from file — {0}. Changed tasks — {1}. Old responses remain in the file.")
    return interface.screen(page, "pud_handout", kit=kit, core=core, english_override=english,
                            vocabulary=interface.hints(payload["words"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--html", help="путь новой автономной страницы вне проекта")
    args = parser.parse_args()
    print(save_html(render(current()), args.html))
