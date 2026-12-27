"""Blind text material, without original sentences, prior readings or grades."""
import argparse
from html import escape
import json
from pathlib import Path
import re

import interface
import lettering
from offline import save_html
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


def reader_data(cards):
    """Keep the original TSV identifiers. Show the pilot first, blind within each set."""
    reference = current()
    if len(cards) != len(reference) or set(cards) != set(reference):
        raise ValueError("Для самостоятельного чтения нужны все текущие сообщения")
    result = data(cards)
    pilot = {c.digest[:16] for c in cards if c.position in pud.PILOT_POSITIONS}
    if len(pilot) != 20 or len(cards) != 1000:
        raise ValueError("Проверьте состав первых четырёх пятёрок и продолжения")
    # data() already hides corpus order by sorting by digest. A stable partition
    # leaves both the 20-item and the 980-item groups in that order.
    result["items"].sort(key=lambda row: row[0] not in pilot)
    result["pilot"] = len(pilot)
    result["scope"] = standard.reading_scope(result["words"])
    return result


def render(cards, *, hints=None, kit=False, core=False):
    cards = list(cards)
    if core and hints is not None:
        raise ValueError("Подсказки для чтения привязаны к кодам сообщений")
    payload = reader_data(cards) if core else data(cards, hints=hints)
    old = [] if hints is not None else earlier(cards)
    template = Path(__file__).with_suffix(".html").read_text(encoding="utf-8-sig")
    template = re.sub(r"@@(core|legacy)@@(.*?)@@/\1@@",
                      lambda match: match[2] if (match[1] == "core") == core else "", template, flags=re.S)
    slots = {
        "FONTS": lettering.css(), "FACES": lettering.selector(),
        "GUIDE": escape(PAGE_GUIDE),
        "OLDER": json.dumps(old, ensure_ascii=False).replace("<", "\\u003c"),
        "TITLE": "Своими словами" if hints is None else "Короткие реплики",
        "NAME": "answers" if hints is None else "usage",
        "CREDIT": "Материал адаптирован из" if hints is None else "Часть подсказок опирается на перевод слов из",
        "DATA": json.dumps(payload, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c"),
    }
    if set(re.findall(r"@@([A-Z]+)@@", template)) != slots.keys():
        raise ValueError("Изменились поля выдачи")
    page = re.sub(r"@@([A-Z]+)@@", lambda m: slots[m[1]], template)
    english = None
    if core:
        english = {key: value for key, value in interface.english("pud_handout").items()
                   if not key.startswith(("Laiu · Письменная проба", "Вишно · Laiu. Экспериментальные",
                                          "Короткие реплики", "Прочитай сообщение и перескажи его по-русски. Если"))}
    return interface.screen(page, "pud_handout", kit=kit, core=core, english_override=english,
                            vocabulary=interface.hints(payload["words"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--html", help="путь новой автономной страницы вне проекта")
    args = parser.parse_args()
    print(save_html(render(current()), args.html))
