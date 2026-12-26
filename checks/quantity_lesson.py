"""Опыт 279. Количество, длительность и тяжесть. Исходная фраза и две редакции.

Адаптации UD English PUD r2.19, Google и участники, CC BY-SA 3.0.
Описание и лицензия в Корпус/Мастерство и двор.md.
"""
import argparse

import pilot_transfer as trial


REFORMS = (
    "оту тэ кирэс сэ киту ло ка на волак сум ло ва мэту на иииу ва кису эт и ри ло ка ин ал вэтом вапок.",
    "оту тэ кирэс сэ киту ло ка на мэту си волак ри ло ва на волак сум ло иииу ва кису эт и ри ло ка ин ал вэтом вапок.",
)
CONTROLS = (
    "мэту си лури си волак ри ло ви. мэту си волак ри ло ва.",
    "кису си волак ри ло ва.",
    "мэту си вус ри ло ва. мэту си лури си вури ри ло ви.",
    "мэту си волак ри ло ви. мэту си лури си волак ри ло ва.",
    "мэту си лури си вури ри ло ва. мэту си вус ри ло ви.",
)
GUIDE = """Перескажи каждую отдельную ситуацию естественной русской фразой. Что пришлось додумать и что неясно? Не переноси факты между ситуациями. Дай ровно шесть строк с тремя столбцами через табуляцию. Номер, пересказ, оговорка.
Порядок слов — подлежащее, глагол, дополнение, обстоятельства. Признак перед существительным. X си Y — X, принадлежащий Y. Частица времени за глаголом."""


def packets():
    original = trial.items()[279]
    pud = trial.pud
    terms, stock = pud.glossary(), pud.inventory()
    examples = [pud.card(279, original.sid, text, terms, stock) for text in REFORMS + CONTROLS]
    words = sorted({w for card in [original, *examples] for w in card.words})
    common = [GUIDE, *(w + " — " + (terms.get(w) or stock[w]["d"]) for w in words)]
    return {arm: "\n".join([*common, "1 " + form,
                            *(f"{i} {line}" for i, line in enumerate(CONTROLS, 2))])
            for arm, form in zip("ABC", (original.form, *REFORMS), strict=True)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arm", choices=tuple("ABC"))
    print(packets()[parser.parse_args().arm])
