"""Перенос на две другие темы пилота. Три формулировки с пояснением и без него.

Фразы адаптированы из UD English PUD r2.19 (Google и участники, CC BY-SA 3.0).
Источники и условия опыта в Корпус/Мастерство и двор.md.
"""
import argparse

import pud_laiu as pud


VARIANTS = (
    "мопуам си ‹Miami Bass› рэку ло рэвари си восуам си бисурам кувис ва кутоал. то рэвари ри ло кавэ мэса си мопуам.",
    "риа мопуам си ‹Miami Bass› сум ло ва кутоал, бисурам рэва ло восуам си бисурам. то рэвари ри ло кавэ мэса си мопуам.",
)
NOTE = "В первой сцене «куру си куро» — двор монарха, обычный круг придворных."
ARMS = {"A": (0, False), "B": (1, True), "C": (2, False),
        "D": (0, True), "E": (1, False), "F": (2, True)}
INTRO = """Перескажи каждую независимую сцену на естественном русском языке. Затем укажи, что осталось неясным и где ты опирался на догадку. Предыдущая сцена не задаёт участников следующей.
Обычный порядок — подлежащее, глагол, дополнение и обстоятельства. Признак перед существительным. X си Y — X, принадлежащий Y. Частица времени за глаголом. Числа соседних убывающих разрядов складываются. В угловых скобках имена.
Дай четыре строки с тремя столбцами через табуляцию. Номер, пересказ, оговорка."""


def items():
    reviews = pud.latest_reviews(pud.build(), through=pud.REPEAT)
    return {c.position: c for c, *_ in reviews if c.position in (526, 151, 279, 901)}


def alternatives(original, terms, stock):
    return [original, *(pud.card(151, original.sid, form, terms, stock) for form in VARIANTS)]


def prompt(arm):
    cards = items()
    terms, stock = pud.glossary(), pud.inventory()
    variants = alternatives(cards[151], terms, stock)
    all_forms = [*cards.values(), *variants[1:]]
    words = sorted({w for card in all_forms for w in card.words})
    result = [INTRO, *(w + " — " + (terms.get(w) or stock[w]["d"]) for w in words)]
    variant, note = ARMS[arm]
    if note:
        result.append(NOTE)
    for n, card in enumerate([cards[526], variants[variant], cards[279], cards[901]], 1):
        result.append(f"{n} {card.form}")
    return "\n".join(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arm", choices=tuple(ARMS))
    print(prompt(parser.parse_args().arm))
