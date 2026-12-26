"""Воспроизводимая слепая выдача новых фраз без ключей и предыдущих ответов."""
import argparse
from pathlib import Path
import sys

from pud_handout import GUIDE, glossary_text
import pud_laiu as pud

SOURCE = pud.CORPUS / "expr-transfer.tsv"
CONTEXT = "Выражения с «томис» взяты из отдельного поля 24-часового расписания."
LESSON = (
    "При повторе действия с временем между повторами оно продолжается. "
    "У «ли нэо … каи» проверь две связи — отрицание остановки с целью и целенаправленный отказ остановиться. "
    "«Тэ … эт ли ри тисэк» отрицает всю связь. Цель не утверждает успеха. "
    "У превосходной степени «ин» задаёт группу. Один час без минут оставляет минуту открытой. "
    "Ноль минут указывает точное начало часа. В расписании после двусловного числа минут можно опустить единицу."
)


def cards():
    terms, stock = pud.glossary(), pud.inventory()
    rows = pud.read(SOURCE, "key digest form target cold lesson")
    result = []
    order = [f"{letter}{i}" for letter in "abc" for i in range(1, 5)]
    for pos, (key, digest, text, *_) in enumerate(rows, 2001):
        c = pud.card(pos, key, text, terms, stock)
        if c.digest != digest:
            raise ValueError(f"{key} — изменились форма или подсказки, нужен новый пересказ")
        result.append(c)
    if [c.sid for c in result] != order:
        raise ValueError("Нарушена последовательность трёх групп")
    return result


def instructions(trial, lesson=False):
    return GUIDE + "\n" + CONTEXT + ("\n" + LESSON if lesson else "") + "\n\n" + glossary_text(trial)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--guide", choices=("cold", "lesson"))
    mode.add_argument("--blind", action="store_true")
    mode.add_argument("--collect", type=Path)
    opt = parser.parse_args()
    trial = cards()
    if opt.guide:
        sys.stdout.write(instructions(trial, opt.guide == "lesson"))
    elif opt.blind:
        pud.blind(trial, sys.stdout)
    else:
        answers = pud.collect(trial, opt.collect)
        print("key\tdigest\treading")
        for card, text in answers:
            print(card.sid, card.digest, text, sep="\t")
