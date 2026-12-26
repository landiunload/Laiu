"""Опыт 751. Показать реплики и словарь без обратных переводов."""
import argparse
import csv

import pud_laiu as pud


ARCHIVE = pud.CORPUS / "ability-back.tsv"
INTRO = """Независимая проба чтения Laiu. Только данное сообщение. Не ищи материалы и не используй инструменты. Каждая строка — отдельная ситуация без продолжения. Порядок слов — подлежащее, глагол, дополнение, обстоятельства. Допустимо обстоятельство в начале. Время названо за глаголом. Соседние десятки и единицы складываются. Дай естественный русский пересказ каждой строки. Отдельно укажи, что мы точно знаем об исходе самого действия по этой реплике, и где сомневаешься. В ответе только 11 строк, номер, табуляция, пересказ, табуляция, вывод и оговорки."""
NOTE = "После «лип» всё зависимое действие, включая его результат, остаётся в пределах способности. «Ли» отрицает следующий за ним глагол вместе с тем, что от него зависит."


def cards():
    with ARCHIVE.open(encoding="utf-8", newline="") as stream:
        return {row["Код"]: row["Laiu"] for row in csv.DictReader(stream, delimiter="\t")}


def prompt(*, taught=False):
    lines = cards()
    words = sorted({word for line in lines.values() for word in line.removesuffix(".").split()})
    stock, terms = pud.inventory(), pud.glossary()
    meanings = " ".join(w + "=" + (terms.get(w) or stock[w]["d"]) for w in words)
    header = [INTRO, NOTE] if taught else [INTRO]
    return "\n".join([*header, meanings, *(f"{n} {text}" for n, text in lines.items())])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--taught", action="store_true", help="включить пояснение о лип и ли")
    print(prompt(taught=parser.parse_args().taught))
