"""TALK 013/038/078. Новые ситуации для свободного пересказа, без ответов."""
import argparse
import csv
from pathlib import Path
import re

from sense_frequency import inventory


ARCHIVE = Path(__file__).resolve().parents[1] / "Корпус/selection-back.tsv"
INTRO = """Независимая проба чтения Laiu. Работай только с этим сообщением, без инструментов и поиска. В каждой сцене А и Б — два человека на «ты», без других участников разговора. Начало новой строки сбрасывает предыдущую ситуацию. Указанная обстановка известна обоим. Любые неназванные предметы, действия и связи неизвестны. Восстанови каждую реплику по-русски. Укажи, что именно спрашивают, что даёт ответ и чего не хватает для понимания. Не достраивай ответ за собеседника.
Обычный порядок — подлежащее, глагол, дополнение и обстоятельства. Признак перед существительным. Открытый вопрос начинается с вопросительного слова. В просьбе можно опустить «ты»."""
NOTE = "В «эмас эн … эла …» выбери один признак предмета из разговора. В «эмас эн» с множественным числом назови один предмет из этой группы. Для «то» или «во» нужен общий ориентир. Первое «эмир» в паре обозначает того, кто действует, второе — на кого направлено действие."
FORMAT = "Верни только 12 строк. В начале строки двузначный номер, затем табуляция и краткий пересказ с оговоркой."


def cards():
    with ARCHIVE.open(encoding="utf-8", newline="") as source:
        rows = csv.DictReader(source, delimiter="\t")
        return [row["Код"] + " " + row["Сцена"] for row in rows]


def utterances(card):
    return re.findall(r"«([а-я ]+)[.?]»", card)


def prompt(*, taught=False):
    scenes = cards()
    words = sorted({word for card in scenes for line in utterances(card) for word in line.split()})
    stock = inventory()
    lexicon = [word + " " + stock[word]["d"] for word in words]
    header = [INTRO, NOTE] if taught else [INTRO]
    return "\n".join([*header, "Словарь", *lexicon, *scenes, FORMAT])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--taught", action="store_true", help="включить дополнительное пояснение")
    print(prompt(taught=parser.parse_args().taught))
