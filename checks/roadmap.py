"""Пересчитать сводку ROADMAP.md из действующих редакций без записи файлов."""
import argparse
from collections import Counter

import precision
import course
import dialogue_practice as practice
import grammar_reference
import pud_laiu as pud
import trial_lexicon
import standard
import core_dialogues


TITLE = "### Готовность к первой версии"
ROADMAP = pud.ROOT / "ROADMAP.md"


def unsettled(pairs):
    return [f"{pair.number:03d}{pair.pending}" for pair in pairs if pair.pending]


def corpus_counts(reviews):
    groups = {c.position: result for c, _, result, _ in reviews}
    if len(groups) != len(reviews) or set(groups) != set(pud.ORDER):
        raise ValueError("Для сводки нужна ровно одна текущая оценка каждой позиции PUD")
    pilot = [n for n in pud.PILOT_POSITIONS if groups[n] != "ядро"]
    return Counter(groups.values()), pilot


def overview():
    book = course.read_course(course.BOOK.read_text(encoding="utf-8-sig"))
    topics = grammar_reference.collect(core=True)
    pairs = practice.build(practice.base.build(), practice.edits())
    standard.check_dialogues(pairs)
    pending = unsettled(pairs)
    turns = sum(len(p.pending) for p in pairs)
    dictionary = trial_lexicon.build()
    entries = dictionary["entries"]
    compared = {word for keys, *_ in dictionary["comparisons"] for word in keys}
    held_in_pairs = sum("held" in entries[w]["flags"] for w in compared)
    flags = Counter(f for entry in entries.values() for f in entry["flags"])
    deck = pud.build()
    initial, _ = corpus_counts(list(pud.reviews(deck, pud.REVIEWS, require_all=True)))
    reviews = pud.latest_reviews(deck)
    totals, pilot = corpus_counts(reviews)
    reader, hints = precision.prepare(reviews=reviews)
    before = {card.position: card.form for card, *_ in reviews}
    updated = sum(c.form != before[c.position] for c in reader)
    return "\n".join((
        "| Материал | Что проверено | Что остаётся |",
        "| --- | --- | --- |",
        f"| [Учебник](Учебник%20Laiu.md) и [справочник](Справочник%20Laiu.md) | "
        f"В курсе {len(book.forms)} разных записей. Заданий с ключами — {len(book.exercises)}. "
        f"В справочнике {len(topics)} темы и {sum(map(len, topics.values()))} примера. "
        "| Проверить обучение с нуля и пересказы без подсказок. |",
        f"| [Словарь](docs/Тетрадь.html#dictionary) | В Атласе {len(pud.inventory()) + len(standard.additions()) + len(standard.additions(precise=True))} форм. "
        f"В [исследовательском указателе](Корпус/Словарь%20проб.md) {len(entries)} форм, у {flags['example']} есть пример в основных материалах. "
        f"| Границы значений определены в [стандарте](Стандарт%20Laiu.md). В [сопоставлении глосс](Корпус/Расхождения%20глосс.md) {flags['compare']} форм. Восемь входят в словарь 1.0. "
        f"Отдельный пересказ отложен для {flags['held']} форм. "
        f"Из них {held_in_pairs} доступны для учебного сравнения на слух. |",
        f"| [Диалоги](Корпус/Практика%20разговоров.md) | В практике {len(pairs)} пар. "
        f"Приняты все {len(pairs)}. Включено ещё {len(core_dialogues.NUMBERS)} независимых упражнений. | "
        f"В исходной разметке {turns} реплика в {len(pending)} парах требовала решения. "
        f"Проверить с людьми перенос на новые сцены. |",
        f"| [Переводы PUD](Корпус/Продолжение%20PUD.md) | Переводов и модельных пересказов — {len(reviews)}. "
        f"При первом чтении потерь — {initial['потеря']}. В оценённой редакции после повторных проверок — {totals['ядро']} с основным прочтением, "
        f"{totals['риск']} с риском, {totals['потеря']} с потерей. | "
        f"В [пилоте](Корпус/Вторая%20проба.md) из {len(pud.PILOT_POSITIONS)} предложений "
        f"уточнены позиции {', '.join(map(str, pilot)) or '—'}. В [текущем чтении](docs/Пересказ.html) изменено {updated} фраз, ещё {len(hints)-updated} получили уточнение без замены слов. Все {len(hints)} требуют независимого пересказа людьми. |",
    ))


def check(text, table):
    _, marker, tail = text.partition(TITLE)
    if not marker or TITLE in tail or tail.lstrip().split("\n\n", 1)[0] != table:
        raise ValueError("Обновите сводку в ROADMAP.md по выводу python checks/roadmap.py")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="сверить таблицу с планом")
    args = parser.parse_args()
    table = overview()
    if args.check:
        check(ROADMAP.read_text(encoding="utf-8"), table)
    else:
        print(table)
