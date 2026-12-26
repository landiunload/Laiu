"""Перенос урока о повторе на PUD и на новые сообщения. Отдельно от журнала переводов."""
import argparse
from hashlib import sha256
from pathlib import Path
from dataclasses import dataclass

import pud_handout
import pud_laiu as pud
from repetition_lesson import examples, lesson
from expression_persons import PEOPLE, normalize_word


REPEATS = (18, 59, 84, 115, 123, 242, 260, 318, 876)
CONTROLS = (154, 211, 262, 265, 342)
ORDERS = {84: ("тил тил лу", "тил лу тил"), 260: ("ри ри ло", "ри ло ри")}
SHORT = (
    "и тил ло тил ки.", "и тил ло ки ки.",
    "а лип лу лип мит эм?", "а лип лу мит мит эм?",
    "у ролу мэру ло ки.", "у мэру ло ролу ки.",
)
HEADER = "code\tform\treading\n"


OPERATORS = ("ми", "лип", "тал", "тил", "мэру")
TIMES = ("", "ло", "лэ", "лу")
ACTIONS = ("ки", "мит", "киран")


@dataclass(frozen=True)
class Frame:
    who: str
    modal: str
    time: str
    action: str
    scope: str

    def render(self):
        body = {"plain": [self.action], "modal": [self.modal, self.action],
                "action": [self.action, self.action]}[self.scope]
        return " ".join([self.who, self.modal, *([self.time] if self.time else []), *body])

    def line(self):
        return " ".join([self.who, self.modal, self.time or "_", self.action, self.scope])


def parse(text):
    """Только ядро сообщения без вопросительной частицы и пунктуации."""
    words = text.split(" ")
    if len(words) < 3 or len(words) > 5 or "" in words:
        return None
    subject, modal, *tail = words
    who = normalize_word(subject)
    if who not in PEOPLE or modal not in OPERATORS or tail[-1] not in ACTIONS:
        return None
    time = tail.pop(0) if tail[0] in TIMES else ""
    action = tail[-1]
    if len(tail) == 1:
        scope = "plain"
    elif len(tail) == 2 and tail[0] in (modal, action):
        scope = "modal" if tail[0] == modal else "action"
    else:
        return None
    return Frame(who, modal, time, action, scope)


def materials():
    records = pud.latest_reviews(pud.build(), through=pud.BINDING)
    snapshot = {card.position: card for card, *_ in records}
    stock, terms = pud.inventory(), pud.glossary()
    selected = []
    for pos in REPEATS + CONTROLS:
        card = snapshot[pos]
        if pos in ORDERS:
            old, new = ORDERS[pos]
            if card.form.count(old) != 1:
                raise ValueError(f"{pos}: исходная редакция изменилась")
            card = pud.card(pos, card.sid, card.form.replace(old, new), terms, stock)
        selected.append(card)
    for i, form in enumerate(SHORT, 1):
        selected.append(pud.card(1000+i, f"extra{i}", form, terms, stock))
    return sorted(selected, key=lambda c: c.digest)


def guide(cards, taught):
    glossary = pud_handout.meanings(cards)
    stock = pud.inventory()
    for example in examples():
        for word in example.split():
            glossary.setdefault(word, stock[word]["d"])
    lines = [pud_handout.GUIDE, "", *(f"{w}\t{glossary[w]}" for w in sorted(glossary)), ""]
    if taught:
        lines.extend([lesson(), ""])
    return "\n".join(lines)


def sheet(cards):
    return HEADER + "".join(f"{c.digest[:16]}\t{c.form}\t\n" for c in cards)


def issue(out, taught):
    cards = materials()
    out.mkdir(exist_ok=False)
    for name, text in (("read.txt", guide(cards, taught)), ("forms.tsv", sheet(cards))):
        (out / name).write_text(text, encoding="utf-8", newline="\n")
        print(name, len(text), sha256(text.encode()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--lesson", action="store_true")
    args = parser.parse_args()
    issue(args.out, args.lesson)
