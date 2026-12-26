"""EXPR · кто ценит чью роль. Ни одно чтение не расширяет обычное управление."""
from dataclasses import dataclass
from itertools import product
import sys

from expression_persons import PEOPLE, _profile, normalize_word, person_word


ROLES = ("пумэвэ", "киэвэ")


@dataclass(frozen=True)
class Judgment:
    role: str
    owner: str
    valuer: str | None

    def __post_init__(self):
        if (self.role not in ROLES or self.owner not in PEOPLE
                or self.valuer is not None and self.valuer not in PEOPLE):
            raise ValueError("Ожидаются известная роль, владелец и при необходимости носитель чувства")

    def line(self):
        return f"{self.role} {self.owner} {self.valuer or '?'}"

    def admits(self, owner, valuer):
        return self.owner == owner and valuer in PEOPLE and self.valuer in (None, valuer)


def owner_of(words):
    match words:
        case ["си", word]:
            return normalize_word(word)
        case [short] if short.startswith("сул"):
            return normalize_word(short[3:])
    return None


def parse(text):
    """The input is a single phrase without punctuation, with word boundaries."""
    head, sep, rest = text.partition(" ри мэли")
    role, *holder = head.split(" ")
    owner = owner_of(holder)
    if not sep or role not in ROLES or owner not in PEOPLE:
        return None
    if not rest:
        return Judgment(role, owner, None)
    match rest.split(" "):
        case ["", "куа", who]:
            valuer = normalize_word(who)
        case ["", "ин", "вим", *possessor]:
            valuer = owner_of(possessor)
        case _:
            return None
    return Judgment(role, owner, valuer) if valuer in PEOPLE else None


def render(frame, *, heart=True, loss=False):
    first = person_word(frame.owner, loss=loss)
    prefix = f"{frame.role} сул{first} ри мэли"
    if frame.valuer is None:
        return prefix
    last = person_word(frame.valuer, loss=loss)
    return prefix + (f" ин вим сул{last}" if heart else f" куа {last}")


def measure(heart):
    frames = [Judgment(*args) for args in product(ROLES, PEOPLE, PEOPLE)]
    def forms(loss):
        return [render(frame, heart=heart, loss=loss) for frame in frames]
    short = forms(False)
    return len(set(short)), len(set(map(_profile, short))), len(set(map(_profile, forms(True))))


if __name__ == "__main__":
    if sys.argv[1:]:
        item = parse(" ".join(sys.argv[1:]))
        if item is None:
            sys.exit("Вне проверяемых конструкций")
        print(item.line(), "·", render(item))
    else:
        for heart in (False, True):
            print("ин вим" if heart else "куа", *measure(heart))
