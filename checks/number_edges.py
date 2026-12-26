"""Опыт без ударения. Сравниваем профили, не ответы слушателей."""
import argparse
from dataclasses import dataclass
from itertools import product, zip_longest
import subprocess

from expression_persons import _profile
from pud_laiu import glossary
from sense_frequency import ROOT, VOWELS, inventory

TIME = ("тилис", "томис", "тум", "тумэр", "нулэс", "тумо", "тэлак")
COUNT = ("лумэ", "тосу", "сэпан", "рамос")
CONTROLS = ("торик", "милос")  # отброшенные формы для сравнения, без назначения
ALPHABET = sorted(VOWELS | set("пбтквсмнрл"))


class Vocabulary:
    """Независимые входы из Атласа. Полные группы отдельно проверяет Lean."""
    def __init__(self):
        stock = inventory()
        self.numbers = {int(v["d"].split()[1]): w for w, v in stock.items()
                        if v["d"].startswith("число ")}

        def group(name):
            return [w for w, v in stock.items() if v["group"] == name]

        # В Атласе три существительных сгруппированы по регистру.
        self.nouns = group("Существительные") + ["савак", "тусар", "пэкат"]
        self.adjectives = group("Прилагательные")
        self.agents = [verb + "ур" for verb in group("Глаголы")]

    def spell(self, n):
        if not 0 <= n < 100:
            raise ValueError(n)
        if n < 10 or n % 10 == 0:
            return self.numbers[n]
        return self.numbers[10 * (n // 10)] + " " + self.numbers[n % 10]

    def groups(self, derived=False):
        nouns = self.nouns + self.agents if derived else self.nouns
        for n, adj, noun in product(range(1, 100), [""] + self.adjectives, nouns):
            parts = (self.spell(n), adj, noun) if adj else (self.spell(n), noun)
            yield (n, adj or "-", noun), parts

    def edge(self, tail):
        for n in range(1, 100):
            yield (n, tail), (self.spell(n), tail)

    def clocks(self, unit="томис"):
        for h, m in product(range(24), range(60)):
            yield (h, m), (self.spell(h), unit, self.spell(m), "тилис")


def boundaries(parts, mode):
    """Каждая позиция соответствует стыку частей, число пока целое."""
    equal = [a[-1] == b[0] for a, b in zip(parts, parts[1:])]
    if mode == "same":
        return equal
    if mode == "short_m":
        # Если часть после числительного начинается с м, отдельный
        # однословный разряд может быть принят за другой.
        equal[0] |= " " not in parts[0] and parts[1].startswith("м")
        return equal
    if mode == "end_m":
        equal[0] |= parts[0].endswith("м")
        return equal
    if mode == "after_number":
        return [True] + [False] * (len(equal) - 1)
    if mode == "after_hour_unit":
        return [False, True, False]
    if mode == "all":
        return [True] * len(equal)
    if mode in {"joined", "loss"}:
        return [False] * len(equal)
    raise ValueError(mode)


def marked(parts, breaks):
    return "".join(("|" if pause else "") + part
                   for part, pause in zip(parts, [False, *breaks], strict=True))


@dataclass(frozen=True)
class Result:
    rows: int
    profiles: int
    ambiguous: int
    affected: int
    mixed: int
    pauses: int


def measure(rows, mode="loss"):
    """mixed — сколько профилей допускают разные значения первого числа."""
    counts = {}
    total = pauses = 0
    for meaning, parts in rows:
        breaks = boundaries(parts, mode)
        pauses += sum(breaks)
        total += 1
        text = marked(parts, breaks)
        key = text.replace(" ", "") if mode == "joined" else _profile(text)
        size, first, mixed = counts.get(key, (0, meaning[0], False))
        counts[key] = size + 1, first, mixed or first != meaning[0]
    bad = [entry for entry in counts.values() if entry[0] > 1]
    return Result(total, len(counts), len(bad), sum(n for n, _, _ in bad),
                  sum(mixed for _, _, mixed in bad), pauses)


def probes(v):
    # Граница числа не передаётся Lean. Проверяем восстановленные компоненты
    # и полный профиль, включая стыки, для каждой строки.
    def series(mode, rows):
        for fields, parts in rows:
            text = " ".join(parts)
            expected = "\t".join([*map(str, fields), _profile(text)])
            yield mode + " " + text, expected

    yield from series("q", v.groups(derived=True))
    yield from series("h", v.clocks())
    yield from series("control", v.clocks("торик"))
    for tail in (*ALPHABET, *TIME, *COUNT, *CONTROLS, *v.adjectives):
        yield from series("edge", v.edge(tail))
    for words in ("кати мэли", "кати томис", "кати тиам", "нэ ти", "ит кати ти",
                  "кати катим ти", "кати ти ур", "кати ал ви ти", "катими ти"):
        yield "q " + words, "reject"
    for words in ("китим оти томис нэ тилис", "нэ томис уким тилис", "кати томис",
                  "нэ томис нэ тилис нэ", "кати торик нэ тилис", "нэ томис тилис"):
        yield "h " + words, "reject"


def verify_lean(v):
    rows = list(probes(v))
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "../checks/number_edges.lean"],
        cwd=ROOT / "Lean", encoding="utf-8", timeout=120, check=True,
        input="".join(q + "\n" for q, _ in rows), stdout=subprocess.PIPE,
    )
    for row, got in zip_longest(rows, run.stdout.splitlines()):
        if row is None or got != row[1]:
            raise ValueError(f"Вход и ожидание Python {row!r}, ответ Lean {got!r}")
    return len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="сверить разбор и профиль")
    args = parser.parse_args()
    v = Vocabulary()
    terms = glossary()
    missing = set(TIME + COUNT) - terms.keys()
    if missing:
        raise ValueError(f"Проверить единицы PUD {sorted(missing)}")
    if args.lean:
        print("Сверено с Lean", verify_lean(v))
    print("Стыки без проверки части речи, 1…99 с неизменным продолжением")
    unsafe = {c for c in ALPHABET if measure(v.edge(c)).profiles < 99}
    print("Начальные звуки с совпадениями", sorted(unsafe))
    print("Проб PUD с таким началом", sum(w[0] in unsafe for w in terms), "из", len(terms))
    for tail in TIME + COUNT + CONTROLS:
        print(tail, measure(v.edge(tail)).profiles)
    for unit in ("торик", "томис"):
        for mode in ("loss", "same", "after_hour_unit"):
            print(unit, mode, measure(v.clocks(unit), mode))
    for derived in (False, True):
        for mode in ("joined", "loss", "after_number", "same", "end_m", "short_m", "all"):
            print("с -ур" if derived else "основы", mode, measure(v.groups(derived), mode))


if __name__ == "__main__":
    main()
