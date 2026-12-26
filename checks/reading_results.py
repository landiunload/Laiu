"""Офлайн-разбор эксперимента Laiu с выбором письменной фразы. Файлы не изменяются."""
import argparse
from collections import Counter
from pathlib import Path
import re
from statistics import median
from typing import NamedTuple


HEADER = "version\tplan\tposition\tpair\tfont\ttarget\tleft\tchoice\tms\tinterrupted"
VERSION = "laiu-read-1"
LANGUAGE_HEADER = HEADER + "\tinterfaceLanguage"
LANGUAGE_VERSION = "laiu-read-2"
LANGUAGES = {"ru": "RU · кириллица", "en": "EN · латиница", "mixed": "смена языка"}
FONTS = ("Bloom", "Flow", "Mono", "Hand")
IDS = range(1, 17)
MAX_BYTES = 1024  # Даже при восьмизначном времени и CRLF экспорт меньше 1 КиБ.
ORDER = (0, 15, 2, 4, 5, 3, 14, 8, 9, 6, 7, 1, 12, 10, 11, 13)
CODES = (2, 15, 6, 5, 3, 11, 7, 12, 0, 13, 10, 4, 14, 1, 8, 9)


class Assignment(NamedTuple):
    pair: int
    font: str
    target: int
    left: int

    @property
    def correct(self):
        return "L" if self.target == self.left else "R"


def assignment(plan, position):
    """Для фиксированной пары, позиции или плана все 16 условий встречаются по разу."""
    if type(plan) is not int or type(position) is not int or plan not in IDS or position not in IDS:
        raise ValueError("Номер плана и позиция должны быть от 1 до 16")
    p, q = plan - 1, ORDER[position - 1]
    # Перестановки p -> shift и p -> (p XOR shift) обе взаимно однозначны.
    shift = ((p << 1) & 15) ^ (3 if p & 8 else 0)
    code = CODES[q ^ shift]
    return Assignment((q ^ p) + 1, FONTS[code & 3], (code >> 2) & 1, code >> 3)


class Answer(NamedTuple):
    choice: str
    ms: int
    interrupted: bool


class Run(NamedTuple):
    plan: int
    answers: tuple[Answer, ...]
    language: str = "legacy"


def parse(raw: bytes) -> Run:
    """Ровно один полный экспорт. Не исправлять поля, не угадывать пропуски."""
    if len(raw) > MAX_BYTES or not raw.isascii():
        raise ValueError("Размер или кодировка не соответствуют протоколу")
    text = raw.decode("ascii")
    newline = "\r\n" if "\r" in text else "\n"
    lines = text.removesuffix(newline).split(newline)
    if len(lines) != 17 or lines[0] not in (HEADER, LANGUAGE_HEADER):
        raise ValueError("Нужны точный заголовок и 16 строк в порядке предъявления")
    tagged = lines[0] == LANGUAGE_HEADER
    version = LANGUAGE_VERSION if tagged else VERSION
    width = 11 if tagged else 10
    rows = [line.split("\t") for line in lines[1:]]
    if any(len(fields) != width for fields in rows):
        raise ValueError(f"Каждая строка должна содержать {width} полей")
    language = rows[0][10] if tagged else "legacy"
    if tagged and (language not in LANGUAGES or any(row[10] != language for row in rows)):
        raise ValueError("Для всего прохождения нужна одна метка языка")
    if not re.fullmatch(r"[1-9]|1[0-6]", rows[0][1]):
        raise ValueError("Неверный номер плана")
    plan = int(rows[0][1])
    answers = []
    for pos, fields in enumerate(rows, 1):
        expected = (version, plan, pos, *assignment(plan, pos))
        if fields[:7] != list(map(str, expected)):
            raise ValueError(f"Строка {pos+1} не соответствует версии или плану")
        choice, ms, stop = fields[7:10]
        if choice not in ("L", "R", "?") or stop not in ("0", "1"):
            raise ValueError(f"Строка {pos+1} содержит неверный ответ или признак прерывания")
        if not re.fullmatch(r"0|[1-9][0-9]{0,7}", ms) or int(ms) > 86_400_000:
            raise ValueError(f"Строка {pos+1} содержит неверное время")
        answers.append(Answer(choice, int(ms), stop == "1"))
    return Run(plan, tuple(answers), language)


def read(path: Path) -> Run:
    # Не обращаться даже за размером файла по явному сетевому пути UNC.
    if str(path).startswith(("\\\\", "//")):
        raise ValueError("Нужен локальный файл TSV")
    try:
        if not path.is_file():
            raise ValueError("Нужен обычный файл TSV")
        with path.open("rb") as stream:
            return parse(stream.read(MAX_BYTES + 1))
    except OSError:
        raise ValueError("Не удалось прочитать файл TSV") from None


class Totals(NamedTuple):
    correct: int
    wrong: int
    unsure: int
    excluded: int
    median_ms: int | float | None


class Report(NamedTuple):
    plans: tuple[int, ...]
    cells: tuple[int, ...]
    fonts: dict[str, Totals]
    language: str = "legacy"


def analyze(paths) -> Report:
    reports = analyze_by_language(paths)
    if len(reports) != 1:
        raise ValueError("Нельзя объединять прохождения с разными метками языка")
    return next(iter(reports.values()))


def analyze_by_language(paths) -> dict[str, Report]:
    seen = set()
    groups = {}
    for number, path in enumerate(paths, 1):
        try:
            run = read(Path(path))
        except ValueError as exc:
            raise ValueError(f"Файл №{number}. {exc}") from None
        if run in seen:
            raise ValueError(f"Файл №{number} повторяет уже учтённое прохождение")
        seen.add(run)
        groups.setdefault(run.language, []).append(run)
    if not seen:
        raise ValueError("Нужно хотя бы одно прохождение")
    return {lang: _summarize(runs) for lang, runs in groups.items()}


def _summarize(runs) -> Report:
    plans = Counter()
    cells = Counter()
    times = {font: [] for font in FONTS}
    wrong, unsure, excluded = Counter(), Counter(), Counter()
    for run in runs:
        plans[run.plan] += 1
        for pos, answer in enumerate(run.answers, 1):
            task = assignment(run.plan, pos)
            font = task.font
            if answer.interrupted:
                excluded[font] += 1
                continue
            cells[task] += 1
            if answer.choice == "?":
                unsure[font] += 1
            elif answer.choice == task.correct:
                times[font].append(answer.ms)
            else:
                wrong[font] += 1
    totals = {f: Totals(len(t), wrong[f], unsure[f], excluded[f], median(t) if t else None)
              for f, t in times.items()}
    return Report(tuple(plans[p] for p in IDS),
                  tuple(cells[assignment(p, i)] for p in IDS for i in IDS), totals, runs[0].language)


def render(report: Report) -> str:
    plans, cells, fonts, language = report
    condition = "без метки языка · кириллица" if language == "legacy" else LANGUAGES[language]
    missing = [str(p) for p, n in enumerate(plans, 1) if not n]
    repeats = [f"{p} ({n})" for p, n in enumerate(plans, 1) if n > 1]
    lines = [
        f"Laiu · выбор одной из двух фраз · прохождений {sum(plans)}",
        f"Условия показа ответов · {condition}",
        f"Охват планов {16-len(missing)}/16. Отсутствуют — {', '.join(missing) or 'нет'}.",
        f"Повторы планов (всего прохождений) — {', '.join(repeats) or 'нет'}.",
        f"Перекос по числу прохождений планов — {'есть' if min(plans) != max(plans) else 'нет'} "
        f"(от {min(plans)} до {max(plans)}).",
        f"Без прерываний представлено {len(cells)-cells.count(0)}/256 сочетаний пары, шрифта, "
        f"цели и стороны. На сочетание от {min(cells)} до {max(cells)} ответов.",
        "Шрифт\tВерно\tОшибка\tНе различаю\tИсключено прерываний\tМедиана верных, мс",
    ]
    for font, (correct, wrong, unsure, excluded, ms) in fonts.items():
        lines.append("\t".join(map(str, (font, correct, wrong, unsure, excluded, "—" if ms is None else ms))))
    lines.extend((
        "Прерванные задания исключены из оценок. Медиана учитывает только верные ответы.",
        "Время включает выбор ответа. Из него нельзя вывести скорость чтения или лучший шрифт.",
        "По анонимным файлам нельзя установить число разных участников.",
    ))
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", type=Path, metavar="TSV")
    args = parser.parse_args()
    try:
        reports = analyze_by_language(args.paths)
        print("\n\n".join(render(report) for report in reports.values()))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
