"""Local analysis of EXPR v1. The input is never uploaded or modified."""

import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
from statistics import median

from check_docs import ROOT, read_trial_script
from report_listening import INTERFACE, check_interface, in_range


def cards():
    base = read_trial_script(ROOT / "Звучание" / "expr-cards.js", "laiuExpression")
    edges = read_trial_script(ROOT / "Звучание" / "expr-edges.js", "laiuExpressionEdges")
    cuts = read_trial_script(ROOT / "Звучание" / "expr-cuts.js", "laiuExpressionCuts")
    length = read_trial_script(ROOT / "Звучание" / "expr-length.js", "laiuExpressionLength")
    return {
        "all": base,
        "core": [c for c in base if c["id"] in (1, 9, 11)],
        "frames": [c for c in base if c["id"] not in (1, 9, 11)],
        "edges": edges,
        "cuts": cuts,
        "length": length,
        "speech": read_trial_script(ROOT / "Звучание" / "expr-speech.js", "laiuExpressionSpeech"),
        "roles": read_trial_script(ROOT / "Звучание" / "expr-roles.js", "laiuExpressionRoles"),
        "continuation": read_trial_script(ROOT / "Звучание" / "expr-continuation.js", "laiuExpressionContinuation"),
        "first": read_trial_script(ROOT / "Звучание" / "expr-first.js", "laiuExpressionFirst"),
    }


BLOCKS = cards()
CONDITIONS = {"cold": "без обучения", "lesson": "с объяснением", "later": "отсроченная проба"}
PACES = {"natural": "обычно", "fast": "быстро", None: "без метки темпа"}
MIN_CELL = 3
MAX_SHEET = 32 * 1024 * 1024


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    require(len(pairs) == len(dict(pairs)), "Повтор поля JSON")
    return dict(pairs)


def read(path, limit=2 * 1024 * 1024):
    try:
        require(path.is_file() and path.stat().st_size <= limit, "Размер или тип файла")
        with path.open("rb") as stream:
            raw = stream.read(limit + 1)
        require(len(raw) <= limit, "Слишком большой файл")
        return json.loads(raw.decode("utf-8-sig"), object_pairs_hook=unique)
    except (OSError, UnicodeError, RecursionError, json.JSONDecodeError) as error:
        raise ValueError("Нужен читаемый JSON в UTF-8") from error


def assignment(run):
    series = run["series"]
    require(in_range(series, 1, 30) and run["block"] in tuple(BLOCKS), "Набор или серия")
    return {c["id"]: (c, c["variants"][(series + c["id"] - 2) % len(c["variants"])])
            for c in BLOCKS[run["block"]]}


def valid_text(value, size):
    return (isinstance(value, str) and len(value) <= size
            and not re.search(r"[\ud800-\udfff]", value) and len(value.encode("utf-16-le")) <= 2 * size)


def clip(data):
    require(type(data) is dict and data.keys() == {"audioMs", "elapsedMs"}
            and in_range(data["audioMs"], 0, 25_000) and in_range(data["elapsedMs"], 0),
            "Проверьте длительности записи")
    return data["elapsedMs"]


def moment_key(variant):
    return "yes" if variant["together"] else "unsaid"


def matches(row, variant):
    main = row["choice"] == str(variant["key"])
    overlap = row["moment"] == moment_key(variant) if "together" in variant else None
    return main, overlap


def check_row(row, expected):
    require(type(row) is dict and type(row.get("card")) is int and row["card"] in expected,
            "Неверная карточка")
    card, variant = expected[row["card"]]
    require(row.get("form") == variant["form"], "Форма не соответствует серии")
    fields = {"card", "form", "first", "replays", "questionsMs"}
    require(fields <= row.keys() and isinstance(row["replays"], list)
            and isinstance(row["questionsMs"], list) and all(in_range(q, 0) for q in row["questionsMs"]),
            "Нужны первое прослушивание и списки повторов и уточнений")
    elapsed = clip(row["first"])
    inside = sum(map(clip, row["replays"])) + sum(row["questionsMs"])
    require(all(replay["audioMs"] == row["first"]["audioMs"] for replay in row["replays"]),
            "Повтор другой длительности")

    # A stop can occur between any two submissions, including before the first rating.
    steps = [
        {"pleasantness", "ratingMs"},
        {"retelling", "retellingMs"},
        {"effort", "articulation", "effortMs"},
        {"revision", "repairMs", "optionOrder"},
        {"choice", "choiceMs", "choiceMatches"},
    ]
    if "together" in variant:
        steps[-1].update(("moment", "momentMatches"))
    stage = 0
    for step in steps:
        if not step <= row.keys():
            break
        fields.update(step)
        stage += 1
    require(fields == row.keys(), "Неполный шаг или лишнее поле")
    for field in ("ratingMs", "retellingMs", "effortMs", "repairMs", "choiceMs"):
        if field in row:
            require(in_range(row[field], 0), "Неверное время шага")
            elapsed += row[field]
    for field in ("pleasantness", "effort"):
        if field in row:
            require(in_range(row[field], 1, 7), "Оценка вне шкалы от 1 до 7")
    if row.get("retelling") is not None:
        require(valid_text(row["retelling"], 2000) and row["retelling"].strip(), "Пустой пересказ")
    require(valid_text(row.get("articulation", ""), 500) and valid_text(row.get("revision", ""), 1500),
            "Проверьте текст пометок")

    indices = list(range(len(card["answers"])))
    if stage >= 4:
        order = row["optionOrder"]
        require(type(order) is list and all(type(i) is int for i in order) and sorted(order) == indices,
                "Неверная перестановка вариантов")
        require(inside <= row["repairMs"], "Разговор и повторы длиннее всего уточнения")
    else:
        elapsed += inside  # Stopped during repair. Count only finished calls and replays.
    stale = False
    if stage == 5:
        require(row["choice"] in [*map(str, indices), "unsaid", "unsure"]
                and type(row["choiceMatches"]) is bool, "Недопустимый выбор")
        main, overlap = matches(row, variant)
        stale = row["choiceMatches"] != main
        if overlap is not None:
            require(row["moment"] in ("yes", "unsaid", "unsure") and type(row["momentMatches"]) is bool,
                    "Проверьте ответ об одновременности")
            stale |= row["momentMatches"] != overlap
    return stage, elapsed, stale


def validate(run):
    fields = set("study version attempt audioSet block series condition trainingMs answers "
                 "interruptions completed elapsedMs".split())
    require(type(run) is dict and fields <= run.keys() <= fields | {"pace", "explanation", "interfaceLanguage"}
            and run["study"] == "expr" and in_range(run["version"], 1, 1), "Нужен протокол EXPR v1")
    check_interface(run)
    require(isinstance(run["attempt"], str)
            and re.fullmatch(r"[a-f0-9]{8}-[a-f0-9]{4}-4[a-f0-9]{3}-[89ab][a-f0-9]{3}-[a-f0-9]{12}", run["attempt"])
            and isinstance(run["audioSet"], str) and re.fullmatch(r"[0-9a-f]{64}", run["audioSet"]),
            "Неверный код сеанса или голоса")
    require(run["condition"] in tuple(CONDITIONS) and run.get("pace", "natural") in ("natural", "fast"),
            "Условие или темп")
    require(type(run["completed"]) is bool and type(run["answers"]) is list
            and type(run["interruptions"]) is list and in_range(run["elapsedMs"], 0, 2**53 - 1)
            and in_range(run["trainingMs"], 0, run["elapsedMs"]), "Неверное время или состояние")
    lesson = run["condition"] == "lesson"
    require((lesson or "explanation" not in run) and (not lesson or "explanation" in run or not run["answers"])
            and valid_text(run.get("explanation", ""), 1200)
            and ("explanation" in run or not run["trainingMs"]), "Проверьте этап обучения")
    last = 0
    for item in run["interruptions"]:
        require(type(item) is dict and item.keys() == {"ms", "hidden"} and type(item["hidden"]) is bool
                and in_range(item["ms"], last, run["elapsedMs"]), "Неверная отметка видимости вкладки")
        last = item["ms"]

    expected = assignment(run)
    rows = run["answers"]
    require(len(rows) <= len(expected), "Лишние карточки")
    states = [check_row(r, expected) for r in rows]
    require(len({r["card"] for r in rows}) == len(rows), "Карточка предъявлена дважды")
    require(run["completed"] == (len(rows) == len(expected) and all(s == 5 for s, _, _ in states)),
            "Состояние завершения расходится с ответами")
    require(run["trainingMs"] + sum(ms for _, ms, _ in states) <= run["elapsedMs"],
            "Сеанс короче суммы завершённых шагов")
    for i, (stage, _, _) in enumerate(states):
        require(stage >= 3 or i + 1 == len(rows), "Первый круг оборван до следующей карточки")
        if stage >= 4 or rows[i]["replays"] or rows[i]["questionsMs"]:
            require(len(rows) == len(expected) and all(s >= 3 for s, _, _ in states)
                    and (not i or states[i-1][0] == 5), "Нарушена очередь уточнений")
    return sum(stale for _, _, stale in states)


def collect(paths):
    attempts, profiles = {}, {}
    duplicates = stale = 0
    for i, path in enumerate(paths, 1):
        try:
            run = read(path)
            flags = validate(run)
            uid = run["attempt"]
            if uid in attempts:
                require(attempts[uid] == run, "Разные данные одного сеанса")
                duplicates += 1
                continue
            profile = (run["block"], run.get("pace"))
            require(profiles.setdefault(run["audioSet"], profile) == profile,
                    "Один код голоса для несовместимых наборов или темпов")
            attempts[uid] = run
            stale += flags
        except ValueError as error:
            raise ValueError(f"Файл №{i} · {error}") from error
    require(attempts, "Нет сеансов")
    return list(attempts.values()), duplicates, stale


def blind_code(run, row):
    opaque = f"{run['attempt']}|{row['card']}|{row['retelling']}"
    return hashlib.sha256(opaque.encode()).hexdigest()[:20]


def blind_sheet(runs):
    items = {}
    for run in runs:
        expected = assignment(run)
        for row in run["answers"]:
            if not row.get("retelling"):
                continue
            card, variant = expected[row["card"]]
            code = blind_code(run, row)
            require(code not in items, "Повтор кода пересказа")
            choices = {str(i): text for i, text in enumerate(card["answers"])}
            choices.update(unsaid="Явно сказано, что сведений нет", missing="Деталь пропущена",
                           other="Иное или неоднозначно")
            item = dict(code=code, retelling=row["retelling"], question=card["question"],
                        options=choices, detail=None)
            if "together" in variant:
                item["timeOptions"] = dict(yes="Одновременность", unsaid="Явно отмечена неопределённость",
                                           missing="Время пропущено", other="Иное или неоднозначно")
                item["moment"] = None
            items[code] = item
    return [items[code] for code in sorted(items)]


def save_sheet(path, runs):
    require(not path.resolve().is_relative_to(ROOT.resolve()), "Сохраните пересказы вне репозитория")
    sheet = blind_sheet(runs)
    require(sheet, "В этих сеансах ещё нет свободных пересказов")
    encoded = json.dumps(sheet, indent=2, ensure_ascii=False).encode("utf-8")
    require(len(encoded) <= MAX_SHEET, "Разделите пакет на несколько частей")
    try:
        with path.open("xb") as stream:
            stream.write(encoded)
    except OSError as error:
        raise ValueError("Не удалось создать новый файл разметки. Исходные ответы сохранены") from error


def load_marks(path, runs):
    sheet = read(path, MAX_SHEET)
    expected = {item["code"]: item for item in blind_sheet(runs)}
    require(type(sheet) is list and len(sheet) == len(expected), "Нужен тот же набор пересказов")
    marks = {}
    for item in sheet:
        require(type(item) is dict and isinstance(item.get("code"), str) and item["code"] in expected,
                "Повтор или неизвестный код пересказа")
        code = item["code"]
        original = expected.pop(code)
        marked = {}
        for field, options in (("detail", "options"), ("moment", "timeOptions")):
            if field in original:
                value = item.get(field)
                require(value is None or value in tuple(original[options]), "Неверная разметка пересказа")
                original[field] = marked[field] = value
        require(original == item, "Изменены пересказ, структура или варианты")
        if any(v is not None for v in marked.values()):
            require(None not in marked.values(), "Для этого пересказа нужны обе отметки или обе пустые")
            marks[code] = marked
    return marks


def stats(values, scale=1):
    values = list(values)
    n = len(values)
    if n < MIN_CELL:
        return f"n={n}"
    nums = (median(values), min(values), max(values))
    mid, low, high = (f"{v / scale:.3f}".rstrip("0").rstrip(".") for v in nums)
    return f"{mid} [{low}–{high}] · n={n}"


def ratio(flags):
    flags = list(flags)
    return f"{sum(flags)}/{len(flags)}" if len(flags) >= MIN_CELL else f"n={len(flags)}"


def table(headers, rows):
    yield "| " + " | ".join(headers) + " |"
    yield "| " + " | ".join("---" for _ in headers) + " |"
    for row in rows:
        yield "| " + " | ".join(map(str, row)) + " |"
    yield ""


def group_data(runs, marks):
    groups = defaultdict(list)
    for run in runs:
        for row in run["answers"]:
            mark = marks.get(blind_code(run, row)) if row.get("retelling") else None
            groups[row["card"], row["form"]].append((row, mark))
    variants = {(c["id"], v["form"]): v for c in BLOCKS[runs[0]["block"]] for v in c["variants"]}
    for (card, form), entries in sorted(groups.items()):
        variant = variants[card, form]
        rows = [r for r, _ in entries]
        coded = [m for _, m in entries if m]
        chosen = [matches(r, variant) for r in rows if "choice" in r]
        name = f"{card} · {form}"
        pleasant = [r["pleasantness"] for r in rows if "pleasantness" in r]
        hist = " ".join(str(pleasant.count(i)) for i in range(1, 8)) if len(pleasant) >= MIN_CELL else "—"
        feel = [name, len(rows), stats(pleasant), hist, stats(r["effort"] for r in rows if "effort" in r)]
        seen = [r["retelling"] for r in rows if "retelling" in r]
        details = [m["detail"] == str(variant["key"]) for m in coded]
        full = [ok and ("together" not in variant or m["moment"] == moment_key(variant))
                for ok, m in zip(details, coded, strict=True)]
        first = [name, seen.count(None), len(seen) - seen.count(None) - len(coded), ratio(details),
                 ratio(m["moment"] == moment_key(variant) for m in coded) if "together" in variant else "—",
                 ratio(full), ratio(m["detail"] == "missing" for m in coded), len(rows) - len(seen)]
        final = [name, ratio(main for main, _ in chosen),
                 ratio(t for _, t in chosen) if "together" in variant else "—",
                 ratio(main and t is not False for main, t in chosen),
                 ratio(r["choice"] == "unsaid" for r in rows if "choice" in r),
                 ratio(r["choice"] == "unsure" for r in rows if "choice" in r),
                 ratio(bool(r["revision"]) for r in rows if "revision" in r)]
        # Replays and questions already lie inside repairMs and elapsedMs.
        questions = [sum(r["questionsMs"]) for r in rows if r["questionsMs"]]
        cost = [name, stats((r["first"]["audioMs"] for r in rows), 1000),
                stats((r["retellingMs"] for r in rows if r.get("retelling")), 1000),
                sum(len(r["replays"]) for r in rows) if len(rows) >= MIN_CELL else "—",
                sum(len(r["questionsMs"]) for r in rows) if len(rows) >= MIN_CELL else "—",
                stats(questions, 1000),
                stats((r["repairMs"] for r in rows if "repairMs" in r), 1000)]
        yield feel, first, final, cost


def report(runs, duplicates=0, stale=0, marks=None):
    yield "# EXPR · локальная сводка опыта"
    yield ""
    yield f"Сеансов {len(runs)}. Повторных файлов {duplicates}. Карточек с устаревшими признаками совпадения {stale}."
    yield "Ключи пересчитаны. Происхождение записей и фактические интервалы не проверены."
    yield f"Медиана [минимум–максимум], время в секундах. При n < {MIN_CELL} видны только объёмы."
    yield "Шкалы от 1 до 7. Разметка отражает только проверяемые различия."
    yield ""
    groups = defaultdict(list)
    voices = {v: i for i, v in enumerate(sorted({r["audioSet"] for r in runs}), 1)}
    for run in runs:
        key = (voices[run["audioSet"]], run["block"], PACES[run.get("pace")], CONDITIONS[run["condition"]],
               run["completed"], bool(run["interruptions"]), INTERFACE[run.get("interfaceLanguage")])
        groups[key].append(run)
    for (voice, block, pace, condition, ok, hidden, language), group in sorted(groups.items()):
        state = "завершены" if ok else "остановлены"
        tabs = "со сменой видимости" if hidden else "без смены видимости"
        yield f"## Набор голоса {voice} · {block} · {pace} · {condition} · {state} · {tabs} · {language}"
        yield ""
        series = Counter(r["series"] for r in group)
        yield f"Сеансов {len(group)}. Серии " + ", ".join(f"{n} × {count}" for n, count in sorted(series.items()))
        yield ""
        data = list(group_data(group, marks or {}))
        sections = [
            ("Первое впечатление", ["Форма", "Слышали", "Приятность", "Частоты 1–7", "Усилие"]),
            ("Пересказ до подсказок · ручная разметка", [
                "Форма", "Пропуск", "Ждут оценки", "Деталь", "Общий момент", "Все вопросы",
                "Деталь опущена", "Не дошли до пересказа"]),
            ("Выбор после этапа уточнения", [
                "Форма", "Деталь", "Общий момент", "Все вопросы", "Не сказано", "Не понял", "Записали поправку"]),
            ("Стоимость задания", [
                "Форма", "Запись", "Ввод пересказа", "Повторов", "Разговоров",
                "Разговоры на карточку", "Весь этап уточнения"]),
        ]
        for i, (title, headers) in enumerate(sections):
            if data:
                yield f"### {title}"
                yield ""
                yield from table(headers, (row[i] for row in data))
        yield "Полное время сеанса — " + stats((r["elapsedMs"] for r in group), 1000) + "."
        trained = [r for r in group if "explanation" in r]
        if trained:
            yield "Завершённое обучение — " + stats((r["trainingMs"] for r in trained), 1000) + "."
            yield "После обучения — " + stats((r["elapsedMs"] - r["trainingMs"] for r in trained), 1000) + "."
        yield ""


def main():
    parser = argparse.ArgumentParser(description="Сводка EXPR v1 без загрузки голосов")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--blind", type=Path, help="создать закрытую копию первых пересказов для разметки")
    mode.add_argument("--marks", type=Path, help="учесть ручные отметки из этой копии")
    parser.add_argument("files", nargs="+", type=Path)
    args = parser.parse_args()
    try:
        runs, copies, stale = collect(args.files)
        if args.blind:
            save_sheet(args.blind, runs)
            print(f"Создан лист с частными пересказами. Сеансов {len(runs)}, копий {copies}.")
        else:
            marks = load_marks(args.marks, runs) if args.marks else {}
            print("\n".join(report(runs, copies, stale, marks)))
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
