"""Count forms, never substituting a family total for a missing sense."""

import argparse
import hashlib
import json
import re
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

from check_pud_lock import LOCK, ROOT, canonicalize_newlines
from frequency import load

REPORT = ROOT / "Корпус" / "Частотность.md"
DIALOGUES = ROOT / "Корпус" / "Сто разговоров.md"
TOKEN = re.compile(r"[а-яё]+|[^а-яё\s]")
VOWELS = set("аиоуэ")


def inventory():
    data = (ROOT / "Атлас/data.js").read_text(encoding="utf-8-sig")
    stock = json.JSONDecoder().raw_decode(data.split("window.LAIU = ", 1)[1])[0][
        "words"
    ]
    lex = (ROOT / "Lean/Laiu/Lexicon.lean").read_text(encoding="utf-8-sig")
    roots = re.findall(r'^\s*\("([^"]+)", "', lex, re.MULTILINE)
    if set(roots) != {
        w for w, d in stock.items() if d["group"] not in {"Производные", "Ясные формы"}
    }:
        raise ValueError("atlas and Lean disagree")
    return stock


def dialogues(text):
    ids = []
    for line in text.splitlines():
        if not re.match(r"^\| [0-9]{3} ", line):
            continue
        row = line.split("|")
        ids.append(int(row[1]))
        for side in (3, 5):
            match = re.fullmatch(r"\s*`([^`]+)`\s*", row[side])
            if not match:
                raise ValueError(f"unreadable utterance {row[1]}")
            yield TOKEN.findall(match[1].lower())
    if ids != list(range(1, 101)):
        raise ValueError("expected 100 ordered scenes")


def usage(turns):
    counts, contexts, pairs = Counter(), Counter(), Counter()
    for turn in turns:
        target = "без глагола"
        for i, w in enumerate(turn):
            if not w.isalpha() or w in {"на", "тэ", "эт"}:
                target = "без глагола"
                if not w.isalpha():
                    continue
            if w in {"ки", "ру", "роки"}:
                target = "движение"
            if w in {"му", "мит"}:
                target = "адресат"
            if w == "куа":
                contexts[target] += 1
            counts[w] += 1
            right = turn[i + 1] if i + 1 < len(turn) else ""
            if right.isalpha():
                pairs[w, right] += 1
            if w == "ли":
                contexts[
                    "ответ" if i == 0 and not right.isalpha() else "отрицание"
                ] += 1
            if w == "ри":
                j = i + 1 + int(right in {"ло", "лу", "лэ"})
                contexts["переход" if turn[j : j + 1] == ["ка"] else "связка"] += 1
    return counts, contexts, pairs


@dataclass(frozen=True)
class Token:
    form: str
    lemma: str
    pos: str
    dep: str
    features: frozenset[str]
    head: int = 0
    index: int = 0


def corpus(folder):
    lock = json.loads(LOCK.read_text(encoding="utf8"))
    by_language = {}
    for info in lock["languages"]:
        if info["code"] not in {"ru", "en"}:
            continue
        raw = canonicalize_newlines(
            (folder / info["repository"] / info["file"]).read_bytes()
        )
        if hashlib.sha256(raw).hexdigest() != info["sha256"]:
            raise ValueError("changed PUD input")
        rows = {}
        for line in raw.decode().splitlines():
            if line.startswith("# sent_id = "):
                sid = line.split(" = ", 1)[1]
                if sid in rows:
                    raise ValueError("duplicate sentence")
                rows[sid] = []
            elif line and line.split("\t", 1)[0].isdigit():
                index, form, lemma, pos, _, features, head, dep, _, _ = line.split("\t")
                rows[sid].append(
                    Token(
                        form.lower(),
                        lemma.lower(),
                        pos,
                        dep,
                        frozenset(features.split("|")),
                        int(head),
                        int(index),
                    )
                )
        by_language[info["code"]] = rows
    ru, en = by_language["ru"], by_language["en"]
    if list(ru) != list(en) or len(ru) != lock["sentences_per_language"]:
        raise ValueError("unaligned PUD")
    return ru, en


# Semantic roles that cannot be counted by spelling, even within one POS.
def role(word, t, question, parent=""):
    if word == "луа":
        return parent == "advcl" and t.dep in {"mark", "advmod"}
    if word in {"эмлу", "эмбо", "эмти", "эмир", "эмас"}:
        return (
            question
            and parent not in {"advcl", "acl", "acl:relcl"}
            and t.dep not in {"mark", "case", "fixed"}
            and t.pos in {"ADV", "PRON", "DET"}
        )
    if word == "ри":
        return t.dep == "cop"
    if word == "сэ":
        return t.dep == "aux:pass" or "Voice=Pass" in t.features
    if word == "сум":
        return t.pos == "VERB" and t.dep != "aux"
    if word == "ли":
        return t.pos in {"PART", "ADV"} and t.dep != "discourse"
    if word in {"и", "а", "у", "о", "ии", "аа", "ээ"}:
        return t.pos == "PRON" and "Poss=Yes" not in t.features
    if word in {"сули", "сула", "сулу", "суло", "сулии", "сулээ"}:
        return t.dep in {"nmod:poss", "det"} or "Poss=Yes" in t.features
    if word in {"на", "эу", "эна"}:
        return t.pos == "CCONJ"
    if word in {"им", "эни", "оту"}:
        return t.pos == "SCONJ"
    if word in {"куа", "ин", "эн", "ба", "бо", "ни"}:
        return t.pos == "ADP"
    if word in {"то", "во", "том", "вом"}:
        return t.pos in {"PRON", "DET"} and t.dep != "mark"
    return False


def pos_for(d):
    if d["group"] == "Производные":
        if d["op"] == "-у":
            return "ADV"
        if d["op"] == "долгота":
            return "ADJ"
        if d["op"] == "сул-":
            return None
        return "NOUN"
    return {
        "Существительные": "NOUN",
        "Глаголы": "VERB",
        "Прилагательные": "ADJ",
        "Другие наречия": "ADV",
        "Числительные": "NUM",
    }.get(d["group"])


def supported(word, d):
    return (
        pos_for(d)
        or word
        in [
            "ло",
            "лу",
            "лэ",
            "сэ",
            "мо",
            "ри",
            "ли",
            "и",
            "а",
            "у",
            "о",
            "ии",
            "аа",
            "ээ",
            "на",
            "эу",
            "эна",
            "им",
            "эни",
            "оту",
            "куа",
            "ин",
            "эн",
            "ба",
            "бо",
            "ни",
            "то",
            "во",
            "том",
            "вом",
            "эмлу",
            "эмбо",
            "эмти",
            "эмир",
            "эмас",
            "луа",
            "тоу",
            "воу",
            "боу",
            "ниу",
            "ину",
            "эну",
        ]
        or d.get("op") == "сул-"
    )


def matches(word, d, t, question, plural=False, parent=""):
    if word in {"ри", "сэ", "сум"}:
        return role(word, t, question, parent)
    pos = pos_for(d)
    if word in {"тоу", "воу", "боу", "ниу", "ину", "эну"}:
        pos = "ADV"
    if pos == "NOUN":
        return (
            t.pos == pos and ("Number=Plur" if plural else "Number=Sing") in t.features
        )
    if pos == "ADJ" and d.get("op") == "долгота":
        return t.pos == pos and "Degree=Sup" in t.features
    if pos == "ADJ":
        return (
            t.pos == pos
            and "Degree=Sup" not in t.features
            and "Degree=Cmp" not in t.features
        )
    if pos:
        return t.pos == pos
    return role(word, t, question, parent)


# A preposition alone (e.g. "access to") is not a movement or transfer.
def target_role(token, by_id):
    if token.dep != "case":
        return None
    obj = by_id.get(token.head)
    governor = by_id.get(obj.head) if obj else None
    if not governor or governor.pos != "VERB":
        return None
    if governor.lemma in {
        "go",
        "come",
        "return",
        "move",
        "walk",
        "идти",
        "прийти",
        "вернуться",
        "возвращаться",
        "подойти",
        "двигаться",
    }:
        return "движение"
    if governor.lemma in {
        "send",
        "give",
        "speak",
        "say",
        "talk",
        "передать",
        "дать",
        "давать",
        "отправить",
        "сказать",
        "говорить",
    }:
        return "адресат"
    return None


def occurrences(stock, probes, folder):
    result = []
    supported_words = {w for w in probes if supported(w, stock[w])}
    plural = {
        d["base"]: w
        for w, d in stock.items()
        if d.get("op") == "-ам"
        and d["base"] in probes
        and pos_for(stock[d["base"]]) == "NOUN"
    }
    for language, rows in zip(("ru", "en"), corpus(folder), strict=True):
        index = defaultdict(set)
        for w in supported_words:
            index[probes[w][language].lower()].add(w)
        hits = defaultdict(set)
        for sid, ts in rows.items():
            question = any(t.form == "?" for t in ts)
            deps = {t.index: t.dep for t in ts}
            by_id = {t.index: t for t in ts}
            for t in ts:
                for w in index[t.lemma] | index[t.form]:
                    if matches(w, stock[w], t, question, parent=deps.get(t.head, "")):
                        if w == "куа":
                            if owner := target_role(t, by_id):
                                hits[owner].add(sid)
                        else:
                            hits[w].add(sid)
                    if w in plural and matches(w, stock[w], t, question, True):
                        hits[plural[w]].add(sid)
                if role("сэ", t, question):
                    hits["сэ"].add(sid)
                if t.pos in {"VERB", "AUX"} and "Mood=Imp" in t.features:
                    hits["мо"].add(sid)
                if t.pos == "NUM" and t.form.isdecimal():
                    hits[int(t.form)].add(sid)
        result.append(hits)
    ru, en = result
    counts = {
        w: len(ru[w] & en[w])
        for w in supported_words | set(plural.values()) | {"сэ", "мо"}
    }
    counts["куа"] = len(
        (ru["движение"] & en["движение"]) | (ru["адресат"] & en["адресат"])
    )
    for w, d in stock.items():
        if m := re.fullmatch(r"число (\d+)", d["d"]):
            n = int(m[1])
            counts[w] = len((ru[n] | ru[w]) & (en[n] | en[w]))
    return counts


def syllables(word):
    return sum(c in VOWELS and (i == 0 or c != word[i - 1]) for i, c in enumerate(word))


def build(stock, probes, counts, paired):
    if not probes.keys() <= stock.keys():
        raise ValueError("unregistered probe")
    groups = defaultdict(list)
    for w, d in stock.items():
        group = d["group"]
        if group == "Производные":
            group = f"Производные · {d['op']}"
        if d.get("base") and d["base"] not in stock:
            raise ValueError(w)
        freq = {"high": "часто", "review": "проверить"}.get(
            probes.get(w, {}).get("priority"), "—"
        )
        groups[group].append(
            (w, d["d"], counts[w], freq, paired.get(w, "—"), syllables(w))
        )
    return groups


def render(folder):
    stock = inventory()
    probes = {r["laiu"]: r for r in load()}
    counts, roles, pairs = usage(dialogues(DIALOGUES.read_text(encoding="utf-8-sig")))
    paired = occurrences(stock, probes, folder)
    groups = build(stock, probes, counts, paired)
    used = stock.keys() & counts.keys()
    total = sum(counts[w] for w in used)
    out = [
        "# Частотность",
        "",
        "[[Сто разговоров]] · [[Деривация#Кому нужна короткая основа|Короткие основы]] · [[Бенчмарк PUD]] · [[Лексика]]",
        "",
        f"В Атласе **{len(stock)}** форм. В 200 учебных репликах встретились **{len(used)}** из них, всего **{total}** употреблений. Ещё {sum(counts.values()) - total} употреблений вне Атласа оставлены отдельно. Это выборка сценок близких людей. По ней нельзя судить о частоте во всей живой речи.",
        "",
        "> [!example] Одно написание, разные роли",
        f"> Из {counts['ли']} употреблений **ли** в начале ответа перед паузой стоят {roles['ответ']}, остальные {roles['отрицание']} относятся к отрицанию внутри реплики. У **ри** есть {roles['связка']} употреблений без результата и {roles['переход']} с показателем перехода **ка**.",
        ">",
        f"> **Луа** связывает события, **эмлу** спрашивает о времени. При одинаковом английском *when* их фильтры дали {paired['луа']} и {paired['эмлу']} пар предложений соответственно. Связку и пассив считаем по синтаксической разметке. Для связки **ри** найдено {paired['ри']} совпадений, для пассива **сэ** — {paired['сэ']}.",
        "",
        "> [!example] К саду или кому-то?",
        f"> Из {counts['куа']} употреблений **куа** в диалогах {roles['движение']} следуют за движением, {roles['адресат']} за передачей или речью, {roles['без глагола']} входят в пожелание и ответ без глагола. Убирать предлог у адресата нельзя. [[Грамматика#Короткое описание и направление|Где можно снять два слога]]",
        ">",
        "> В PUD для **куа** ищем предлог при дополнении глагола движения или передачи с совпадением роли в обоих языках. Сочетание «доступ к» сюда не входит. Такой фильтр пропускает переводы с одним дательным падежом.",
        "",
        "## Что проверять первым",
        "",
        "Слева частые сочетания внутри реплик. Справа частые многосложные слова. Слова из разных колонок независимы. Соседство само по себе не даёт разрешения на пропуск.",
        "",
        "| Два слова | Раз | От двух слогов | Раз |",
        "|---|---:|---|---:|",
    ]
    frequent = [
        (w, n) for w, n in counts.most_common() if w in stock and syllables(w) > 1
    ]
    chunks = [(k, n) for k, n in pairs.most_common() if all(w in stock for w in k)]
    for ((a, b), m), (w, n) in zip(chunks[:10], frequent[:10]):
        out.append(f"| `{a} {b}` | {m} | `{w}` | {n} |")
    out += [
        "",
        "> [!warning] Как читать таблицы",
        "> **Речь** — точные употребления формы в диалогах. Ноль означает только отсутствие в этой выборке. Ласковое обращение, множественное число и корень считаются раздельно.",
        ">",
        f"> **Фон** — для {len(probes)} форм выбраны [пять переводов](../checks/frequency.tsv). «Часто» означает результат от 5,5 по шкале Ципфа хотя бы у четырёх словоформ. Это предварительный сигнал. Другие значения перевода тоже влияют на него.",
        ">",
        f"> **Пары** — для {len(paired)} форм доступен поиск в 1 000 парах предложений PUD. Считаем одну пару один раз, когда совпадают русские и английские признаки. Для имён различаем число, для ряда вопросов требуем вопросительный знак. Для временного союза ищем обстоятельственную придаточную часть у обоих предикатов. Пропущенная связка в русском и косвенный вопрос могут не засчитаться. Совпадение в пределах предложения требует ручной сверки. Прочерк означает отсутствие подходящего фильтра.",
        ">",
        "> **Слоги** — одинаковые соседние гласные дают одну вершину слога. Долгота при этом сохраняется.",
        "",
        "## Словарь",
        "",
    ]
    for group, rows in groups.items():
        out += [
            f"> [!info]- {group} · {len(rows)}",
            "> | Форма | Значение | Речь | Фон | Пары | Слоги |",
            "> |---|---|---:|---|---:|---:|",
        ]
        for w, gloss, count, bg, num, length in sorted(
            rows, key=lambda x: (-x[2], x[0])
        ):
            out.append(f"> | `{w}` | {gloss} | {count} | {bg} | {num} | {length} |")
        out.append("")
    out += [
        "## Вне Атласа",
        "",
        ", ".join(f"`{w}` × {counts[w]}" for w in sorted(counts.keys() - stock.keys())),
        "",
        "## Воспроизводимость",
        "",
        "В [анализаторе](../checks/sense_frequency.py) используются [зафиксированные версии PUD](pud-r2.19.lock.json). Сводные подсчёты по [английской](https://universaldependencies.org/treebanks/en_pud/index.html) и [русской](https://universaldependencies.org/treebanks/ru_pud/index.html) разметке Universal Dependencies PUD распространяются по [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/). Фоновые оценки получены с [wordfreq 3.1.1](https://pypi.org/project/wordfreq/3.1.1/) по методике [Robyn Speer](https://doi.org/10.5281/zenodo.7199437), включая SUBTLEX Марка Брисбарта и соавторов.",
    ]
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    text = render(args.folder)
    if args.write:
        REPORT.write_text(text, encoding="utf8")
    elif REPORT.read_text(encoding="utf8") != text:
        raise SystemExit("Frequency report out of date")
    print(text.splitlines()[4])


if __name__ == "__main__":
    main()
