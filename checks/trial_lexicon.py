"""Указатель пробных форм Laiu. Сборка из открытых материалов для ревью."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import subprocess

import dialogue_practice as practice
import dialogue_release
import input_trials
import interface
import lettering
from offline import save_html
from one_vowel_duration import one_step
import pud_laiu as pud
import pud_sounds as sound
import trial_usage

ROOT = pud.ROOT
TEMPLATE = Path(__file__).with_suffix(".html")
ARCHIVE = {("PUD", "вэну"): "возраст"}
IPA = str.maketrans("аэиоупбтквсмнрл", "aɛioupbtkvsmnrl")
# Only for forms generated from the small, typed trial sets. Never guess a
# derivation by stripping a familiar ending from an arbitrary PUD word.
SUFFIXES = {
    "ри": "состояние", "ур": "деятель", "эвэ": "роль", "ас": "орудие",
    "ив": "место", "ал": "качество", "ум": "результат", "у": "наречие",
    "ам": "множественное число", "ун": "ласковое обращение",
    "лун": "ласковое обращение со связкой л",
}
QUESTIONS = {
    "вэну": "«Возраст» снято в PUD. Не занимать наречие от вэн. В редакции 751 возраст передан числом прожитых лет.",
    "вэмаивам": "Достаточно ли контекста для «больницы»? Места лечения могут включать поликлиники.",
    "мури": "Указан ли предмет передачи и понятен ли перенос на право?",
    "коасам": "Обозначает ли инструмент именно орудие труда в этой сцене?",
    "сул": "Проверять рядом с сулсии. Сохранить сул- в действующих формах принадлежности.",
    "сулсии": "Проверить владельца при двух участниках и вложении. Сохранить явного владельца при конкуренции.",
    "тун": "Действительно ли ожидание в каждой фразе направлено на человека?",
}
FLAGS = {
    "archive": "Снятое значение", "atlas": "Совпадение с Атласом",
    "shared": "Одинаковая форма в опытах", "compare": "Сверить толкования",
    "gloss": "Та же глосса у другой формы", "loss": "Совпадение без долготы",
    "cross": "Без долготы между наборами", "duration": "Разница в одну долю",
    "split": "Другое деление без пробелов", "opened": "Новая граница в слове Атласа",
    "warning": "Ограничение звучания", "family": "Установлена основа",
    "generated": "Расчётное производное", "example": "Есть пример или строка",
    "missing": "Без примера в исходных материалах", "revised": "Есть новая редакция",
    "trial": "Новая реплика для проверки", "held": "Отложен самостоятельный пересказ",
    "counter": "Контрпример в новой пробе",
    "pending": "Нет пересказа новой или текущей строки", "risk": "Риск или потеря во фразе PUD",
    "talk": "Два пересказа реплики", "alternative": "Замена из пилота",
    "frame": "Проверяемая конструкция TALK",
    "question": "Вопрос Лайе",
}


def location(path, line):
    return f"{path.relative_to(ROOT).as_posix()}:{line}"


def supplements(pools):
    """Reuse the checked glossary, retaining line anchors to its public copy."""
    raw = input_trials.render()
    if raw != input_trials.TARGET.read_text(encoding="utf-8-sig"):
        raise ValueError("Устарел Письмо/input_trials.js. Сверьте checks/input_trials.py")
    labels = json.loads(raw.split("window.inputTrials = ", 1)[1].strip().removesuffix(";"))
    lines = {m[1]: i for i, line in enumerate(raw.splitlines(), 1)
             if (m := re.match(r'^  "([^"]+)": ', line))}
    if set(lines) != set(labels) or {w: s for w, (s, _) in labels.items()} != {
        w: k for k, words in pools.items() if k != "Атлас" for w in words
    }:
        raise ValueError("Расхождение набора подписей и проб")
    return {w: (s, g, location(input_trials.TARGET, lines[w])) for w, (s, g) in labels.items()}


def trial_family(word, gloss, trial):
    if gloss.startswith("от "):
        base = gloss.split()[1]
        suffix = word.removeprefix(base)
        if suffix in SUFFIXES:
            parts = [suffix]
        elif suffix.endswith("ам") and suffix[:-2] in SUFFIXES:
            parts = [suffix[:-2], "ам"]
        else:
            raise ValueError(f"Проверьте образование {word}")
        if base not in trial or base + "".join(parts) != word:
            raise ValueError(f"Проверьте основу {word}")
        return base, [SUFFIXES[p] for p in parts]
    if word in ("вээн", "мээлэ"):
        return sound.flat(word), ["превосходная степень"]
    if word in ("тумло", "тумлэ", "тумлу"):
        return "тум", ["сутки относительно разговора"]
    for end, label in SUFFIXES.items():
        if word.endswith(end) and (stem := word[:-len(end)]) in trial:
            # Named derivatives in the source tables. Do not equate, for
            # example, unrelated words that happen to end in у.
            if (stem, end) in {("вэн", "у"), ("пум", "ур"), ("вэма", "ив"), ("вэма", "ур"),
                               ("вэма", "ри"), ("вэма", "эвэ"), ("вэмаур", "ам"),
                               ("сивэ", "ас"), ("сивэ", "ри"), ("сивэри", "ам")}:
                return stem, [label]
    return None, []


def pud_base(word, gloss, known):
    if " + " in gloss:
        parts = gloss.rsplit("(", 1)[-1].removesuffix(")").split(" + ")
        if "".join(parts) != word or parts[0] not in known:
            raise ValueError(f"Проверьте состав {word} в PUD")
        return parts[0]
    if gloss.startswith(("самый ", "наиболее ")):
        stem = sound.flat(word)
        if stem in known and re.sub("[аэиоу]", lambda m: m[0] * 2, stem, count=1) == word:
            return stem
    return None


def lexemes(stock, pools, terms):
    small = supplements(pools)
    known = stock.keys() | small.keys() | terms.keys()
    entries = {}
    bases = {w: d["base"] for w, d in stock.items() if d.get("base")}

    def add(word, source, gloss, status, ref):
        if (source, word) in ARCHIVE:
            if ARCHIVE[source, word] != gloss:
                raise ValueError(f"Изменилась снятая глосса {word}")
            status = "снято"
        entries.setdefault(word, {"senses": [], "refs": []})["senses"].append({
            "source": source, "gloss": gloss, "status": status, "ref": ref,
        })

    for word, (source, gloss, ref) in small.items():
        generated = gloss.startswith("от ")
        add(word, source, gloss, "расчёт" if generated else "проба", ref)
        base, ops = trial_family(word, gloss, small)
        if base:
            bases[word] = base
            entries[word]["ops"] = ops
    for line, (word, gloss) in enumerate(terms.items(), 2):
        if word in stock:
            if word not in pud.EXTENSIONS:
                raise ValueError(f"Повторное назначение формы Атласа {word}")
            add(word, "Атлас", stock[word]["d"], "канон", "Атлас/data.js")
        add(word, "PUD", gloss, "расширение" if word in stock else "проба",
            location(pud.TERMS, line))
        if base := pud_base(word, gloss, known):
            bases.setdefault(word, base)

    def root(word):
        while word in bases:
            base = bases[word]
            if base not in known or len(base) >= len(word):
                raise ValueError(f"Проверьте семью {word}")
            word = base
        return word

    for word, entry in entries.items():
        if word in bases:
            entry["root"] = root(word)
            if (base := pud_base(word, terms.get(word, ""), known)) and root(base) != entry["root"]:
                raise ValueError(f"Разные основы {word}")
    return entries


def readings(deck, path):
    # A growing series may contain untouched rows. Validate all *submitted*
    # readings and their digests, including duplicates and unknown IDs.
    partial = {sid: deck[sid] for sid, *_ in pud.read(path, pud.BACK_HEADER) if sid in deck}
    return {c.sid: (result, location(path, n))
            for n, (c, _, result, _) in enumerate(pud.reviews(partial, path, require_all=True), 2)}


def references(entries, deck, changes, initial, repeated):
    return index_references(entries, [(pud.FORMS, deck, initial), (pud.EDITS, changes, repeated)])


def current_sources(deck):
    for groups, back in pud.review_batches(deck):
        cards = {sid: c for _, batch in groups for sid, c in batch.items()}
        results = readings(cards, back)
        for path, group in groups:
            yield path, group, results


def index_references(entries, sources):
    rows = []
    latest = {}
    for path, cards, reviews in sources:
        for line, (sid, card) in enumerate(cards.items(), 2):
            version = "редакция" if sid in latest else "исходная"
            if sid in latest:
                rows[latest[sid]]["version"] = "архив"
            latest[sid] = len(rows)
            result, ref = reviews.get(sid, ("ждёт", None))
            for w in entries.keys() & set(card.words):
                entries[w]["refs"].append(len(rows))
            rows.append(dict(sid=sid, position=card.position, version=version,
                             ref=location(path, line), result=result, back=ref))
    for r in rows:
        if r["version"] == "архив":
            r["next"] = latest[r["sid"]]
    return rows


def examples(entries, known):
    def lines(path):
        return enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1)

    def remember(text, ref):
        tokens = re.findall(pud.WORD, text)
        for word in set(tokens) & entries.keys():
            entries[word].setdefault("example", [text, ref])

    anchors = {match[1]: location(path, n)
               for path in (dialogue_release.DIALOGUES, dialogue_release.CANDIDATES)
               for n, line in lines(path) if (match := re.match(r"^\| (\d{3}[АБ]?) \|", line))}
    # Reuse the exact stimuli of the two blind readings. Never attach these
    # readings merely because the same word appeared elsewhere in the scene.
    deck, edits = dialogue_release.build(), practice.edits()
    tested = practice.selection(deck, edits)
    practice.archive(tested)
    def table_refs(path):
        return {line.split("\t")[0]: location(path, n) for n, line in lines(path) if n > 1}
    answers = table_refs(practice.ARCHIVE)
    proposals = table_refs(practice.EDITS)
    for pair in tested:
        for side, speech in zip(dialogue_release.SIDES, (pair.a, pair.b), strict=True):
            number = f"{pair.number:03d}"
            code = number + side
            ref = anchors[code if side in pair.trials else number]
            if code in edits and edits[code].text == speech:
                ref = proposals[code]
            remember(speech, ref)
            for w in set(re.findall(pud.WORD, speech)) & entries.keys():
                record = {"code": code, "ref": ref, "back": answers[code]}
                if w in practice.TRIALS:
                    record["gloss"] = practice.TRIALS[w]
                entries[w].setdefault("talk", []).append(record)

    pilot = pud.CORPUS / "Слова пилота.md"
    for n, line in lines(pilot):
        if line.startswith("| ") and re.match(r"\| \d+ · ", line):
            word, other = (field.split(chr(96))[1] for field in line.split("|")[1:3])
            if word not in entries or not set(other.split()) <= known:
                raise ValueError(f"Проверьте сравнение в {pilot.name}, строка {n}")
            entries[word]["alternative"] = [other, location(pilot, n)]
    # Restrict quotations to explicit examples and short phrases, not lists
    # of glossary words, syntax templates, or unrelated prose.
    quote = chr(96)
    for name in ("Деривация.md", "Выразительность.md", "Обладание и передача.md"):
        path = ROOT / name
        for line_no, line in lines(path):
            for text in re.findall(f"{quote}([^{quote}]+){quote}", line):
                if (" " in text and re.fullmatch(dialogue_release.FORM, text.rstrip(".?!") + ".")
                        and set(re.findall(pud.WORD, text)) <= known):
                    remember(text, location(path, line_no))

def frames(entries, lean):
    """Selected TALK contexts. These do not license arbitrary constructions."""
    path = ROOT / "Lean/Laiu/DialogueTrial.lean"
    source = path.read_text(encoding="utf-8-sig").splitlines()
    rules = {
        "parseAsk": ("тун пум вэл", "Кто + действие + при необходимости лу + кого + эм. "
                     "Скрытое «ты» требует одного известного адресата."),
        "readRoles": ("лав нэн лан рэв лэм", "Связь + участник или именная форма. "
                      "Одну связь в списке нельзя назвать дважды."),
        "readWish": ("мэмиам", "Признак + имя во множественном числе + куа а."),
        "repeatRequest": ("малэ", "В просьбе с мо ролу мит назови повторяемый предмет явно."),
        "alreadyHere": ("мэс", "В вопросе о месте перед участником. После ри требуется место."),
    }
    result = {}
    for name, (words, label) in rules.items():
        line, = [i for i, text in enumerate(source, 1) if text.startswith(f"def {name} ")]
        result[name] = [label, location(path, line)]
        for word in words.split():
            entries[word]["frame"] = name
    if lean:
        checks = """import Laiu.DialogueTrial
open Laiu.DialogueTrial
example : (["тун", "пум", "вэл"].all fun v =>
  (parseAsk none ["а", v, "лу", "и", "эм"]).isSome &&
  (parseAsk (some .one) [v, "лу", "и", "эм"]).isSome &&
  (parseAsk none [v, "лу", "и", "эм"]).isNone) = true := by decide
example : (["лав", "нэн", "лан", "рэв", "лэм"].all fun v =>
  (readRoles [v, "а"]).isSome && (readRoles [v, "а", v, "и"]).isNone &&
  (readRoles [v]).isNone) = true := by decide
example : (readWish ["ал","мэмиам","куа","а"]).isSome &&
  (readWish ["ал","мэми","куа","а"]).isNone &&
  (repeatRequest ["малэ","мо","ролу","мит","то"]).isSome &&
  (repeatRequest ["малэ","мо","ролу","мит"]).isNone &&
  (alreadyHere ["мэс","а","ри","тоу","эм"]).isSome &&
  (alreadyHere ["мэс","а","ри","то","эм"]).isNone := by decide
"""
        checked = subprocess.run(["lake", "env", "lean", "--stdin"], input=checks,
                                 cwd=ROOT / "Lean", encoding="utf-8", capture_output=True, timeout=90)
        if checked.returncode:
            raise ValueError(checked.stdout + checked.stderr)
    return result


def contrast(entries, stock):
    """Single-word lexical rivals, with and without cues to length."""
    all_words = set(entries) | set(stock)
    exact = sound.index(all_words, str)
    profile = sound.index(all_words, sound._profile)
    reject = sound.avoided()
    active = {w: {s["source"] for s in e["senses"] if s["status"] != "снято"}
              for w, e in entries.items()}
    for w in stock:
        active.setdefault(w, {"Атлас"})
    glosses = defaultdict(set)
    for w, entry in entries.items():
        for sense in entry["senses"]:
            if sense["status"] not in ("снято", "расчёт") and not sense["gloss"].startswith("локальное имя"):
                glosses[sense["gloss"].split(" (")[0].casefold()].add(w)
    for w, d in stock.items():
        glosses[d["d"].casefold()].add(w)
    for group in glosses.values():
        for w in entries.keys() & group:
            if len(group) > 1:
                entries[w].setdefault("gloss", set()).update(group - {w})

    # Keep one witness per newly splittable Atlas form. Avoid attributing a
    # pre-existing alternative segmentation to a new experimental word.
    atlas = sound.index(stock, str)
    for w in sorted(stock):
        if not sound.segmentation(w, atlas, False) and (parts := sound.segmentation(w, exact, False)):
            for part in set(parts) - stock.keys():
                entries[part].setdefault("opened", []).append([w, list(parts)])

    labels = {}
    for w, entry in entries.items():
        entry["beats"] = sum(c in pud.VOWELS for c in w)
        entry["sound"] = w.translate(IPA)
        key = sound._profile(w)
        if key != w:
            entry["short"] = key
        if not sound.spellable(w) or sound.flat(w) in reject:
            entry["warning"] = True
        if rivals := sorted(set(profile[key]) - {w}):
            entry["loss"] = rivals
            if any(len(active[w] | active[v]) > 1 for v in rivals):
                entry["cross"] = True
        if steps := one_step(w, all_words):
            entry["duration"] = sorted(steps)
        if "gloss" in entry:
            entry["gloss"] = sorted(entry["gloss"])
        if split := sound.segmentation(w, exact, False):
            entry["split"] = list(split)
        near = sound.neighbours(w, all_words) - set(entry.get("loss", []))
        # One canonical and one trial contrast if possible. No copy of the
        # Atlas table or full lookup by canonical word.
        selected = sorted(near & stock.keys())[:1] + sorted(near - stock.keys())[:1]
        if selected:
            entry["near"] = selected
        linked = {v for k in ("gloss", "near", "loss") for v in entry.get(k, [])}
        if "root" in entry:
            linked.add(entry["root"])
        for v in linked & stock.keys() - entries.keys():
            labels[v] = stock[v]["d"]
    return labels


def classify(word, entry, rows):
    senses = entry["senses"]
    statuses = {s["status"] for s in senses}
    flags = {k for k in ("loss", "cross", "duration", "split", "opened", "gloss",
                           "warning", "talk", "alternative", "frame") if k in entry}
    if "снято" in statuses:
        flags.add("archive")
    if "канон" in statuses:
        flags.add("atlas")
    if len({s["source"] for s in senses} - {"Атлас"}) > 1:
        flags.add("shared")
    if len({s["gloss"].split(" (")[0] for s in senses if s["status"] != "снято"}) > 1:
        flags.add("compare")
    if "расчёт" in statuses:
        flags.add("generated")
    if "root" in entry:
        flags.add("family")
    if word in QUESTIONS:
        entry["question"] = QUESTIONS[word]
        flags.add("question")
    refs = [rows[n] for n in entry["refs"]]
    live = [r for r in refs if r["version"] != "архив"]
    flags.add("example" if live or "example" in entry else "missing")
    if any(r["version"] == "редакция" for r in live):
        flags.add("revised")
    if any(r["result"] == "ждёт" for r in live):
        flags.add("pending")
    if any(r["result"] in ("риск", "потеря") for r in live):
        flags.add("risk")
    return sorted(flags)


def build(lean=False, *, historical=False):
    stock = pud.inventory()
    pools = sound.vocabularies()
    terms = pud.glossary()
    entries = lexemes(stock, pools, terms)
    if max(map(len, entries)) > 64:
        raise ValueError("Предел перебора — 64 буквы на слово")
    deck = pud.build(terms=terms)
    if historical:
        changes = pud.revisions(deck)
        rows = references(entries, deck, changes, readings(deck, pud.REVIEWS), readings(changes, pud.RETEST))
    else:
        rows = index_references(entries, current_sources(deck))
    examples(entries, stock.keys() | entries.keys())
    grammar = frames(entries, lean)
    labels = contrast(entries, stock)
    if lean:
        sample = sorted(entries)
        for start in range(0, len(sample), 600):
            sound.verify_lean(sample[start:start+600], pools)
    for w, entry in entries.items():
        entry["flags"] = classify(w, entry, rows)
    comparisons = []
    if not historical:
        trial_usage.attach(entries, stock)
        comparisons = trial_usage.comparisons(entries, stock)
        if lean:
            check_market(comparisons)
    return dict(entries=dict(sorted(entries.items())), labels=labels, rows=rows, grammar=grammar,
                comparisons=comparisons,
                flags=FLAGS, sources={**{k: len(v) for k, v in pools.items()}, "PUD": len(terms)})


def check_market(pairs):
    """Run the actual teaching examples through the result-sensitive Lean parser."""
    examples = {s for _, a, b, _, _ in pairs for s in (a, b)}
    items = {"мирэк": "bond", "мурак": "share"}
    checks = ["import Laiu.MarketTrial", "open Laiu.MarketTrial"]
    seen = set()
    for form in sorted(examples):
        words = form.removesuffix(".").split()
        item = items.get(words[-1])
        literal = json.dumps(form, ensure_ascii=False)
        if not item:
            checks.append(f"#guard parse {literal} == none")
            continue
        flag = "ка" in words
        seen.add((item, flag))
        checks.append(f"#guard parse {literal} == some ⟨.{item}, {str(flag).lower()}⟩")
        for world, valid in (("none", False), ("some false", not flag), ("some true", True)):
            checks.append(f"#guard evaluate {literal} (fun _ => {world}) == some {str(valid).lower()}")
    if len(seen) != 4:
        raise ValueError("Для обеих бумаг нужна пара с ка и без ка")
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(checks) + "\n",
                            cwd=ROOT / "Lean", encoding="utf-8", capture_output=True, timeout=90)
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)


def render(data, *, kit=False):
    raw = json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    template = TEMPLATE.read_text(encoding="utf-8-sig")
    if template.count("__TRIAL_DATA__") != 1:
        raise ValueError("Проверьте шаблон указателя")
    page = (template.replace("__FONTS__", lettering.css(ink=".native")).replace("__FACES__", lettering.selector())
            .replace("__TRIAL_DATA__", raw.replace("<", r"\u003c")))
    explanations = {ru: en for _, _, _, ru, en in data.get("comparisons", [])}
    return interface.screen(page, "trial_lexicon", kit=kit, vocabulary=interface.lexicon() | explanations)


def publish_local(data, target=None):
    return save_html(render(data), target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="сверить профили и словари с Lean")
    parser.add_argument("--historical", action="store_true", help="срез после первых 45 редакций PUD")
    parser.add_argument("--word", help="показать одну точную форму")
    parser.add_argument("--html", nargs="?", const="", help="новый автономный файл вне репозитория")
    args = parser.parse_args()
    data = build(args.lean, historical=args.historical)
    entries = data["entries"]
    if args.word:
        if args.word not in entries:
            parser.error("Формы нет среди проб")
        record = entries[args.word]
        print(json.dumps({args.word: {**record, "refs": [data["rows"][n] for n in record["refs"]]}},
                         ensure_ascii=False, indent=2))
    else:
        counts = Counter(k for e in entries.values() for k in e["flags"])
        print("Разных форм", len(entries), "· версии PUD", len(data["rows"]))
        for key, title in FLAGS.items():
            selected = [w for w in entries if key in entries[w]["flags"]] if counts[key] <= 25 else []
            print(title, counts[key], *selected)
    if args.html is not None:
        print(publish_local(data, args.html))


if __name__ == "__main__":
    main()
