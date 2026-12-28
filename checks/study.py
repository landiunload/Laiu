"""Build a self-contained practice book from the checked course and dialogue edition."""
import argparse
from base64 import b64encode
from html import escape
import json
from pathlib import Path
import re

import course
import dialogue_practice as practice
import interface
import lettering
from offline import ROOT, save_html

TEMPLATE = Path(__file__).with_suffix(".html")
REVIEW = ROOT / "Корпус" / "dialogue-lesson.tsv"
SPAN = re.compile(r"`([^`]+)`|\*\*([^*]+)\*\*|\[([^\]]+)\]\((?:<[^>]+>|[^() ]+)\)")


def rich(line):
    """Render the tiny inline subset used in the book. Never copy a URL or tag."""
    # Keep a role and its separator together. An isolated А can be a conjunction.
    line = re.sub(r"^\*\*([АБ])\*\* · ", r"**\1 ·** ", line)
    fragments = []
    start = 0
    for hit in SPAN.finditer(line):
        fragments.append(escape(line[start:hit.start()]))
        tag = ("code", "strong", "em")[hit.lastindex-1]
        value = hit[hit.lastindex]
        if tag == "strong" and re.fullmatch(r"`[^`]+`", value):
            tag, value = "code", value[1:-1]
        # The letters in the handwriting exercise can also be Russian words.
        if tag == "strong" and value in {"и", "к", "ки"} and "петлёй" in line:
            tag = "code"
        fragments.append(f"<{tag}>{escape(value)}</{tag}>")
        start = hit.end()
    return "".join(fragments) + escape(line[start:])


def resource(name):
    path = ROOT / "Письмо" / name
    data = path.read_text(encoding="utf-8-sig").encode() if path.suffix == ".svg" else path.read_bytes()
    return b64encode(data).decode("ascii")


def lessons(text, exercises):
    book, keys = text.split("## Ключи\n")
    # Keep the final open-ended dialogue behind its own disclosure.
    example = keys.split("### Один из возможных разговоров\n")[1].split("\nДальше")[0]
    sections = re.split(r"^## (?=\d+\. )", book, flags=re.M)[1:]
    prompts = {item.label: item for item in exercises}
    result = []
    for i, section in enumerate(sections, 1):
        title, *lines = section.splitlines()
        chunks = [f'<article id="l{i}" hidden><h2>{escape(title)}</h2>']
        if i == len(sections):
            lines.extend(["", "### Один из возможных разговоров", *example.splitlines()])
        table = 0
        for line in [*lines, ""]:
            if line.startswith("|"):
                cells = [c.strip() for c in line.split("|")[1:-1]]
                if table == 0:
                    table = len(cells)
                    chunks.append('<div class="scroll"><table>')
                    tag = "th"
                else:
                    if len(cells) != table:
                        raise ValueError(f"Число столбцов в уроке {i}")
                    if set(cells) == {"---"}:
                        continue
                    tag = "td"
                row = "".join(f"<{tag}>{rich(c)}</{tag}>" for c in cells)
                chunks.append(f"<tr>{row}</tr>")
                continue
            if table:
                chunks.append("</table></div>")
                table = 0
            if not line or line == ">":
                continue
            if match := course.LABEL.fullmatch(line):
                item = prompts.pop(match[1])
                label = item.label
                chunks.append(
                    f'<form id="q{label}"><label for="a{label}"><b>{label}</b> {escape(item.task)}'
                    f' · <code>{escape(item.source)}</code></label><div class="actions">'
                    f'<input id="a{label}" maxlength="160" spellcheck="false" autocomplete="off">'
                    '<button>Сверить</button><button type="button" class="key">Ключ</button></div>'
                    '<output aria-live="polite"></output></form>'
                )
            elif line.startswith("### "):
                title = escape(line[4:])
                if line == "### Один из возможных разговоров":
                    chunks.append(f"<details><summary>{title}</summary>")
                else:
                    chunks.append(f"<h3>{title}</h3>")
            elif line.startswith("!["):
                if not line.endswith("](Письмо/Азбука.svg)"):
                    raise ValueError("Незнакомая иллюстрация")
                alt = escape(line[2:line.index("]")])
                chunks.append(f'<img alt="{alt}" src="data:image/svg+xml;base64,{resource("Азбука.svg")}">')
            elif line.startswith("> "):
                chunks.append('<p class="talk">' + rich(line[2:]) + "</p>")
            else:
                chunks.append("<p>" + rich(line) + "</p>")
        if i == len(sections):
            chunks.append("</details>")
        chunks.append("</article>")
        result.append("\n".join(chunks))
    if prompts:
        raise ValueError("Потеряны задания")
    return "\n".join(result)


def review(pairs, path=REVIEW):
    """Keep the original Russian prompts in the corpus. Bind teaching cues to both current turns."""
    header = "scene\tcode\ta\tb\tquestion\tcorrect\tfoil\twhy"
    checked = []
    with path.open(encoding="utf-8-sig") as src:
        for pair, fields in zip(pairs, practice.rows(src, header), strict=True):
            number, code, a, b, q, correct, other, why = fields
            if number != f"{pair.number:03d}" or code != pair.code:
                raise ValueError(f"{number} — проверьте обе реплики и вопрос после изменения текста")
            if (not q.endswith("?") or correct.casefold() == other.casefold()
                    or max(map(len, (q, correct, other))) > 110 or len(why) > 205
                    or "-" in (a, b, correct, other, why)):
                raise ValueError(f"Проверьте переводы и варианты ответа в сцене {number}")
            checked.append((a, b, [q, correct, other, why]))
    return checked


def classroom(text):
    """Preserve the exact blind assessment. Adapt its framing only in the course."""
    return text.replace("В этой пробе «", "В этой сцене «").replace("In this trial, “", "In this scene, “")


def build(lean=False, *, core=False):
    source = course.BOOK.read_text(encoding="utf-8-sig")
    book = course.read_course(source)
    if lean:
        course.lean_check(book)
    keys = {}
    for item in book.exercises:
        line, = [s for s in source.split("## Ключи\n")[1].splitlines()
                 if s.startswith("**" + item.label + ".** ")]
        keys[item.label] = [item.answer, line.split(" — ", 1)[1]]
    stock = course.inventory()
    words = {w: [d["d"], d["group"], d.get("base", ""), d.get("detail", "")] for w, d in stock.items()}
    for w, meaning in course.SHORT.items():
        if w in stock or w in practice.TRIALS:
            raise ValueError("Проверьте статус краткой записи " + w)
        words[w] = [meaning, "Краткая запись", "", "Зависит от соседних слов. Сверься с примером урока."]
    if core:
        import standard
        for word, (group, ru, _, base) in standard.vocabulary().items():
            if word in words or practice.TRIALS.get(word, ru) != ru:
                raise ValueError(word)
            words[word] = [ru, group, base, ""]
    else:
        for w, meaning in practice.TRIALS.items():
            if w in stock:
                raise ValueError("Обновите статус пробы " + w)
            words[w] = [meaning, "Проба", "", ""]
    table = practice.edits()
    pairs = practice.build(practice.base.build(), table)
    if core:
        standard.check_dialogues(pairs)
    scenes, questions = [], []
    for p, (a, b, lesson) in zip(pairs, review(pairs), strict=True):
        turns = []
        for side, text, ru, flag in zip("АБ", [p.a, p.b], [a, b], p.permits, strict=True):
            unknown = practice.base._outside(text, words)
            if unknown:
                raise ValueError(f"Нет толкований {unknown}")
            update = table.get(f"{p.number:03d}{side}")
            # Never show a note for the shorter version that requires a visible choice.
            note = update.note if update and update.condition not in ("вода", "звёзды") else ""
            turns.append([text, ru, not core and flag != "—", "" if core else note])
        scenes.append(turns)
        questions.append(list(map(classroom, lesson)) if core else lesson)
    if core:
        import core_dialogues
        extra_scenes, extra_questions, _ = core_dialogues.build()
        for n in core_dialogues.NUMBERS:
            scenes.append(extra_scenes[n - 1])
            questions.append(extra_questions[n - 1])
    return lessons(source, book.exercises), dict(keys=keys, scenes=scenes, words=words, questions=questions)


def core_english(data):
    """Keep translated teaching cues only for the turns actually included."""
    import core_dialogues
    import standard
    _, _, extra = core_dialogues.build()
    scenes, questions = data["scenes"], data["questions"]
    needed = {t[1] for pair in scenes for t in pair} | {s for q in questions for s in q}
    old = build()[1]
    remove = {s for pair in old["scenes"] for turn in pair for s in (turn[1], turn[3])}
    remove.update(s for q in old["questions"] for s in q)

    remove.update(("Проба", "Проба · требуется решение", "К следующей пробе", "Пробы диалогов"))
    result = {classroom(k): classroom(v) for k, v in interface.english("study").items()
              if (k not in remove or classroom(k) in needed) and not k.startswith("Пробная тетрадь")}
    result[standard.STRONG] = 'Expletives'
    result.update({
        "Ругань и мат": "Swearing and profanity",
        "Грубую реплику можно выкрикнуть от боли. Если направить её на человека, она может обидеть.":
            "You can swear when something hurts. A remark directed at someone may be hurtful.",
    })
    result.update({ru: en for _, ru, en, _ in standard.vocabulary().values()})
    result.update({"100 разговоров": "100 conversations", "17 дополнительных сцен": "17 more scenes",
                   "Укажи целое число от 1 до 117.": "Enter a whole number from 1 to 117."})
    for key in needed:
        if key in extra:
            result[key] = extra[key]
        if not result.get(key):
            raise ValueError(f"Нет перевода — {key}")
    return result


def render(content, data, *, kit=False, core=False):
    raw = json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    template = TEMPLATE.read_text(encoding="utf-8-sig")
    parts = {"LESSONS": content, "DATA": raw.replace("<", r"\u003c"),
             "FONT": lettering.css(ink="h1 span,.script code"), "FACES": lettering.selector(),
             "FOOTER": ("Тетрадь Laiu · 100 разговоров. Работает без сети." if core else
                        "Пробная тетрадь · Учебник Laiu, Атлас и «Практика ста разговоров». "
                        "Переводы учитывают обе реплики. Открытые решения отмечены отдельно. Работает без сети.")}
    template = re.sub(r"<!--research-->(.*?)<!--/research-->", "" if core else r"\1", template, flags=re.S)
    template = re.sub(r"<!--core-->(.*?)<!--/core-->", r"\1" if core else "", template, flags=re.S)
    if core:
        template = template.replace('max="100"', 'max="117"').replace("от 1 до 100.", "от 1 до 117.")
    for label in parts:
        if template.count(f"__{label}__") != 1:
            raise ValueError("Изменился шаблон тетради")
    page = re.sub(r"__(LESSONS|DATA|FONT|FACES|FOOTER)__", lambda m: parts[m[1]], template)
    return interface.screen(page, "study", kit=kit, vocabulary=interface.atlas(), core=core,
                            english_override=core_english(data) if core else None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="вывести ключи из заданий в Lean")
    parser.add_argument("--html", nargs="?", const="", help="новый файл .html вне исходного дерева")
    args = parser.parse_args()
    content, data = build(args.lean)
    page = render(content, data)
    print("Уроков", content.count("<article "), "· упражнений", len(data["keys"]),
          "· разговоров", len(data["scenes"]), "· словоформ с пробами", len(data["words"]))
    if args.html is not None:
        print(save_html(page, args.html))


if __name__ == "__main__":
    main()
