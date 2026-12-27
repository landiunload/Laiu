"""Local listening practice, sharing the vocabulary and turns of the published workbook."""
from hashlib import sha256
from html import unescape
import json
from pathlib import Path
import re

import core_dialogues
import course
import interface
import lettering
import study

TEMPLATE = Path(__file__).with_suffix(".html")
UI = {
    "Слух · Laiu": "Listening · Laiu",
    "На слух": "Listening practice",
    "Выбери запись, послушай и запиши услышанное.": "Choose a set, listen and write what you hear.",
    "Материал": "Material",
    "Слова": "Words",
    "Примеры курса": "Course examples",
    "Диалоги": "Conversations",
    "Дополнительные сцены": "Extra scenes",
    "Заданий в раунде": "Items per round",
    "Все": "All",
    "Когда показывать ответы": "When to show answers",
    "Тренировка": "Practice",
    "После каждого ответа": "After each answer",
    "Проверка": "Test",
    "В конце раунда": "At the end of the round",
    "Начать": "Start",
    "Доступно": "Available",
    "Не все записи доступны.": "Some recordings are unavailable.",
    "Нет звука. Проверь файлы комплекта и открой страницу снова.": "No audio. Check the files and reopen this page.",
    "Запись не воспроизвелась. Попробуй снова.": "Audio failed to play. Try again.",
    "Прослушай запись до конца.": "Listen to the entire recording.",
    "Можно записать ответ или послушать ещё раз.": "Write your answer or listen again.",
    "Слушать": "Listen",
    "Слушать ещё раз": "Listen again",
    "Остановить": "Stop",
    "Звучит запись": "Playing",
    "Реплика А": "Speaker A",
    "Реплика Б": "Speaker B",
    "Что прозвучало?": "What did you hear?",
    "Можно писать латиницей или кириллицей. Сохраняй пробелы и долгие гласные.": (
        "Use Latin or Cyrillic letters. Keep word spaces and long vowels."),
    "Смысл своими словами": "Meaning in your own words",
    "Необязательно. Для разбора с человеком.": "Optional. For a human reviewer.",
    "Ответить": "Submit",
    "Не удалось расслышать": "I couldn’t make it out",
    "Дальше": "Next",
    "Результат": "Results",
    "Закончить раунд": "End round",
    "Верно": "Correct",
    "Проверь границы слов": "Check the word boundaries",
    "Сравни с записью": "Compare with the recording",
    "Пропущено": "Skipped",
    "Твой ответ": "Your answer",
    "В записи": "Recording",
    "Пересказ": "Paraphrase",
    "Письмо Laiu": "Laiu script",
    "Раунд завершён": "Round complete",
    "Верно с границами слов": "Exact with word spaces",
    "Совпали все буквы": "All letters correct",
    "Полных прослушиваний": "Complete plays",
    "Весь диалог считается одним заданием. Регистр и знаки препинания не влияют на счёт.": (
        "A dialogue counts as one item. Capitalization and punctuation do not affect the score."),
    "В диалоге должны совпасть обе реплики. Пересказ оценивает человек.": (
        "Both turns must match. A person reviews the paraphrase."),
    "Посмотреть ответы": "Review answers",
    "Новый раунд": "New round",
    "Скачать результаты": "Download results",
    "JSON за все раунды на этой странице, включая твой текст.": (
        "JSON for all rounds on this page, including your text."),
    "Синтез речи. Микрофон не нужен. Ответы никуда не отправляются и исчезают при обновлении страницы.": (
        "Synthetic speech. No microphone needed. Answers stay on this device and disappear on reload."),
}
LATIN = str.maketrans("аэиоупбтквсмнрл", "aeioupbtkvsmnrl")


def _line(form, ru, en):
    # Some glosses quote Laiu particles in Cyrillic. Render them in the same
    # keyboard spelling used by the rest of the English reader.
    en = en.translate(LATIN)
    if (not re.fullmatch(r"[аэиоупбтквсмнрл ,.!?]+", form) or not ru or not en
            or re.search("[а-яёА-ЯЁ]", en)):
        raise ValueError(f"Проверьте форму или перевод — {form}")
    return [form, ru, en]


def _single(prefix, line):
    return {"id": prefix + sha256(line[0].encode()).hexdigest()[:12], "lines": [line]}


def build():
    book, data = study.build(core=True)
    english = interface.atlas() | study.core_english(data)
    # Context-bound spellings are taught inside a phrase, never as prompts
    # for isolated words. Keep a single occurrence of each course utterance.
    words = [_single("W", _line(form, gloss, english[gloss]))
             for form, (gloss, *_) in data["words"].items() if form not in course.SHORT]
    forms = {}
    talks = re.findall(r'<p class="talk">.*?<code>(.+?)</code> — (.+?)</p>', book)
    if len(talks) != book.count('<p class="talk">'):
        raise ValueError("Проверьте разметку примеров курса")
    for form, ru in talks:
        ru = unescape(ru)
        forms.setdefault(form, _line(form, ru, english["— " + ru].removeprefix("— ")))
    for form, ru in data["keys"].values():
        if not form.isdecimal():
            forms[form] = _line(form, ru, english[ru])
    ids = [f"D{i:03}" for i in range(1, 101)] + [f"T{i:03}" for i in core_dialogues.NUMBERS]
    scenes = []
    for key, scene in zip(ids, data["scenes"], strict=True):
        if len(scene) != 2 or any(flag or note for _, _, flag, note in scene):
            raise ValueError(f"Проверьте обе реплики — {key}")
        scenes.append({"id": key, "lines": [_line(form, ru, english[ru]) for form, ru, *_ in scene]})
    return {"words": words, "course": [_single("C", line) for line in forms.values()],
            "dialogues": scenes[:100], "transfer": scenes[100:]}


def check_coverage(available):
    missing = {form for deck in build().values() for row in deck
               for form, *_ in row["lines"] if form not in available}
    if missing:
        raise ValueError(f"Нет записи — {sorted(missing)[:3]}")


def render():
    page = TEMPLATE.read_text(encoding="utf-8-sig")
    raw = json.dumps(build(), ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
    parts = {"TASKS": raw, "AUDIO": interface.audio_scripts("study", True),
             "FONT": lettering.css(ink=".entry .glyph"), "FACES": lettering.selector()}
    for key, value in parts.items():
        marker = f"__{key}__"
        if page.count(marker) != 1:
            raise ValueError(f"Проверьте шаблон — {key}")
        page = page.replace(marker, value)
    return interface.screen(page, "core_ear", kit=True, core=True, english_override=UI)
