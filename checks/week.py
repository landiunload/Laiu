"""Course material for a week of increasingly independent conversations."""
import json
import re

import compact_speech
import interface
import lettering
import week_story


def slot(label, question, choices):
    """Keep the same participant, predicate, tense and qualifiers in both readings."""
    rows = []
    for short, full, ru, en in choices:
        beats = [compact_speech.profile(question[0] + " " + reply).beats
                 for reply in (full, short)]
        if beats[1] >= beats[0]:
            raise ValueError((full, short))
        rows.append(dict(short=short, full=full, meaning=[ru, en], beats=beats))
    return dict(label=label, ask=question[0], prompt=question[1:], rows=rows)


def noun(label, question, frame, choices):
    return slot(label, question, [(w + ".", frame + " " + w + ".", ru, en)
                                  for w, ru, en in choices])


def polar(label, question, ending):
    return slot(label, question, [
        ("ла.", "и " + ending + ".", "Да", "Yes"),
        ("ли.", "и ли " + ending + ".", "Нет", "No")])


MENU = [("нэпу", "Чай", "Tea"), ("ил", "Вода", "Water"), ("пувир", "Какао", "Cocoa")]
WANT = ("эмас а ми?", "Чего тебе хочется?", "What would you like?")
SEE = ("эмас а пи?", "Что ты видишь?", "What do you see?")
SLOTS = {
    "drink": noun(["Что хочется выпить", "Drink order"],
                  ("эмас а ми нум?", "Что хочешь выпить?", "What would you like to drink?"),
                  "и ми нум", MENU),
    "snack": noun(["Хочется к чаю", "Treat order"], WANT, "и ми", [
        ("ви пува", "Маленькая булочка", "A little bun"), ("пулика", "Печенье", "A cookie"),
        ("вимису", "Клубника", "Strawberries")]),
    "cup": noun(["Сейчас пьёт", "Drinking now"],
                ("эмас а нум?", "Что ты пьёшь?", "What are you drinking?"),
                "и нум", MENU),
    "there": noun(["Куда пойдёт", "Destination"],
                  ("эмкуа а ки лу?", "Куда ты пойдёшь?", "Where will you go?"),
                  "и ки лу куа", [("тив", "В сад", "To the garden"), ("там", "К дому", "To the house"),
                                 ("мэпон", "На рынок", "To the market")]),
    "here": noun(["Где сейчас", "Current location"],
                 ("эмбо а ри?", "Где ты?", "Where are you?"),
                 "и ри ин", [("тив", "В саду", "In the garden"), ("там", "В доме", "In the house"),
                             ("мэпон", "На рынке", "At the market")]),
    "from": noun(["Откуда идёт", "Starting point"],
                 ("эмэн а ки?", "Откуда ты идёшь?", "Where are you coming from?"),
                 "и ки эн", [("тив", "Из сада", "From the garden"), ("там", "Из дома", "From the house"),
                             ("мэпон", "С рынка", "From the market")]),
    "sound": noun(["Что слышит", "Can hear"],
                  ("эмас а би?", "Что ты слышишь?", "What can you hear?"),
                  "и би", [("бимипу", "Бубенчик", "A bell"), ("бэмусу", "Мяуканье", "A meow"),
                           ("муром", "Мурлыканье", "A purr")]),
    "sight": noun(["Что видит", "Can see"], SEE, "и пи", [
        ("ви вумипо", "Маленький котёнок", "A little kitten"), ("випику", "Светлячок", "A firefly"),
        ("ну", "Луна", "The moon")]),
    "snow": noun(["Что видит", "Can see"], SEE, "и пи", [
        ("павивэ пулипу", "Розовая варежка", "A pink mitten"), ("нэлопо", "Снеговик", "A snowman"),
        ("мэлуми вумипо", "Пушистый котёнок", "A fluffy kitten")]),
    "coat": noun(["Какую вещь хочет", "Item wanted"], WANT, "и ми", [
        ("пулипу", "Варежка", "A mitten"), ("понол", "Свитер", "A jumper"),
        ("пэмом", "Тёплая шапка", "A warm hat")]),
    "video": polar(["Видит собеседника", "Can see the other person"],
                   ("а пи ас и эм?", "Видишь меня?", "Can you see me?"), "пи ас а"),
    "audio": polar(["Слышит собеседника", "Can hear the other person"],
                   ("а би ас и эм?", "Слышишь меня?", "Can you hear me?"), "би ас а"),
    "walk": polar(["Хочет прогуляться", "Wants to walk"],
                  ("а ми ки эм?", "Хочешь погулять?", "Want to walk?"), "ми ки"),
    "return": polar(["Вернётся", "Will come back"],
                    ("а роки лу эм?", "Ты вернёшься?", "Will you come back?"), "роки лу"),
    "day": slot(["Когда вернётся", "Return day"],
                ("эмлу а роки лу?", "Когда ты вернёшься?", "When will you come back?"), [
                    ("тумлэ.", "тумлэ и роки лу.", "Сегодня", "Today"),
                    ("тумлу.", "тумлу и роки лу.", "Завтра", "Tomorrow")]),
}

# A holds the first fact and must learn the second. B has the opposite task.
SCENES = [
    (1, "Полдник", "Afternoon snack", "drink", "snack"),
    (1, "Две чашки", "Two cups", "cup", "drink"),
    (2, "У калитки", "At the gate", "here", "there"),
    (2, "Смена караула", "Changing places", "from", "here"),
    (3, "Вечерние огоньки", "Evening lights", "sight", "sound"),
    (3, "По первому снегу", "First snow", "coat", "snow"),
    (4, "Видеозвонок", "Video call", "video", "audio"),
    (4, "До ужина", "Before dinner", "walk", "return"),
    (5, "Оставь мне чашку", "Save me a cup", "day", "drink"),
    (6, "У пруда", "By the pond", "sound", "here"),
    (7, "Ночная прогулка", "A night walk", "there", "sight"),
    (7, "Перед отъездом", "Before leaving", "snack", "day"),
]

REPEAT = "малэ, мо ролу мит то."
CONTRAST = ["а пи и эм?", "а пи э эм?", "а пи ас и эм?", "а пи ас э эм?"]


def clips():
    phrases = {REPEAT, *CONTRAST, *(line[0] for line in week_story.LINES)}
    for item in SLOTS.values():
        phrases.add(item["ask"])
        for row in item["rows"]:
            phrases.update((row["full"], row["short"]))
    return phrases


def render():
    data = {"slots": SLOTS, "scenes": SCENES, "repeat": REPEAT, "contrast": CONTRAST,
            "story": {"title": week_story.TITLE, "lines": week_story.LINES, "quiz": week_story.QUIZ}}
    fields = {
        "DATA": json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c"),
        "SELECT": lettering.selector(),
        "FONT": lettering.css(folder="Письмо/", ink=".native"),
        "PAL": interface.read("checks/week_pal.js"),
        "SCRIPT": interface.read("checks/week.js"),
    }
    page = re.sub(r"__(\w+)__", lambda m: fields[m[1]], interface.read("checks/week.html"))
    # Use the same offline voices, typeface selector and language switch as the course.
    return interface.screen(page, "standard", kit=True, core=True,
                            english_override={"Семь дней на Laiu": "Seven days of Laiu"})
