"""Offline phrase checker built from the same readers as the development page.

The normal source page runs unchanged. In a release, @study sections are
absent from the delivered bytes and // @core lines replace optional hooks.
There is no run-time switch or file import. Atlas data belongs to the package.
"""
import json
import re

import concise
import interface
import expr_graph
import length_comparison
import standard
from offline import ROOT


SOURCE = ROOT / "Письмо"
READERS = ("short_seams", "input_check", "input_short", "input_syntax", "input_dialogue",
           "input_numbers", "input_relations", "input_roles", "input_links", "input_turns", "input_page")

MODULES = ("input_nominal", "input_scope", "input_meaning", "input_composition", "input_brief", "input_condition", "input_complete",
           "input_spoken", "input_echo", "input_reply", "input_scene", "input_experience", "input_talk")

LABELS = {
    "Здесь доступны словарные значения. Для всей фразы пока нет проверенной схемы.":
        "You can look up the words here. No verified pattern covers this whole phrase.",
    "Имена и цитаты": "Names and quotations",
    "Разбор простых фраз": "Simple phrases",
    "В этом образце время стоит сразу после глагола.":
        "In this pattern, time comes immediately after the verb.",
    "Вопрос о том, устал ли собеседник или другой участник.":
        "The question asks whether the person is tired.",
    "После получателя названа тема сказки.": "The topic of the story follows the recipient.",
    "После просьбы о сказке этот вопрос уточняет тему. Ответ собеседника ещё неизвестен.":
        "After a request for a story, this question checks the topic. The listener’s answer is still unknown.",
    "Эта фраза есть на карте мысли. Здесь проверены только слова и границы рамок.":
        "This phrase is on the thought map. Only the words and frame boundaries were checked here.",
    "Здесь проверены только слова и границы рамок. На карте мысли есть пример с таким словом.":
        "Only words and frame boundaries were checked here. The thought map shows an example with this word.",
    "Открыть карту мысли ↗": "Open thought map ↗",
    "Эта конструкция не входит в основной разбор.": "This pattern is outside the basic parser.",
    "Ласковое обращение. В начале фразы отдели его паузой.":
        "A term of affection. Pause after it at the start of a sentence.",
    "Этого слова нет в словаре. Проверьте написание и границы слов.":
        "This word is missing from the dictionary. Check the spelling and word boundaries.",
    "Слов из Атласа {0} · По правилу {1} · Без разбора {2} · Долей {3}":
        "Atlas words {0} · By rule {1} · Unparsed {2} · Beats {3}",
    "Слов из Атласа {0} · Без разбора {1} · Долей {2}":
        "Atlas words {0} · Unparsed {1} · Beats {2}",
}
ISSUE = "Сначала проверьте выделенное место. "
UNKNOWN = "Этого слова нет в словаре. Проверьте написание и границы слов."
LABELS[ISSUE + UNKNOWN] = "Check the highlighted part first. " + LABELS[UNKNOWN]


def project(source):
    """Handle only whole marked lines. Fail on missing or nested boundaries."""
    result = []
    study = False
    for line in source.splitlines(keepends=True):
        token = line.strip()
        if token in {"// @study", "<!-- @study -->"} and not study:
            study = True
        elif token in {"// @end", "<!-- @end -->"} and study:
            study = False
        elif token.startswith("// @core ") and not study:
            result.append(line.replace("// @core ", "", 1))
        elif re.search(r"@(study|core|end)\b", token):
            raise ValueError(f"Граница режима ввода: {token}")
        elif not study:
            result.append(line)
    if study:
        raise ValueError("Незакрытая граница режима ввода")
    return "".join(result)


def _page():
    page = project((SOURCE / "Проверка.html").read_text(encoding="utf-8"))
    for old, new in (
        ('data-reader="Проверка"', 'data-reader="Проверка" data-home="../index.html"'),
        ('<script defer src="input_dialogue.js"></script>',
         '<script defer src="input_dialogue.js"></script>\n<script defer src="input_turns.js"></script>'),
        ("#loadState,", ""), ("input[type=file]{font-size:.88rem;width:100%}\n", ""),
        (":is([data-state=outside],[data-state=trial])", "[data-state=outside]"),
        (",.trial", ""), (".trial{color:#775012;font-weight:600}\n", ""),
        ("<small>Эксперимент</small>", ""),
        ("Вставки и дополнительные слова", "Имена и цитаты"),
        ("Пробный разбор", "Разбор простых фраз"),
    ):
        if page.count(old) != 1:
            raise ValueError(f"Изменилась страница ввода: {old}")
        page = page.replace(old, new)
    anchor = '<script defer src="input_page.js"></script>'
    imports = ''.join(f'<script defer src="{f}.js"></script>\n' for f in MODULES)
    if page.count(anchor) != 1:
        raise ValueError("Check input script order")
    page = page.replace('</style>', interface.read('checks/talk.css') + '\n</style>', 1)
    page = page.replace('<h1>Проверка фразы</h1>', '<h1 id="conversation">Проверка фразы</h1>')
    page = page.replace('<small>Разбор простых фраз</small>',
                        '<small id="readingKind">Разбор простых фраз</small>')
    marker = '<textarea id="phrase"'
    if page.count(marker) != 1:
        raise ValueError('Missing input editor')
    page = page.replace(marker, """<div id="talkControls" hidden><span id="speakers"></span><span id="topics"></span><span id="implicit"></span><span id="threads"></span><span id="setting"></span><span id="memory"></span><span id="recall"></span>
<div class="row"><label for="talkMode">Как читать</label>
<select id="talkMode" autocomplete="off">
<option value="plain">Фраза</option>
<option value="story">Рассказ</option>
<option value="two">Вдвоём</option>
<option value="group">Группа</option>
</select>
<button type="button" id="talkSample" hidden>Пример разговора</button></div>
<small id="talkHelp"></small>
<div id="quoteOptions" class="row" hidden><button type="button" id="quoteSample">Пример с цитатой</button><button type="button" id="returnSample">Вернуться к теме</button></div>
<small id="returnHelp" hidden>Чтобы вернуться к вопросу, скажи «лэм», повтори название предмета и сделай паузу. В переписке выбери «Ответить».</small>
<label id="sameHeroOption" hidden><input type="checkbox" id="sameReferent" autocomplete="off">Повторное местоимение называет того же героя</label>
<label id="samePlaceOption" hidden><input type="checkbox" id="samePlace" autocomplete="off">У нас общее «здесь»</label>
<details id="sceneFacts" hidden>
<summary>Что известно собеседникам</summary>
<label><input type="checkbox" id="fixedSites" autocomplete="off">Каждый остаётся в названном им месте</label>
<label><input type="checkbox" id="fixedFocus" autocomplete="off">Виден жест на тот же предмет</label>
<small>Место или предмет надо сначала назвать этому собеседнику. При смене сцены оставь пустую строку.</small>
</details>
<details id="experiencePanel" hidden>
<summary>Что оба помнят</summary>
<label for="past">Общие события до начала разговора</label>
<small id="pastHelp">В группе подпиши обоих, например Mia → Lia. Вдвоём пиши от лица первого говорящего. По одному событию в прошедшем времени на строку.</small>
<textarea id="past" maxlength="2048" rows="2" spellcheck="false" autocomplete="off" autocapitalize="off" autocorrect="off" aria-describedby="pastHelp" translate="no"></textarea>
<small>Только для первой сцены. Эти строки остаются в открытой вкладке.</small>
<button type="button" id="memoryExample">Пример с общим прошлым</button>
<button type="button" id="memoryClear">Очистить события</button>
</details>
</div>
""" + marker)
    return page.replace(anchor, imports + anchor)


def _english():
    raw = (SOURCE / "en.js").read_text(encoding="utf-8")
    labels = json.loads(raw.strip().removeprefix("window.laiuEnglish = ").removesuffix(";"))
    # Select the named groups for the two pages sharing this dictionary.
    # This includes dynamically composed messages and excludes unrelated pages.
    keys = list(labels)
    result = {}
    for first, last in (
        ("Имена в Laiu", "Для набора и копирования включи"),
        ("Проверка фразы · Laiu", "Атлас"),
        ("Проверка фразы", "Из справочника"),
        ("Например, и та тэ а ки эт эм?", "Одна дуга означает"),
        ("Проверять речь на Laiu в «…»", "По умолчанию «…»"),
        ("Результаты проверки", "По фразе"),
        ("Нажмите на роль,", "Для проверки в этой вкладке"),
        ("Округли губы как для «у»", "Вставка выделена для копирования."),
        ("Вставить {0}", "Вставить {0}"),
        ("Атлас ↗", "Обращаюсь на «ты»"),
        ("Показать место", "Есть несколько разборов."),
        ("Чтобы понять роль этой группы", "Пробел"),
        ("Сообщение · краткая запись", "Атлас · {0}"),
        ("Полная запись — {0}", "В подключённом наборе есть"),
        ("· на {0} долю короче", "{0} форм Атласа"),
        ("Здесь число.", "Допустима одна согласная по краям"),
        ("Проверяйте фрагменты", "День отсчитывается"),
        ("Рядом с ориентиром,", "Вопрос о самом рассказе."),
        ("Получатель сказки назван явно.", "Получатель сказки назван явно."),
        ("Возможность", "Возможность"),
        ("Невозможность", "Часть после «каи»"),
        ("«Па» разделяет блоки", "Здесь для разбора нужен глагол."),
        ("Здесь проверяются бытовые действия", "Для «сул» нужна"),
        ("Проверьте одну фразу", "Проверяется один короткий ответ"),
        ("При потере долготы совпадает с {0}.", "Стык с «{0}». Две"),
        ("Вопрос внутри рамки.", "После «эт» снова"),
        ("Числитель · {0}", "«Тэр» отсылает к «{0}». Его роль внутри описания — «где»."),
        ("Все в группе спали.", "Никто в группе не будет спать."),
        ("Владелец обозначен местоимением «и»", ISSUE + "Допустима одна согласная по краям"),
        (ISSUE + "После «тэ»", "{0} + долгота"),
    ):
        def index(label):
            if label in labels:
                return keys.index(label)
            match, = (i for i, key in enumerate(keys) if key.startswith(label))
            return match

        left, right = index(first), index(last)
        if left > right:
            raise ValueError(f"Изменились группы перевода: {first}")
        result.update((key, labels[key]) for key in keys[left:right + 1])
    for name in MODULES:
        script = (SOURCE / (name + ".js")).read_text(encoding="utf-8")
        extra = json.JSONDecoder().raw_decode(script.split("const labels = ", 1)[1])[0]
        for ru, en in extra.items():
            result.setdefault(ru, en)
    result.update(LABELS)
    return "window.laiuEnglish = " + json.dumps(result, ensure_ascii=False, indent=2) + ";\n"


def _map_links(source):
    """Only links. The gallery cannot change a parse or validate a sentence."""
    examples, related = {}, {}
    precise = standard.additions(precise=True)
    for number, pair in enumerate(expr_graph.CARDS, 1):
        for side, text in zip("ab", pair, strict=True):
            root = expr_graph.parse(text)
            for compact in (True, False):
                phrase = expr_graph.say(root, compact)
                query = f"?card={number}&side={side}" + ("" if compact else "&full=1")
                examples.setdefault(phrase, query)
                for word in phrase.split():
                    if word in precise:
                        related.setdefault(word, query)
    if related.keys() != precise.keys():
        raise ValueError("Для каждого слова точного описания нужен пример на карте мысли")
    for name, entries in (("examples", examples), ("related", related)):
        placeholder = f"/* {name} */ []"
        if source.count(placeholder) != 1:
            raise ValueError(placeholder)
        source = source.replace(placeholder, json.dumps(list(entries.items()), ensure_ascii=False))
    return source


def files() -> dict[str, bytes]:
    sources = {"Проверка.html": _page(), "en.js": _english()}
    for name in (*READERS, *MODULES):
        file = name + ".js"
        sources[file] = project((SOURCE / file).read_text(encoding="utf-8"))
    sources["input_turns.js"] = _map_links(sources["input_turns.js"])
    # Reuse the graph decoder without any example graphs or card answers.
    grammar = json.dumps(expr_graph.grammar(), ensure_ascii=False)
    decoder = (SOURCE / "expr-reader.js").read_text(encoding="utf-8-sig")
    sources["input_meaning.js"] = (f"window.exprGallery = {grammar};\n" + decoder +
                                   sources["input_meaning.js"])
    complete = sources["input_complete.js"]
    for marker, value in (("/* speech rules */ {}", concise.speech_rules()),
                          ("/* place words */ {}", json.dumps(length_comparison.places(), ensure_ascii=False))):
        if complete.count(marker) != 1:
            raise ValueError(marker)
        complete = complete.replace(marker, value)
    sources["input_complete.js"] = (interface.read("checks/compact_speech.js") +
                                    interface.read("checks/numerals.js") + complete)
    for file, text in sources.items():
        bad = re.search(r"(?i)\b(?:PUD|EXPR|TALK|trial|trials|experiment\w*)\b|эксперим\w*|"
                        r"inputTrials|prepareMay|prepareNominalDegree|readTerms|вэну|сулсии", text)
        if bad:
            raise ValueError(f"{file}: {bad.group()}")
    return {"Письмо/" + name: text.encode() for name, text in sources.items()}
