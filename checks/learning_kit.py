"""Автономный учебный комплект Laiu. Сборка и сверка по открытым материалам."""
import argparse
from hashlib import sha256
from html.parser import HTMLParser
from io import BytesIO
import json
from pathlib import Path
import posixpath
import re
from urllib.parse import urlsplit
from zlib import error as ZlibError
from zipfile import BadZipFile, ZipFile, ZipInfo, ZIP_DEFLATED

import check_docs
import expr_graph
import grammar_reference
import interface
import lettering
from offline import ROOT
import pronunciation
import pud_handout
import repetition_lesson
import study
import trial_lexicon
import trial_usage

# Расширение каталога или новый набор для записи не расширяют состав архива.
STATIC = {
    "Атлас": "index.html atlas.css network.css app.js data.js graph.js layout.js network.js render.js",
    "Письмо": ("Проверка.html input_trials.js short_seams.js input_check.js input_short.js input_syntax.js input_dialogue.js "
               "input_roles.js input_numbers.js input_links.js input_relations.js input_restrict.js input_feelings.js "
               "input_page.js Имена.html Имена.js Имена.svg en.js LaiuHand.ttf Чтение.html reading_trial.js "
               "Мысль.html expr-gallery.js expr-reader.js expr-board.js "
               + " ".join(map(lettering.filename, lettering.FACES))),
    "Звучание": "en.js Проба.html recording.js Выразительность.html expr-listening.js",
    "Корпус": "pud-terms.tsv",
}
SYNTHETIC = "practices timing love dialogue invitation conditions modal-time group-time".split()
PROMPTS = "quantifiers comfort echo warm locations desire water affection".split()
SOUNDS = {s + ".js" for s in SYNTHETIC + PROMPTS}
PAGES = ("Тетрадь.html", "Письмо/Проверка.html", "Атлас/index.html", "Звучание/Проба.html",
         "Словарь.html", "Справочник.html", "Письмо/Мысль.html", "Звучание/Выразительность.html",
         "Письмо/Чтение.html", "Пересказ.html", "Реплики.html")
MANIFEST = "manifest.json"
CREDIT = "Корпус/Источник.txt"
LICENSE = "https://creativecommons.org/licenses/by-sa/3.0/"
ORIGINAL = ("https://github.com/UniversalDependencies/UD_English-PUD/blob/"
            "b476442618b0bd52c973bbc0235205397f765f03/en_pud-ud-test.conllu")
IPA = "https://www.internationalphoneticassociation.org/IPAcharts/IPA_charts_TI/IPA_charts_TI.html"
SOURCE = f"""Laiu · автор Вишно · проект https://github.com/landiunload/Laiu
Шрифты Вишно · Studio 1.331 · Bloom Narrow, Flow Narrow, Mono Narrow
Опыты с переводом, глоссы pud-terms.tsv и указатель PUD в «Словаре проб»
используют материалы UD English PUD r2.19 (Google, Universal Dependencies).
Исходник {ORIGINAL}
Перевод и адаптация для Laiu · CC BY-SA 3.0 · {LICENSE}
Страница «Пересказ» содержит экспериментальные переводы 1 000 сообщений.
В «Репликах» собраны 117 новых фраз. Часть подсказок взята из словаря проб PUD.
Английские предложения и тексты прежних пересказов в комплект не входят.
Примеры произношения озвучены нейросетью Kokoro. В отдельных слепых пробах используется eSpeak NG.

Laiu by Vishno · https://github.com/landiunload/Laiu
Typefaces by Vishno · Studio 1.331 · Bloom Narrow, Flow Narrow, Mono Narrow
The translation trials, pud-terms.tsv glosses and the PUD index in the
trial dictionary use UD English PUD r2.19 (Google, Universal Dependencies).
Source · {ORIGINAL}
Translation and adaptation for Laiu · CC BY-SA 3.0 · {LICENSE}
In your own words contains trial translations of 1,000 messages.
Short exchanges contains 117 new lines. Some hints use the PUD trial glossary.
The original English sentences and earlier retellings are omitted.
Pronunciation examples use Kokoro. Separate blind trials use eSpeak NG.
"""


def home(lessons, tasks, dialogues, recordings, *, navigation=None, samples=None):
    page = f"""<!doctype html>
<html lang="ru"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Laiu · Первое занятие</title>
<style>
{lettering.css(folder="Письмо/", ink=".flow i,section span")}
*{{box-sizing:border-box}}
body{{margin:0 auto;padding:1.6rem 5% 3rem;max-width:62rem;background:#fffaf0;color:#163f3a;
font:1.05rem/1.53 system-ui,sans-serif}}
header,footer{{font-size:.92rem}}
header{{display:flex;justify-content:space-between;align-items:center;gap:.8rem;flex-wrap:wrap}}
header{{font-size:.84rem;color:var(--gray)}}
header samp{{font-size:1em;font-weight:600;user-select:all}}
h1{{font:normal clamp(2rem,6vw,3.8rem)/1.07 Georgia,serif;margin:1.4rem 0 1rem}}
nav{{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(17rem,100%),1fr));gap:.8rem}}
.intro,.primary{{display:grid;grid-template-columns:minmax(0,4fr) minmax(0,5fr);gap:2rem;align-items:center}}
.intro{{margin:2rem 0}}
.intro h1{{font-size:clamp(2.6rem,6.65vw,4.6rem);letter-spacing:-.04em;margin:.45rem 0 .8rem}}
.eyebrow{{font-size:.75rem;text-transform:uppercase;letter-spacing:.13em;color:var(--copper);font-weight:700;margin:0}}
.sample{{font-size:.94rem;background:var(--card);border-radius:1.35rem;overflow:hidden;border:1px solid var(--line);box-shadow:0 10px 24px #204a3610}}
.flow{{width:100%;text-align:left;font:600 .92rem/1.45 var(--sans);color:var(--copper);
border:none;border-top:1px solid #e6d6c6;background:#fff2e7;padding:1rem 1.45rem;cursor:pointer;
display:grid;grid-template-columns:1fr max-content;gap:0 .55rem;align-items:center}}
html button.flow{{border-radius:0}}
.flow:hover,:root:has(#scriptFace option[value="FlowNarrow"]:checked) .flow{{background:#ffe5cf}}
.flow i{{--pen:.008em;font:normal 1.15rem/1.5 FlowNarrow;grid-column:1}}
.flow b{{font-size:1.4rem;grid-row:1/3;grid-column:2}}
.primary{{align-items:stretch;gap:.8rem;font-size:.95rem}}
.primary a,nav a{{padding:1.05rem 1.3rem;border-radius:1rem;display:block;text-decoration:none}}
.primary .map{{background:var(--mint)}}
.primary strong,nav strong{{margin-bottom:.28rem}}
nav a{{background:var(--card);font-size:.92rem}}
main h2{{font:normal 2rem var(--display);margin:2rem 0 1rem}}
@media(max-width:720px){{.intro,.primary{{grid-template-columns:minmax(0,1fr);gap:1rem}}.intro{{margin-top:1.2rem}}}}
section{{display:grid;grid-template-columns:1fr 1fr;padding:1rem .7rem 1.4rem;text-align:center}}
section span{{display:block;font:1.2rem/1.5 var(--writing),serif;color:#184d43}}
select{{font:inherit;max-width:100%;padding:.46rem .65rem;background:white;color:inherit;
border:1px solid #799d8f;border-radius:.5rem;min-height:44px}}
a{{color:#125548;text-underline-offset:.2em}}
nav a,.start{{display:block;border-radius:.9rem;padding:1rem;text-decoration:none}}
.start{{background:#155444;color:white}}
nav a{{border:1px solid var(--line)}}
a:hover,a:focus-visible{{outline:3px solid #b65828;outline-offset:2px}}
strong{{display:block;font-size:1.2rem}}
footer{{border-top:1px solid #8da49b;margin-top:1.2rem}}
</style></head>
<body><header><span>Учебная проба · Шрифты Studio 1.331</span>
<span>Код комплекта <samp id="edition"></samp></span></header>
<main>
<div class="intro">
<div><p class="eyebrow">01 &nbsp; / &nbsp; Письмо и звучание</p>
<h1>Кто идёт?</h1>
<p>Прочти обе фразы вслух. Во второй продли первый звук на одну долю.
Найди в письме Laiu дугу над первым знаком.</p>
{lettering.selector()}</div>
<div class="sample">
<section aria-label="Две фразы">
<div><span aria-hidden="true" translate="no">и ки.</span><b>и ки.</b> &nbsp; Я иду.<i data-utterance="и ки."></i></div>
<div><span aria-hidden="true" translate="no">ии ки.</span><b>ии ки.</b> &nbsp; Мы идём.<i data-utterance="ии ки."></i></div>
</section>
<button type="button" class="flow" id="tryFlow" onclick="document.getElementById('scriptFace').value='FlowNarrow'">
<span>Рукописный сжатый · Flow Narrow</span>
<i aria-hidden="true" translate="no">и ки. &nbsp; ии ки.</i><b aria-hidden="true">↗</b></button>
</div></div>
<div class="primary">
<a class="start" href="Тетрадь.html"><strong>Открыть первый урок →</strong>
В тетради {lessons} уроков, {tasks} задания с ключами и {dialogues} разговоров.</a>
<a class="map" href="Атлас/index.html"><strong>Открыть Атлас →</strong>
Поищи «слышать» и «слушать». Сравни слова и их связи на карте.</a></div>
<h2>Самостоятельная практика</h2>
<nav aria-label="Самостоятельная практика">
<a href="Тетрадь.html#dialogues"><strong>Проверить понимание</strong>
Прочти обе реплики и ответь на вопрос. В ста разговорах можно поменяться ролями и увидеть перевод.</a>
<a href="Справочник.html"><strong>Свериться с правилом</strong>
Введи «и ли лип ки» и сравни два способа отрицания. Проверь себя, затем открой ответ.</a>
<a href="Письмо/Проверка.html"><strong>Набрать фразу</strong>
Введи «а ки эм?» и найди знак вопроса. Проверка охватывает часть грамматики.</a>
<a href="Письмо/Чтение.html"><strong>Различить долготу на письме</strong>
Прочти 16 фраз в четырёх начертаниях. Выбери точную запись или отметь, где дугу трудно различить.</a>
<a href="Звучание/Проба.html"><strong>Сравнить на слух</strong>
Нажми «Начать пробу». В восьми пробах звучит синтезатор. Всего записей — {recordings}.
Ещё восемь требуют своего голоса или локального файла.</a>
<a href="Реплики.html"><strong>Понять короткую реплику</strong>
Начни с пяти фраз. Нажми на незнакомое слово. Отметь, что захочется переспросить.</a>
<a href="Словарь.html"><strong>Заглянуть в словарь проб</strong>
Нажми «Сравнить на слух». Найди «мирэк» и послушай, как «ка» меняет смысл фразы.</a>
<a href="Пересказ.html"><strong>Пересказать своими словами</strong>
Прочти пять сообщений. Сверь значения слов и запиши, что понял. Скачай ответы, чтобы продолжить позже.</a>
</nav>
<h2>Опыты с выражением мысли</h2>
<nav aria-label="Эксперименты EXPR">
<a href="Письмо/Мысль.html"><strong>Открыть карту мысли</strong>
Прочти по стрелкам, чего человек боится и на что надеется. Сравни «Кратко» и «Полно».</a>
<a href="Звучание/Выразительность.html"><strong>Как звучит мысль</strong>
Для этой пробы нужны ведущий и набор записей живого голоса. Открой «Ведущему · подготовка».</a>
</nav></main><footer>
<p>Для занятий достаточно этой папки. Внешние ссылки словаря и таблица МФА
требуют сети. Пробы PUD можно подключить вручную в проверке ввода,
выбрав <b>Корпус/pud-terms.tsv</b>. Это экспериментальные толкования.</p>
<p>Автор Laiu — Вишно. Учебный голос — Kokoro. Слепые пробы — eSpeak NG. Адаптация UD English PUD r2.19 ·
Google, Universal Dependencies · CC BY-SA 3.0 · <a href="{CREDIT}">Источники и лицензия PUD</a>.</p>
</footer></body></html>
"""
    if navigation:
        end, extra = navigation
        page = page.split('<a href="Письмо/Чтение.html">', 1)[0] + end
        page = page.replace("Учебная проба · Шрифты Studio 1.331", "Laiu 1.0 · Studio 1.331")
        labels = {ru: en for ru, en in interface.english("home").items()
                  if ru in page or ru.startswith(("В тетради {0}", "01 /", "Прочти обе фразы"))}
        return interface.screen(page, "home", core=True, english_override=labels | extra, samples=samples)
    return interface.screen(page, "home")


def public_file(name):
    path = ROOT / name
    if path.resolve(strict=True) != path or not path.is_file():
        raise ValueError(f"Требуется обычный файл в дереве проекта — {name}")
    if name.endswith(".ttf"):
        return path.read_bytes()
    return path.read_text(encoding="utf-8-sig").encode("utf-8")


def listening(files):
    count = 0
    for study_id, (filename, target, _) in check_docs.LISTENING_STUDIES.items():
        name = "Звучание/" + filename
        if filename not in SOUNDS or name in files:
            raise ValueError(f"Непроверенная проба — {filename}")
        data, _ = check_docs.load_listening_material(study=study_id)
        keys = {"study", "pairs", "preference", "training", "studyNote", "controlForms", "primaryRating"}
        if filename[:-3] in SYNTHETIC:
            keys |= {"source", "audioSet", "audio"}
            if data.get("source") != "synthetic" or not data.get("audio"):
                raise ValueError(f"Нужен проверенный синтез — {filename}")
            count += len(data["audio"])
        if data.keys() - keys:
            raise ValueError(f"Посторонние поля пробы — {filename}")
        # Переносим только разобранное содержимое и сохраняем порядок звуков.
        blob = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
        files[name] = f"window.{target} = {blob};\n".encode()
    return count


def expr_guide():
    """Короткая версия памятки без ключей и зависимостей от хранилища заметок."""
    note = public_file("Звучание/Проба EXPR.md").decode()
    start, body = note.split("\n## Что лежит в файле ответов\n")
    protocol, rest = body.split("\n## Два темпа\n")
    pace = rest.split("\n## Долгота · VOICE-12\n")[0]
    steps = re.findall(r"^(\d+)\. (.+)$", start, re.M)
    if [n for n, _ in steps] != list("123456") or "\n## " in pace:
        raise ValueError("Проверьте разделы памятки EXPR")
    intro, table, caution = protocol.strip().split("\n\n")
    codes = table.splitlines()[2:]
    if not codes or any(line.count("|") != 3 for line in codes):
        raise ValueError("Изменились поля протокола EXPR")
    out = ["""<!doctype html>
<html lang="ru"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Laiu · Ведущему EXPR</title>
<style>
body{margin:auto;max-width:45rem;padding:1rem 5%;font:1.04rem/1.55 system-ui,sans-serif;
color:#163f3a;background:#fffaf0;overflow-wrap:anywhere}
li,dd{margin-bottom:1rem}dd{margin-left:0}dt{font-weight:bold}a{color:inherit}
</style></head><body><main>
<p>Laiu · EXPR · Эксперимент</p>
<h1>Как провести слуховую пробу</h1>
<p>Для ведущего. Запишите голос заранее. Не подсказывайте смысл до первого пересказа.
Не показывайте тексты диктора во время пробы. Для возврата закройте эту вкладку.</p>
<ol>"""]
    for _, step in steps:
        # Убираем отсылки к номерам исследований. Обычные ссылки станут текстом.
        step = re.sub(r" \((?:\[\[[^]]+\]\]|VOICE-\d+)\)", "", step)
        out.append(f"<li>{study.rich(step)}</li>")
    out.append("</ol><h2>Два темпа</h2>")
    out.extend(f"<p>{study.rich(p)}</p>" for p in pace.strip().split("\n\n"))
    out.append("<h2>Разговор · для ведущего</h2>"
               "<p>Заранее разделите группы. Одной не объясняйте повтор. Для другой после старта "
               "прочитайте только текст ниже и учтите время урока. Через день проверьте без "
               "подсказки с другой серией и тем же темпом. Сравнивайте пересказы до показа ответов.</p>"
               f"<blockquote>{study.rich(repetition_lesson.lesson())}</blockquote>")
    out.append("<h2>Детали разговора · для ведущего</h2>"
               "<p>Запишите все 25 фраз точно как на экране. Среди них есть намеренно оборванная. "
               "Не договаривайте её. Слушатель услышит пять фраз в случайном порядке. "
               "Не подсказывайте ему заранее, какие детали предстоит различить. Сначала соберите "
               "свободные пересказы. Отметьте отдельно, когда слушатель заметил отсутствие сведений "
               "и когда просто пропустил деталь в своём ответе.</p>")
    out.append("<h2>Путь и речь · для ведущего</h2>"
               "<p>Запишите 12 фраз. Не выделяйте повтор голосом. Каждый услышит четыре разные фразы. "
               "Разделите слушателей на группы по тому же правилу, что для «Разговора». "
               "Текст объяснения для второй группы тот же. До свободного пересказа не раскрывайте "
               "предмет проверки. По окончании уточните, что было раньше, и спросите, известно ли, "
               "выполнил ли человек требование. Эти дополнительные ответы запишите отдельно. "
               "Не приравнивайте правильное различение с оговоркой к потере смысла.</p>")
    out.append("<h2>Начало разговора · для ведущего</h2>"
               "<p>Запишите 15 фраз без ответных реплик. Один слушатель услышит пять. "
               "Сначала соберите свободный пересказ. Если объясняете пробные слова, "
               "сохраните текст объяснения и длительность отдельно. В последней теме после "
               "основного опыта спросите, допустимо ли закончить раньше утра и какой именно "
               "день имелся в виду. Затем прочтите ответ «и ри тоу» и уточните, что он обещает. "
               "Не подсказывайте, что обещания может не быть.</p>")
    out.append(f"<h2>Поля протокола</h2><p>{study.rich(intro)}</p><dl>")
    for row in codes:
        _, field, meaning, _ = row.split("|")
        out.append(f"<dt>{study.rich(field.strip())}</dt><dd>{study.rich(meaning.strip())}</dd>")
    out.append(f"</dl><p>{study.rich(caution)}</p></main></body></html>")
    return "\n".join(out).encode()


def expression(files):
    if files["Письмо/expr-gallery.js"] != expr_graph.render().encode():
        raise ValueError("Обновите галерею графов EXPR")
    for group, suffix in (("cards", ""), ("edges", "Edges"), ("cuts", "Cuts"), ("length", "Length"),
                          ("speech", "Speech"), ("roles", "Roles"), ("continuation", "Continuation"),
                          ("first", "First")):
        name = f"Звучание/expr-{group}.js"
        target = "laiuExpression" + suffix
        cards = check_docs.read_trial_script(ROOT / name, target)
        for card in cards:
            # answers — варианты смысла для выбора. Ответы людей хранятся отдельно.
            if card.keys() != {"id", "question", "answers", "variants"} or any(
                    v.keys() - {"form", "key", "text", "together"} for v in card["variants"]):
                raise ValueError(f"Изменились поля заданий — {name}")
        blob = json.dumps(cards, ensure_ascii=False, separators=(",", ":"))
        files[name] = f"window.{target} = {blob};\n".encode()
    page = "Звучание/Выразительность.html"
    link = 'href="Проба%20EXPR.md"'.encode()
    if files[page].count(link) != 1:
        raise ValueError("Изменилась ссылка на памятку EXPR")
    files[page] = files[page].replace(link, 'href="Ведущему.html"'.encode())
    sheet = expr_guide().decode()
    files["Звучание/Ведущему.html"] = interface.screen(sheet, "guide", kit=True).replace(
        'data-home="index.html"', 'data-home="../index.html"', 1).encode()


def dictionary(data=None):
    if data is None:
        data = trial_lexicon.build()
    if data.keys() != {"entries", "labels", "rows", "grammar", "flags", "sources", "comparisons"}:
        raise ValueError("Изменился формат словаря проб")
    if data["comparisons"] != trial_usage.comparisons(data["entries"], trial_usage.pud.inventory()):
        raise ValueError("Сверьте учебные пары с опубликованными репликами")
    # Метки и координаты публичного разбора допустимы, самих ответов нет.
    sources = {"laiu": "back", "retest": "back-retest", "third": "back-third",
               "contrast": "back-contrast", "stance": "back-perspective", "scope": "back-perspective",
               "repair": "back-repair", "focus": "back-focus", "binding": "back-binding",
               "repeat": "back-repeat"}
    for row in data["rows"]:
        origin = re.fullmatch(r"Корпус/pud-([a-z]+)\.tsv:[1-9][0-9]*", row.get("ref", ""))
        answer = re.fullmatch(r"Корпус/pud-([a-z-]+)\.tsv:[1-9][0-9]*", row.get("back") or "")
        if (row.keys() - {"sid", "position", "version", "ref", "result", "back", "next"} or
                not origin or origin[1] not in sources or
                row.get("result") not in {"ядро", "риск", "потеря", "ждёт"} or
                (row.get("back") is None) != (row.get("result") == "ждёт") or
                row.get("back") is not None and (not answer or answer[1] != sources[origin[1]])):
            raise ValueError("Лишние данные в указателе PUD")
    for entry in data["entries"].values():
        if "usage" in entry:
            trial = entry["usage"]
            fields = {"source", "ref", "note"}
            if "text" in trial:
                fields.update(("text", "meaning", "result"))
                if trial.get("result") not in {"ядро", "риск", "потеря"}:
                    raise ValueError("Нет оценки новой реплики")
            if (trial.keys() != fields or trial["source"] not in {"PUD", "Стол", "TALK", "Врач"}
                    or not re.fullmatch(r"Корпус/trial-usage\.tsv:[1-9][0-9]*", trial["ref"])):
                raise ValueError("Лишние данные в новой пробе")
        if any(t.keys() - {"code", "ref", "back", "gloss"} or
               not re.fullmatch(r"Корпус/dialogue-practice-back\.tsv:\d+", t.get("back", ""))
               for t in entry.get("talk", [])):
            raise ValueError("Лишние данные в указателе разговоров")
    return trial_lexicon.render(data, kit=True)


class References(HTMLParser):
    """Проверка локальных переходов и ресурсов. Наружу ведут только справочные ссылки."""

    def __init__(self):
        super().__init__()
        self.links = []

    def handle_starttag(self, tag, attrs):
        for key, value in attrs:
            if key in ("src", "href", "poster", "action"):
                self.links.append((tag, value or ""))


def verify_links(files, *, required=PAGES + (CREDIT,)):
    for name in sorted(files):
        if not name.endswith((".html", ".css")):
            continue
        text = files[name].decode()
        page = References()
        if name.endswith(".html"):
            page.feed(text)
            page.close()
        web = {"Словарь.html": {ORIGINAL, LICENSE}, "Пересказ.html": {ORIGINAL, LICENSE},
               "Реплики.html": {ORIGINAL, LICENSE},
               "Письмо/Имена.html": {IPA}}.get(name, set())
        if not web <= {link for tag, link in page.links if tag == "a"}:
            raise ValueError(f"{name} — утрачена ссылка на источник или лицензию")
        if name == "index.html" and not set(required) <= {v for k, v in page.links if k == "a"}:
            raise ValueError("Неполная стартовая страница")
        for _, address in re.findall(r"""url\(\s*(["']?)(.*?)\1\s*\)""", text):
            page.links.append(("css", address))
        for tag, link in page.links:
            if tag == "a" and link in web:
                continue
            if tag in {"css", "img"} and link.startswith(("data:image/", "data:font/")):
                continue
            parsed = urlsplit(link)
            path = (posixpath.normpath(posixpath.join(posixpath.dirname(name), parsed.path))
                    if parsed.path else name)
            if (not link or parsed.scheme or parsed.netloc or parsed.path.startswith("/") or
                    "\\" in link or path not in files):
                raise ValueError(f"{name} — недоступный ресурс {link[:90]}")


def edition(hashes):
    """Короткая метка материалов до вставки кода на обложку."""
    catalog = json.dumps(hashes, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return sha256(catalog.encode()).hexdigest()[:12]


def build():
    files = {f"{folder}/{item}": public_file(f"{folder}/{item}")
             for folder, names in STATIC.items() for item in names.split()}
    for name in ("laiu.css", "laiu.js", "voice.js", *pronunciation.BANKS.values()):
        files[name] = public_file(name)
    pronunciation.check(files)
    for name, value in files.items():
        if not name.endswith(".html"):
            continue
        if name == "Атлас/index.html":
            link = '<a href="../index.html" id="kitHome"><span id="kitTitle">Все разделы</span></a>'
            # Keep the separate research baseline at its original 830 forms.
            value = value.replace(b'<script src="standard.js"></script>', b'')
            files[name] = value.replace(b'<div class="search">', link.encode() + b'<div class="search">', 1)
        else:
            files[name] = value.replace(b'<html ', b'<html data-home="../index.html" ', 1)
    count = listening(files)
    expression(files)
    content, data = study.build()
    if data.keys() != {"keys", "scenes", "words", "questions"}:
        raise ValueError("Изменился формат тетради")
    files["Тетрадь.html"] = study.render(content, data, kit=True).encode()
    files["Справочник.html"] = grammar_reference.render(kit=True).encode()
    files["Пересказ.html"] = pud_handout.render(pud_handout.current(), kit=True).encode()
    trial = trial_lexicon.build()
    files["Словарь.html"] = dictionary(trial).encode()
    entries, stock = trial["entries"], trial_usage.pud.inventory()
    cards = [c for _, _, c, *_ in trial_usage.read_usage(entries, stock) if c]
    hints = trial_usage.hints(cards, entries, stock)
    files["Реплики.html"] = pud_handout.render(cards, hints=hints, kit=True).encode()
    files["index.html"] = home(content.count("<article "), len(data["keys"]),
                               len(data["scenes"]), count).encode()
    files[CREDIT] = SOURCE.encode("utf-8-sig")
    if not all(token in files["Словарь.html"].decode() for token in ("Google", "CC BY-SA 3.0", "UD English PUD r2.19")):
        raise ValueError("Утрачена атрибуция словаря")
    recordings = {"Звучание/" + filename for filename in SOUNDS}
    if not recordings <= files.keys():
        raise ValueError("Нет материалов для одной из проб")
    verify_links(files)
    return finalize(files, credits=CREDIT)


def finalize(files, **metadata):
    # Include the cover itself, with only its code left blank to avoid a cycle.
    # The manifest retains the full hash of every *final* file.
    hashes = {name: sha256(value).hexdigest() for name, value in files.items()}
    code = edition(hashes)
    slot = b'<samp id="edition">'
    if files["index.html"].count(slot + b"</samp>") != 1:
        raise ValueError("На обложке нужно одно место для кода комплекта")
    files["index.html"] = files["index.html"].replace(slot, slot + code.encode(), 1)
    hashes["index.html"] = sha256(files["index.html"]).hexdigest()
    manifest = {"schema": "laiu-learning/1", "start": "index.html", **metadata,
                "edition": code, "sha256": hashes}
    files[MANIFEST] = (json.dumps(manifest, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()
    return files


def pack(files):
    buffer = BytesIO()
    with ZipFile(buffer, "w") as archive:
        for name in sorted(files):
            header = ZipInfo(name)  # фиксированная дата вместо времени сборки
            header.create_system = 3
            header.external_attr = 0o100644 << 16
            archive.writestr(header, files[name], compress_type=ZIP_DEFLATED)
    return buffer.getvalue()


def verify(payload, files):
    # Эталон заново строится из проекта. Список имён из архива не используем как разрешение.
    # При пустом комментарии завершающая запись ZIP имеет ровно 22 байта.
    with ZipFile(BytesIO(payload)) as archive:
        if (archive.comment or archive.namelist() != sorted(files) or
                archive.infolist()[0].header_offset != 0 or payload[-22:-18] != b"PK\x05\x06"):
            raise ValueError("Лишний, пропущенный или повторный файл в комплекте")
        for entry in archive.infolist():
            name = entry.filename
            expected = files[name]
            if (entry.orig_filename != name or entry.extra or entry.comment or
                    entry.external_attr >> 16 != 0o100644 or entry.compress_type != ZIP_DEFLATED or
                    entry.file_size != len(expected) or archive.read(entry) != expected):
                raise ValueError(f"Файл изменён или устарел — {name}")


def verify_folder(root, files):
    """Сверить только публичные материалы, не обходя папки с ответами."""
    root = root.resolve(strict=True)
    if not root.is_dir():
        raise ValueError("Укажите папку с index.html")
    changed = []
    for name, expected in files.items():
        path = root / name
        if path.resolve() == path and path.is_file() and path.stat().st_size == len(expected):
            with path.open("rb") as stream:
                if stream.read(len(expected) + 1) == expected:
                    continue
        changed.append(name)
    if changed:
        raise ValueError("Отсутствуют или отличаются от этой редакции — " + ", ".join(sorted(changed)))


def outside(path):
    resolved = path.parent.resolve() / path.name
    if resolved.is_relative_to(ROOT) or resolved.exists() or resolved.is_symlink():
        raise ValueError("Нужен новый путь вне дерева проекта")
    return resolved


def write_folder(root, files):
    """Write only a new directory. No source tree or existing user file is overwritten."""
    root = outside(root)
    if any(not name or "\\" in name or ":" in name or name.startswith("/") or
           any(part in {"", ".", ".."} for part in name.split("/")) for name in files):
        raise ValueError("Недопустимый путь в комплекте")
    root.mkdir()
    for name, value in files.items():
        dest = root / name
        dest.parent.mkdir(exist_ok=True)
        with dest.open("xb") as out:
            out.write(value)
    verify_folder(root, files)


def run(*, target=None, source=None, unpack=None):
    if (target is None) == (source is None):
        raise ValueError("Укажите сборку или сверку")
    if target is not None:
        target = outside(target)
        if target.suffix.lower() != ".zip":
            raise ValueError("Ожидается расширение .zip")
    if unpack is not None:
        unpack = outside(unpack)
        if target == unpack:
            raise ValueError("Разделите пути архива и папки")
    files = build()
    if source is not None:
        limit = 2 * sum(map(len, files.values()))
        with source.open("rb") as incoming:
            payload = incoming.read(limit + 1)
        if len(payload) > limit:
            raise ValueError("Слишком большой архив")
    else:
        payload = pack(files)
    verify(payload, files)
    if target:
        with target.open("xb") as out:
            out.write(payload)
    if unpack:
        write_folder(unpack, files)
    return len(files), len(payload), sha256(payload).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--folder", type=Path, help="собрать комплект сразу в новую папку")
    action.add_argument("--zip", type=Path, help="новый ZIP за пределами проекта")
    action.add_argument("--check", type=Path, help="сверить ZIP с этой редакцией источников")
    action.add_argument("--edition", action="store_true", help="показать код комплекта без записи файлов")
    action.add_argument("--check-dir", type=Path, help="сверить уже распакованные материалы без перезаписи")
    parser.add_argument("--unpack", type=Path, help="распаковать после проверки в новую папку")
    args = parser.parse_args()
    try:
        if args.edition or args.check_dir or args.folder:
            if args.unpack:
                parser.error("Для распаковки укажите --zip или --check")
            files = build()
            if args.folder:
                write_folder(args.folder, files)
                print(args.folder / "index.html")
            if args.check_dir:
                verify_folder(args.check_dir, files)
                print(f"Проверено файлов — {len(files)}. Код комплекта ", end="")
            print(json.loads(files[MANIFEST])["edition"])
            return
        count, size, digest = run(target=args.zip, source=args.check, unpack=args.unpack)
    except (ValueError, OSError, BadZipFile, ZlibError) as exc:
        parser.error(str(exc))
    print(f"{args.zip or args.check} · {count} файлов · {size} байт · SHA-256 {digest}")
    if args.unpack:
        print(args.unpack / "index.html")


if __name__ == "__main__":
    main()
