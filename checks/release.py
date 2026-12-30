"""Assemble the supported bilingual Laiu course, without private or test data."""
import argparse
import json
from pathlib import Path
import re

import book
import concise
import core_guide
import core_input
import endearments
import expression
import expression_trial
import grammar_reference
import interface
import learning_kit as kit
import lia
import pronunciation
import standard
import study
import week


def materials():
    book, data = study.build(core=True)
    words = set(data['words'])
    phrases = set(re.findall(r"<code>([^<]+)</code>", book))
    phrases |= {turn[0] for scene in data["scenes"] for turn in scene}
    phrases |= {row[0].text.lower() for group in grammar_reference.collect(core=True).values() for row in group}
    phrases |= {key[0] for key in data["keys"].values()}
    phrases.update(form for row in concise.examples() for form in row[:2])
    phrases.update(line for chat in concise.CHATS for line in chat[:3])
    phrases.update(line for _, line, *_ in concise.TOPIC)
    phrases.update(concise.RETURN)
    phrases.add(concise.IMPLICIT)
    phrases.update(concise.THREAD)
    phrases.update(line for _, line, *_ in concise.SETTING)
    phrases.update(line for line, *_ in concise.MEMORY)
    phrases.update(clip for pair in concise.episode_audio() for clip in pair)
    phrases.update(clip for deck in concise.little_audio() for pair in deck for clip in pair)
    phrases.update(concise.picnic_audio())
    phrases.update(concise.shore_audio())
    phrases.update(concise.rain_audio())
    phrases.update(concise.mochi_audio())
    phrases.update(concise.exchange_audio(concise.nest()))
    for lesson in (concise.mutual, concise.stroll, concise.quality, concise.one_object):
        phrases.update(concise.exchange_audio(lesson()))
    phrases.update(endearments.names())
    phrases.update(week.clips())
    phrases.update(concise.INDICATE)
    phrases.add(concise.REVERSED_REPLY)
    phrases.update(line for line, *_ in core_guide.precision_examples())
    phrases |= {"и ки.", "ии ки.", *core_guide.local_example()}
    phrases |= {expression.say(expression.parse(line), short)
                for pair in expression_trial.CARDS for line in pair for short in (False, True)}
    phrases = {s for s in phrases if not s.isdigit() and re.search("[аиоуэ]", s)}
    if any(not re.fullmatch(r"[аэиоупбтквсмнрл ,.!?]+", line) for line in phrases | words):
        raise ValueError('Unexpected spelling')
    return {'words': words, 'course': phrases - words}


def recorded():
    result = {}
    for bank in pronunciation.BANKS:
        result.update(pronunciation.read_bank(bank))
    return result


def audio(clips=None):
    groups = materials()
    clips = recorded() if clips is None else dict(clips)
    extra = pronunciation.read_bank('extra', interface.read("Звучание/extra.js"))
    missing = set.union(*groups.values()) - clips.keys()
    if missing != extra.keys():
        raise ValueError(f'Update extra.js — {missing ^ extra.keys()}')
    clips.update(extra)
    result = {}
    for bank, keys in groups.items():
        lines = {k: clips[k] for k in sorted(keys)}
        raw = json.dumps(lines, ensure_ascii=False, separators=(',', ':'))
        result[pronunciation.BANKS[bank]] = (pronunciation.PREFIX + raw + ");\n").encode()
    return result


SECTIONS = (
    ("Лия.html", "Поговорить с Лией", "Talk to Lia",
     "Скажи что-нибудь на Laiu. Лия ответит вслух и поможет подобрать слова.",
     "Speak or type in Laiu. Lia can reply aloud and help you find the words."),
    ("Неделя.html", "Семь дней на Laiu", "Seven days of Laiu",
     "Поговори с Лией, послушай сказку и реши 12 задач вдвоём. У каждого своя часть истории.",
     "Chat with Lia, hear a bedtime story and play 12 paired challenges. Each player knows part of the story."),
    ("Письмо/Проверка.html#speakers", "Поговорить в группе", "Join a group conversation",
     "Укажи, кто к кому обращается. Проверь ответы и загляни внутрь цитаты.",
     "Choose who speaks to whom. Check each answer and explore a conversation inside a quote."),
    ("Письмо/Проверка.html#conversation", "Разобрать разговор", "Read a conversation",
     "Попробуй ответить одним словом. Посмотри, что собеседник узнает из вопроса.",
     "Try a one-word reply. See how the question fills in the rest."),
    ("Книга.html", "Читать книгу", "Read a book",
     "Открой свою книгу. Сравни краткую и полную запись Laiu с переводом.",
     "Open a book from your device. Compare the short and full forms with a translation."),
    ("Тетрадь.html#extra", "Сменить ситуацию", "Change the scene",
     "Ещё 17 разговоров. Сначала ответь от себя, затем поменяйся ролями.",
     "Try 17 more conversations. Answer in your own words, then switch roles."),
    ("Слух.html", "Потренировать слух", "Train your ear",
     "Послушай слово или реплику без подсказки. Сравни свой ответ с записью.",
     "Listen to a word or line without a hint. Check what you heard."),
    ("Письмо/Чтение.html", "Прочитать дуги", "Read the arcs",
     "Сравни долготу на письме в трёх начертаниях Narrow.",
     "Recognise long vowels in all three Narrow typefaces."),
    ("Тетрадь.html#dictionary", "Открыть словарь", "Browse the dictionary",
     "{count} {forms} и пять сокращений с озвучкой. Ищи по слову или по смыслу.",
     "{count} forms and five short spellings with audio. Look up a word or a meaning."),
    ("Письмо/Имена.html", "Записать имя", "Write a name",
     "Подбери звуки для имени и скопируй готовую запись.",
     "Choose sounds for a name and copy the result."),
    ("Смысл.html", "Уточнить смысл", "Express a precise idea",
     "Как скучать по настоящему? Разбери десять мыслей и сравни близкие фразы.",
     "Can you miss the present? Explore ten thoughts and compare similar phrases."),
    ("Письмо/Мысль.html", "Открыть карту мысли", "Open the thought map",
     "Раскрой общую часть, послушай обе формы и прочти граф самостоятельно.",
     "Expand a shared branch, listen to both forms and read the map yourself."),
    ("Краткость.html", "Сказать короче", "Say it in fewer words",
     "Загляни в кондитерскую, подбери ласковое имя и попробуй ответить короче в 28 разговорах.",
     "Visit the sweet shop, try a pet name and practise shorter replies in 28 conversations."),
    ("Пересказ.html", "Независимый пересказ", "Independent retelling",
     "Начни с 20 сообщений. Доступны ещё 980 и подсказки к трудным оборотам.",
     "Start with 20 texts, then try 980 more. Reveal a tricky phrase when you need help."),
)
REQUIRED = ("Тетрадь.html", "Тетрадь.html#dialogues", "Справочник.html", "Письмо/Проверка.html",
            "Атлас/index.html", *(row[0] for row in SECTIONS))
FOOTER = "Laiu · Вишно. Все уроки работают без сети. Примеры произношения озвучены нейросетью Kokoro. Ударения нет."


# Sharing metadata is read by link preview crawlers, not loaded by the lesson.
PREVIEW = """<meta name="description" content="Laiu — искусственный язык Вишно. Послушайте, как одна доля меняет «я» на «мы». Learn Laiu through sound, handwriting and stories.">
<meta property="og:type" content="website">
<meta property="og:site_name" content="Laiu">
<meta property="og:title" content="Laiu · От «я» до «мы» · One beat from I to we">
<meta property="og:description" content="Услышь разницу и ответь Лие. Hear the difference and try a conversation with Lia.">
<meta property="og:url" content="https://landiunload.github.io/Laiu/">
<meta property="og:image" content="https://raw.githubusercontent.com/landiunload/Laiu/main/.github/art/laiu.png">
<meta property="og:image:width" content="1280">
<meta property="og:image:height" content="640">
<meta property="og:image:alt" content="Лия читает под луной · Lia reading by moonlight">
<meta name="twitter:card" content="summary_large_image">
"""


def home(content, data, clips=None):
    labels = {FOOTER: "Laiu by Vishno. All lessons work offline. Pronunciation examples use Kokoro neural speech. Laiu has no word stress."}
    links = []
    count = sum(row[1] != "Краткая запись" for row in data["words"].values())
    forms = "форм"
    if not 11 <= count % 100 <= 14:
        if count % 10 == 1:
            forms = "форма"
        elif count % 10 in (2, 3, 4):
            forms = "формы"
    for path, title, en, description, english in SECTIONS:
        description = description.format(count=f"{count:,}".replace(",", " "), forms=forms)
        english = english.format(count=f"{count:,}")
        labels[title] = en
        labels[description] = english
        links.append(f'<a href="{path}"><strong>{title}</strong>{description}</a>')
    links.append(f'</nav></main><footer><p>{FOOTER}</p></footer></body></html>')
    if clips is None:
        clips = recorded()
    # Two pronunciation examples should not block first use on the full course bank.
    samples = {line: clips[line] for line in ("и ки.", "ии ки.")}
    page = kit.home(content.count("<article "), len(data["keys"]), 100, 0,
                    navigation=("\n".join(links), labels), samples=samples)
    return page.replace("<title>", PREVIEW + "<title>", 1).encode()


READER = {
    "Проба чтения": ("Тренировка чтения", "Reading practice"),
    "Для этой пробы нужно зрительно сравнить образец с двумя вариантами записи.":
        ("Сравни образец с двумя вариантами записи.", "Compare the sample with two spellings."),
    "Не спеши. Сохраняй один язык, масштаб и размер окна до конца пробы.":
        ("До конца занятия сохраняй язык, масштаб и размер окна.",
         "Keep the language, zoom and window size the same until the end."),
    "Начать пробу": ("Начать занятие", "Start practice"),
    "Новая проба": ("Ещё раз", "Practise again"),
    "Для пробы нужен JavaScript. Файлы шрифтов должны лежать рядом со страницей.":
        ("Включи JavaScript для тренировки.", "Enable JavaScript to practise."),
    "По одной пробе нельзя выбрать самый удобный шрифт. Время включает сравнение вариантов и нажатие. Прерванные задания исключены.":
        ("Время включает сравнение и нажатие. Прерванные задания исключены.",
         "Time includes comparing and selecting an answer. Interrupted items are excluded."),
}
MAP_HELP = {
    "Вставьте первую строку": (
        "Нажмите «Показать текущий JSON». Скопируйте текст, чтобы сохранить карту, или вставьте его и нажмите «Открыть граф». Корень идёт последним. Положение вершин на листе не сохраняется.",
        "Select “Show current JSON”. Copy the text to keep the map, or paste it and open the graph. The root comes last. Node positions are not saved."),
    "Многоточие в чтении": (
        "Многоточие отмечает скрытую часть, его не произносят. Сокращай повтор только при совпадении ролей и общей цели. Раннее «лэ» связывает два отношения одним моментом. Сам по себе союз «на» этого не делает.",
        "Skip the ellipsis when speaking. Drop a repetition only when the roles and target match. Early “le” gives two attitudes a shared instant. The conjunction “na” alone does not."),
}


def lettering(files):
    for family in kit.lettering.FACES:
        files["Письмо/" + kit.lettering.filename(family)] = kit.lettering.content(family)
    for name in ("Имена.js", "Имена.svg", "reading_trial.js", "expr-gallery.js", "expr-reader.js", "expr-board.js"):
        files["Письмо/" + name] = kit.public_file("Письмо/" + name)
    if files["Письмо/expr-gallery.js"] != kit.expr_graph.render().encode():
        raise ValueError('Update the thought maps')
    for name in ("Имена", "Мысль", "Чтение"):
        path = "Письмо/" + name + ".html"
        page = interface.read(path).replace('<html ', '<html data-home="../index.html" ', 1)
        if name == 'Мысль':
            page = page.replace("Laiu · EXPR · Эксперимент", "Laiu 1.0")
            for start, (ru, _) in MAP_HELP.items():
                page, count = re.subn(f"<p>{start}.*?</p>", f"<p>{ru}</p>", page)
                if count != 1:
                    raise ValueError(start)
            page = page.replace("connect-src 'none'", "media-src data:; connect-src 'none'")
            page = page.replace('</head>', '<script defer src="../Звучание/course.js"></script>'
                                '<script defer src="../voice.js"></script></head>')
            page = page.replace('<p class="muted" id="cost">', '<div id="narration"></div><p class="muted" id="cost">')
        if name == 'Чтение':
            for old, (ru, _) in READER.items():
                if page.count(old) != 1:
                    raise ValueError(old)
                page = page.replace(old, ru)
            page = page.replace('<html ', '<html data-narrow ', 1).replace('max="16"', 'max="12"')
            page = re.sub(r"@font-face\{font-family:Hand;.*?\}", "", page)
            page = re.sub(r"<p>В пробе 16 фраз.*?</p>", "<p>Прочитай 12 фраз в трёх начертаниях Narrow. Результаты появятся в конце.</p>", page)
            page = re.sub(r"<p>Bloom, Flow и Mono.*?</p>", "", page)
        files[path] = page.encode()
    prefix = 'window.laiuEnglish = '
    def terms(text):
        return json.loads(text.strip().removeprefix(prefix).removesuffix(';'))
    labels = terms(files["Письмо/en.js"].decode())
    other = terms(interface.read("Письмо/en.js"))
    keys = list(other)
    for first, last in (("Карта мысли · Laiu", "Для показа графа включите JavaScript."),
                        ("Чтение · Laiu", "К набору фраз"), ("Свой граф", "ветвь {0} скрыта")):
        for key in keys[keys.index(first):keys.index(last)+1]:
            if key in READER or key.startswith(tuple(MAP_HELP)):
                continue
            if not any(w in key for w in ("Эксперимент", "Hand", "16 фраз")):
                labels[key] = other[key]
    labels.update((ru, en) for ru, en in (READER | MAP_HELP).values())
    labels.update({k: v for k, v in other.items() if k.startswith('Если ведущий дал номер')})
    labels.update({
        "Прочитай 12 фраз в трёх начертаниях Narrow. Результаты появятся в конце.":
            "Read 12 phrases in three Narrow typefaces. Results appear at the end.",
        "Проверь, что все три шрифта лежат рядом со страницей.":
            "Check that all three fonts are in the same folder as this page.",
        "Фраза {0} из 12": "Phrase {0} of 12",
        "Набор {0} · выполнено без прерываний {1} из 12.": "Set {0} · {1} of 12 completed without interruption.",
    })
    files["Письмо/en.js"] = (prefix + json.dumps(labels, ensure_ascii=False) + ";\n").encode()


def build():
    import core_ear
    files = core_input.files()
    lettering(files)
    for name in ("laiu.css", "laiu.js", "voice.js"):
        files[name] = kit.public_file(name)
    for name in kit.STATIC['Атлас'].split():
        path = "Атлас/" + name
        files[path] = kit.public_file(path)
    link = '<a href="../index.html" id="kitHome"><span id="kitTitle">Все разделы</span></a>'
    page = files["Атлас/index.html"].decode().replace('<script src="standard.js"></script>', '')
    files['Атлас/index.html'] = page.replace('<div class="search">', link + '<div class="search">', 1).encode()
    files['Атлас/data.js'] = standard.atlas()
    if interface.read("Атлас/standard.js") != standard.atlas_extension():
        raise ValueError("Update the direct Atlas with python checks/standard.py")
    clips = recorded()
    files.update(audio(clips))
    content, data = study.build(core=True)
    files["index.html"] = home(content, data, clips)
    del clips
    files["Тетрадь.html"] = study.render(content, data, kit=True, core=True).encode()
    files["Справочник.html"] = grammar_reference.render(kit=True, core=True).encode()
    files["Смысл.html"] = core_guide.render().encode()
    files["Краткость.html"] = concise.render().encode()
    files["Неделя.html"] = week.render().encode()
    files["Лия.html"] = lia.render().encode()
    files["Слух.html"] = core_ear.render().encode()
    reader = kit.pud_handout
    files["Пересказ.html"] = reader.render(reader.current(), kit=True, core=True).encode()
    files["Книга.html"] = book.render().encode()
    for path in files:
        if path.endswith('.html'):
            files[path] = re.sub(rb'[ \t]+(?=\n)', b'', files[path])
    kit.verify_links(files, required=REQUIRED)
    return kit.finalize(files, version="1.0.0")


def publish(files, root=standard.ROOT / 'docs'):
    """Only materialise the public course. Never replace unrecognised files."""
    if root.is_symlink() or root.resolve() != root.absolute():
        raise ValueError('Expected a regular directory')
    before = {}
    if root.exists():
        manifest = root / kit.MANIFEST
        if not manifest.is_file() or manifest.is_symlink():
            raise ValueError('No previous manifest')
        before = json.loads(manifest.read_bytes())['sha256']
        present = {p.relative_to(root).as_posix() for p in root.rglob('*') if not p.is_dir()}
        if present != (set(before) | {kit.MANIFEST}) or present - files.keys():
            raise ValueError('Review the list of files before updating the site')
        for path in root.rglob('*'):
            if path.resolve() != path or path.is_symlink():
                raise ValueError(path)
            name = path.relative_to(root).as_posix()
            if name in before and kit.sha256(path.read_bytes()).hexdigest() != before[name]:
                raise ValueError(f'Local change to {name}')
    for name, value in files.items():
        dest = root / name
        if dest.resolve() != dest or not dest.resolve().is_relative_to(root):
            raise ValueError(name)
        if not dest.exists() or dest.read_bytes() != value:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(value)
    kit.verify_folder(root, files)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--list", action="store_true")
    mode.add_argument("--site", action="store_true", help="refresh the tracked docs/ site")
    mode.add_argument("--folder", type=Path)
    mode.add_argument("--check-dir", type=Path)
    args = cli.parse_args()
    if args.list:
        print(json.dumps({'extra': sorted(set.union(*materials().values()) - recorded().keys())}, ensure_ascii=False))
        return
    files = build()
    if args.site:
        publish(files)
    if args.folder:
        kit.write_folder(args.folder, files)
    if args.check_dir:
        kit.verify_folder(args.check_dir, files)
    print("Laiu 1.0 ·", json.loads(files[kit.MANIFEST])["edition"], "·", len(files), "files")


if __name__ == '__main__':
    main()
