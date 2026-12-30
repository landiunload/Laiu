"""Build the same local-only screen and language controls for standalone pages."""
import json

import pronunciation
from offline import ROOT


def read(name):
    return (ROOT / name).read_text(encoding="utf-8-sig")


def english(section):
    return json.loads(read(f"checks/{section}.en.json"))


def atlas():
    source = read("Атлас/data.js")
    data = json.JSONDecoder().raw_decode(source.split("window.LAIU = ", 1)[1])[0]
    terms = {"домен л+и": "л+и domain", "Фоносемантика#Домен силы": "Sound imagery · power"}
    for form, item in data["words"].items():
        terms[item["d"]] = data["en"][form]
        terms[item["group"]] = data["en"][item["group"]]
        if item.get("detailEn"):
            terms[item["detail"]] = item["detailEn"]
    return terms


def hints(words):
    vocabulary = atlas() | english("terms")
    return {text: " / ".join(vocabulary[part] for part in text.split(" / "))
            for text in words.values()}


def lexicon():
    return atlas() | english("terms") | english("usage")


def audio_scripts(section, external, samples=None):
    if samples is not None:
        if section != "home" or not external:
            raise ValueError("Inline samples belong to the start page")
        data = json.dumps(samples, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        return ("<script>" + pronunciation.PREFIX + data.replace("<", r"\u003c") +
                ');</script><script defer src="voice.js"></script>')
    groups = {"home": ("course",), "standard": ("words", "course"), "study": ("words", "course"),
              "grammar_reference": ("course", "words"), "trial_lexicon": ("words", "course", "trials")}
    if section not in groups:
        return ""
    paths = [pronunciation.BANKS[key] for key in groups[section]] + ["voice.js"]
    if external:
        return "".join(f'<script defer src="{path}"></script>' for path in paths)
    return "".join(f"<script>{read(path)}</script>" for path in paths)


def screen(page, section, *, kit=False, vocabulary=None, core=False, english_override=None, samples=None):
    """Keep vocabulary scoped to this task. Blind pages must not contain answers."""
    markup = f'lang="ru" data-reader="{section}"'
    if kit:
        markup += ' data-home="index.html"'
    page = page.replace('lang="ru"', markup, 1)
    if core and english_override is None:
        raise ValueError(f"Проверьте переводы учебного раздела {section}")
    glossary = english(section) if english_override is None else english_override
    dictionary = {**(vocabulary or {}), **glossary}
    payload = json.dumps(dictionary, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    script = "window.laiuEnglish=" + payload.replace("<", r"\u003c") + ";\n" + read("laiu.js")
    style = read("laiu.css")
    # Production embeds only clips in the selected vocabulary. Never insert an
    # entire research bank into an otherwise self-contained core document.
    audio = audio_scripts(section, core or kit or section == "home", samples)
    if audio:
        scripts = "'self' 'unsafe-inline'" if kit or core else "'unsafe-inline'"
        page = page.replace("script-src 'unsafe-inline';", f"script-src {scripts}; media-src data:;", 1)
    return page.replace("</style>", f"\n{style}</style>\n<script>{script}</script>{audio}", 1)
