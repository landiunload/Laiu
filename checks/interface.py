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


def audio_scripts(section, external):
    groups = {"home": ("course",), "study": ("words", "course"),
              "grammar_reference": ("course", "words"), "trial_lexicon": ("words", "course", "trials")}
    if section not in groups:
        return ""
    paths = [pronunciation.BANKS[key] for key in groups[section]] + ["voice.js"]
    if external:
        return "".join(f'<script defer src="{path}"></script>' for path in paths)
    return "".join(f"<script>{read(path)}</script>" for path in paths)


def screen(page, section, *, kit=False, vocabulary=None):
    """Keep vocabulary scoped to this task. Blind pages must not contain answers."""
    markup = f'lang="ru" data-reader="{section}"'
    if kit:
        markup += ' data-home="index.html"'
    page = page.replace('lang="ru"', markup, 1)
    dictionary = {**(vocabulary or {}), **english(section)}
    payload = json.dumps(dictionary, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    script = "window.laiuEnglish=" + payload.replace("<", r"\u003c") + ";\n" + read("laiu.js")
    style = read("laiu.css")
    audio = audio_scripts(section, kit or section == "home")
    if audio:
        scripts = "'self' 'unsafe-inline'" if kit else "'unsafe-inline'"
        page = page.replace("script-src 'unsafe-inline';", f"script-src {scripts}; media-src data:;", 1)
    return page.replace("</style>", f"\n{style}</style>\n<script>{script}</script>{audio}", 1)
