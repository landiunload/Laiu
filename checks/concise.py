"""Bilingual practice with verified alternatives for speech and writing."""
from html import escape
import json
import re

import compact_speech
import interface
import length_comparison
import lettering
import standard


def examples():
    source = (standard.ROOT / 'Корпус/Краткая речь.md').read_text(encoding="utf-8")
    rows = re.findall(r"^\| `([^`]+\.)` \| `([^`]+\.)` \| ([^|]+) \| ([^|]+) \|$", source, re.M)
    if len(rows) != 5:
        raise ValueError("Check the spoken examples")
    for full, short, *_ in rows:
        if compact_speech.shorten(full) != short or compact_speech.expand(short) != full:
            raise ValueError(short)
    return rows


def render():
    labels = {}

    def local(ru, en):
        if labels.setdefault(ru, en) != en:
            raise ValueError(ru)
        return escape(ru)

    rows = []
    for index, (full, short, ru, en) in enumerate(examples(), 1):
        a, b = [compact_speech.profile(s).beats for s in (full, short)]
        def spoken(s):
            return f'<span class="talk"><span class="form" data-utterance="{escape(s)}">{escape(s)}</span></span>'

        rows.append(f"""<article>
<div class="cap">0{index} <span>{local('Гласные доли', 'Vowel beats')}</span> <b>{a} → {b}</b></div>
<h3>{local(ru, en)}</h3>
<div class="pair"><div><small>{local('Полностью', 'In full')}</small>{spoken(full)}</div>
<div class="short"><small>{local('Кратко', 'Short form')}</small>{spoken(short)}
<div class="native" aria-hidden="true">{escape(short)}</div></div></div></article>""")
    template = interface.read("checks/concise.html")
    page = re.sub(r"\{\{([^{}|]+)\|([^{}|]+)\}\}", lambda m: local(*m.groups()), template)
    fields = {
        'SPEECH': interface.read('checks/compact_speech.js'),
        'RULES': json.dumps(dict(clear=compact_speech.CLEAR, verbs=compact_speech.VERBS,
                                 nouns=compact_speech.NOUNS, times=compact_speech.TIMES), ensure_ascii=False),
        'ROWS': '\n'.join(rows), 'FONT': lettering.css(folder="Письмо/"),
        'SELECT': lettering.selector().replace('value="FlowNarrow"', 'value="FlowNarrow" selected'),
        'PLACES': json.dumps(length_comparison.places(), ensure_ascii=False),
        'CODEC': interface.read('checks/numerals.js'),
    }
    page = re.sub(r"__(\w+)__", lambda m: fields[m[1]], page)
    return interface.screen(page, "standard", kit=True, core=True, english_override=labels)
