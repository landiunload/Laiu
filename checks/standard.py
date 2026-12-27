"""Laiu 1.0 conversation vocabulary and accepted frames."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'Стандарт Laiu.md'
GROUPS = {
    'Глаголы': 'тун пум вэл',
    'Прилагательные': 'вэн',
    'Этикет': 'малэ',
    'Существительные': 'мэми мэра пур тум',
    'Производные': 'мэмиам тумло тумлэ тумлу',
    'Предлоги': 'лав нэн лан рэв лэм',
    'Другие наречия': 'мэс',
}
PRECISE = {
    'Глаголы': 'нэпо вэри рувэ лэром тэпо мэти',
    'Существительные': 'тэсу тэпу тэвин',
    'Предлоги': 'лэмэ',
}
FRAMES = {
    'эмас эн пар эла нар?', 'эмас эн ариам а пи?', 'эмир мил эмир?',
    'и мит мэра куа а лэм ну эм?', 'арун, ал мэмиам куа а!', 'ал мэмиам куа а!',
}


def additions(*, precise=False):
    rows = re.findall(r'^\| `([а-я]+)` \| ([^|\n]+) \| ([^|\n]+) \| ([а-я]+|—) \|$',
                      SOURCE.read_text(encoding='utf-8').split('## Точные описания')[int(precise)], re.M)
    result = {word: (ru, en, '' if base == '—' else base) for word, ru, en, base in rows}
    expected = {w for ws in (PRECISE if precise else GROUPS).values() for w in ws.split()}
    if len(rows) != len(result) or result.keys() != expected:
        raise ValueError('Check the conversation glossary in ' + SOURCE.name)
    return result


def atlas():
    data = (ROOT / 'Атлас/data.js').read_text(encoding='utf-8-sig')
    prefix = 'window.LAIU = '
    d = json.loads(data.removeprefix(prefix).strip().removesuffix(';'))
    glossary = additions() | additions(precise=True)
    for group, words in (*GROUPS.items(), *PRECISE.items()):
        for word in words.split():
            if word in d['words'] or word in d['en']:
                raise ValueError('Duplicate entry ' + word)
            ru, en, base = glossary[word]
            theme = {'Глаголы': 'Движение и повседневные занятия',
                     'Существительные': 'Места, вещи и понятия'}.get(group, group)
            entry = dict(d=ru, group=group, theme=theme)
            if base:
                if not word.startswith(base) or base not in d['words']:
                    raise ValueError(word)
                entry.update(base=base, theme=d['words'][base]['theme'], derived=True)
                if word == 'мэмиам':
                    entry.update(op='-ам', parts=[base, '-ам'])
                else:
                    entry.update(parts=[base, word[len(base):]])
            d['words'][word] = entry
            d['en'][word] = en
    return (prefix + json.dumps(d, ensure_ascii=False, separators=(',', ':')) + ';\n').encode()


def reading_scope(glossary):
    """Distinguish an outside form from a different cue on a familiar spelling."""
    words = json.loads(atlas().decode().removeprefix('window.LAIU = ').strip().removesuffix(';'))['words']
    return {word: ('local' if word not in words else
                   'standard' if words[word]['d'] == hint else 'context')
            for word, hint in glossary.items()}


def check_dialogues(pairs):
    glossary = additions()
    used, frames = set(), set()
    for pair in pairs:
        for text, rule in zip((pair.a, pair.b), pair.permits, strict=True):
            words = set(re.findall('[а-я]+', text)) & glossary.keys()
            needs_frame = text in FRAMES
            if (set(rule.split()) - {'—', '+'}) != words or ('+' in rule) != needs_frame:
                raise ValueError((pair.number, text, rule))
            used.update(words)
            if needs_frame:
                frames.add(text)
    if len(pairs) != 100 or frames != FRAMES or used != glossary.keys() - {'тум', 'тумло', 'мэми'}:
        raise ValueError('Conversation coverage changed')


def atlas_extension():
    """Only direct Atlas uses an overlay. The portable app carries a single dictionary."""
    import pronunciation
    atlas_data = json.loads(atlas().decode().removeprefix('window.LAIU = ').strip().removesuffix(';'))
    keys = additions().keys() | additions(precise=True).keys()
    output = []
    for field in ('words', 'en'):
        values = {w: v for w, v in atlas_data[field].items() if w in keys}
        output.append(f'Object.assign(window.LAIU.{field}, {json.dumps(values, ensure_ascii=False)});')
    words = pronunciation.read_bank('words')
    clips = pronunciation.read_bank('trials')
    clips.update(pronunciation.read_bank('extra', (ROOT / 'Звучание/extra.js').read_text(encoding='utf-8')))
    sounds = {w: clips[w] for w in sorted(keys - words.keys())}
    output.append(pronunciation.PREFIX + json.dumps(sounds, ensure_ascii=False) + ');')
    return '\n'.join(output) + '\n'


if __name__ == '__main__':
    (ROOT / 'Атлас/standard.js').write_text(atlas_extension(), encoding='utf-8')
