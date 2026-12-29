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


def everyday():
    return _entries("everyday.tsv")


def practical():
    return _entries("practical.tsv")


def friendly():
    return _entries("friendly.tsv")


def company():
    return _entries("company.tsv")


def moments():
    return _entries("moments.tsv")


def living():
    return _entries("living.tsv")


def daily():
    return _entries("daily.tsv")


def scenes():
    return _entries("scenes.tsv")


def together():
    return _entries("together.tsv")


def discovery():
    return _entries("discovery.tsv")


def kindness():
    return _entries("kindness.tsv")


def cozy():
    return _entries('cozy.tsv')


def cuddly():
    return _entries('cuddly.tsv')


def picnic():
    return _entries('picnic.tsv')


def nest():
    return _entries('nest.tsv')


def stroll():
    return _entries('stroll.tsv')


def petal():
    return _entries('petal.tsv')


def mochi():
    return _entries('mochi.tsv')


def orchard():
    return _entries('orchard.tsv')


def lantern():
    return _entries('lantern.tsv')


def bloom():
    return _entries('bloom.tsv')


def ripple():
    return _entries('ripple.tsv')


def meadow():
    return _entries('meadow.tsv')


def nearby():
    return _entries('nearby.tsv')


def _entries(name):
    header, *rows = (ROOT / 'Корпус' / name).read_text(encoding='utf-8').splitlines()
    if header.split('\t') != ['form', 'group', 'ru', 'en', 'base']:
        raise ValueError('Check everyday vocabulary columns')
    result = {}
    for row in rows:
        word, group, ru, en, base = row.split('\t')
        if (word in result or not re.fullmatch('[аэиоупбтквсмнрл]+', word)
                or group not in {*GROUPS, 'Частицы'} or re.search('[А-яЁё]', en)
                or not all(field and field.strip() == field for field in (ru, en, base))
                or (base == '—') != (group != 'Производные')):
            raise ValueError(row)
        result[word] = (group, ru, en, '' if base == '—' else base)
    return result


STRONG = 'Бранные междометия'
LEVELS = {
    'mild': ('Мягкая брань', 'Mild expletive'),
    'rough': ('Грубая речь', 'Rude language'),
    'taboo': ('Мат', 'Strong profanity'),
}


def expletives():
    path = ROOT / 'Корпус/strong.tsv'
    header, *rows = path.read_text(encoding='utf-8').splitlines()
    if header != 'form\tru\ten\tlevel\tact':
        raise ValueError('Check ' + path.name)
    result = {}
    for line in rows:
        word, ru, en, level, act = line.split('\t')
        if (word in result or not re.fullmatch('[аэиоупбтквсмнрл]+', word)
                or level not in LEVELS or not re.fullmatch('[a-z_]+', act)
                or not ru or not en or re.search('[А-яЁё]', en)):
            raise ValueError(line)
        result[word] = (ru, en, level, act)
    return result


def vocabulary(*, extended=True, practical=True, friendly=True, company=True,
               moments=True, living=True, daily=True, scenes=True, together=True, discovery=True, kindness=True, strong=True, cozy=True, cuddly=True, nearby=True, picnic=True, meadow=True, ripple=True, bloom=True, lantern=True, orchard=True, mochi=True,
               nest=True, petal=True, stroll=True):
    meanings = additions() | additions(precise=True)
    words = {w: (group, *meanings[w]) for group, forms in (*GROUPS.items(), *PRECISE.items())
             for w in forms.split()}

    def extend(name):
        more = _entries(name)
        if more.keys() & words.keys():
            raise ValueError('Duplicate dictionary entry')
        words.update(more)

    # Each course slice is a prefix. Later entries may depend on earlier roots.
    for enabled, name in ((extended, 'everyday.tsv'), (practical, 'practical.tsv'),
                          (friendly, 'friendly.tsv'), (company, 'company.tsv'),
                          (moments, 'moments.tsv'), (living, 'living.tsv'),
                          (daily, 'daily.tsv'), (scenes, 'scenes.tsv'), (together, 'together.tsv'),
                          (discovery, 'discovery.tsv'), (kindness, 'kindness.tsv')):
        if not enabled:
            return words
        extend(name)
    # The register is optional even with the whole everyday vocabulary.
    if strong:
        for word, (ru, en, level, _) in expletives().items():
            if word in words:
                raise ValueError('Duplicate dictionary entry ' + word)
            ru_level, en_level = LEVELS[level]
            words[word] = (STRONG, f'{ru} · {ru_level}', f'{en} · {en_level}', '')
    for enabled, name in ((cozy, 'cozy.tsv'), (cuddly, 'cuddly.tsv'),
                          (nearby, 'nearby.tsv'), (picnic, 'picnic.tsv'),
                          (meadow, 'meadow.tsv'), (ripple, 'ripple.tsv'),
                          (bloom, 'bloom.tsv'), (lantern, 'lantern.tsv'),
                          (orchard, 'orchard.tsv'), (mochi, 'mochi.tsv'),
                          (nest, 'nest.tsv'), (petal, 'petal.tsv'), (stroll, 'stroll.tsv')):
        if not enabled:
            break
        extend(name)
    return words


def atlas(*, extended=True, practical=True, friendly=True, company=True,
          moments=True, living=True, daily=True, scenes=True, together=True, discovery=True, kindness=True, strong=True, cozy=True, cuddly=True, nearby=True, picnic=True, meadow=True, ripple=True, bloom=True, lantern=True, orchard=True, mochi=True,
          nest=True, petal=True, stroll=True):
    data = (ROOT / 'Атлас/data.js').read_text(encoding='utf-8-sig')
    prefix = 'window.LAIU = '
    d = json.loads(data.removeprefix(prefix).strip().removesuffix(';'))
    expanded = vocabulary(extended=extended, practical=practical, friendly=friendly,
                          company=company, moments=moments, living=living, daily=daily,
                          scenes=scenes, together=together, discovery=discovery, kindness=kindness, strong=strong, cozy=cozy, cuddly=cuddly, nearby=nearby, picnic=picnic, meadow=meadow, ripple=ripple, bloom=bloom, lantern=lantern, orchard=orchard, mochi=mochi,
                          nest=nest, petal=petal, stroll=stroll)
    lexical_only = expanded.keys() - vocabulary(extended=False).keys() if extended else set()
    interjections = expletives() if strong and any(x[0] == STRONG for x in expanded.values()) else {}
    if interjections:
        d['en'][STRONG] = 'Expletives'
    for word, (group, ru, en, base) in expanded.items():
        if word in d['words'] or word in d['en']:
            raise ValueError('Duplicate entry ' + word)
        theme = {'Глаголы': 'Движение и повседневные занятия',
                 'Существительные': 'Места, вещи и понятия'}.get(group, group)
        entry = dict(d=ru, group=group, theme=theme)
        if word in interjections:
            entry.update(register=interjections[word][2], act=interjections[word][3])
        if word in lexical_only:
            # Keep all words in seam tests. Only checked frames may infer a role.
            entry['lexicalOnly'] = True
        if base:
            if not word.startswith(base) or base not in d['words']:
                raise ValueError(word)
            entry.update(base=base, theme=d['words'][base]['theme'], derived=True)
            suffix = word[len(base):]
            if suffix in ('ам', 'ри', 'ум', 'ив', 'ал', 'у', 'ур', 'ас', 'эвэ'):
                entry.update(op='-' + suffix, parts=[base, '-' + suffix])
            else:
                entry.update(parts=[base, suffix])
        d['words'][word] = entry
        d['en'][word] = en
    return (prefix + json.dumps(d, ensure_ascii=False, separators=(',', ':')) + ';\n').encode()


def reading_scope(glossary, *, extended=True, practical=True, friendly=True, company=True,
                  moments=True, living=True, daily=True, scenes=True, together=True, discovery=True, kindness=True, strong=True, cozy=True, cuddly=True, nearby=True, picnic=True, meadow=True, ripple=True, bloom=True, lantern=True, orchard=True, mochi=True,
                  nest=True, petal=True, stroll=True):
    """Distinguish an outside form from a different cue on a familiar spelling."""
    raw = atlas(extended=extended, practical=practical, friendly=friendly,
                company=company, moments=moments, living=living, daily=daily,
                scenes=scenes, together=together, discovery=discovery, kindness=kindness, strong=strong, cozy=cozy, cuddly=cuddly, nearby=nearby, picnic=picnic, meadow=meadow, ripple=ripple, bloom=bloom, lantern=lantern, orchard=orchard, mochi=mochi,
                nest=nest, petal=petal, stroll=stroll)
    words = json.loads(raw.decode().removeprefix('window.LAIU = ').strip().removesuffix(';'))['words']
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
    keys = vocabulary().keys()
    output = []
    for field in ('words', 'en'):
        values = {w: v for w, v in atlas_data[field].items() if w in keys or w == STRONG}
        output.append(f'Object.assign(window.LAIU.{field}, {json.dumps(values, ensure_ascii=False)});')
    words = pronunciation.read_bank('words')
    clips = pronunciation.read_bank('trials')
    clips.update(pronunciation.read_bank('extra', (ROOT / 'Звучание/extra.js').read_text(encoding='utf-8')))
    sounds = {w: clips[w] for w in sorted(keys - words.keys())}
    output.append(pronunciation.PREFIX + json.dumps(sounds, ensure_ascii=False) + ');')
    return '\n'.join(output) + '\n'


if __name__ == '__main__':
    (ROOT / 'Атлас/standard.js').write_text(atlas_extension(), encoding='utf-8')
