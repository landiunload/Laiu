"""Additional reading view. Compare the printed hints, never alter the source deck."""
from collections import Counter
import json

import interface
import standard


# Course RU / PUD RU / course EN / PUD EN. Recheck both before treating the
# last two descriptions as the same cue. No fuzzy matching or suffix removal.
_EQUIVALENT = {
    'лэм': ('на тему', 'на тему, о', 'about a topic', 'about, concerning'),
    'тумлэ': ('сегодня', 'сегодня (тум + лэ)', 'today', 'today (тум + лэ)'),
    'пум': ('помогать кому-то', 'помогать кому-либо', 'help someone', 'help someone'),
    'тэпу': ('способ действия', 'способ действия, метод',
             'way of doing something', 'method, way of doing something'),
}


def assess(words, scope, cards, notes):
    """Keep 97 strict prompts fixed independently of the simpler word list."""
    atlas = json.loads(standard.atlas().decode().removeprefix('window.LAIU = ').strip().removesuffix(';'))
    translations = interface.hints({w: row[1] for w, row in _EQUIVALENT.items()})
    ordinary = {}
    for form, (ru, cue, en, cue_en) in _EQUIVALENT.items():
        if (scope.get(form) != 'context' or words.get(form) != cue
                or atlas['words'][form]['d'] != ru or atlas['en'][form] != en
                or translations[cue] != cue_en):
            raise ValueError(f'Проверьте значение слова «{form}» в учебнике и в тексте')
        ordinary[form] = ru

    groups = Counter()
    solo = []
    remaining = glossary_free = note_free = 0
    for card in cards:
        key = card.digest[:16]
        extra = {w for w in card.words if scope[w] != 'standard'}
        if not extra:
            groups['same'] += 1
            if key in notes:
                solo.append(key)
        elif any(scope[w] == 'local' for w in extra):
            groups['outside'] += 1
        else:
            groups['different'] += 1
        needed = extra - ordinary.keys()
        remaining += len(needed)
        if not needed:
            glossary_free += 1
            note_free += key not in notes

    return dict(solo=sorted(solo), groups=dict(sorted(groups.items())), ordinary=ordinary,
                remaining=remaining, glossary_free=glossary_free, note_free=note_free)


def ordinary_english():
    return {ru: en for ru, _, en, _ in _EQUIVALENT.values()}


if __name__ == '__main__':
    import pud_handout
    report = pud_handout.reader_data(pud_handout.current(), practice=True)['independent']
    report['solo'] = len(report['solo'])
    print(json.dumps(report, ensure_ascii=False, indent=2))
