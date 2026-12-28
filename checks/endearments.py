"""Regular affectionate forms, separate from the dictionary entries."""
import json

import standard

NOMINAL = frozenset(('-ур','-ас','-ив','-ри','-ум','-эвэ','-ал'))


def names():
    lexicon = json.loads(standard.atlas().decode().removeprefix('window.LAIU = ').strip().removesuffix(';'))
    words = lexicon['words']
    result = {}
    for stem, entry in words.items():
        if entry['group'] != 'Существительные' and entry.get('op') not in NOMINAL:
            continue
        form = stem + ('лун' if stem[-1] in 'аиоуэ' else 'ун')
        if form in result or (form in words and
                              (words[form].get('base') != stem or words[form].get('op') != '-ун')):
            raise ValueError(f'Conflicting term of affection: {form}')
        result[form] = (stem, entry['d'], lexicon['en'][stem])
    return result
