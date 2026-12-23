"""5б. Count a fixed, sourced sample. No general syllabifier or semantic score."""
import argparse
import hashlib
from itertools import product
import re
from statistics import median
import unicodedata

from expression_persons import _profile, normalize_word, person_word
from sense_frequency import ROOT, VOWELS, inventory

SOURCE = ROOT / "Корпус" / "Сравнение языков.md"
LANGUAGES = ("Laiu", "Lojban", "Toki Pona", "English", "Русский")
MOODS = ("FAC", "SUB", "ASM", "SPC", "COU", "HYP")
PROMPT = "Это разговор двоих. Речь о настоящем."
WALK = "Тема — прогулка вдвоём, я и она."
REQUEST = "Повтори, пожалуйста."


def rows(text, codes, size):
    """Coded markdown rows are the single source of the stimuli."""
    result = []
    for line in text.splitlines():
        if line.startswith("| ") and line.split("|")[1].strip() in codes:
            cells = [c.strip() for c in line.split("|")]
            if (len(cells) != size + 3 or cells[-1] or len(result) >= len(codes)
                    or cells[1] != codes[len(result)]):
                raise ValueError(f"Порядок или состав строк · {line}")
            values = []
            for item in cells[2:-1]:
                if (not re.fullmatch(r"`[^`]+`", item) or not item.isprintable()
                        or len(item) > 400 or not unicodedata.is_normalized("NFC", item)):
                    raise ValueError(f"Проверьте формулировку · {item}")
                values.append(item[1:-1])
            result.append(tuple(values))
    if len(result) != len(codes):
        raise ValueError("Неполная серия")
    return result


def letters(form):
    return sum(c.isalpha() for c in form)


def signs(form):
    return sum(not c.isspace() for c in form)


def syllables(lang, form):
    # Only for the three common sentences and the Russian prompts.
    text = form.lower()
    if lang == "English":
        if not set(text.split()) <= {"i", "love", "you", "want", "to", "sleep", "see"}:
            raise ValueError(form)
        return len(text.split())  # all seven words in these readings have one syllable
    if lang == "Русский":
        return sum(c in "аоэеиыуюяё" for c in text)
    if lang == "Laiu":
        return sum(c in VOWELS for w in text.split() for c in _profile(w))
    if lang not in ("Lojban", "Toki Pona"):
        raise ValueError("Нет проверенного слогоделения")
    if lang == "Lojban":
        text = text.replace(".au ", "a ")
    return sum(c in "aeiou" for c in text)


def series(text):
    basic = rows(text, ("A1", "A2", "A3"), len(LANGUAGES))
    walk = rows(text, MOODS, 2)
    stock = inventory()
    for form in [row[0] for row in basic] + [row[1] for row in walk]:
        if (not re.fullmatch(r"[аиоуэпбтквсмнрл]+(?:[.,]? [аиоуэпбтквсмнрл]+)*[.]?", form)
                or set(re.findall(r"[а-я]+", form)) - stock.keys()):
            raise ValueError(f"Вне Атласа · {form}")
    data = dict(zip(LANGUAGES, zip(*basic), strict=True))
    data["New Ithkuil"], data["Laiu-N"] = zip(*walk)
    return data


def summaries(data):
    for lang in LANGUAGES:
        forms = data[lang]
        counts = [syllables(lang, form) for form in forms]
        fields = [lang, ", ".join(map(str, counts)), str(sum(counts)),
                  f"{median(counts)} · {min(counts)}–{max(counts)}",
                  str(sum(map(letters, forms))), str(sum(map(signs, forms)))]
        yield "| " + " | ".join(fields) + " |"


def variants(data):
    """Keep the original face/number domain explicit. No claim about likely mishearings."""
    stock = inventory()
    result = []
    for form in data["Laiu"]:
        domains = [{"и": ("и", "ии"), "а": ("а", "аа", "ааа")}.get(w, (w,))
                   for w in form.split()]
        for ordinary in product(*domains):
            clear = tuple(person_word(w, loss=True) if len(d) > 1 else w
                          for w, d in zip(ordinary, domains, strict=True))
            if (not set(ordinary + clear) <= stock.keys()
                    or tuple(map(normalize_word, clear)) != ordinary):
                raise ValueError("Нарушена подстановка участника")
            result.append((" ".join(ordinary), " ".join(clear)))
    return result


def blind(forms):
    items = sorted((hashlib.sha256(s.encode()).hexdigest()[:12], s) for s in forms)
    if len({code for code, _ in items}) != len(items):
        raise ValueError("Повтор стимула или кода")
    yield "code\tform\treading"
    for code, form in items:
        yield f"{code}\t{form}\t"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blind", choices=(*LANGUAGES, "New Ithkuil", "Laiu-N"))
    args = parser.parse_args()
    text = SOURCE.read_text(encoding="utf-8-sig")
    data = series(text)
    if args.blind:
        print(*blind(data[args.blind]), sep="\n")
        return
    for line in summaries(data):
        if line not in text.splitlines():
            raise ValueError(f"Обновите сводку · {line}")
        print(line)
    for code, a, b in zip(MOODS, data["New Ithkuil"], data["Laiu-N"], strict=True):
        print(code, "знаки", signs(a), signs(b), "гласные доли Laiu", sum(c in VOWELS for c in b))
    for prompt in (PROMPT, WALK, REQUEST):
        print(prompt, "Слоги", syllables("Русский", prompt), "знаки", signs(prompt))
    for mode, forms in zip(("обычные", "ясные"), zip(*variants(data)), strict=True):
        print(mode, len(forms), len(set(map(_profile, forms))),
              "доли", sum(c in VOWELS for f in forms for c in f), "буквы", sum(map(letters, forms)))


if __name__ == "__main__":
    main()
