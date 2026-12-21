"""Reproduce the EXPR listening cards and structural loss probes."""
import itertools
import json
from pathlib import Path
import re

from expression import JOINT, NAMES, costs, graph, parse, say, unfold

# Each foil changes a specific interpretation. Some are intentionally shorter.
CARDS = (
    ("и лэ мэу на нэм тэ а роки лу эт",
     "и мэу лэ тэ а роки лу эт на и нэм лэ тэ а ли роки лу эт"),
    ("и мэло тэ то лури ри лэ ри эт",
     "и мэло тэ то лури ри ло ри эт"),
    ("и мэло тэ тэсу и ло лэмэ а эт",
     "и мэло тэ тэсу а ло лэмэ и эт"),
    ("и тим тэ ли нэпо эт эна и рис рис тэ нэпо эт",
     "и ли тим тэ нэпо эт эна и рис рис тэ нэпо эт"),
    ("и ми тэ и ми тэ и вэри нал тэпу эн тэ и вэри ло эт эт эт",
     "и ми ми тэ и вэри нал тэпу эн тэ и вэри ло эт эт"),
    ("и ми тэ и рувэ роум си то тэвин на и лэром то тэвин эт",
     "и ми тэ и рувэ то тэвин на и лэром роум си то тэвин эт"),
    ("и мэти эн лу тэ и мэло лэ тэ то лури ри лэ ри эт эт",
     "и мэти эн лэ тэ и мэло лу тэ то лури ри лэ ри эт эт"),
    ("мэн о тэ у тэпо ааму тэ а но ло эт эт",
     "мэн у тэ о тэпо ааму тэ а но ло эт эт"),
    ("о нэм ло ааму тэ а ки лу эт на о нэм лэ ооу тэ а ки лу эт",
     "о нэм ло ооу тэ а ки лу эт на о нэм лэ ааму тэ а ки лу эт"),
    ("у ру лу нал сиу эн тэ о ки ло эт",
     "у ру лу нал тэпу эн тэ о ки ло эт"),
)

PROBES = ("вэри", "нэпо", "рувэ", "лэром", "тэвин", "тэпо", "тэсу", "тэпу",
          "лэмэ", "мэти", *NAMES)


def flat(text):
    return re.sub(r"([аиуоэ])\1+", r"\1", text.replace(" ", ""))


def dictionary_cuts():
    file = Path(__file__).resolve().parents[1] / "Атлас" / "data.js"
    raw = file.read_text(encoding="utf-8").split("=", 1)[1]
    lexicon = json.loads(raw.strip().rstrip(";"))["words"]
    known = {flat(w) for w in lexicon}

    def split(word):
        if not word:
            yield ()
        for i in range(1, len(word) + 1):
            if word[:i] in known:
                for tail in split(word[i:]):
                    yield (word[:i], *tail)

    return len(known), {w: list(split(flat(w))) for w in PROBES}


def deletions(text):
    original = parse(text)
    tokens = text.split()
    for i, token in enumerate(tokens):
        try:
            changed = parse(" ".join(tokens[:i] + tokens[i + 1:]))
        except ValueError:
            continue
        if changed != original:
            yield i + 1, token


def sweep():
    seen = {}
    totals = [0] * 4
    for actor, (x, y), action, time, neg in itertools.product(
            ("и", "о", "у", "а"), itertools.permutations(JOINT, 2),
            ("но", "ру", "ки", "роки"), ("ло", "лэ", "лу"), ("", "ли ")):
        child = f"тэ а {neg}{action} {time} эт"
        short = f"{actor} лэ {x} на {y} {child}"
        full = f"лэлэ {actor} {x} лэ {child} на {actor} {y} лэ {child}"
        root = parse(full)
        if parse(short) != root or say(root, True) != short or unfold(graph(root)) != root:
            raise ValueError(short)
        seen.setdefault(flat(short), []).append(short)
        totals = [a + b for a, b in zip(totals, (*costs(full), *costs(short)))]
    return totals, sum(map(len, seen.values())), [v for v in seen.values() if len(v) > 1]


if __name__ == "__main__":
    print("Словарь", dictionary_cuts())
    print("Полная и краткая, число пар, совпадения", sweep())
    for i, (text, foil) in enumerate(CARDS, 1):
        print(i, costs(text), costs(foil), len(graph(parse(text))), list(deletions(text)), text)
    print("Полная 1", costs(say(parse(CARDS[0][0]))), list(deletions(say(parse(CARDS[0][0])))))
