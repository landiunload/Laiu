"""Эксперимент. Лексические совпадения и стыки в PUD, без оценки понимания."""
import argparse
from collections import defaultdict
from itertools import product
import json
import re
import subprocess

from expression_persons import _profile
from expression_trial import PROBES, flat
from pud_laiu import PILOT_POSITIONS, ROOT, TOKEN, VOWELS, WORD, build, glossary, inventory, latest_reviews

PILOT_TERMS = 144  # Includes bases that only occur with affixes in the first 20 rows.


def vocabularies():
    """Atlas and the three finite trial sets of DialogueAudit, before PUD."""
    stock = inventory()
    suffixes = {d["op"][1:] for d in stock.values() if d.get("base") == "ки"}

    def verb(w):
        return {w} | {w + s + p for s in suffixes for p in ("", "ам")}

    def noun(w):
        return {w, w + "ам", w + ("лун" if w[-1] in VOWELS else "ун")}

    def adjective(w):
        degree = re.sub(r"[аэиоу]", lambda m: m[0] * 2, w, count=1)
        return {w, degree, w + "у", w + "ал", w + "алам"}

    talk = (ROOT / "Lean/Laiu/DialogueTrial.lean").read_text(encoding="utf-8-sig")

    def labels(start, end):
        block = talk.split("def " + start, 1)[1].split("def " + end, 1)[0]
        return re.findall(rf'"({WORD})"', block)

    trial = set(labels("standalone", "proposed"))
    trial.update("тум" + end for end in labels("Day.ending", "Day.word"))
    trial.update(adjective(*labels("trialAdjective", "standalone")))
    for w in labels("trialNouns", "trialVerbs"):
        trial.update(noun(w))
    for w in labels("Contact.word", "contacts"):
        trial.update(verb(w))
    doc = (ROOT / "Деривация.md").read_text(encoding="utf-8-sig")
    table = doc.split("### За столом", 1)[1].split("### ", 1)[0]
    meal = adjective("мэлэ")
    for line in table.splitlines():
        if line.startswith("| ") and "`" in line:
            meal.update(noun(line.split("|")[3].strip(" `")))
    care = noun("лэсу") | verb("вэма") | verb("сивэ")
    return {"Атлас": set(stock), "TALK": trial, "Стол": meal, "Врач": care,
            "EXPR": set(PROBES), "OWN": {"сул", "сулсии"}}


def spellable(w):
    # Phonology.hasSyllableShape and fitsRepeatMarks
    runs = re.split("[аэиоу]", w)
    return bool(re.fullmatch(WORD, w) and not re.search(r"(.)\1{3}", w) and len(runs) > 1
                and len(runs[0]) <= 1 and len(runs[-1]) <= 1 and all(len(r) <= 2 for r in runs))


def avoided():
    source = (ROOT / "Lean/Laiu/Phonology.lean").read_text(encoding="utf-8-sig")
    block = source.split("private def avoidedProfiles", 1)[1].split("def unwantedResemblance", 1)[0]
    return set(re.findall(rf'"({WORD})"', block))


def groups(form):
    """The input is a validated PUD row. Never connect across labels or punctuation."""
    run = []
    for token in TOKEN.findall(form):
        if token.isalpha():
            run.append(token)
        elif token != " " and run:
            yield run
            run = []
    if run:
        yield run


def neighbours(w, words):
    """One deletion, substitution or insertion in the original spelling."""
    variants = set()
    for i in range(len(w) + 1):
        left, right = w[:i], w[i:]
        variants.add(left + right[1:])
        for c in "аэиоупбтквсмнрл":
            variants.add(left + c + right)
            variants.add(left + c + right[1:])
    return (variants & words) - {w}


def index(words, norm):
    lex = defaultdict(list)
    for word in sorted(words):
        lex[norm(word)].append(word)
    return lex


def cuts(key, lex, loss):
    """All two-word cuts. A shared segment must leave both sides audible."""
    for i in range(1, len(key)):
        left = lex.get(key[:i], ())
        yield from product(left, lex.get(key[i:], ()))
        if loss and i >= 2:
            yield from product(left, lex.get(key[i-1:], ()))


def segmentation(key, lex, loss):
    """One witness with at least two words, including longer sequences."""
    # A one-sound final word cannot share its only segment. Preserve both
    # states at every boundary, even when a shorter path also gets there.
    paths = [{} for _ in range(len(key) + 1)]
    paths[0][False] = ()
    for start in range(len(key)):
        for share, path in paths[start].items():
            for stop in range(start + 1, len(key) + 1):
                if start == 0 and stop == len(key):
                    continue
                for shift in range(1 + share):
                    part = key[start-shift:stop]
                    if matches := lex.get(part):
                        tail = loss and len(part) > 1
                        new = (*path, matches[0])
                        old = paths[stop].get(tail)
                        if not old or len(new) < len(old):
                            paths[stop][tail] = new
    return min(paths[-1].values(), key=len, default=None)


def probe(terms, cards, pools, loss):
    norm = _profile if loss else str
    prior = set().union(*pools.values())
    combined = prior | terms
    old, lex = index(prior, norm), index(combined, norm)
    pairs = set()
    before, after = {}, {}
    for w in sorted(terms):
        key = norm(w)
        for v in lex[key]:
            if v != w:
                pairs.add(tuple(sorted((w, v))))
        if path := segmentation(key, old, loss):
            before[w] = path
        elif path := segmentation(key, lex, loss):
            after[w] = path

    opened = {}
    for w in sorted(prior - terms):
        key = norm(w)
        if not segmentation(key, old, loss) and (path := segmentation(key, lex, loss)):
            opened[w] = path

    edges, shared = [], []
    checked = 0
    for c in cards:
        for run in groups(c.form):
            for a, b in zip(run, run[1:]):
                if a not in terms and b not in terms:
                    continue
                checked += 1
                if a[-1] == b[0]:
                    shared.append((c.position, a, b))
                key = norm(a+b)
                rivals = list(lex.get(key, ()))
                for x, y in cuts(key, lex, loss):
                    if (norm(x), norm(y)) != (norm(a), norm(b)):
                        rivals.append(x + " " + y)
                if rivals:
                    edges.append((c.position, a, b, sorted(rivals)))

    return {"pairs": sorted(pairs), "before": before, "after_only": after,
            "opened": opened, "checked": checked, "recut": edges, "shared": shared}


def verify_lean(words, pools):
    """Optional independent check against the built Lean library, via stdin."""
    # Only the single-word alphabet can enter the Lean list literal.
    sample = sorted(words)
    if not all(re.fullmatch(WORD, w) for w in sample):
        raise ValueError("Недопустимая форма")
    source = """import Laiu.DialogueTrial
open Laiu Laiu.Phonology
set_option maxRecDepth 8192
#eval IO.println (String.intercalate " " Morphology.reservedForms.eraseDups)
#eval IO.println (String.intercalate " " DialogueTrial.proposed)
def terms : List String := """ + json.dumps(sample, ensure_ascii=False) + """
#eval IO.println (String.intercalate " " (terms.map withoutSoundLength))
#eval IO.println (String.intercalate " " (terms.filter fun w =>
  !(hasSyllableShape w && fitsRepeatMarks w && (unwantedResemblance [w]).isNone)))
"""
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT / "Lean", input=source,
                            stdout=subprocess.PIPE, encoding="utf-8", timeout=90)
    if result.returncode:
        raise ValueError(result.stdout)
    atlas, talk, sounds, rejected = result.stdout.splitlines()
    reject = avoided()
    if (set(atlas.split()) != pools["Атлас"] or set(talk.split()) != pools["TALK"]
            or sounds.split() != list(map(_profile, sample))
            or rejected.split() != [w for w in sample if not spellable(w) or flat(w) in reject]):
        raise ValueError("Расхождение с Lean. Сверьте словарь и правила речи")


def audit(full=False, lean=False, *, latest=False):
    if latest and not full:
        raise ValueError("Для последних редакций нужен полный набор PUD")
    terms = glossary()
    deck = build(terms=terms)
    cards = [c for c, *_ in latest_reviews(deck)] if latest else list(deck.values())
    if not full:
        terms = dict(list(terms.items())[:PILOT_TERMS])
        cards = cards[:len(PILOT_POSITIONS)]
    if not terms or max(map(len, terms)) > 64:
        raise ValueError("Предел перебора — 64 буквы на слово")
    words = set(terms)
    pools = vocabularies()
    if lean:
        verify_lean(words, pools)
    used = {w for c in cards for w in c.words}
    if missing := used - words - pools["Атлас"]:
        raise ValueError(f"За пределами выбранного словаря {sorted(missing)}")
    reject = avoided()
    flagged = []
    for c in cards:
        for run in groups(c.form):
            for i in range(len(run)):
                for n in range(1, min(len(run)-i, 4)+1):
                    block = run[i:i+n]
                    if flat("".join(block)) in reject:
                        flagged.append((c.position, *block))
    combined = set().union(words, *pools.values())
    near = {w: neighbours(w, combined) for w in sorted(words)}
    return {
        "cards": len(cards), "terms": len(words), "unused": sorted(words - used),
        "sources": {name: len(pool) for name, pool in pools.items()},
        "exact": {name: sorted(words & pool) for name, pool in pools.items()},
        "shape": sorted(w for w in words if not spellable(w)),
        "avoided": sorted(w for w in words if flat(w) in reject), "windows": flagged,
        "near": {name: {w: sorted(v & pool) for w, v in near.items() if v & pool}
                 for name, pool in {**pools, "PUD": words}.items()},
        "intact": probe(words, cards, pools, False),
        "loss": probe(words, cards, pools, True),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="включить строки после пилота")
    parser.add_argument("--latest", action="store_true", help="все 1 000 с последними проверенными редакциями")
    parser.add_argument("--lean", action="store_true", help="сверить Атлас, TALK и профили со сборкой Lean")
    parser.add_argument("--json", action="store_true", help="все свидетельства")
    args = parser.parse_args()
    data = audit(args.all or args.latest, args.lean, latest=args.latest)
    if args.json:
        print(json.dumps(data, ensure_ascii=False, indent=2))
        return
    if args.latest:
        print("Последние проверенные редакции")
    print("Строки, глоссы, формы вне текста", data["cards"], data["terms"], len(data["unused"]))
    print("Нарушения формы, нежелательные слова и окна", data["shape"], data["avoided"], data["windows"])
    print("Источник · объём · пересечения · глоссы с соседом в одну правку")
    for name, near in data["near"].items():
        print(name, data["sources"].get(name, data["terms"]), data["exact"].get(name, "—"), len(near))
    for k in ("intact", "loss"):
        section = data[k]
        print(k, "пары", section["pairs"], "разбиения до и только после добавления",
              len(section["before"]), len(section["after_only"]),
              "прежних слов с новым делением", len(section["opened"]),
              "другие границы в тексте", len(section["recut"]), "из", section["checked"])


if __name__ == "__main__":
    main()
