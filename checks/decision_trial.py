"""Эксперимент с рамкой выбора и доступом. Без скрытого выбора смысла пуриум."""
import argparse
from dataclasses import dataclass
from itertools import product, zip_longest
from pathlib import Path
import re
import subprocess
import tempfile

from expression_persons import CLEAR, PEOPLE, _profile, normalize_word
from sense_frequency import ROOT, VOWELS

# В Lean внутренняя реплика проходит через Frames и Particles.
# Здесь граница и обе позиции эм проверяются независимо по целой строке.
PATTERN = re.compile(
    r"(\w+) (ли )?тукин ло ка тэ (\w+) (ли )?ки лу (куа|ин) (тив|там)( эм)? эт( эм)?"
)
PEER = tuple(dict.fromkeys((*PEOPLE, *CLEAR.values())))
BITS = (False, True)


@dataclass(frozen=True)
class Decision:
    maker: str
    actor: str
    relation: str
    place: str
    outer: bool
    inner: bool
    whether: bool
    asking: bool

    def render(self, clear=False):
        name = CLEAR.__getitem__ if clear else str
        return (f"{name(self.maker)} {'ли ' if self.outer else ''}тукин ло ка тэ "
                f"{name(self.actor)} {'ли ' if self.inner else ''}ки лу "
                f"{self.relation} {self.place}{' эм' if self.whether else ''} эт"
                f"{' эм' if self.asking else ''}")

    def compatible_answers(self):
        # Возможные решения, при которых верно утверждение или следует ответить «ла».
        selected = {False, True} if self.whether else {not self.inner}
        return {None, False, True} - selected if self.outer else selected

    def signature(self):
        good = self.compatible_answers()
        return ("?" if self.asking else ".") + "".join(
            "1" if state in good else "0" for state in (None, False, True))


def parse(text):
    m = PATTERN.fullmatch(text)
    if not m:
        return None
    who, outer, actor, inner, role, place, whether, asking = m.groups()
    if who not in PEER or actor not in PEER:
        return None
    return Decision(normalize_word(who), normalize_word(actor), role, place,
                    bool(outer), bool(inner), bool(whether), bool(asking))


def decisions():
    for maker, actor, role, place, outer, inner, whether, asking in product(
            PEER, PEER, ("куа", "ин"), ("тив", "там"), BITS, BITS, BITS, BITS):
        middle = ("ли " * outer + "тукин ло ка тэ " + actor + " " + "ли " * inner)
        text = f"{maker} {middle}ки лу {role} {place}" + " эм" * whether + " эт" + " эм" * asking
        yield text, Decision(normalize_word(maker), normalize_word(actor), role, place,
                             outer, inner, whether, asking)


# Интерпретация этих семи реплик ограничена одним человеком и одним садом.
PAST = "тив сэ кэнис ло ка"
INVENTORY = {
    "сум лэ пуриум куа тив": "access",
    "сум лэ бокул куа тив": "ticket",
    "лип лэ ки": "capable",
    "тал лэ ки ин тив": "permitted",
    "тил лэ ли ки ин тив": "forbidden",
    "ми лэ ки ин тив": "wants",
}
ACCESS, TICKET, ABILITY, PERMIT, BAN, WANT = ("и " + phrase for phrase in INVENTORY)
NO_ACCESS = "и ли сум лэ пуриум куа тив"
DECLINE = "и тукин ло ка тэ и ли ки лу ин тив эт"
UNRESOLVED = "и ли тукин ло ка тэ и ки лу ин тив эм эт"
DENIED = "и ли тукин ло ка тэ и ки лу ин тив эт"
QUERY = "и тукин ло ка тэ и ки лу ин тив эт эм"


def observation(line):
    who, _, rest = line.partition(" ")
    negative = rest.startswith("ли ")
    body = rest.removeprefix("ли ")
    if who == "тив" and body == "сэ кэнис ло ка":
        return who, "past", negative
    if who in PEER and body in INVENTORY:
        return normalize_word(who), INVENTORY[body], negative
    return None


def facts():
    for p, tail, n in product(PEER, INVENTORY, BITS):
        yield p + " " + "ли " * n + tail
    yield PAST
    yield "тив ли сэ кэнис ло ка"


def worlds():
    for past, gate, other, right, ticket, rule, can, want, chosen in product(
            BITS, BITS, BITS, BITS, BITS, ("permit", "ban", "neither"),
            BITS, BITS, (None, False, True)):
        yield dict(past=past, gate=gate, other=other, route=gate or other, right=right, ticket=ticket,
                   permitted=rule == "permit", forbidden=rule == "ban", capable=can,
                   wants=want, chosen=chosen, decided=chosen is not None, going=chosen is True)


SCENES = tuple(worlds())
FIELDS = ("gate", "route", "right", "permitted", "forbidden", "decided", "going")


def remaining(lines, sense=None, who="и"):
    """Возвращает номера миров. None означает непроверяемый вход, пустое множество — конфликт."""
    options = ("route", "right") if sense is None else (sense,)
    if who not in PEOPLE or any(key not in ("route", "right") for key in options):
        return None
    tests = []
    resolutions = {None, True, False}
    for text in lines:
        item = observation(text)
        if item is not None:
            person, key, negative = item
            if key != "past" and person != who:
                return None
            tests.append((key, not negative))
            continue
        d = parse(text)
        if (d is None or d.asking or d.actor != who or d.maker != who
                or d.relation != "ин" or d.place != "тив"):
            return None
        resolutions.intersection_update(d.compatible_answers())
    return {i for i, world in enumerate(SCENES) if world["chosen"] in resolutions
            and any(all(world[mode if key == "access" else key] == yes for key, yes in tests)
                    for mode in options)}


def describe(lines, sense=None):
    rows = remaining(lines, sense)
    if rows is None:
        return "reject"
    summary = str(len(rows))
    for k in FIELDS:
        values = {SCENES[i][k] for i in rows}
        summary += "!" if not values else "?" if len(values) > 1 else "1" if True in values else "0"
    return summary


BASE = (PAST, TICKET, ABILITY, PERMIT, WANT, DECLINE)
DIALOGUES = (
    (), (PAST,), (TICKET,), (BAN,), (WANT,), (PERMIT,), (ACCESS,), (NO_ACCESS,),
    BASE, (*BASE, NO_ACCESS), (*BASE, ACCESS), (ACCESS, BAN), (ACCESS, NO_ACCESS),
    (PERMIT, BAN), (TICKET, "а тал лэ ки ин тив"), (UNRESOLVED,), (DENIED,),
    (DECLINE,), (DECLINE, DENIED), (DECLINE, UNRESOLVED), (QUERY,),
    ("и тукин ло ка тэ а ки лу ин тив эт",),
    ("и тукин ло ка тэ и ки лу куа тив эт",),
    ("и ли тал лэ ки ин тив",), ("и ли тал лэ ки ин тив", "и ли тил лэ ли ки ин тив"),
)

REJECT = (
    "тукин ло ка тэ и ки лу куа тив эт",
    "и тукин ло ка тэ ки лу куа тив эт",
    "и тукин ло ка тэ а ки лу куа тив",
    "и тукин ло ка тэ а ки лу куа тив эт эт",
    "и тукин ло ка тэ а ки лу куа тив эт ли",
    "и тукин ло ка тэ а ки лу куа тив лам эт",
    "и тукин ло ка тэ а ки лу куа тив эт лам",
    "и тукин ло ка тэ а ки ло куа тив эт",
    "и тукин ло ка тэ а ки лу ка куа тив эт",
    "и тукин ло ка тэ а ки лу эн тив эт",
    "и тукин ло ка тэ а ки лу куа ти эт",
    "и тукин ло ка тэ а ки лу куа тив эм эм эт",
    "и тукин ло ка тэ а ки лу куа тив эт эм эм",
    "и тукин ло ка тэ а ки лу куа тив эт тэ а ки эт",
    "и тукин ло ка тэ а ки лу куа тив тэ у ки эт эт",
    "и ли ли тукин ло ка тэ а ки лу куа тив эт",
    "и тукин ло ка тэ а ли ли ки лу куа тив эт",
    "и тукин лэ ка тэ и ки лу куа тив эт",
    "и ми ло ка тэ и ки лу куа тив эт",
    "и тукин ло ка и ки лу куа тив",
    "и сум лэ пуриум", "и сум ло пуриум куа тив", "и сум лэ бокул куа там",
    "и сум лэ бокул куа тив эм", "и лип лэ пуриум", "и тал лэ ки куа тив",
    "и ли тил лэ ки ин тив", "и ми лэ ли ки ин тив", "и ли тал лэ ки ин тив эт",
    "там сэ кэнис ло ка", "тив сэ кэнис лэ ка", "тив сэ кэнис ло", "тив кэнис ло ка",
)


def probes():
    for text, expected in decisions():
        d = parse(text)
        if d != expected:
            raise ValueError(f"Роли решения {text!r}")
        yield text, f"{d.render()}|{d.signature()}|{_profile(text)}"
    for text in facts():
        who, key, negative = observation(text)
        yield text, f"{who}|{key}|{int(negative)}"
    for text in REJECT:
        if parse(text) is not None or observation(text) is not None:
            raise ValueError(f"Вне опыта {text!r}")
        yield text, "reject"
    for mode, lines in product((None, "route", "right"), DIALOGUES):
        yield (mode or "unknown") + "|" + "|".join(lines), describe(lines, mode)


# Тот же текст поступает в Lean. Через разделитель передаётся только внешняя
# гипотеза о пуриум. Число решений, роли и разметку отрицания не сообщаем.
DRIVER = r"""
import Laiu.DecisionTrial
open Laiu Laiu.DecisionTrial

def bit (value : Bool) : String := if value then "1" else "0"

def label : Kind → String
  | .access => "access"
  | .ticket => "ticket"
  | .capable => "capable"
  | .permitted => "permitted"
  | .forbidden => "forbidden"
  | .wants => "wants"

def checkLine (s : String) : String := Id.run do
  let ws := s.splitOn " "
  if let some d := decision ws then
    let mask := [none, some false, some true].map fun chosen =>
      match d.atValue chosen with
      | .claim val | .query val => bit val
    let profile := Phonology.withoutSoundLength (String.join ws)
    return String.intercalate " " d.render ++ (if d.asking then "|?" else "|.") ++
      String.join mask ++ "|" ++ profile
  if let some f := fact ws then
    match f with
    | .earlierClosure n => return "тив|past|" ++ bit n
    | .personal p k n => return p.word ++ "|" ++ label k ++ "|" ++ bit n
  return "reject"

def sign : Verdict → String
  | .yes => "1"
  | .no => "0"
  | .unknown => "?"
  | .conflict => "!"

def inspect (row : String) : String := Id.run do
  let mode :: rest := row.splitOn "|" | return "reject"
  if rest.isEmpty then return checkLine row
  let reading := if mode == "route" then some Sense.passage else
    if mode == "right" then some Sense.right else none
  let lines := if rest == [""] then [] else rest.map (·.splitOn " ")
  let some ss := remaining .speaker reading lines | return "reject"
  let tests : List (Scene → Bool) :=
    [Scene.gate, Scene.route, Scene.right, (·.rule == .allow), (·.rule == .forbid),
     (·.chosen.isSome), (·.chosen == some true)]
  return toString ss.length ++ String.join (tests.map fun t => sign (check ss t))

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    IO.println (inspect row.trimAscii.toString)
"""


def verify_lean():
    # Только строки фиксированного опыта. Проект не получает временных файлов.
    rows = list(probes())
    data = "\n".join(q for q, _ in rows)
    with tempfile.TemporaryDirectory() as folder:
        source = Path(folder) / "Probe.lean"
        source.write_text(DRIVER, encoding="utf-8")
        child = subprocess.run(
            ["lake", "env", "lean", "--run", str(source)], cwd=ROOT / "Lean",
            encoding="utf-8", input=data + "\n", stdout=subprocess.PIPE, timeout=120,
        )
    if child.returncode:
        raise ValueError(child.stdout[:1200])
    for row, got in zip_longest(rows, child.stdout.splitlines()):
        if row is None or got != row[1]:
            raise ValueError(f"Вход и ожидание Python {row!r}, ответ Lean {got!r}")
    return len(rows)


def counts(clear):
    texts = {d.render(clear) for _, d in decisions()}
    return (len(texts), len({_profile(s) for s in texts}),
            sum(c in VOWELS for s in texts for c in s),
            sum(len(s.replace(" ", "")) for s in texts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    if args.lean:
        print("Сверено с Lean", verify_lean())
    print("Форм, профилей, гласных долей и букв")
    print("Обычные", counts(False))
    print("Ясные", counts(True))
    print("Сцены при неизвестном чтении, проходе и праве")
    for lines in (BASE, (*BASE, NO_ACCESS), (*BASE, ACCESS), (ACCESS, BAN)):
        print(" · ".join(lines))
        print(*(len(remaining(lines, s)) for s in (None, "route", "right")))


if __name__ == "__main__":
    main()
