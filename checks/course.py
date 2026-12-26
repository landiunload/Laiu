"""Read the actual lessons. Use --lean after lake build for parsing and solving."""
import argparse
import json
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

from sense_frequency import inventory

ROOT = Path(__file__).resolve().parents[1]
BOOK = ROOT / "Учебник Laiu.md"
# Indexed in their own section. These are parts of complete constructions,
# never extra dictionary roots. ShortReading verifies the surrounding phrase.
SHORT = {
    "нонки": "перестать идти · нэо ки",
    "рунки": "пойти снова · ролу ки",
    "мав": "очень · после признака",
    "ирман": "люди в … · ирам ин",
    "сул": "свой · только в конце сообщения с личным подлежащим и ясными границами",
}
FORM = re.compile(r"[аэиоупбтквсмнрл]+(?: [аэиоупбтквсмнрл]+)*[.?]?")
LABEL = re.compile(r"\*\*([1-9][0-9]*[а-я])\.\*\* (.+)")
VALUE = r"(?:`([^`]+)`|([0-9]{1,7}))"


@dataclass(frozen=True)
class Exercise:
    label: str
    task: str
    source: str
    answer: str


@dataclass(frozen=True)
class Course:
    forms: set[str]
    words: set[str]
    exercises: list[Exercise]


def read_course(text):
    """All Laiu is in code spans. A numbered item has exactly one input or key."""
    stock = inventory()
    forms, words = set(), set()
    prompts, keys = {}, {}
    in_keys = False
    lesson = 0
    for n, line in enumerate(text.splitlines(), 1):
        if line == "## Ключи":
            if in_keys:
                raise ValueError(f"{n}: повтор раздела ключей")
            in_keys = True
        if match := re.match(r"## ([0-9]+)\. ", line):
            lesson += 1
            if int(match[1]) != lesson or in_keys:
                raise ValueError(f"{n}: нарушен порядок уроков")
        spans = line.split("`")
        if len(spans) % 2 == 0 or (line.startswith("> **") and len(spans) != 3):
            raise ValueError(f"{n}: проверь разметку реплики")
        for form in spans[1::2]:
            if not FORM.fullmatch(form):
                raise ValueError(f"{n}: неверная запись {form}")
            tokens = form.rstrip(".?").split()
            missing = set(tokens) - stock.keys() - (SHORT.keys() if len(tokens) > 1 else set())
            if missing:
                raise ValueError(f"{n}: вне словаря {sorted(missing)}")
            words.update(tokens)
            forms.add(form)
        if not re.match(r"\*\*[0-9]", line):
            continue
        item = LABEL.fullmatch(line)
        if not item:
            raise ValueError(f"{n}: неверный номер")
        label, body = item.groups()
        if in_keys:
            key = re.fullmatch(VALUE + r" — .+", body)
            if not key or label in keys:
                raise ValueError(f"{n}: неверный или повторный ключ {label}")
            keys[label] = key[1] or key[2]
        else:
            task = re.fullmatch(r"([А-Яа-яё«» ]+) · " + VALUE, body)
            if not task or label in prompts or int(label[:-1]) != lesson:
                raise ValueError(f"{n}: неверное или повторное задание {label}")
            prompts[label] = task[1], task[2] or task[3]
    if not prompts or list(prompts) != list(keys):
        raise ValueError("Номера или порядок ключей не совпадают с упражнениями")
    if {int(k[:-1]) for k in prompts} != set(range(1, lesson + 1)):
        raise ValueError("Есть урок без упражнений")
    return Course(forms, words, [Exercise(k, *p, keys[k]) for k, p in prompts.items()])


# No generated files and no change to the stock language. Narrow checks call
# the parsers in the built library, then transform the input *without* its key.
LEAN = """
import Laiu
open Laiu
abbrev Words := List String

def written (s : String) : Bool :=
  (Morphology.reservedForms.contains s || (PhaseJoin.table.lookup s).isSome ||
    (PluralInside.inventory.lookup s).isSome || s == "сул" || (s == "мав" && HighDegree.eligible)) &&
  ((Script.encode s).bind Script.decode == some s)

def counted (ws : Words) : Option (NumberWords.Quantity × Morphology.NounPhrase) := do
  let [pair] := (List.range ws.length).filterMap fun n => do
    let num ← NumberWords.parseQuantity (ws.take n)
    let name ← Morphology.readNounPhrase (ws.drop n)
    guard (name.noun.number == .singular)
    return (num, name)
    | none
  return pair

def groupOK (ws : Words) : Bool :=
  (Morphology.readNounPhrase ws).any (·.words == ws) ||
  (NumberWords.parse ws).any (fun n => NumberWords.spell n == ws) ||
  (Possessives.parseGroup ws).any (fun p =>
    Possessives.renderGroup true p == ws || Possessives.renderGroup false p == ws) ||
  (counted ws).any (fun (n,p) => NumberWords.spellQuantity n ++ p.words == ws)

def sentenceOK (q : Bool) (ws : Words) : Bool :=
  if q then
    (SpatialAnswers.readQuestion ws).isSome ||
    (ws.getLast?.bind Particles.readQuestion).isSome &&
      ((YesNoQuestions.parse ws).any (·.render == ws) ||
       (CopularQuestions.parse ws).any (·.render == ws) ||
       (EmotionalContent.parseUtterance ws).any (·.render == ws))
  else
    (ws.length == 1 && (ws.head?.bind Particles.readCourtesy).isSome) ||
    (PolarityAnswers.readAnswer ws).isSome ||
    (Directives.parse none ws).any (fun p => Directives.renderExplicit p == ws) ||
    (YesNoQuestions.readPredicate ws).any (·.render == ws) ||
    (EmotionalContent.parse ws).any (·.render == ws) ||
    (FlatSpeech.parse ws).any (·.renderFull == ws)

def tokens (s : String) : Words :=
  (if s.endsWith "." || s.endsWith "?" then (s.dropEnd 1).toString else s).splitOn " "

def matchesEnding (s : String) (reading : ShortReading.Reading) : Bool :=
  match reading.kind with
  | .group => !s.endsWith "." && !s.endsWith "?"
  | .statement | .request => s.endsWith "."
  | .question => s.endsWith "?"

def exampleOK (s : String) : Bool :=
  let ws := tokens s
  (Phonology.unwantedResemblance ws).isNone &&
    (if ws.contains "сул" then
       s.endsWith "." && (BoundOwner.read ws).any (fun c => BoundOwner.personal c.actor)
     else
       (if s.endsWith "." || s.endsWith "?" then sentenceOK (s.endsWith "?") ws
        else (ws.length == 1 && Morphology.reservedForms.contains s) || groupOK ws) ||
       (ShortReading.read ws).any (matchesEnding s) ||
       (s.endsWith "." && ((DesireContrast.parse ws).isSome ||
         (OwnedAction.parse ws).any (·.render == ws))))

def say (ws : Words) := String.intercalate " " ws
def state (ws : Words) := say ws ++ "."

def solve (task s : String) : Option String := do
  let ws := tokens s
  match task with
  | "Восстанови полную запись" =>
    let reading ← ShortReading.read ws
    guard (matchesEnding s reading && reading.full != ws)
    let ending := match reading.kind with
      | .group => ""
      | .question => "?"
      | _ => "."
    return say reading.full ++ ending
  | "Сосчитай доли" => return toString (ws.map Phonology.vowelBeats).sum
  | "Сосчитай дуги" | "Сосчитай знаки без пробелов и точки в основном начертании" =>
    let signs := (← ws.mapM Script.encode).flatten.length
    return toString (if task == "Сосчитай дуги" then (ws.map String.length).sum - signs else signs)
  | "Задай нейтральный вопрос" =>
    guard (s.endsWith ".")
    return say (ws ++ [Particles.Question.neutral.word]) ++ "?"
  | "Подтверди полным предложением" | "Опровергни полным предложением" =>
    let ctx ← PolarityAnswers.readContext ws
    let reply := if task.startsWith "Подтверди" then Particles.Answer.confirm else .deny
    return state (Syntax.render (PolarityAnswers.expand ctx reply))
  | "Перенеси движение в будущее" | "Укажи достигнутый результат" =>
    let event ← Syntax.parse ws
    let target := if task.startsWith "Перенеси" then { event with time := .future }
                  else { event with result := true }
    return state (Syntax.render target)
  | "Ответь полным предложением про сад" =>
    return state (SpatialAnswers.full (← SpatialAnswers.readQuestion ws) .garden)
  | "Выдели дополнение на слух" =>
    let c ← Voice.parse ws
    return state (Voice.render c true)
  | "Сократи обозначение владельца" =>
    return say (Possessives.renderGroup true (← Possessives.parseGroup ws))
  | "Замени «слышать» на «слушать»" =>
    let c ← OwnedAction.parse ws
    guard (c.predicate.verb == .hear)
    return state ({ c with predicate := { c.predicate with verb := .listen } }.render)
  | "Отрицай способность" | "Отрицай само движение" =>
    let c ← Modality.parse ws
    guard (c.operator == .ability)
    if task == "Отрицай способность" then return state (c.withPolarity true).render
    let .action (.simple a) := c.complement | none
    guard (Syntax.parse (a.subject.word :: a.render)).isSome
    return state ({ c with complement := .action (.simple (a.withPolarity true)) }.render)
  | "Выдели словом «только» предмет" | "Выдели словом «только» получателя"
  | "Выдели словом «только» исполнителя" =>
    let e ← Restriction.parse ws
    guard e.scope.isNone
    let slot := if task.endsWith "предмет" then Restriction.Scope.item
                else if task.endsWith "исполнителя" then .actor else .recipient
    return state (← Restriction.render { e with scope := some slot })
  | "Запиши словами" => return say (NumberWords.spell (← s.toNat?))
  | "Запиши цифрами" => return toString (← NumberWords.parse ws)
  | "Укажи место по порядку вместо количества" =>
    let (.cardinal (n+1), noun) ← counted ws | none
    return say (NumberWords.spellQuantity (.ordinal n) ++ noun.words)
  | "Скажи «я надеюсь» об этом событии" | "Скажи «я боюсь» об этом событии"
  | "Скажи «я знаю» об этом событии" | "Вложи вопрос после «я знаю»" =>
    let verb := if task.contains "надеюсь" then EmotionalContent.ContentVerb.hope
                else if task.contains "боюсь" then .fear else .know
    let h : EmotionalContent.Header := ⟨.speaker, verb, false, .neutral, .implicit, false⟩
    if task.startsWith "Вложи" then
      let .question body marker ← EmotionalContent.parseUtterance ws | none
      return state (EmotionalContent.Statement.contentQuestion h body marker).render
    return state (EmotionalContent.Statement.content h (← EmotionalContent.parse ws)).render
  | _ => none
"""


def lean_check(course):
    def literal(value):
        return json.dumps(value, ensure_ascii=False)

    commands = [LEAN]
    for word in sorted(course.words):
        commands.append(f"#guard written {literal(word)}")
    for form in sorted(course.forms):
        commands.append(f"#guard exampleOK {literal(form)}")
    for item in course.exercises:
        commands.append(
            f"#guard solve {literal(item.task)} {literal(item.source)} == some {literal(item.answer)}"
        )
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT / "Lean", input="\n".join(commands),
        capture_output=True, encoding="utf-8", timeout=120,
    )
    if proc.returncode:
        raise ValueError(proc.stdout + proc.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="разобрать фразы и вывести ключи")
    args = parser.parse_args()
    course = read_course(BOOK.read_text(encoding="utf-8-sig"))
    print(f"Словарь: {len(course.words)} форм. Разметка: {len(course.exercises)} заданий с ключами.")
    if args.lean:
        lean_check(course)
        print(f"Lean: {len(course.forms)} разных записей проверено, все ключи получены из заданий.")


if __name__ == "__main__":
    main()
