import Laiu.Attempt
import Laiu.NumberWords

namespace Laiu.Repetitions

def mark (token : String) : String := Morphology.attach token Morphology.repetitionSuffix

def unmark (token : String) : Option String :=
  match token.toList.reverse with
  | 'э' :: 'в' :: rest => some (String.ofList rest.reverse)
  | _ => none

theorem unmark_mark (token : String) : unmark (mark token) = some token := by
  simp [unmark, mark, Morphology.attach, Morphology.repetitionSuffix, String.toList_append]

private def markLast (words : List String) : List String :=
  match words.reverse with
  | [] => []
  | last :: earlier => (mark last :: earlier).reverse

private def unmarkLast (words : List String) : Option (List String) :=
  match words.reverse with
  | [] => some []
  | last :: earlier => (unmark last).map fun plain => (plain :: earlier).reverse

theorem unmarkLast_markLast (words : List String) : unmarkLast (markLast words) = some words := by
  cases reversed : words.reverse with
  | nil =>
    have empty := congrArg List.reverse reversed
    simp [markLast, unmarkLast, reversed]
    simpa using empty.symm
  | cons last earlier =>
    have original := congrArg List.reverse reversed
    simp [markLast, unmarkLast, reversed, unmark_mark]
    simpa using original.symm

def spell (count : Nat) : List String := markLast (NumberWords.spell count)

def parse (words : List String) : Option Nat := do
  let number ← unmarkLast words
  NumberWords.parse number

theorem parse_spell (count : Nat) : parse (spell count) = some count := by
  simp [parse, spell, unmarkLast_markLast, NumberWords.parse_spell]

theorem spell_injective : Function.Injective spell := by
  intro first second equal
  have parsed := congrArg parse equal
  simpa only [parse_spell, Option.some.injEq] using parsed

theorem spell_uses_only_number_words (count : Nat) :
    (spell count).length = (NumberWords.spell count).length := by
  cases reversed : (NumberWords.spell count).reverse with
  | nil =>
    have length := congrArg List.length reversed
    simp [spell, markLast, reversed]
    simpa using length.symm
  | cons token earlier =>
    have length := congrArg List.length reversed
    simp [spell, markLast, reversed]
    simpa using length.symm

/-- The marked numeral ends immediately before the action it counts. -/
private def takeMarked : List String → Option (List String × List String)
  | [] => none
  | word :: rest =>
    if (unmark word).isSome then some ([word], rest)
    else (takeMarked rest).map fun (count, remaining) => (word :: count, remaining)

def takeCount (words : List String) : Option Nat × List String :=
  match takeMarked words with
  | some (before, rest) =>
    match parse before with
    | some number => (some number, rest)
    | none => (none, words)
  | none => (none, words)

private def takeAfterNegation (words : List String) : Option Nat × List String :=
  let (negative, rest) := Syntax.takeFlag "ли" words
  let (count, rest) := takeCount rest
  (count, if negative then "ли" :: rest else rest)

def parseMovement (words : List String) : Option (Syntax.Phrase × Option Nat) := do
  let subject :: rest := words | none
  let (count, body) := takeAfterNegation rest
  let movement ← Syntax.parse (Pronouns.normalizeWord subject :: body)
  return (movement, count)

def questionWord : String := mark "эмки"

def parseMovementQuestion (words : List String) : Option Syntax.Phrase := do
  let question :: rest := words | none
  if question != questionWord then none
  else
    let (movement, count) ← parseMovement rest
    if count.isNone then some movement else none

structure AttemptReading where
  clause : Attempt.Clause
  attempts : Option Nat
  targetOccurrences : Option Nat
  deriving DecidableEq, Repr

private def takeTarget (words : List String) : Option Nat × List String :=
  match words with
  | "тэ" :: rest =>
    match rest with
    | subject :: body =>
      if (Syntax.readPerson (Pronouns.normalizeWord subject)).isSome then
        let (count, body) := takeAfterNegation body
        (count, "тэ" :: subject :: body)
      else
        let (count, body) := takeAfterNegation rest
        (count, "тэ" :: body)
    | [] => (none, words)
  | _ => takeAfterNegation words

def parseAttempt (words : List String) : Option AttemptReading := do
  let subject :: rest := words | none
  let (negative, afterNegation) := Syntax.takeFlag "ли" rest
  let (attempts, rest) := takeCount afterNegation
  let verb :: rest := rest | none
  if verb != Attempt.word then none
  else
    let (time, rest) := Syntax.takeTime rest
    let (finished, rest) := Syntax.takeFlag "ка" rest
    let (targetOccurrences, target) := takeTarget rest
    let clause ← Attempt.parse ([subject] ++ (if negative then ["ли"] else []) ++
      [verb] ++ time.words ++ (if finished then ["ка"] else []) ++ target)
    return ⟨clause, attempts, targetOccurrences⟩

def exactly (occurrences : Nat) (events : List α) : Prop := events.length = occurrences

def assertsCount (negative : Bool) (occurrences : Nat) (events : List α) : Prop :=
  if negative then ¬ exactly occurrences events else exactly occurrences events

theorem zero_times_iff_no_occurrences (events : List α) : exactly 0 events ↔ events = [] := by
  cases events <;> simp [exactly]

#guard spell 2 == ["китивэ"]
#guard spell 21 == ["китим", "кативэ"]
#guard takeCount ["кативэ", "ки", "ло"] == (some 1, ["ки", "ло"])
#guard (parse ["кативэ", "китивэ"]).isNone
#guard (parseMovement ["и", "ли", "китивэ", "ки", "ло"]).map (fun (p, n) => (p.negative, n)) ==
    some (true, some 2)
example : assertsCount true 2 ([] : List Unit) := by simp [assertsCount, exactly]
example : assertsCount true 2 [(), (), ()] := by simp [assertsCount, exactly]
example : parseMovementQuestion ["эмкивэ", "а", "ки", "ло"] =
    some ⟨.listener, false, .neutral, .go, .past, false, none⟩ := by decide
#guard (parseAttempt ["и", "китивэ", "мэру", "ло", "кативэ", "ки", "ка"]).map
    (fun r => (r.attempts, r.targetOccurrences, r.clause.target.result)) ==
    some (some 2, some 1, true)
#guard (parseAttempt ["и", "мэру", "ло", "тэ", "авэ", "китивэ", "ки", "лу", "эт"]).map
    (fun r => (r.clause.target.person, r.clause.target.time, r.targetOccurrences)) ==
    some (.polite, .future, some 2)

end Laiu.Repetitions
