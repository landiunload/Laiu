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

def againWord : String := "ролу"

/-- In a continuing predicate the second copy comes after the optional time. -/
def splitContinuation (verb : String) (words : List String) : Syntax.Time × Bool × List String :=
  let (time, afterTime) := Syntax.takeTime words
  let (continuing, remaining) := Syntax.takeFlag verb afterTime
  (time, continuing, remaining)

theorem split_continuation (verb : String) (time : Syntax.Time) (remaining : List String)
    (known : Morphology.verbs.contains verb = true) :
    splitContinuation verb (time.words ++ (verb :: remaining)) = (time, true, remaining) := by
  have notPast : verb ≠ "ло" := by
    rintro rfl
    contradiction
  have notPresent : verb ≠ "лэ" := by
    rintro rfl
    contradiction
  have notFuture : verb ≠ "лу" := by
    rintro rfl
    contradiction
  cases time <;> simp [splitContinuation, Syntax.Time.words, Syntax.takeTime, Syntax.takeFlag,
    notPast, notPresent, notFuture]

structure Modifiers where
  count : Option Nat
  again : Bool
  deriving DecidableEq, Repr

private def takeModifiers (words : List String) : Modifiers × List String :=
  let (count, rest) := takeCount words
  let (again, rest) := Syntax.takeFlag againWord rest
  (⟨count, again⟩, rest)

private def takeAfterNegation (words : List String) : Option (Modifiers × List String) :=
  let (negative, rest) := Syntax.takeNegation words
  let (modifiers, rest) := takeModifiers rest
  if rest.head? == some "ли" then none
  else some (modifiers, if negative then "ли" :: rest else rest)

def parseModifiedMovement (words : List String) : Option (Syntax.Phrase × Modifiers) := do
  let subject :: rest := words | none
  let (modifiers, body) ← takeAfterNegation rest
  let movement ← Syntax.parse (Pronouns.normalizeWord subject :: body)
  return (movement, modifiers)

def parseMovement (words : List String) : Option (Syntax.Phrase × Option Nat) := do
  let (movement, modifiers) ← parseModifiedMovement words
  if modifiers.again then none else some (movement, modifiers.count)

def questionWord : String := mark "эмки"

def parseModifiedMovementQuestion (words : List String) : Option (Syntax.Phrase × Bool) := do
  let question :: rest := words | none
  if question != questionWord then none
  else
    let (movement, modifiers) ← parseModifiedMovement rest
    if modifiers.count.isNone then some (movement, modifiers.again) else none

def parseMovementQuestion (words : List String) : Option Syntax.Phrase := do
  let (movement, again) ← parseModifiedMovementQuestion words
  if again then none else some movement

structure AttemptReading where
  clause : Attempt.Clause
  attempts : Option Nat
  targetOccurrences : Option Nat
  deriving DecidableEq, Repr

private def takeTarget (words : List String) : Option (Modifiers × List String) :=
  match words with
  | "тэ" :: rest =>
    match rest with
    | subject :: body => do
      if (Syntax.readPerson (Pronouns.normalizeWord subject)).isSome then
        let (count, body) ← takeAfterNegation body
        return (count, "тэ" :: subject :: body)
      else
        let (count, body) ← takeAfterNegation rest
        return (count, "тэ" :: body)
    | [] => some (⟨none, false⟩, words)
  | _ => takeAfterNegation words

structure ModifiedAttemptReading where
  clause : Attempt.Clause
  attempts : Modifiers
  target : Modifiers
  deriving DecidableEq, Repr

def parseModifiedAttempt (words : List String) : Option ModifiedAttemptReading := do
  let subject :: rest := words | none
  let (negative, afterNegation) := Syntax.takeNegation rest
  let (attempts, rest) := takeModifiers afterNegation
  let verb :: rest := rest | none
  if verb != Attempt.word then none
  else
    let (time, rest) := Syntax.takeTime rest
    let (finished, rest) := Syntax.takeFlag "ка" rest
    let (targetOccurrences, target) ← takeTarget rest
    let clause ← Attempt.parse ([subject] ++ (if negative then ["ли"] else []) ++
      [verb] ++ time.words ++ (if finished then ["ка"] else []) ++ target)
    return ⟨clause, attempts, targetOccurrences⟩

def parseAttempt (words : List String) : Option AttemptReading := do
  let reading ← parseModifiedAttempt words
  if reading.attempts.again || reading.target.again then none
  else some ⟨reading.clause, reading.attempts.count, reading.target.count⟩

def exactly (occurrences : Nat) (events : List α) : Prop := events.length = occurrences

def assertsCount (negative : Bool) (occurrences : Nat) (events : List α) : Prop :=
  if negative then ¬ exactly occurrences events else exactly occurrences events

theorem zero_times_iff_no_occurrences (events : List α) : exactly 0 events ↔ events = [] := by
  cases events <;> simp [exactly]

/-- The input counts earlier occurrences and new occurrences of the same action separately. -/
def recurrenceClaim (earlier current : Nat) (exactCount : Option Nat) (negative : Bool) : Option Bool :=
  if earlier = 0 then none
  else
    let positive := exactCount.elim (decide (0 < current)) (fun n => current == n)
    some (if negative then !positive else positive)

theorem recurrence_requires_an_earlier_occurrence (earlier current : Nat) (count : Option Nat)
    (negative : Bool) : recurrenceClaim earlier current count negative = none ↔ earlier = 0 := by
  by_cases absent : earlier = 0 <;> simp [recurrenceClaim, absent]

theorem recurrence_negation_keeps_the_same_presupposition (earlier current : Nat) (count : Option Nat) :
    recurrenceClaim earlier current count true =
      (recurrenceClaim earlier current count false).map (!·) := by
  by_cases absent : earlier = 0 <;> simp [recurrenceClaim, absent]

theorem recurrence_counts_only_new_occurrences (earlier current count : Nat) (prior : earlier ≠ 0) :
    recurrenceClaim earlier current (some count) false = some true ↔ current = count := by
  simp [recurrenceClaim, prior]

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
#guard (parseModifiedAttempt ["ила", "ролу", "мэру", "лу", "ки"]).map
    (fun r => (r.attempts.again, r.target.again, r.clause.head.time)) == some (true, false, .future)
#guard (parseModifiedAttempt ["и", "мэру", "ло", "тэ", "а", "ролу", "ки", "лу", "эт"]).map
    (fun r => (r.attempts.again, r.target.again, r.clause.target.person)) == some (false, true, .listener)
#guard (parseModifiedMovement ["и", "китивэ", "ролу", "ки", "ло"]).map Prod.snd ==
    some ⟨some 2, true⟩
#guard (parseModifiedMovement ["и", "ролу", "китивэ", "ки", "ло"]).isNone
#guard (parseModifiedMovementQuestion ["эмкивэ", "а", "ролу", "ки", "ло"]).map Prod.snd == some true

end Laiu.Repetitions
