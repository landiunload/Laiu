import Laiu.Repetitions

namespace Laiu.RepeatQuestions

open Syntax

def short (negative : Bool) (time : Time) : List String :=
  time.words ++ (if negative then ["ли"] else []) ++ [Repetitions.againWord, "эм"]

def full (clause : Phrase) : List String :=
  [clause.person.word] ++ (if clause.negative then ["ли"] else []) ++ [Repetitions.againWord] ++
    (Syntax.render { clause with negative := false }).tail ++ ["эм"]

private def readShort (words : List String) : Option (Bool × Time) :=
  let (time, rest) := takeTime words
  let (negative, rest) := takeFlag "ли" rest
  let (again, rest) := takeFlag Repetitions.againWord rest
  if again && rest == ["эм"] then some (negative, time) else none

private def resolved (clause : Phrase) : Phrase := { clause with time := Attempt.explicitTime clause.time }

/-- Context supplies one action, already expressed from the current speaker's perspective. -/
def recover (context : List Phrase) (words : List String) : Option Phrase := do
  let [action] := context | none
  let (negative, time) ← readShort words
  return { action with negative, time := Attempt.inheritedTime action.time time }

private def readFull (words : List String) : Option Phrase := do
  let subject :: rest := words | none
  let (negative, rest) := takeFlag "ли" rest
  let (again, rest) := takeFlag Repetitions.againWord rest
  if !again || rest.getLast? != some "эм" then none
  else
    let words := Pronouns.normalizeWord subject :: (if negative then ["ли"] else []) ++ rest.dropLast
    return resolved (← Syntax.parse words)

def parse (context : List Phrase) (words : List String) : Option Phrase :=
  (recover context words).orElse fun _ => readFull words

theorem read_short (negative : Bool) (time : Time) :
    readShort (short negative time) = some (negative, time) := by
  cases negative <;> cases time <;> decide

theorem recover_short (action : Phrase) (negative : Bool) (time : Time) :
    recover [action] (short negative time) =
      some { action with negative, time := Attempt.inheritedTime action.time time } := by
  simp [recover, read_short]

theorem recover_needs_one_action (context : List Phrase) (words : List String)
    (notUnique : context.length ≠ 1) : recover context words = none := by
  cases context with
  | nil => rfl
  | cons action more =>
    cases more with
    | nil => contradiction
    | cons second rest => rfl

private theorem full_is_not_short (clause : Phrase) : readShort (full clause) = none := by
  obtain ⟨person, negative, phase, travel, time, result, spatial⟩ := clause
  cases person <;> rfl

private theorem read_full (clause : Phrase) : readFull (full clause) = some (resolved clause) := by
  obtain ⟨person, negative, phase, travel, time, result, spatial⟩ := clause
  have ordinary := Syntax.parse_render (⟨person, negative, phase, travel, time, result, spatial⟩ : Phrase)
  cases negative <;>
    simp [readFull, full, takeFlag, Repetitions.againWord, Pronouns.normalize_standard,
      List.getLast?_append] <;>
    simpa [Syntax.render] using
      congrArg (fun parsed => parsed.bind (fun action => some (resolved action))) ordinary

theorem parse_full (context : List Phrase) (clause : Phrase) :
    parse context (full clause) = some (resolved clause) := by
  have unrecoverable : recover context (full clause) = none := by
    cases context with
    | nil => rfl
    | cons action rest =>
      cases rest with
      | nil => simp [recover, full_is_not_short]
      | cons other more => rfl
  simp [parse, unrecoverable, read_full]

private def candidate (context : List Phrase) (clause : Phrase) : List String :=
  let time := match context with
    | [action] => if action.time.resolved == clause.time.resolved then .implicit else Attempt.explicitTime clause.time
    | _ => .implicit
  short clause.negative time

def compact (context : List Phrase) (clause : Phrase) : List String :=
  let written := candidate context clause
  if recover context written == some (resolved clause) &&
      written.length < (full clause).length &&
      (Phonology.unwantedResemblance written).isNone then written
  else full clause

theorem compact_preserves_question (context : List Phrase) (clause : Phrase) :
    parse context (compact context clause) = some (resolved clause) := by
  dsimp only [compact]
  split
  · rename_i accepted
    simp at accepted
    simp [parse, accepted.1.1]
  · exact parse_full context clause

theorem compact_saves_words (context : List Phrase) (clause : Phrase)
    (shortened : compact context clause ≠ full clause) :
    (compact context clause).length < (full clause).length := by
  dsimp only [compact] at shortened ⊢
  split
  · rename_i accepted
    simp at accepted
    exact accepted.1.2
  · rename_i rejected
    simp [rejected] at shortened

#guard compact [⟨.inclusive, false, .neutral, .go, .past, false, some (.location, .garden)⟩]
    ⟨.inclusive, false, .neutral, .go, .future, false, some (.location, .garden)⟩ ==
  ["лу", "ролу", "эм"]
#guard (parse [] ["ролу", "эм"]).isNone

end Laiu.RepeatQuestions
