import Laiu.Dialogue
import Laiu.Repetitions

namespace Laiu.RepeatQuestions

open Syntax Dialogue

def short (negative : Bool) (time : Time) : List String :=
  time.words ++ (if negative then ["ли"] else []) ++ [Repetitions.againWord, "эм"]

private def splitAfterArgument (reading : Quantifiers.ArgumentRead) : List String × List String :=
  let (focused, words) := takeFlag Restriction.marker reading.tail
  let (negations, words) := takeNegationCount words
  (reading.surface ++ (if focused then [Restriction.marker] else []) ++ List.replicate negations "ли", words)

private def splitPrefix (words : List String) : Option (List String × List String) :=
  (Quantifiers.readArgument words).map splitAfterArgument

def full (clause : Clause) : List String :=
  match splitPrefix clause.render with
  | some (header, rest) => header ++ [Repetitions.againWord] ++ rest ++ ["эм"]
  | none => []

private def readShort (words : List String) : Option (Bool × Time) :=
  let (time, rest) := takeTime words
  let (negative, rest) := takeNegation rest
  let (again, rest) := takeFlag Repetitions.againWord rest
  if again && rest == ["эм"] then some (negative, time) else none

def resolved (clause : Clause) : Clause :=
  clause.withTimeAndPolarity (Attempt.explicitTime clause.time) clause.negative

/-- Context supplies one action, already expressed from the current speaker's perspective. -/
def recover (context : List Clause) (words : List String) : Option Clause := do
  let [action] := context | none
  let (negative, time) ← readShort words
  return action.withTimeAndPolarity (Attempt.inheritedTime action.time time) negative

def readFullClause (words : List String) : Option Clause := do
  let (header, rest) ← splitPrefix words
  let (again, rest) := takeFlag Repetitions.againWord rest
  if !again || rest.getLast? != some "эм" then none
  else
    let body := rest.dropLast
    if body.head? == some "ли" then none else Clause.parse (header ++ body)

private def readFull (words : List String) : Option Clause :=
  (readFullClause words).map resolved

def parse (context : List Clause) (words : List String) : Option Clause :=
  (readFull words).orElse fun _ => recover context words

private theorem full_is_not_read_from_short (negative : Bool) (time : Time) :
    readFull (short negative time) = none := by
  cases negative <;> cases time <;> rfl

private theorem flag_rejoins (flag : String) (words : List String) :
    (if (takeFlag flag words).1 then [flag] else []) ++ (takeFlag flag words).2 = words := by
  cases words with
  | nil => rfl
  | cons first tail =>
    by_cases same : first = flag <;> simp [takeFlag, same]

private theorem header_rejoins (words header rest : List String)
    (parts : splitPrefix words = some (header, rest)) : header ++ rest = words := by
  obtain ⟨reading, read, equal⟩ := Option.map_eq_some_iff.mp parts
  have headEqual : (splitAfterArgument reading).1 = header := congrArg Prod.fst equal
  have suffix : (splitAfterArgument reading).2 = rest := congrArg Prod.snd equal
  rw [← headEqual, ← suffix]
  simp only [splitAfterArgument, List.append_assoc, takeNegationCount_rejoin, flag_rejoins]
  exact Quantifiers.read_argument_rejoins read

private theorem header_with_question (words header rest : List String)
    (parts : splitPrefix words = some (header, rest)) :
    splitPrefix (header ++ [Repetitions.againWord] ++ rest ++ ["эм"]) =
      some (header, Repetitions.againWord :: rest ++ ["эм"]) := by
  obtain ⟨reading, read, equal⟩ := Option.map_eq_some_iff.mp parts
  let tail := Repetitions.againWord :: rest ++ ["эм"]
  let count := (takeNegationCount (takeFlag Restriction.marker reading.tail).2).1
  let stacked := List.replicate count "ли" ++ tail
  have negative : takeNegationCount stacked = (count, tail) :=
    takeNegationCount_replicate count tail (by simp [tail, Repetitions.againWord])
  have unmarked : takeFlag Restriction.marker stacked = (false, stacked) := by
    dsimp only [stacked, tail]
    generalize count = n
    cases n <;> rfl
  have marked : takeFlag Restriction.marker (Restriction.marker :: stacked) = (true, stacked) := by
    simp [takeFlag]
  have headEqual : (splitAfterArgument reading).1 = header := congrArg Prod.fst equal
  cases focused : (takeFlag Restriction.marker reading.tail).1 <;>
    rw [← headEqual] <;>
    simp only [splitAfterArgument, focused, Bool.false_eq_true, ite_false, ite_true,
      List.append_assoc, List.cons_append, List.nil_append, splitPrefix]
  · change (Quantifiers.readArgument (reading.surface ++ stacked)).map splitAfterArgument =
      some (reading.surface ++ List.replicate count "ли", tail)
    rw [Quantifiers.read_argument_with_tail read]
    simp [splitAfterArgument, unmarked, negative]
  · change (Quantifiers.readArgument (reading.surface ++ Restriction.marker :: stacked)).map splitAfterArgument =
      some (reading.surface ++ (Restriction.marker :: List.replicate count "ли"), tail)
    rw [Quantifiers.read_argument_with_tail read]
    simp [splitAfterArgument, marked, negative, List.append_assoc]

private theorem body_starts_after_negation (words header rest : List String)
    (parts : splitPrefix words = some (header, rest)) : rest.head? ≠ some "ли" := by
  obtain ⟨reading, _, equal⟩ := Option.map_eq_some_iff.mp parts
  have suffix : (splitAfterArgument reading).2 = rest := congrArg Prod.snd equal
  rw [← suffix]
  exact takeNegationCount_boundary _

theorem parse_full (context : List Clause) (clause : Clause)
    (canonical : Clause.parse clause.render = some clause) :
    parse context (full clause) = some (resolved clause) := by
  obtain ⟨header, rest, parts⟩ : ∃ header rest, splitPrefix clause.render = some (header, rest) := by
    obtain ⟨first, read⟩ := Clause.parse_reads_argument canonical
    exact ⟨(splitAfterArgument first).1, (splitAfterArgument first).2, by simp [splitPrefix, read]⟩
  have decoded : readFull (header ++ [Repetitions.againWord] ++ rest ++ ["эм"]) =
      some (resolved clause) := by
    unfold readFull readFullClause
    rw [header_with_question _ _ _ parts]
    have last : (rest ++ ["эм"]).getLast? = some "эм" := by simp
    have body : (rest ++ ["эм"]).dropLast = rest := by simp
    have afterNegation := body_starts_after_negation _ _ _ parts
    simp [takeFlag, last, body, afterNegation, header_rejoins _ _ _ parts, canonical]
  simp only [parse, full, parts, decoded] <;> rfl

theorem read_short (negative : Bool) (time : Time) :
    readShort (short negative time) = some (negative, time) := by
  cases negative <;> cases time <;> decide

theorem recover_short (action : Clause) (negative : Bool) (time : Time) :
    recover [action] (short negative time) =
      some (action.withTimeAndPolarity (Attempt.inheritedTime action.time time) negative) := by
  simp [recover, read_short]

theorem recover_quantified (clause : Quantifiers.Clause) (negative : Bool) (time : Time) :
    recover [.quantified clause] (short negative time) =
      some (.quantified { clause with predicate :=
        { clause.predicate with time := Attempt.inheritedTime clause.predicate.time time, negative } }) := by
  rw [recover_short]
  rfl

theorem recover_needs_one_action (context : List Clause) (words : List String)
    (notUnique : context.length ≠ 1) : recover context words = none := by
  cases context with
  | nil => rfl
  | cons action more =>
    cases more with
    | nil => contradiction
    | cons second rest => rfl

private def candidate (context : List Clause) (clause : Clause) : List String :=
  let time := match context with
    | [action] => if action.time.resolved == clause.time.resolved then .implicit else Attempt.explicitTime clause.time
    | _ => .implicit
  short clause.negative time

def compact (context : List Clause) (clause : Clause) : List String :=
  let written := candidate context clause
  if recover context written == some (resolved clause) &&
      written.length < (full clause).length &&
      (Phonology.unwantedResemblance written).isNone then written
  else full clause

theorem compact_preserves_question (context : List Clause) (clause : Clause)
    (canonical : Clause.parse clause.render = some clause) :
    parse context (compact context clause) = some (resolved clause) := by
  dsimp only [compact]
  split
  · rename_i accepted
    simp at accepted
    have notFull : readFull (candidate context clause) = none := by
      unfold candidate
      exact full_is_not_read_from_short _ _
    simp [parse, notFull, accepted.1.1]
  · exact parse_full context clause canonical

theorem compact_saves_words (context : List Clause) (clause : Clause)
    (shortened : compact context clause ≠ full clause) :
    (compact context clause).length < (full clause).length := by
  dsimp only [compact] at shortened ⊢
  split
  · rename_i accepted
    simp at accepted
    exact accepted.1.2
  · rename_i rejected
    simp [rejected] at shortened

#guard compact [.movement ⟨.inclusive, false, .neutral, .go, .past, false, some (.location, .garden)⟩]
    (.movement ⟨.inclusive, false, .neutral, .go, .future, false, some (.location, .garden)⟩) ==
  ["лу", "ролу", "эм"]
#guard (parse [] ["ролу", "эм"]).isNone

end Laiu.RepeatQuestions
