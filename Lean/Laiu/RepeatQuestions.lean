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

private def uniqueReading : List Clause → Option Clause
  | [] => none
  | first :: rest => if rest.all (· == first) then some first else none

private theorem unique_reading_iff (readings : List Clause) (clause : Clause) :
    uniqueReading readings = some clause ↔ clause ∈ readings ∧ ∀ other ∈ readings, other = clause := by
  cases readings with
  | nil => simp [uniqueReading]
  | cons first rest =>
    constructor
    · intro read
      simp [uniqueReading] at read
      obtain ⟨same, rfl⟩ := read
      refine ⟨by simp, ?_⟩
      intro other inside
      rcases List.mem_cons.mp inside with equal | inside
      · exact equal
      · exact same other inside
    · rintro ⟨_, same⟩
      have firstEq := same first (List.mem_cons_self ..)
      subst clause
      have restEq : rest.all (· == first) = true := List.all_eq_true.mpr fun other inside =>
        by simpa using same other (List.mem_cons_of_mem _ inside)
      simp [uniqueReading, restEq]

private theorem unique_reading_same_members (first second : List Clause)
    (same : ∀ clause, clause ∈ first ↔ clause ∈ second) : uniqueReading first = uniqueReading second := by
  apply Option.ext
  intro clause
  simp only [unique_reading_iff, same]

/-- Candidate actions are already expressed from the current speaker's perspective. -/
def recover (context : List Clause) (words : List String) : Option Clause := do
  let (negative, time) ← readShort words
  uniqueReading (context.map fun action =>
    action.withTimeAndPolarity (Attempt.inheritedTime action.time time) negative)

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
  simp [recover, read_short, uniqueReading]

theorem recover_short_iff (context : List Clause) (negative : Bool) (time : Time) (clause : Clause) :
    recover context (short negative time) = some clause ↔
      clause ∈ (context.map fun action => action.withTimeAndPolarity (Attempt.inheritedTime action.time time) negative) ∧
      ∀ action ∈ context, action.withTimeAndPolarity (Attempt.inheritedTime action.time time) negative = clause := by
  simp [recover, read_short, unique_reading_iff]

theorem recover_same_context (first second : List Clause) (words : List String)
    (same : ∀ clause, clause ∈ first ↔ clause ∈ second) : recover first words = recover second words := by
  cases read : readShort words with
  | none => simp [recover, read]
  | some markers =>
    rcases markers with ⟨negative, time⟩
    simp only [recover, read]
    apply unique_reading_same_members
    intro clause
    simp only [List.mem_map, same]

theorem recover_quantified (clause : Quantifiers.Clause) (negative : Bool) (time : Time) :
    recover [.quantified clause] (short negative time) =
      some (.quantified { clause with predicate :=
        { clause.predicate with time := Attempt.inheritedTime clause.predicate.time time, negative } }) := by
  rw [recover_short]
  rfl

private def preferredSound (first second : List String) : Bool :=
  let firstCount := Voice.junctionCount first
  let secondCount := Voice.junctionCount second
  firstCount < secondCount || (firstCount == secondCount && first.length ≤ second.length)

private def chooseCompact (read : List String → Option Clause) (clause : Clause)
    (baseline : List String) (candidates : List (List String)) : List String :=
  ((candidates.mergeSort preferredSound).find? fun written =>
    read written == some (resolved clause) && written.length < baseline.length &&
      Voice.junctionCount written ≤ Voice.junctionCount baseline &&
      (Phonology.unwantedResemblance written).isNone).getD baseline

private theorem compact_selection (read : List String → Option Clause) (clause : Clause)
    (baseline : List String) (candidates : List (List String))
    (shortened : chooseCompact read clause baseline candidates ≠ baseline) :
    read (chooseCompact read clause baseline candidates) = some (resolved clause) ∧
      (chooseCompact read clause baseline candidates).length < baseline.length ∧
      Voice.junctionCount (chooseCompact read clause baseline candidates) ≤ Voice.junctionCount baseline := by
  dsimp only [chooseCompact, Option.getD] at shortened ⊢
  split at shortened
  · rename_i written selected
    have accepted := List.find?_some selected
    simp at accepted
    exact ⟨accepted.1.1.1, accepted.1.1.2, accepted.1.2⟩
  · contradiction

def compact (context : List Clause) (clause : Clause) : List String :=
  chooseCompact (parse context) clause (full clause)
    [short clause.negative .implicit, short clause.negative (Attempt.explicitTime clause.time)]

theorem compact_preserves_question (context : List Clause) (clause : Clause)
    (canonical : Clause.parse clause.render = some clause) :
    parse context (compact context clause) = some (resolved clause) := by
  by_cases same : compact context clause = full clause
  · rw [same]
    exact parse_full context clause canonical
  · exact (compact_selection _ _ _ _ same).1

theorem compact_saves_words (context : List Clause) (clause : Clause)
    (shortened : compact context clause ≠ full clause) :
    (compact context clause).length < (full clause).length := by
  exact (compact_selection _ _ _ _ shortened).2.1

/-- Locate the first copy after the subject group and its predicate modifiers. -/
private def splitContinuingPredicate (words : List String) : Option (List String × String × List String) := do
  let (_, core) ← splitPrefix words
  let (_, core) := takeFlag Voice.passiveMarker core
  let (_, core) := takePhase core
  let verb :: tail := core | none
  if Morphology.verbs.contains verb then some (words.take (words.length - tail.length), verb, tail) else none

def continuingBody (clause : Clause) : List String :=
  match splitContinuingPredicate clause.render with
  | none => []
  | some (header, verb, tail) =>
    let (time, tail) := takeTime tail
    header ++ time.words ++ verb :: tail

def continuingFull (clause : Clause) : List String := continuingBody clause ++ ["эм"]

def continuingShort (verb : String) (negative : Bool) (time : Time) (retained : List String := []) : List String :=
  (if negative then ["ли"] else []) ++ [verb] ++ time.words ++ verb :: retained ++ ["эм"]

private def readShortContinuation (words : List String) : Option (String × Bool × Time × List String) := do
  let (negative, words) := takeNegation words
  let verb :: tail := words | none
  let (time, continuing, rest) := Repetitions.splitContinuation verb tail
  if continuing && rest.getLast? == some "эм" then some (verb, negative, time, rest.dropLast) else none

def continuingDependents (clause : Clause) : List String :=
  ((splitContinuingPredicate clause.render).map (fun (_, _, tail) => (takeTime tail).2)).getD []

private def continuationFrom (verb : String) (negative : Bool) (time : Time)
    (retained : List String) (clause : Clause) : Option Clause :=
  let recovered := clause.withTimeAndPolarity (Attempt.inheritedTime clause.time time) negative
  if verb == clause.verb && (retained.isEmpty || retained == continuingDependents recovered) then
    some recovered else none

def possibleContinuations (context : List Clause) (words : List String) : List Clause :=
  match readShortContinuation words with
  | none => []
  | some (verb, negative, time, retained) => context.filterMap (continuationFrom verb negative time retained)

def recoverContinuing (context : List Clause) (words : List String) : Option Clause :=
  uniqueReading (possibleContinuations context words)

theorem recover_continuing_iff (context : List Clause) (words : List String) (clause : Clause) :
    recoverContinuing context words = some clause ↔
      clause ∈ possibleContinuations context words ∧ ∀ other ∈ possibleContinuations context words, other = clause :=
  unique_reading_iff _ _

theorem recover_continuing_same_context (first second : List Clause) (words : List String)
    (same : ∀ clause, clause ∈ first ↔ clause ∈ second) :
    recoverContinuing first words = recoverContinuing second words := by
  unfold recoverContinuing
  apply unique_reading_same_members
  intro clause
  cases read : readShortContinuation words with
  | none => simp [possibleContinuations, read]
  | some markers =>
    rcases markers with ⟨verb, negative, time, retained⟩
    simp only [possibleContinuations, read, List.mem_filterMap, same]

def readContinuingClause (words : List String) : Option Clause := do
  let (header, verb, tail) ← splitContinuingPredicate words
  let (time, continuing, rest) := Repetitions.splitContinuation verb tail
  if continuing && rest.getLast? == some "эм" then Clause.parse (header ++ time.words ++ rest.dropLast)
  else none

def parseContinuing (context : List Clause) (words : List String) : Option Clause :=
  (readContinuingClause words).map resolved <|> recoverContinuing context words

private theorem supported_verb (clause : Clause) : Morphology.verbs.contains clause.verb = true := by
  cases clause with
  | movement phrase =>
    change Morphology.verbs.contains phrase.travel.word = true
    cases phrase.travel <;> decide
  | transfer reading =>
    change Morphology.verbs.contains reading.event.action.word = true
    cases reading.event.action <;> decide
  | quantified reading =>
    change Morphology.verbs.contains reading.predicate.verb.word = true
    cases reading.predicate.verb <;> decide

theorem recover_continuing (clause : Clause) (negative : Bool) (time : Time) :
    recoverContinuing [clause] (continuingShort clause.verb negative time) =
      some (clause.withTimeAndPolarity (Attempt.inheritedTime clause.time time) negative) := by
  have known := supported_verb clause
  have endOfNegation : ([clause.verb] ++ time.words ++ [clause.verb, "эм"]).head? ≠ some "ли" := by
    have verb : clause.verb ≠ "ли" := by
      intro same
      rw [same] at known
      contradiction
    simpa using verb
  have strip (count : Nat) :
      takeNegation (List.replicate count "ли" ++ ([clause.verb] ++ time.words ++ [clause.verb, "эм"])) =
        (count % 2 != 0, [clause.verb] ++ time.words ++ [clause.verb, "эм"]) :=
    takeNegation_replicate count _ endOfNegation
  have copies := Repetitions.split_continuation clause.verb time ["эм"] known
  have read : takeNegation (continuingShort clause.verb negative time) =
      (negative, clause.verb :: (time.words ++ [clause.verb, "эм"])) := by
    cases negative with
    | false => simpa [continuingShort, List.append_assoc] using strip 0
    | true => simpa [continuingShort, List.append_assoc] using strip 1
  simp [recoverContinuing, possibleContinuations, continuationFrom, uniqueReading, readShortContinuation, read, copies]

set_option maxHeartbeats 0 in
/-- The two short question patterns remain distinct without duration or word boundaries. -/
theorem continuing_short_sounds_distinct (clause : Clause) (continuing again : Bool)
    (continuingTime againTime : Time) :
    Phonology.withoutSoundLength (String.join (continuingShort clause.verb continuing continuingTime)) ≠
      Phonology.withoutSoundLength (String.join (short again againTime)) := by
  cases clause with
  | movement phrase =>
    simp only [Clause.verb]
    cases phrase.travel <;> cases continuing <;> cases again <;> cases continuingTime <;> cases againTime <;> decide
  | transfer reading =>
    simp only [Clause.verb]
    cases reading.event.action <;> cases continuing <;> cases again <;>
      cases continuingTime <;> cases againTime <;> decide
  | quantified reading =>
    simp only [Clause.verb]
    cases reading.predicate.verb <;> cases continuing <;> cases again <;>
      cases continuingTime <;> cases againTime <;> decide

def compactContinuing (context : List Clause) (clause : Clause) : List String :=
  let retained := continuingDependents (resolved clause)
  let times := [Time.implicit, Attempt.explicitTime clause.time]
  let candidates := times.flatMap fun time =>
    [continuingShort clause.verb clause.negative time, continuingShort clause.verb clause.negative time retained]
  chooseCompact (parseContinuing context) clause (continuingFull clause) candidates

theorem compact_continuing_keeps_reading (context : List Clause) (clause : Clause)
    (shortened : compactContinuing context clause ≠ continuingFull clause) :
    parseContinuing context (compactContinuing context clause) = some (resolved clause) ∧
      (compactContinuing context clause).length < (continuingFull clause).length ∧
      Voice.junctionCount (compactContinuing context clause) ≤ Voice.junctionCount (continuingFull clause) := by
  exact compact_selection _ _ _ _ shortened

#guard compact [.movement ⟨.inclusive, false, .neutral, .go, .past, false, some (.location, .garden)⟩]
    (.movement ⟨.inclusive, false, .neutral, .go, .future, false, some (.location, .garden)⟩) ==
  ["лу", "ролу", "эм"]
#guard (parse [] ["ролу", "эм"]).isNone

end Laiu.RepeatQuestions
