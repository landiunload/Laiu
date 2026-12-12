import Laiu.OpenQuestions

namespace Laiu.SpatialAnswers

open Syntax

/-- The shared part of the affirmative answer, in the respondent's perspective. -/
structure Context where
  lead : List String
  relation : Relation
  deriving DecidableEq, Repr

private def questionRelation : String → Option Relation
  | "эмбо" => some .location
  | "эмкуа" => some .direction
  | "эмэн" => some .source
  | _ => none

/-- The listener answers as "I". Third-person referents stay fixed across
    turns. Group membership of "we" and "you all" requires more context. -/
def answerPerson (p : Person) : Option Person :=
  match p with
  | .listener => some .speaker
  | .man | .woman | .neutral | .men | .women | .neutralPlural => some p
  | _ => none

private def readExplicitQuestion : List String → Option Context
  | "эмбо" :: subject :: "ри" :: rest => do
    let person ← readPerson (Pronouns.normalizeWord subject)
    let reply ← answerPerson person
    let (time, tail) := takeTime rest
    if tail.isEmpty then some ⟨[reply.word, "ри"] ++ time.words, .location⟩ else none
  | word :: body => do
    let relation ← questionRelation word
    let clause ← Syntax.parse body
    if clause.person = .listener ∧ clause.negative = false ∧ clause.spatial = none then
      pure ⟨render { clause with person := .speaker }, relation⟩
    else none
  | [] => none

def readQuestion (words : List String) (active : Option Directives.Addressee := none) : Option Context :=
  readExplicitQuestion (OpenQuestions.restore active words)

theorem location_question (active : Option Directives.Addressee) (p reply : Person)
    (time : Time) (clear : Bool) (known : answerPerson p = some reply) :
    readQuestion (["эмбо", if clear then p.clearWord else p.word, "ри"] ++ time.words) active =
      some ⟨[reply.word, "ри"] ++ time.words, .location⟩ := by
  cases clear <;> cases time <;>
    simp [readQuestion, Time.words, OpenQuestions.restore_preserves_clear_person,
      OpenQuestions.restore_preserves_explicit_person, readExplicitQuestion,
      Pronouns.normalize_clear, Pronouns.normalize_standard, readPerson_word, known, takeTime]

def compactQuestion (active : Option Directives.Addressee) (words : List String) : List String :=
  OpenQuestions.compact active (fun explicit => (readExplicitQuestion explicit).isSome) words

def short (place : Place) : List String := [place.word]

def marked (context : Context) (place : Place) : List String :=
  spatialWords (some (context.relation, place))

def full (context : Context) (place : Place) : List String := context.lead ++ marked context place

private def recoverMarked (context : Context) (answer : List String) : Option (List String) := do
  let some (relation, place) ← readSpatial answer | none
  if context.relation = relation then some (full context place) else none

def recover (active : Option Context) (answer : List String) : Option (List String) := do
  let context ← active
  match answer with
  | [word] => return full context (← readPlace word)
  | _ => recoverMarked context answer

theorem recover_short (context : Context) (place : Place) :
    recover (some context) (short place) = some (full context place) := by
  simp [recover, short]

theorem recover_marked (context : Context) (place : Place) :
    recover (some context) (marked context place) = some (full context place) := by
  change recoverMarked context (spatialWords (some (context.relation, place))) = _
  simp [recoverMarked, readSpatial_render]

/-- A wrong spatial role cannot be recovered by substituting the role from the question. -/
theorem recover_wrong_role (context : Context) (relation : Relation) (place : Place)
    (wrong : context.relation ≠ relation) :
    recover (some context) (spatialWords (some (relation, place))) = none := by
  change recoverMarked context (spatialWords (some (relation, place))) = none
  simp [recoverMarked, readSpatial_render, wrong]

theorem recover_requires_context (answer : List String) : recover none answer = none := rfl

/-- Repeating the same parsed question adds no ambiguity. -/
def recoverFrom (contexts : List Context) (answer : List String) : Option (List String) :=
  match (contexts.filterMap (fun context => recover (some context) answer)).eraseDups with
  | [reading] => some reading
  | _ => none

@[simp] theorem recoverFrom_singleton (context : Context) (answer : List String) :
    recoverFrom [context] answer = recover (some context) answer := by
  cases reading : recover (some context) answer <;> simp [recoverFrom, reading, List.eraseDups_cons]

theorem recoverFrom_refuses_conflict {contexts : List Context} {answer left right : List String}
    {first second : Context} (firstIn : first ∈ contexts) (secondIn : second ∈ contexts)
    (firstReading : recover (some first) answer = some left)
    (secondReading : recover (some second) answer = some right) (different : left ≠ right) :
    recoverFrom contexts answer = none := by
  have firstPossible : left ∈ (contexts.filterMap (fun context => recover (some context) answer)).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨first, firstIn, firstReading⟩)
  have secondPossible : right ∈ (contexts.filterMap (fun context => recover (some context) answer)).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨second, secondIn, secondReading⟩)
  unfold recoverFrom
  generalize (contexts.filterMap (fun context => recover (some context) answer)).eraseDups =
    readings at firstPossible secondPossible ⊢
  cases readings with
  | nil => rfl
  | cons only rest =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at firstPossible secondPossible
      exact False.elim (different (firstPossible.trans secondPossible.symm))
    | cons second rest => rfl

private def lastWords (utterance : List String) (count : Nat) : List String :=
  utterance.drop (utterance.length - count)

def compactFrom (contexts : List Context) (utterance : List String) : List String :=
  let bare := lastWords utterance 1
  let explicit := lastWords utterance 2
  if recoverFrom contexts bare = some utterance then bare
  else if recoverFrom contexts explicit = some utterance then explicit
  else utterance

def compact (active : Option Context) (utterance : List String) : List String :=
  compactFrom active.toList utterance

theorem compactFrom_recovers_original (contexts : List Context) (utterance : List String)
    (changed : compactFrom contexts utterance ≠ utterance) :
    recoverFrom contexts (compactFrom contexts utterance) = some utterance := by
  by_cases bare : recoverFrom contexts (lastWords utterance 1) = some utterance
  · simp [compactFrom, bare]
  · by_cases explicit : recoverFrom contexts (lastWords utterance 2) = some utterance
    · simp [compactFrom, bare, explicit]
    · exact False.elim (changed (by simp [compactFrom, bare, explicit]))

/-- A shortening is performed only when the omitted words are recovered exactly. -/
theorem compact_recovers_original (active : Option Context) (utterance : List String)
    (changed : compact active utterance ≠ utterance) :
    recover active (compact active utterance) = some utterance := by
  cases active with
  | none => simp [compact, compactFrom, recoverFrom] at changed
  | some context => simpa [compact] using compactFrom_recovers_original [context] utterance changed

theorem compactFrom_never_lengthens (contexts : List Context) (utterance : List String) :
    (compactFrom contexts utterance).length ≤ utterance.length := by
  by_cases bare : recoverFrom contexts (lastWords utterance 1) = some utterance
  · rw [show compactFrom contexts utterance = lastWords utterance 1 by simp [compactFrom, bare]]
    simp [lastWords]
  · by_cases explicit : recoverFrom contexts (lastWords utterance 2) = some utterance
    · rw [show compactFrom contexts utterance = lastWords utterance 2 by simp [compactFrom, bare, explicit]]
      simp [lastWords]
    · simp [compactFrom, bare, explicit]

theorem compact_never_lengthens (active : Option Context) (utterance : List String) :
    (compact active utterance).length ≤ utterance.length :=
  compactFrom_never_lengthens active.toList utterance

theorem compact_full (context : Context) (place : Place) :
    compact (some context) (full context place) = short place := by
  have suffix : lastWords (full context place) 1 = short place := by
    simp [lastWords, full, marked, short, spatialWords, List.drop_append]
  simp [compact, compactFrom, suffix, recover_short]

theorem full_and_short_word_counts (context : Context) (place : Place) :
    (short place).length = 1 ∧
      (marked context place).length = 2 ∧
      (full context place).length = context.lead.length + 2 := by
  simp [full, short, marked, spatialWords]

theorem recover_accepts_only_one_or_two_words (context : Context) {answer reconstructed : List String}
    (accepted : recover (some context) answer = some reconstructed) :
    answer.length = 1 ∨ answer.length = 2 := by
  cases answer with
  | nil => simp [recover, recoverMarked, readSpatial] at accepted
  | cons first tail =>
    cases tail with
    | nil => simp
    | cons second tail =>
      cases tail with
      | nil => simp
      | cons third rest => simp [recover, recoverMarked, readSpatial] at accepted

example : recover (readQuestion ["эмбо", "эмэ", "ри"] (some .one)) ["тив"] =
    some ["ээ", "ри", "ин", "тив"] := by decide
example : readQuestion ["эмбо", "амэ", "ри"] (some .one) = none := by decide
example : readQuestion ["эмбо", "эмэ", "ри", "лу", "ло"] = none := by decide
example : recoverFrom ([
    ["эмбо", "эмэ", "ри"], ["эмбо", "ри"]].filterMap (fun q => readQuestion q (some .one)))
    ["тив"] = none := by decide

example : recover (readQuestion ["эмбо", "а", "ри"]) ["ин", "тив"] =
    some ["и", "ри", "ин", "тив"] := by decide
example : recover (readQuestion ["эмкуа", "а", "ки", "лу"]) ["куа", "тив"] =
    some ["и", "ки", "лу", "куа", "тив"] := by decide
example : (readQuestion ["эмкуа", "ки", "лу"] (some .one)).isSome = true ∧
    readQuestion ["эмкуа", "ки", "лу"] (some .one) =
      readQuestion ["эмкуа", "а", "ки", "лу"] := by decide
example : readQuestion ["эмбо", "ри"] = none := by decide
example : recover (readQuestion ["эмэн", "а", "ки"]) ["эн", "тив"] =
    some ["и", "ки", "эн", "тив"] := by decide
example : recover (readQuestion ["эмэн", "а", "ки"]) ["ин", "тив"] = none := by decide
example : recover (readQuestion ["эмэн", "а", "ки"]) ["тив"] =
    some ["и", "ки", "эн", "тив"] := by decide
example : recover none ["тив"] = none := by decide
example : compactFrom [⟨["и", "ри"], .location⟩, ⟨["и", "ки", "лу"], .direction⟩]
    ["и", "ки", "лу", "куа", "тив"] = ["куа", "тив"] := by decide
example : compact (readQuestion ["эмкуа", "а", "ки", "лу"]) ["и", "ки", "ло", "куа", "тив"] =
    ["и", "ки", "ло", "куа", "тив"] := by decide

end Laiu.SpatialAnswers
