import Laiu.OpenQuestions
import Laiu.PolarityAnswers
import Laiu.Pronouns
import Laiu.Repetitions
import Laiu.Restriction

namespace Laiu.TransferAnswers

open Syntax

def Role.scope : Role → Restriction.Scope
  | .source => .source
  | .recipient => .recipient

private def readRole : String → Option Role
  | "эмэн" => some .source
  | "эмкуа" => some .recipient
  | _ => none

/-- A question to one addressee, asking for one participant of a transfer. -/
structure Context where
  role : Role
  action : Action
  phase : Phase
  time : Time
  result : Bool
  item : Item
  negative : Bool := false
  again : Bool := false
  knownOther : Option Person := none
  scope : Option Restriction.Scope := none
  deriving DecidableEq, Repr

private def readOther (role : Role) : List String → Option (Option Person × Bool)
  | [] => some (none, false)
  | marker :: word :: tail => do
    if marker != role.other.marker then none else
      let person ← readPerson (Pronouns.normalizeWord word)
      let (focused, tail) := takeFlag Restriction.marker tail
      if tail.isEmpty then some (some person, focused) else none
  | _ => none

private def readExplicitQuestion : List String → Option Context
  | interrogative :: words => do
    let role ← readRole interrogative
    let (askedFocus, words) := takeFlag Restriction.marker words
    let "а" :: rest := words | none
    let (actorFocus, rest) := takeFlag Restriction.marker rest
    let (negative, rest) := takeNegation rest
    let (again, rest) := takeFlag Repetitions.againWord rest
    let (phase, rest) := takePhase rest
    let action ← rest.head?.bind readAction
    let (time, rest) := takeTime rest.tail
    let (result, rest) := takeFlag "ка" rest
    let (actionFocus, rest) := takeFlag Restriction.marker rest
    let item ← rest.head?.bind readItem
    let (itemFocus, rest) := takeFlag Restriction.marker rest.tail
    let (knownOther, otherFocus) ← readOther role rest
    let scope ← Restriction.readScope [(role.scope, askedFocus), (.actor, actorFocus),
      (.action, actionFocus), (.item, itemFocus), (role.other.scope, otherFocus)]
    return ⟨role, action, phase, time, result, item, negative, again, knownOther, scope⟩
  | _ => none

private def splitAskedFocus : List String → Bool × List String
  | interrogative :: rest =>
    let (focused, rest) := takeFlag Restriction.marker rest
    (focused, interrogative :: rest)
  | [] => (false, [])

private def putAskedFocus (focused : Bool) : List String → List String
  | interrogative :: rest => interrogative :: (if focused then Restriction.marker :: rest else rest)
  | [] => []

private def restoreSubject (active : Option Directives.Addressee) (words : List String) : List String :=
  let (focused, bare) := splitAskedFocus words
  putAskedFocus focused (OpenQuestions.restore active bare)

/-- Fixed perspective: keep the other participant as named in the question.
    For a change of speaker use readForReply before recover or compact. -/
def readQuestion (words : List String) (active : Option Directives.Addressee := none) : Option Context :=
  readExplicitQuestion (restoreSubject active words)

/-- In a two-person dialogue only the participant already named in the
    question changes perspective. The new answer is in the respondent's
    own words. Unresolved groups require an explicit reply. -/
def readForReply (words : List String) (active : Option Directives.Addressee := none) :
    Option Context := do
  let question ← readQuestion words active
  let other ← question.knownOther.mapM PolarityAnswers.replyPerson
  return { question with knownOther := other }

/-- The source or recipient carried over from the question denotes the
    same participant after the speakers exchange roles. -/
theorem readForReply_same_reference {words : List String} {active : Option Directives.Addressee}
    {question reply : Context} (asked : readQuestion words active = some question)
    (answered : readForReply words active = some reply) {α : Type} (before after : Person → α)
    (same : ∀ p q, PolarityAnswers.replyPerson p = some q → after q = before p) :
    reply.knownOther.map after = question.knownOther.map before := by
  unfold readForReply at answered
  rw [asked] at answered
  cases h : question.knownOther with
  | none =>
    simp [h] at answered
    subst reply
    rfl
  | some p =>
    cases moved : PolarityAnswers.replyPerson p with
    | none => simp [h, moved] at answered
    | some q =>
      simp [h, moved] at answered
      subst reply
      simp [same p q moved]

def compactQuestion (active : Option Directives.Addressee) (words : List String) : List String :=
  let (focused, bare) := splitAskedFocus words
  let valid := fun explicit => (readExplicitQuestion (putAskedFocus focused explicit)).isSome
  let short := putAskedFocus focused (OpenQuestions.compact active valid bare)
  if restoreSubject active short == words &&
      (Phonology.sharedVowelBoundaries short).length ≤ (Phonology.sharedVowelBoundaries words).length
  then short else words

theorem compactQuestion_preserves_scope (active : Option Directives.Addressee) (words : List String)
    (changed : compactQuestion active words ≠ words) :
    readQuestion (compactQuestion active words) active = readExplicitQuestion words := by
  dsimp only [compactQuestion] at changed ⊢
  split
  · rename_i admissible
    simp at admissible
    exact congrArg readExplicitQuestion admissible.1
  · rename_i inadmissible
    rw [ite_eq_right inadmissible] at changed
    exact False.elim (changed rfl)

private def otherWords (context : Context) : List String :=
  context.knownOther.toList.flatMap fun person =>
    [context.role.other.marker, person.word] ++ Restriction.mark context.scope context.role.other.scope

private def afterAnswer (context : Context) : List String :=
  Restriction.mark context.scope context.role.scope ++
    (if context.role == .source then otherWords context else [])

private def beforeAnswer (context : Context) : List String :=
  ["и"] ++ Restriction.mark context.scope .actor ++ (if context.negative then ["ли"] else []) ++
  (if context.again then [Repetitions.againWord] else []) ++
  context.phase.words ++ [context.action.word] ++ context.time.words ++
  (if context.result then ["ка"] else []) ++ Restriction.mark context.scope .action ++
  [context.item.word] ++ Restriction.mark context.scope .item ++
  (if context.role == .recipient then otherWords context else []) ++ [context.role.marker]

def full (context : Context) (person : Person) : List String :=
  beforeAnswer context ++ person.word :: afterAnswer context

private def readAnswer (role : Role) : List String → Option Person
  | [word] => readPerson (Pronouns.normalizeWord word)
  | [marker, word] => if marker = role.marker then readPerson (Pronouns.normalizeWord word) else none
  | _ => none

def recover (active : Option Context) (words : List String) : Option (List String) := do
  let context ← active
  let person ← readAnswer context.role words
  return full context person

theorem recover_short (context : Context) (person : Person) :
    recover (some context) [person.word] = some (full context person) := by
  simp [recover, readAnswer, Pronouns.normalize_standard, readPerson_word]

theorem recover_marked (context : Context) (person : Person) :
    recover (some context) [context.role.marker, person.word] = some (full context person) := by
  simp [recover, readAnswer, Pronouns.normalize_standard, readPerson_word]

theorem recover_requires_context (words : List String) : recover none words = none := rfl

theorem answer_has_at_least_one_word (context : Context) {words expanded : List String}
    (accepted : recover (some context) words = some expanded) : 1 ≤ words.length := by
  cases words with
  | nil => simp [recover, readAnswer] at accepted
  | cons _ _ => simp

theorem recover_rejects_wrong_role (context : Context) (role : Role) (word : String)
    (different : role ≠ context.role) :
    recover (some context) [role.marker, word] = none := by
  have markers : role.marker ≠ context.role.marker := by
    cases role <;> cases expected : context.role <;> simp_all [Role.marker]
  simp [recover, readAnswer, markers]

private def shortCandidate (active : Option Context) (utterance : List String) : List String :=
  let suffixLength := (active.map (fun context => (afterAnswer context).length)).getD 0
  ((utterance.reverse.drop suffixLength).head?).toList

def compact (active : Option Context) (utterance : List String) : List String :=
  let candidate := shortCandidate active utterance
  if recover active candidate = some utterance then candidate else utterance

theorem compact_recovers_original (active : Option Context) (utterance : List String)
    (changed : compact active utterance ≠ utterance) :
    recover active (compact active utterance) = some utterance := by
  by_cases allowed : recover active (shortCandidate active utterance) = some utterance
  · simp [compact, allowed]
  · exact False.elim (changed (by simp [compact, allowed]))

theorem compact_full (context : Context) (person : Person) :
    compact (some context) (full context person) = [person.word] := by
  have wanted : shortCandidate (some context) (full context person) = [person.word] := by
    simp [shortCandidate, full, List.reverse_append]
  simp [compact, wanted, recover_short]

theorem short_saves_at_least_four_words (context : Context) (person : Person) :
    (compact (some context) (full context person)).length + 4 ≤ (full context person).length := by
  rw [compact_full]
  simp only [full, beforeAnswer, List.length_append, List.length_cons, List.length_nil]
  omega

theorem short_has_no_word_junction (person : Person) :
    Phonology.sharedVowelBoundaries [person.word] = [] := rfl

example : recover (readQuestion ["эмкуа", "а", "му", "лу", "ил"]) ["а"] =
    some ["и", "му", "лу", "ил", "куа", "а"] := by decide
example : recover (readQuestion ["эмкуа", "му", "лу", "ил"] (some .one)) ["а"] =
    some ["и", "му", "лу", "ил", "куа", "а"] := by decide
example : compactQuestion (some .group) ["эмкуа", "а", "му", "лу", "ил"] =
    ["эмкуа", "а", "му", "лу", "ил"] := by decide

example : recover (readQuestion ["эмэн", "а", "кэ", "ло", "ка", "вус"]) ["эн", "у"] =
    some ["и", "кэ", "ло", "ка", "вус", "эн", "у"] := by decide

example : compact (readQuestion ["эмкуа", "а", "му", "лу", "ил"]) ["и", "му", "ло", "ил", "куа", "а"] =
    ["и", "му", "ло", "ил", "куа", "а"] := by decide

example : readQuestion ["эмкуа", "аа", "му", "ил"] = none := by decide
example : readQuestion ["эмкуа", "а", "му", "ил", "куа", "о"] = none := by decide
example : recover (readQuestion ["эмкуа", "ролу", "му", "лу", "ил", "эн", "о"] (some .one)) ["а"] =
    some ["и", "ролу", "му", "лу", "ил", "эн", "о", "куа", "а"] := by decide
example : compact (readQuestion ["эмэн", "а", "ли", "ролу", "кэ", "ло", "вус", "куа", "о"])
    ["и", "ли", "ролу", "кэ", "ло", "вус", "эн", "у", "куа", "о"] = ["у"] := by decide
example : recover (readQuestion ["эмкуа", "а", "ролу", "му", "лу", "ил"]) ["амэ"] =
    some ["и", "ролу", "му", "лу", "ил", "куа", "аа"] := by decide
example : recover (readQuestion ["эмкуа", "ролу", "му", "лу", "ил", "бу"] (some .one)) ["а"] =
    some ["и", "ролу", "му", "лу", "ил", "бу", "куа", "а"] := by decide
example : recover (readQuestion ["эмкуа", "бу", "ролу", "му", "лу", "ил"] (some .one)) ["а"] =
    some ["и", "ролу", "му", "лу", "ил", "куа", "а", "бу"] := by decide
example : compactQuestion (some .one) ["эмкуа", "а", "бу", "му", "ил"] =
    ["эмкуа", "а", "бу", "му", "ил"] := by decide
example : compactQuestion (some .one) ["эмкуа", "бу", "а", "му", "ил"] =
    ["эмкуа", "бу", "му", "ил"] := by decide
example : readQuestion ["эмкуа", "бу", "а", "му", "ил", "бу"] = none := by decide

example : recover (readForReply ["эмэн", "а", "му", "лу", "ил", "куа", "и", "бу"]) ["эн", "а"] =
    some ["и", "му", "лу", "ил", "эн", "а", "куа", "а", "бу"] := by decide
example : compact (readForReply ["эмкуа", "му", "лу", "ил", "эн", "а"] (some .one))
    ["и", "му", "лу", "ил", "эн", "и", "куа", "у"] = ["у"] := by decide
example : readForReply ["эмкуа", "а", "му", "ил", "эн", "имэ"] = none := by decide

end Laiu.TransferAnswers
