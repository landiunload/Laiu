import Laiu.YesNoQuestions
import Laiu.EmotionalContent
import Laiu.PolarityAnswers

namespace Laiu.EmotionalReplies

open Syntax Modality EmotionalContent

/-- The caller supplies one confirmed pending question in a two-person
    conversation and a shared temporal reference. No guess about an old turn. -/
structure Context where
  pending : List (List String)
  sameReferenceTime : Bool
  deriving DecidableEq, Repr

/-- Identities are supplied by the conversation, never inferred from pronouns.
    The parameters distinguish missing, stale and competing pending turns. -/
structure Turn where
  speaker : Nat
  listener : Nat
  referenceTime : Nat
  deriving DecidableEq, Repr

def Turn.reverses (answer question : Turn) : Bool :=
  question.speaker != question.listener &&
    answer.speaker == question.listener && answer.listener == question.speaker &&
    answer.referenceTime == question.referenceTime

theorem reversed_roles {answer question : Turn} (h : answer.reverses question = true) :
    question.speaker ≠ question.listener ∧ answer.speaker = question.listener ∧
    answer.listener = question.speaker ∧ answer.referenceTime = question.referenceTime := by
  simpa [Turn.reverses, and_assoc] using h

private def swap : Person → Option Person
  | .speaker => some .listener
  | .listener => some .speaker
  | _ => none

private def shiftArgument : Argument → Option Argument
  | .object (.person p) marked => do
    let other ← swap p
    return .object (.person other) marked
  | .object (.nominal n) marked => some (.object (.nominal n) marked)
  | _ => none

private def shift (action : SimpleAction) : Option SimpleAction := do
  let subject ← swap action.subject
  let arguments ← action.arguments.mapM shiftArgument
  return { action with subject, arguments }

def applyAnswer (answer : Particles.Answer) (action : SimpleAction) : SimpleAction :=
  { action with negative := if answer == .confirm then action.negative else !action.negative }

/-- Confirm or deny the entire questioned proposition. The bias of a
    question is not an extra assertion. -/
def recover (context : Context) (words : List String) : Option SimpleAction := do
  if !context.sameReferenceTime then none
  let [pending] := context.pending | none
  let someQuestion ← YesNoQuestions.parseAddressed (some .one) pending
  let .emotion action := someQuestion.predicate | none
  let answer ← PolarityAnswers.readAnswer words
  let shifted ← shift action
  let target := applyAnswer answer shifted
  if EmotionalContent.parse (Statement.simple target).render = some (.simple target) then
    some target
  else none

def expand (context : Context) (words : List String) : Option (List String) :=
  (recover context words).map (fun action => (Statement.simple action).render)

/-- Use this entry point for a dialogue log. In particular do not filter a
    collection of competing questions down to a convenient one. -/
def answerTurn (pending : List (Turn × List String)) (speaker : Turn) (reply : List String) :
    Option (List String) := do
  let [(question, words)] := pending | none
  if !speaker.reverses question then none
  expand ⟨[words], true⟩ reply

def compact? (context : Context) (target : SimpleAction) : Option (List String) :=
  if recover context ["ла"] = some target then some ["ла"]
  else if recover context ["ли"] = some target then some ["ли"]
  else none

theorem compact_recovers {context : Context} {target : SimpleAction} {words : List String}
    (h : compact? context target = some words) : recover context words = some target := by
  unfold compact? at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    exact ok
  · split at h
    · rename_i ok
      obtain rfl := Option.some.inj h
      exact ok
    · contradiction

/-- At the given reference world, denial negates the whole original
    proposition, including a proposition that was already negative. -/
theorem answer_truth (answer : Particles.Answer) (action : SimpleAction) (positive : Bool) :
    (if (applyAnswer answer action).negative then !positive else positive) =
      answer.correct (if action.negative then !positive else positive) := by
  cases answer <;> cases h : action.negative <;> cases positive <;>
    simp [applyAnswer, Particles.Answer.correct, h]

set_option maxRecDepth 8192
set_option maxHeartbeats 0

example : answerTurn [(⟨1,2,0⟩, ["тим","и","эм"])] ⟨2,1,0⟩ ["ла"] =
    some ["и","тим","а"] := by decide
example : answerTurn [(⟨1,2,0⟩, ["тим","и","эм"])] ⟨3,1,0⟩ ["ла"] = none := by decide
example : answerTurn [(⟨1,2,0⟩, ["тим","и","эм"])] ⟨2,1,1⟩ ["ла"] = none := by decide

example : expand ⟨[["тим", "и", "эм"]], true⟩ ["ла"] = some ["и", "тим", "а"] := by decide
example : expand ⟨[["тим", "и", "эм"]], true⟩ ["ли"] = some ["и", "ли", "тим", "а"] := by decide
example : expand ⟨[["рэл", "и", "лам"]], true⟩ ["ли"] = some ["и", "ли", "рэл", "а"] := by decide
example : expand ⟨[["ли", "нэм", "эм"]], true⟩ ["ла"] = some ["и", "ли", "нэм"] := by decide
example : expand ⟨[["ли", "нэм", "эм"]], true⟩ ["ли"] = some ["и", "нэм"] := by decide
example : expand ⟨[["и", "тим", "а", "эм"]], true⟩ ["ла"] = some ["а", "тим", "и"] := by decide
example : expand ⟨[["а", "ро", "ло", "и", "эм"]], true⟩ ["ла"] = some ["и", "ро", "ло", "а"] := by decide
example : expand ⟨[["тим", "и", "эм"]], false⟩ ["ла"] = none := by decide
example : expand ⟨[], true⟩ ["ла"] = none := by decide
example : expand ⟨[["тим", "и", "эм"], ["нэм", "эм"]], true⟩ ["ла"] = none := by decide
example : expand ⟨[["и", "тим", "а"]], true⟩ ["ла"] = none := by decide
example : expand ⟨[["а", "мэу", "тэ", "и", "роки", "лу", "эт", "эм"]], true⟩ ["ла"] = none := by decide
example : (match recover ⟨[["тим", "и", "эм"]], true⟩ ["ла"] with
  | some target => compact? ⟨[["тим", "и", "эм"]], true⟩ target == some ["ла"]
  | none => false) = true := by decide

end Laiu.EmotionalReplies
