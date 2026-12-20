import Laiu.FlatSpeech

namespace Laiu.WhenClause

open EmotionalContent

/-- Fronted temporal clause and matrix assertion, in surface order.
    The relation between their meanings is supplied by the interpretation. -/
structure Pair where
  anchor : Statement
  main : Statement
  deriving DecidableEq, Repr

def parseParts (left right : List String) : Option Pair := do
  let first ← EmotionalContent.parse left
  let completed ← Pronouns.restoreSubject (FlatSpeech.subjectOf first) right
  return ⟨first, ← EmotionalContent.parse completed⟩

def parse (words : List String) : Option Pair := do
  let "луа" :: rest := words | none
  let [left, right] := rest.splitOn "," | none
  parseParts left right

def Pair.consequent (p : Pair) (share : Bool) : List String :=
  if share then
      Pronouns.shareSubject (FlatSpeech.subjectOf p.anchor) (FlatSpeech.subjectOf p.main) p.main.render
    else p.main.render

def render (p : Pair) (share : Bool) : List String :=
  ["луа"] ++ p.anchor.render ++ [","] ++ p.consequent share

/-- Require a valid long form too. No inference across a missing comma. -/
def compact? (p : Pair) : Option (List String) :=
  if parse (render p false) = some p then
    if parse (render p true) = some p then some (render p true)
    else some (render p false)
  else none

theorem recovers {p : Pair} {s : List String} (ok : compact? p = some s) :
    parse (render p false) = some p ∧ parse s = some p := by
  by_cases full : parse (render p false) = some p
  · refine ⟨full, ?_⟩
    by_cases small : parse (render p true) = some p
    · simp [compact?, full, small] at ok
      exact ok ▸ small
    · simp [compact?, full, small] at ok
      exact ok ▸ full
  · simp [compact?, full] at ok

theorem never_longer (p : Pair) : (render p true).length ≤ (render p false).length := by
  simp [render, Pair.consequent, Pronouns.shareSubject]
  split <;> simp

def Pair.meaning {W : Type} (p : Pair) (model : Model W)
    (during : (W → Prop) → (W → Prop) → Prop) : Prop :=
  during (p.anchor.meaning model) (p.main.meaning model)

theorem compact_meaning {W : Type} (model : Model W)
    (during : (W → Prop) → (W → Prop) → Prop)
    {p : Pair} {s : List String} (ok : compact? p = some s) :
    (parse s).map (fun q => q.meaning model during) = some (p.meaning model during) := by
  rw [(recovers ok).2]
  rfl

set_option maxHeartbeats 0

example : ((parse ["луа","и","ки",",","и","мэло","а"]).bind compact?) =
    some ["луа","и","ки",",","мэло","а"] := by decide
example : (parse ["луа","и","ки","ло",",","ли","роки","лу"]).map (·.main.render) =
    some ["и","ли","роки","лу"] := by decide
example : (parse ["луа","и","мэу","тэ","а","ки","лу","эт",",","роки"]).map (·.main.render) =
    some ["и","роки"] := by decide
example : (parse ["луа","и","ки",",","о","роки"]).map (·.main.render) =
    some ["о","роки"] := by decide
example : parse ["луа","и","ки","роки"] = none ∧
    parse ["луа","ки",",","роки"] = none ∧
    parse ["луа","и","ки",","] = none ∧
    parse ["луа","и","ки",",","роки",",","ру"] = none ∧
    parse ["луа","и","ки",",","ки","ну"] = none := by decide

end Laiu.WhenClause
