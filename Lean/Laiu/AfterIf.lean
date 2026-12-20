import Laiu.IfClause
import Laiu.NarrativeSubject

namespace Laiu.AfterIf
open EmotionalContent FlatSpeech

abbrev Words := List String

/-- Two closed assertions. The second is outside the conditional's scope. -/
structure Reading where
  premise : IfClause.Reading
  next : Statement
  deriving DecidableEq, Repr

def actor (r : IfClause.Reading) := subjectOf r.clauses.anchor

def parse (first second : Words) : Option Reading := do
  let r ← IfClause.parse first
  guard (NarrativeSubject.third (actor r) && first == IfClause.render r true &&
    first.length < (IfClause.render r false).length)
  let words ← Pronouns.restoreSubject (actor r) second
  let next ← EmotionalContent.parse words
  let .simple _ := next | none
  let p := subjectOf next
  let (_,body) := Syntax.takeFlag "ли" words.tail
  let v :: tail := body | none
  guard (["ки","роки","ру"].contains v && [[],["ло"],["лэ"],["лу"]].contains tail &&
    words == next.render && (second == next.render ||
      second == Pronouns.shareSubject (actor r) p next.render))
  return ⟨r,next⟩

def compact (same : Bool) (first second : Words) : Words := Id.run do
  if !same then return second
  let some r := parse first second | return second
  if r.next.render == second && parse first second.tail == some r then return second.tail
  return second

def Reading.meaning {W : Type} (r : Reading) (m : IfClause.Model W) (w : W) : Prop :=
  r.premise.meaning m w ∧ r.next.meaning m.event w

theorem restore {same : Bool} {a b : Words} (cut : compact same a b ≠ b) :
    same = true ∧ ∃ r, parse a b = some r ∧ parse a (compact same a b) = some r ∧
      r.next.render = b ∧ compact same a b = b.tail := by
  cases same <;> simp [compact] at cut ⊢
  split at cut
  · next r ok =>
      simp [ok] at *
      split at cut
      · next h => simp_all
      · contradiction
  · contradiction

theorem preserves {W : Type} (m : IfClause.Model W) (w : W) {same : Bool} {a b : Words}
    (cut : compact same a b ≠ b) :
    ∃ p, (parse a b).map (·.meaning m w) = some p ∧
      (parse a (compact same a b)).map (·.meaning m w) = some p := by
  obtain ⟨_,r,h,g,_⟩ := restore cut
  exact ⟨r.meaning m w,by rw [h]; rfl,by rw [g]; rfl⟩

example :
    compact true ["ним","о","ки","ло",",","эли","роки","лу"] ["о","ли","ру","ло"] =
      ["ли","ру","ло"] ∧
    compact false ["им","у","ки",",","роки"] ["у","ру"] = ["у","ру"] ∧
    parse ["им","у","ки",",","о","роки"] ["ру"] = none ∧
    parse ["им","у","ки",",","у","роки"] ["ру"] = none ∧
    parse ["им","у","ки",",","роки"] ["мо","ру"] = none ∧
    parse ["им","у","ки",",","роки"] ["ру","эм"] = none ∧
    parse ["им","у","ки",",","роки"] ["ли","ли","ру"] = none ∧
    parse ["им","у","ки",",","роки"] ["ру","ка"] = none := by native_decide

/-- The caller needs an unambiguous antecedent. If number is already lost
    in the first sentence, the continuation cannot recover it from the audio. -/
example :
    Phonology.withoutSoundLength "имууки,роки" =
      Phonology.withoutSoundLength "имуки,роки" ∧
    parse ["им","уу","ки",",","роки"] ["ру"] = none ∧
    parse ["им","умэ","ки",",","роки"] ["ру"] = none ∧
    (parse ["им","у","ки",",","роки"] ["ру"]).isSome := by native_decide

end Laiu.AfterIf
