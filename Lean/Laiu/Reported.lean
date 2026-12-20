import Laiu.ActionPair
import Laiu.EmotionalContent

namespace Laiu.Reported
open Syntax EmotionalContent Modality

abbrev Words := List String

inductive Force where
  | message | directive
  deriving DecidableEq, Repr

structure Speech where
  speaker : Person
  recipient : Person
  time : Time
  force : Force
  child : SimpleAction
  deriving DecidableEq, Repr

def Speech.render (s : Speech) (short : Bool) : Words :=
  [s.speaker.clearWord,"мит"] ++ s.time.words ++ ["куа",s.recipient.clearWord,"тэ"] ++
    (if short then [] else [s.child.subject.clearWord]) ++
    (if s.force == .directive then ["мо"] else []) ++ s.child.render ++
    (if short then [] else ["эт"])

/-- Closed indirect speech. The directive is addressed to the explicitly
    named recipient. An informational report cannot omit its subject here. -/
def parse (short : Bool) (xs : Words) : Option Speech := do
  let src :: "мит" :: rest := xs | none
  let origin ← readClearPerson src
  let (t,rest) := takeTime rest
  let "куа" :: dst :: "тэ" :: tail := rest | none
  let recipient ← readClearPerson dst
  guard (origin != recipient)
  let (actor,body) ← if short then some (recipient,tail) else do
    let x :: ys := tail | none
    guard (ys.getLast? == some "эт")
    pure (← readClearPerson x,ys.dropLast)
  let (order,words) := takeFlag "мо" body
  guard (!short || (order && ActionPair.seam ShortJoin.occupied "тэ" "мо"))
  let some (.simple child) := EmotionalContent.parse (actor.clearWord :: words) | none
  guard (!order || (actor == recipient && child.time != .past))
  let r : Speech := ⟨origin,recipient,t,if order then .directive else .message,child⟩
  guard (r.render short == xs)
  return r

def compact (closed : Bool) (xs : Words) : Words :=
  match parse false xs with
  | none => xs
  | some r =>
    let ys := r.render true
    if closed = true ∧ r.force = .directive ∧ r.child.subject = r.recipient ∧
        parse true ys = some r ∧ Coordination.syllables ys < Coordination.syllables xs
    then ys else xs

theorem restore {closed : Bool} {xs : Words} (cut : compact closed xs ≠ xs) :
    ∃ r, parse false xs = some r ∧ closed = true ∧ r.force = .directive ∧
      r.child.subject = r.recipient ∧ parse true (compact closed xs) = some r ∧
      Coordination.syllables (compact closed xs) < Coordination.syllables xs := by
  unfold compact at *
  split <;> rename_i h
  · simp [h] at cut
  · dsimp only
    split
    · exact ⟨_,h,by assumption⟩
    · simp_all

/-- Requesting a proposition does not assert it. Both force and the
    addressee are visible to the speech relation, even for the same content. -/
structure Model (W : Type) where
  events : EmotionalContent.Model W
  say : W → Person → Person → Force → (W → Prop) → Prop

def Speech.meaning {W : Type} (r : Speech) (m : Model W) (w : W) : Prop :=
  (m.events.localModel w).time r.time
    (m.say w r.speaker r.recipient r.force ((Statement.simple r.child).meaning m.events))

theorem preserves {W : Type} (m : Model W) (w : W) {closed : Bool} {xs : Words}
    (cut : compact closed xs ≠ xs) :
    ∃ p, (parse false xs).map (·.meaning m w) = some p ∧
      (parse true (compact closed xs)).map (·.meaning m w) = some p := by
  obtain ⟨r,h,_,_,_,g,_⟩ := restore cut
  exact ⟨r.meaning m w,by rw [h]; rfl,by rw [g]; rfl⟩

example :
    compact true ["и","мит","ло","куа","о","тэ","о","мо","ли","ки","лу","эт"] =
      ["и","мит","ло","куа","о","тэ","мо","ли","ки","лу"] ∧
    (parse false ["и","мит","ло","куа","о","тэ","о","ли","ки","лу","эт"]).map Speech.force =
      some .message ∧
    parse true ["и","мит","куа","о","тэ","ли","ки"] = none ∧
    parse true ["и","мит","куа","о","тэ","мо","ки","ло"] = none ∧
    parse true ["и","мит","куа","о","тэ","мо","ки","эм"] = none ∧
    parse true ["и","мит","куа","о","тэ","мо","ки","на","ру"] = none ∧
    parse false ["и","мит","куа","о","тэ","у","мо","ки","эт"] = none ∧
    parse false ["и","мит","куа","о","тэ","о","мо","ки"] = none := by native_decide

end Laiu.Reported
