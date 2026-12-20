import Laiu.ActionPair
import Laiu.DialogueTrial
import Laiu.EmotionalContent

namespace Laiu.Addressee
open Syntax EmotionalContent Modality

abbrev Words := List String

structure Reading where
  question : Bool
  event : SimpleAction
  deriving DecidableEq, Repr

def finish (question : Bool) (xs : Words) := if question then xs ++ ["эм"] else xs

def split (xs : Words) : Bool × Words :=
  if xs.getLast? == some "эм" then (true,xs.dropLast) else (false,xs)

/-- A final, audible pronoun, never a second noun or a source.
    Do not accept reduced plural pronouns which depend on length alone. -/
def full (xs : Words) : Option Reading := do
  let (q,body) := split xs
  let p ← readClearPerson (← body.getLast?)
  let some (.simple a) := EmotionalContent.parse body | none
  let [.object (.nominal _) false, .transfer .recipient (.person who)] := a.arguments | none
  guard (["му","мит"].contains a.verb.word && p == who && a.subject != p)
  return ⟨q,a⟩

def clear (n p : String) : Bool :=
  let stock := ShortJoin.occupied
  let a := Phonology.withoutSoundLength n
  let b := Phonology.withoutSoundLength p
  ActionPair.seam stock n p && !DialogueTrial.canSplit ((stock.erase a).erase b) (a ++ b) true &&
    (Phonology.unwantedResemblance [n,p]).isNone

def read (xs : Words) : Option Reading := do
  let (q,body) := split xs
  let p ← body.getLast?
  let rest := body.dropLast
  guard ((readClearPerson p).isSome && clear (← rest.getLast?) p &&
    (EmotionalContent.parse body).isNone && !body.contains "куа")
  full (finish q (rest ++ ["куа",p]))

def compact (xs : Words) : Words :=
  match full xs with
  | none => xs
  | some r =>
    let ys := xs.erase "куа"
    if read ys = some r ∧ Coordination.syllables ys + 2 = Coordination.syllables xs then ys else xs

theorem restore {xs : Words} (cut : compact xs ≠ xs) :
    ∃ r, full xs = some r ∧ read (compact xs) = some r ∧
      Coordination.syllables (compact xs) + 2 = Coordination.syllables xs := by
  unfold compact at *
  split <;> rename_i h
  · simp [h] at cut
  · dsimp only
    split
    · exact ⟨_,h,by assumption⟩
    · simp_all

/-- Two possible answers to a polar question. A statement only asserts the first. -/
def Reading.contents {W : Type} (r : Reading) (m : Model W) : List (W → Prop) :=
  let claim := (Statement.simple r.event).meaning m
  if r.question then [claim,fun w => ¬ claim w] else [claim]

theorem preserves {W : Type} (m : Model W) {xs : Words} (cut : compact xs ≠ xs) :
    ∃ c, (full xs).map (·.contents m) = some c ∧
      (read (compact xs)).map (·.contents m) = some c := by
  obtain ⟨r,h,g,_⟩ := restore cut
  exact ⟨r.contents m,by rw [h]; rfl,by rw [g]; rfl⟩

example :
    compact ["и","му","вус","куа","у"] = ["и","му","вус","у"] ∧
    compact ["и","мит","бэ","куа","а","эм"] = ["и","мит","бэ","а","эм"] ∧
    compact ["и","му","ил","куа","а"] = ["и","му","ил","куа","а"] ∧
    read ["и","му","ил","а"] = none ∧ read ["и","му","вус","уу"] = none ∧
    read ["и","кэ","вус","у"] = none ∧ read ["и","му","вус","ир"] = none ∧
    read ["и","му","вус","эн","а","у"] = none ∧ read ["и","му","вус","куа","у"] = none ∧
    read ["и","мит","бэ","а","эм","эм"] = none ∧ read ["и","мит","а"] = none ∧
    read ["и","мит","бэ","и"] = none ∧ read ["и","ки","вус","у"] = none := by native_decide

end Laiu.Addressee
