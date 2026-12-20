import Laiu.PhaseJoin

namespace Laiu.ClauseLink
open Syntax EmotionalContent Modality

abbrev Words := List String

inductive Link where
  | cause | contrast
  deriving DecidableEq, Repr

def Link.word : Link → Bool → String
  | .cause, false => "риа"
  | .cause, true => "ран"
  | .contrast, false => "эна"
  | .contrast, true => "нат"

def stock := (PhaseJoin.stock.insert "ран").insert "нат"
def available := ["ран","нат"].all fun w =>
  !PhaseJoin.stock.toList.any (·.contains w) && !DialogueTrial.canSplit stock w true

structure Pair where
  first : SimpleAction
  link : Link
  second : SimpleAction
  deriving DecidableEq, Repr

def Pair.render (p : Pair) (short : Bool) : Words :=
  [p.first.subject.clearWord] ++ p.first.render ++ [",",p.link.word short] ++
    (if short && p.link == .cause then [] else [p.second.subject.clearWord]) ++ p.second.render

def action (xs : Words) : Option SimpleAction := do
  let some (.simple a) := EmotionalContent.parse xs | none
  guard (a.subject.clearWord :: a.render == xs)
  return a

/-- A pause marks the join. A causal subject can be inherited. A contrast
    must keep its own subject, even when both referents happen to coincide. -/
def parse (short : Bool) (xs : Words) : Option Pair := do
  let [left,marker :: body] := xs.splitOn "," | none
  let a ← action left
  let some link := [Link.cause,.contrast].find? (fun l => l.word short == marker) | none
  let first :: _ := body | none
  if short then
    guard (available && PhaseJoin.clear stock marker first &&
      (Phonology.unwantedResemblance (marker :: body)).isNone)
  let b ← action (if short && link == .cause then a.subject.clearWord :: body else body)
  let r : Pair := ⟨a,link,b⟩
  guard (r.render short == xs)
  return r

def compact (closed : Bool) (xs : Words) : Words :=
  match parse false xs with
  | none => xs
  | some p =>
    let ys := p.render true
    if closed = true ∧ parse true ys = some p ∧ Coordination.syllables ys < Coordination.syllables xs
    then ys else xs

theorem restore {xs : Words} {c : Bool} (cut : compact c xs ≠ xs) :
    ∃ p, parse false xs = some p ∧ parse true (compact c xs) = some p ∧ c = true ∧
      Coordination.syllables (compact c xs) < Coordination.syllables xs := by
  unfold compact at *
  split <;> rename_i h
  · simp [h] at cut
  · dsimp only
    split
    · exact ⟨_,h,by simp_all⟩
    · simp_all

structure Relations (W : Type) where
  causes : W → SimpleAction → SimpleAction → Prop
  contrasts : W → SimpleAction → SimpleAction → Prop

def Pair.meaning {W : Type} (m : Model W) (rel : Relations W) (w : W) (p : Pair) : Prop :=
  p.first.meaning (m.localModel w) ∧ p.second.meaning (m.localModel w) ∧
    match p.link with
    | .cause => rel.causes w p.second p.first
    | .contrast => rel.contrasts w p.first p.second

theorem preserves {W : Type} (m : Model W) (rel : Relations W) (w : W)
    {c : Bool} {xs : Words} (cut : compact c xs ≠ xs) :
    ∃ q, (parse false xs).map (Pair.meaning m rel w) = some q ∧
      (parse true (compact c xs)).map (Pair.meaning m rel w) = some q := by
  obtain ⟨p,h,g,_⟩ := restore cut
  exact ⟨p.meaning m rel w,by rw [h]; rfl,by rw [g]; rfl⟩

example : compact true ["и","ли","нум","ил",",","риа","и","ли","сум","ил"] =
      ["и","ли","нум","ил",",","ран","ли","сум","ил"] ∧
    compact true ["и","ки",",","эна","у","ли","ки"] = ["и","ки",",","нат","у","ли","ки"] ∧
    compact true ["и","ки",",","риа","у","пи","ну"] = ["и","ки",",","риа","у","пи","ну"] ∧
    parse true ["и","ки",",","ран","но"] = none ∧
    parse true ["и","ки",",","нат","ли","ки"] = none ∧
    parse true ["и","ки",",","нат","о","ли","ки"] = none ∧
    parse true ["и","ки","ран","ли","ки"] = none ∧
    parse true ["и","ки",",","ран","ли","ки","эм"] = none := by native_decide

end Laiu.ClauseLink
