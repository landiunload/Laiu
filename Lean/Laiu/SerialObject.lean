import Laiu.ClauseLink

namespace Laiu.SerialObject
open Modality Syntax

abbrev Words := List String
structure Pair where
  first : SimpleAction
  second : SimpleAction
  deriving DecidableEq, Repr

def Pair.render (p : Pair) (short : Bool) : Words :=
  [p.first.subject.clearWord] ++ p.first.render ++
    (if short then [] else ["на",p.second.subject.clearWord]) ++ p.second.render

/-- A completed argument list is the left boundary. Perception, speech and
    attitude verbs could take a clause here, so use only physical actions. -/
def eligible (p : Pair) : Bool :=
  let a := p.first
  let b := p.second
  !a.negative && !b.negative && !a.continuing && !b.continuing &&
    a.subject == b.subject && a.verb.word != b.verb.word &&
    ["кэ","нум","ву","ко"].contains a.verb.word &&
    match a.arguments with
    | [.object (.nominal _) _] => true
    | _ => false

def full (xs : Words) : Option Pair := do
  let [left,right] := xs.splitOn "на" | none
  let a ← ClauseLink.action left
  let b ← ClauseLink.action right
  return ⟨a,b⟩

def splitAt (xs : Words) (i : Nat) : Option Pair := do
  let left := xs.take i
  let right := xs.drop i
  let a ← ClauseLink.action left
  let b ← ClauseLink.action (a.subject.clearWord :: right)
  let p := Pair.mk a b
  guard (eligible p && p.render true == xs)
  return p

def candidates (xs : Words) : List Pair :=
  (List.range xs.length).filterMap (splitAt xs)

def read (xs : Words) : Option Pair := do
  guard (!xs.contains "на" && (EmotionalContent.parseFinished xs).isNone &&
    (ActionPair.read xs).isNone && (Phonology.unwantedResemblance xs).isNone)
  let [p] := candidates xs | none
  let x ← p.first.render.getLast?
  let y ← p.second.render.head?
  guard (PhaseJoin.clear ClauseLink.stock x y)
  return p

/-- The writer vouches for co-reference. The listener receives only words. -/
def compact (same : Bool) (xs : Words) : Words :=
  match full xs with
  | none => xs
  | some p =>
    let ys := p.render true
    if same = true ∧ eligible p = true ∧ read ys = some p ∧ Coordination.syllables ys < Coordination.syllables xs
    then ys else xs

theorem restore {xs : Words} {same : Bool} (cut : compact same xs ≠ xs) :
    ∃ p, full xs = some p ∧ read (compact same xs) = some p ∧ same = true ∧
      Coordination.syllables (compact same xs) < Coordination.syllables xs := by
  unfold compact at *
  split <;> rename_i h
  · simp [h] at cut
  · dsimp only
    split
    · exact ⟨_,h,by simp_all⟩
    · simp_all

def Pair.meaning (m : Interpretation) (p : Pair) : Prop :=
  p.first.meaning m ∧ p.second.meaning m

theorem preserves (m : Interpretation) {xs : Words} {same : Bool} (cut : compact same xs ≠ xs) :
    ∃ q, (full xs).map (Pair.meaning m) = some q ∧
      (read (compact same xs)).map (Pair.meaning m) = some q := by
  obtain ⟨p,h,k,_⟩ := restore cut
  exact ⟨p.meaning m,by rw [h]; rfl,by rw [k]; rfl⟩

example : compact true ["и","кэ","ил","на","и","нум","ил"] = ["и","кэ","ил","нум","ил"] ∧
    compact true ["и","кэ","ло","ил","на","и","ки","лу"] = ["и","кэ","ло","ил","ки","лу"] ∧
    read ["и","пи","ир","ки"] = none ∧ read ["и","кэ","ил","ли","ки"] = none ∧
    read ["и","кэ","ил","кэ","ну"] = none := by native_decide

end Laiu.SerialObject
