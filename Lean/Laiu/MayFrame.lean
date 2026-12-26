import Laiu.Attribution
import Laiu.Coordination
import Laiu.Frames

/-! Experiment. Possibility applied to a pair of movements versus two
    separate possibilities. A shared world does not imply a shared time.
    No unspoken second stance, participant or right boundary is restored. -/
namespace Laiu.MayFrame
open Syntax

abbrev Words := List String

inductive Scope where
  | together | separately
  deriving Repr, DecidableEq

structure Pair where
  scope : Scope
  left : Phrase
  right : Phrase
  deriving Repr, DecidableEq

def Pair.render (p : Pair) : Words :=
  match p.scope with
  | .together => ["эли","тэ"] ++ Syntax.render p.left ++ ["на"] ++ Syntax.render p.right ++ ["эт"]
  | .separately => ["эли"] ++ Syntax.render p.left ++ ["на","эли"] ++ Syntax.render p.right

def Pair.holds {W : Type} (p : Pair) (event : Phrase → W → Prop) : Prop :=
  match p.scope with
  | .together => ∃ w, event p.left w ∧ event p.right w
  | .separately => (∃ w, event p.left w) ∧ (∃ w, event p.right w)

private def possible (words : Words) : Option Phrase := do
  let ⟨none,.possible,phrase⟩ ← Attribution.parse words | none
  return phrase

private def raw (ws : Words) : Option Pair := do
  if ws.take 2 == ["эли","тэ"] then
    let some (.frame inner .empty) := Frames.parse ws.tail | none
    let ⟨a,b,[]⟩ ← Coordination.parse .all (Frames.render inner) | none
    return ⟨.together, a, b⟩
  let [a,b] := ws.splitOn "на" | none
  return ⟨.separately, ← possible a, ← possible b⟩

def parse (ws : Words) : Option Pair :=
  (raw ws).filter (fun p => decide (p.render = ws))

theorem restored {ws : Words} {p : Pair} (h : parse ws = some p) :
    p.render = ws ∧ parse p.render = some p := by
  unfold parse at h
  obtain ⟨_,ok⟩ := Option.filter_eq_some_iff.mp h
  have eq := of_decide_eq_true ok
  exact ⟨eq, eq.symm ▸ h⟩

theorem separate_of_together {W : Type} (event : Phrase → W → Prop) (a b : Phrase) :
    Pair.holds ⟨.together,a,b⟩ event → Pair.holds ⟨.separately,a,b⟩ event := by
  rintro ⟨w,ha,hb⟩
  exact ⟨⟨w,ha⟩,⟨w,hb⟩⟩

/-- Two possible continuations, each with a different traveller.
    Either may leave. Neither continuation has both travellers leaving. -/
private def alternative (p : Phrase) (w : Bool) : Prop :=
  if p.person = .listener then w = true else w = false

def accepts {W : Type} (event : Phrase → W → Prop) (ws : Words) : Prop :=
  ∃ p, parse ws = some p ∧ p.holds event

theorem separate_is_weaker :
    accepts alternative ["эли","а","ки","лу","на","эли","о","ки","лу"] ∧
    ¬ accepts alternative ["эли","тэ","а","ки","лу","на","о","ки","лу","эт"] := by
  let a : Phrase := ⟨.listener,false,.neutral,.go,.future,false,none⟩
  let b : Phrase := { a with person := .woman }
  have one : parse ["эли","а","ки","лу","на","эли","о","ки","лу"] =
      some ⟨.separately,a,b⟩ := by decide +revert
  have two : parse ["эли","тэ","а","ки","лу","на","о","ки","лу","эт"] =
      some ⟨.together,a,b⟩ := by decide +revert
  simp [accepts,one,two,Pair.holds,alternative,a,b]

example : parse ["эли","а","ки","лу","на","о","ки","лу"] = none ∧
    parse ["эли","тэ","а","ки","лу","на","о","ки","лу"] = none ∧
    parse ["эли","тэ","а","ки","лу","на","роки","лу","эт"] = none ∧
    parse ["эли","тэ","а","ки","лу","эт","на","о","ки","лу","эт"] = none := by decide

end Laiu.MayFrame
