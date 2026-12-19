import Laiu.WarmTurns

/-! A two-answer rehearsal, not a decoder for unrestricted speech.
    Both speakers must know the question and the pair of answers.
    The channel erases length, then at most one segment, then length again. -/
namespace Laiu.ClearFeelings

open WarmTurns EmotionalReplies Phonology

abbrev Pair := Words × Words

/-- First the confirmation, then the denial. No inferred polarity from the
    question's spelling, and no default when either answer is unsupported. -/
def meanings (past : History) (now : Turn) : Option Pair := do
  let yes ← answerTurn past now ["ла"]
  let no ← answerTurn past now ["ли"]
  return (yes,no)

def variants (particle : String) (full : Words) : List Words :=
  [[particle],full,particle :: full]

def choices (m : Pair) : List Pair :=
  (variants "ла" m.1).flatMap fun a => (variants "ли" m.2).map fun b => (a,b)

def possible (ws : Words) : List String :=
  let s := withoutSoundLength (String.join ws)
  s :: OwnerSpeech.drops .either s

def separate (p : Pair) : Bool :=
  (possible p.1).all fun s => !(possible p.2).contains s

def cost (p : Pair) := ((p.1 ++ p.2).map vowelBeats).sum

def shortest (m : Pair) : List Pair :=
  let clear := (choices m).filter separate
  clear.filter fun p => clear.all fun q => cost p ≤ cost q

/-- Ambiguous and unknown sounds both require clarification. -/
def hear (m p : Pair) (s : String) : Option Words :=
  match (possible p.1).contains s, (possible p.2).contains s with
  | true, false => some m.1
  | false, true => some m.2
  | _, _ => none

theorem shortest_recovers {m p : Pair} (best : p ∈ shortest m) :
    p ∈ choices m ∧
    (∀ q ∈ choices m, separate q = true → cost p ≤ cost q) ∧
    (∀ s ∈ possible p.1, hear m p s = some m.1) ∧
    (∀ s ∈ possible p.2, hear m p s = some m.2) := by
  obtain ⟨selected,least⟩ := List.mem_filter.mp best
  obtain ⟨allowed,ok⟩ := List.mem_filter.mp selected
  have disjoint : ∀ s ∈ possible p.1, s ∉ possible p.2 := by
    simpa [separate, List.all_eq_true] using ok
  refine ⟨allowed,?_,?_,?_⟩
  · intro q h sep
    exact of_decide_eq_true (List.all_eq_true.mp least q (List.mem_filter.mpr ⟨h,sep⟩))
  · intro s h
    simp [hear,h,disjoint s h]
  · intro s h
    have other : s ∉ possible p.1 := fun both => disjoint s both h
    simp [hear,h,other]

def fearQuestion (neg : Bool) : Words :=
  if neg then ["ли","нэм","эм"] else ["нэм","эм"]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem fear_meaning (neg : Bool) (asked now : Turn) (ok : now.reverses asked = true) :
    meanings [(asked,fearQuestion neg)] now =
      some (if neg then (["и","ли","нэм"],["и","нэм"]) else (["и","нэм"],["и","ли","нэм"])) := by
  cases neg <;> simp only [meanings,answerTurn,ok, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, fearQuestion] <;> decide

/-- The contexts reverse which particle means the absence of fear. -/
theorem fear_shortest (neg : Bool) (asked now : Turn) (ok : now.reverses asked = true) :
    (meanings [(asked,fearQuestion neg)] now).map shortest =
      some [if neg then (["ла"],["и","нэм"]) else (["и","нэм"],["ли"])] := by
  rw [fear_meaning _ _ _ ok]
  cases neg <;> decide

example : "л" ∈ possible ["ла"] ∧ "л" ∈ possible ["ли"] := by decide
example : "инэм" ∈ possible ["и","ли","нэм"] ∧ "инэм" ∈ possible ["и","нэм"] := by decide

end Laiu.ClearFeelings
