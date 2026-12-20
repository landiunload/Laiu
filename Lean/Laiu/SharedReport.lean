import Laiu.Reported

namespace Laiu.SharedReport
open Reported

/-- Only use a shared head when the referents, not merely their spellings,
    are known to agree. The missing argument is supplied by discourse. -/
def compatible {α : Type} [DecidableEq α] (bound : Bool)
    (speaker listener nextSpeaker nextListener : α) : Bool :=
  bound && speaker != listener && speaker == nextSpeaker && listener == nextListener

abbrev Pair := Words × Words

def header (xs : Words) := xs.takeWhile (· != "тэ")

/-- The second record begins at a marked clause boundary. Each content
    keeps its subject, polarity, time and explicit closing marker. -/
def read (bound short : Bool) (xs : Pair) : Option (Speech × Speech) := do
  let a ← parse false xs.1
  if short then guard (xs.2.head? == some "тэ")
  let b ← parse false (if short then header xs.1 ++ xs.2 else xs.2)
  guard (compatible bound a.speaker a.recipient b.speaker b.recipient &&
    a.time == b.time && a.force == .message && b.force == .message)
  return (a,b)

def restore (xs : Pair) : Pair := (xs.1,header xs.1 ++ xs.2)
def cost (xs : Pair) := Coordination.syllables xs.1 + Coordination.syllables xs.2

def compact (bound : Bool) (xs : Pair) : Pair :=
  match read bound false xs with
  | none => xs
  | some r =>
    let ys := (xs.1, xs.2.drop (header xs.1).length)
    if restore ys = xs ∧ read bound true ys = some r ∧ cost ys < cost xs then ys else xs

theorem recovered {bound : Bool} {xs : Pair} (cut : compact bound xs ≠ xs) :
    ∃ r, read bound false xs = some r ∧ read bound true (compact bound xs) = some r ∧
      restore (compact bound xs) = xs ∧ cost (compact bound xs) < cost xs := by
  unfold compact at *
  split <;> rename_i h
  · simp [h] at cut
  · dsimp only
    split
    · exact ⟨_,h,by simp_all⟩
    · simp_all

/-- Two reported propositions stay separate. No claim is made that the
    speaker asserted the conjunction or that either content is true. -/
def meaning {W : Type} (m : Model W) (w : W) (r : Speech × Speech) :=
  r.1.meaning m w ∧ r.2.meaning m w

theorem preserves {W : Type} (m : Model W) (w : W) {bound : Bool} {xs : Pair}
    (cut : compact bound xs ≠ xs) :
    ∃ p, (read bound false xs).map (meaning m w) = some p ∧
      (read bound true (compact bound xs)).map (meaning m w) = some p := by
  obtain ⟨r,h,k,_,_⟩ := recovered cut
  exact ⟨meaning m w r,by rw [h]; rfl,by rw [k]; rfl⟩

private def one := ["и","мит","ло","куа","о","тэ","о","ли","ки","лу","эт"]
private def two := ["и","мит","ло","куа","о","тэ","у","ру","ло","эт"]

example : compact true (one,two) = (one,["тэ","у","ру","ло","эт"]) ∧
    compact false (one,two) = (one,two) ∧
    read true false (one,two.set 0 "а") = none ∧
    read true false (one,two.set 4 "а") = none ∧
    read true false (one,two.set 2 "лу") = none ∧
    read true false (one,["и","мит","ло","куа","о","тэ","о","мо","ки","эт"]) = none ∧
    read true true (one,["тэ","ру","ло","эт"]) = none := by native_decide

end Laiu.SharedReport
