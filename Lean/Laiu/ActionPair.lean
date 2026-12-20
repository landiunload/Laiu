import Laiu.Coordination
import Laiu.Destination

namespace Laiu.ActionPair
open Syntax Coordination

abbrev Words := List String

/-- Check any second split into two known words, including a one-sound
    overlap. E.g. ки ру and ки иру have the same sound after reduction. -/
def seam (pool : Std.HashSet String) (left right : String) : Bool := Id.run do
  let a := Phonology.withoutSoundLength left
  let b := Phonology.withoutSoundLength right
  let chars := (a ++ b).toList
  if left.toList.getLast? == right.toList.head? || pool.contains (a ++ b) then return false
  for i in [1:chars.length] do
    if !pool.contains (String.ofList (chars.take i)) then continue
    if i != a.length && pool.contains (String.ofList (chars.drop i)) then return false
    if i > 1 && pool.contains (String.ofList (chars.drop (i-1))) then return false
  return true

/-- Two independent predicates, both affirmative. No modal complement, verb
    repetition, subject change, shared time frame or omitted spatial relation. -/
def splitAt (xs : Words) (i : Nat) : Option Chain := do
  let left := xs.take i
  let right := xs.drop i
  let a ← Syntax.parse left
  let b ← Syntax.parse (a.person.word :: right)
  guard (!a.negative && !b.negative && a.travel != b.travel &&
    left == Syntax.render a && right == (Syntax.render b).tail)
  let x ← left.getLast?
  let y ← right.head?
  guard (seam ShortJoin.occupied x y &&
    (Phonology.unwantedResemblance xs).isNone)
  return ⟨a,b,[]⟩

def candidates (xs : Words) : List Chain :=
  (List.range xs.length).filterMap (splitAt xs)

def read (xs : Words) : Option Chain := do
  guard (!xs.contains "на" && (Syntax.parse xs).isNone &&
    (Destination.implicitGoal xs).isNone)
  let [c] := candidates xs | none
  return c

/-- The listener uses only the shorter surface. Keep the conjunction if
    either side cannot be read or if the new reading changes either action. -/
def compact (xs : Words) : Words :=
  match Coordination.parse .all xs with
  | none => xs
  | some c =>
    let short := xs.erase "на"
    if read short = some c ∧ syllables short + 1 = syllables xs then short else xs

theorem recovered {xs : Words} (cut : compact xs ≠ xs) :
    ∃ c, Coordination.parse .all xs = some c ∧ read (compact xs) = some c ∧
      syllables (compact xs) + 1 = syllables xs := by
  unfold compact at *
  split <;> rename_i h
  · simp [h] at cut
  · dsimp only
    split
    · exact ⟨_,h,by assumption⟩
    · simp_all

theorem unique {xs : Words} {c : Chain} (ok : read xs = some c) :
    candidates xs = [c] := by
  unfold read at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases h : candidates xs with
  | nil => simp [h] at ok
  | cons a rest =>
    cases rest <;> simp [h] at ok
    simp [ok]

/-- Independent time and polarity are arguments of the two evaluations.
    The second action keeps its own implicit time outside a shared frame. -/
def holds (event : Phrase → Prop) (c : Chain) : Prop :=
  ∀ p ∈ c.phrases, event p

theorem preserves_both {xs : Words} (cut : compact xs ≠ xs) (event : Phrase → Prop) :
    ∃ a b, Coordination.parse .all xs = some a ∧ read (compact xs) = some b ∧
      (holds event a ↔ holds event b) := by
  obtain ⟨c,h,k,_⟩ := recovered cut
  exact ⟨c,c,h,k,Iff.rfl⟩

example : compact ["и","ки","ло","ка","на","роки","лу"] = ["и","ки","ло","ка","роки","лу"] ∧
    compact ["ила","ки","на","роки"] = ["ила","ки","роки"] ∧
    compact ["и","ки","куа","тив","на","роки"] = ["и","ки","куа","тив","роки"] ∧
    compact ["и","ки","эу","роки"] = ["и","ки","эу","роки"] ∧
    compact ["и","ки","эла","роки"] = ["и","ки","эла","роки"] ∧
    Phonology.withoutSoundLength "кииру" = "киру" ∧
    Phonology.withoutSoundLength "рууки" = "руки" ∧
    compact ["и","ки","на","ру"] = ["и","ки","на","ру"] ∧
    compact ["и","ру","на","ки"] = ["и","ру","на","ки"] ∧
    compact ["и","ки","на","ки"] = ["и","ки","на","ки"] ∧
    compact ["и","ки","на","а","ру"] = ["и","ки","на","а","ру"] ∧
    read ["и","ки","ки"] = none ∧ read ["и","ми","ки"] = none ∧
    read ["и","ки","ли","ру"] = none ∧ read ["и","ли","ки","ру"] = none ∧
    read ["и","ки","ру","роки"] = none ∧ read ["и","ки","ру","эм"] = none ∧
    read ["и","ки","ло","ка","роки"] =
      some ⟨⟨.speaker,false,.neutral,.go,.past,true,none⟩,
            ⟨.speaker,false,.neutral,.returnTo,.implicit,false,none⟩,[]⟩ := by native_decide
end Laiu.ActionPair
