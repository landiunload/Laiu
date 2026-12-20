import Laiu.ActionPair
import Laiu.DialogueTrial
import Laiu.MorphemeSemantics

namespace Laiu.PluralInside
open Morphology MorphemeSemantics Phonology

abbrev Words := List String

/-- Two referents in an already delimited group. Number belongs to the head,
    and the complement has its own independent number. -/
structure Group where
  head : String
  landmark : NounForm
  deriving DecidableEq, Repr

def ending := String.ofList (pluralSuffix.toList.reverse ++ "ин".toList.drop 1)

def propose (base : String) : Option String := do
  guard (base.toList.getLast?.any consonants.contains)
  let code := base ++ ending
  guard (hasSyllableShape code && withoutSoundLength code == code &&
    (unwantedResemblance [code]).isNone &&
    !reservedForms.any (fun w => (withoutSoundLength w).contains code) &&
    !DialogueTrial.canSplit ShortJoin.occupied code true)
  return code

def inventory := nouns.filterMap fun h => (propose h).map (fun w => (w,h))
def allCodes := inventory.map Prod.fst
def pool := allCodes.foldl (fun s w => s.insert w) ShortJoin.occupied

def usable (w n : String) : Bool :=
  n.toList.head?.any consonants.contains && allCodes.contains w && !DialogueTrial.canSplit (pool.erase w) w true &&
    ActionPair.seam pool w n && (unwantedResemblance [w,n]).isNone &&
    !DialogueTrial.canSplit ((pool.erase w).erase (withoutSoundLength n))
      (withoutSoundLength (w ++ n)) true

def full : Words → Option Group
  | [h,"ин",n] => do
    let some ⟨stem,.plural⟩ := readNounForm h | none
    let loc ← readNounForm n
    guard (nouns.contains stem && nouns.contains loc.stem)
    return ⟨stem,loc⟩
  | _ => none

def Group.words (g : Group) : Words := [g.head ++ pluralSuffix, "ин", g.landmark.word]

def read (closed : Bool) (ws : Words) : Option Group := do
  let [w,n] := ws | none
  guard (closed && usable w n)
  let some stem := inventory.lookup w | none
  let loc ← readNounForm n
  guard (nouns.contains loc.stem)
  return ⟨stem,loc⟩

def compact (closed : Bool) (ws : Words) : Words := Id.run do
  let some g := full ws | return ws
  let result := [g.head ++ ending,g.landmark.word]
  if g.words == ws && read closed result == some g &&
      Coordination.syllables result + 1 == Coordination.syllables ws then return result
  return ws

theorem restore {closed : Bool} {ws : Words} (cut : compact closed ws ≠ ws) :
    ∃ g, full ws = some g ∧ read closed (compact closed ws) = some g ∧
      g.words = ws ∧ Coordination.syllables (compact closed ws) + 1 = Coordination.syllables ws := by
  simp [compact] at cut ⊢
  split at cut
  · next g ok =>
      simp [ok] at *
      split at cut
      · next h => simp_all
      · contradiction
  · contradiction

/-- A plural collection can be inside one or several landmarks.
    No existential claim about either group is made by the modifier. -/
structure Model (D : Type) where
  describes : AnyMeaning → D → Prop
  inside : D → D → Prop

def meaningOfNoun (n : NounForm) : Option AnyMeaning := do
  let [a] := nounAnalyses n.word | none
  nounMeaning a

def Group.sense (g : Group) : Option (AnyMeaning × AnyMeaning) := do
  return (← meaningOfNoun ⟨g.head,.plural⟩, ← meaningOfNoun g.landmark)

def denotes {D : Type} (m : Model D) (x y : D) (pair : AnyMeaning × AnyMeaning) : Prop :=
  m.describes pair.1 x ∧ m.describes pair.2 y ∧ m.inside x y

set_option maxHeartbeats 1600000 in
theorem interpretable (n : NounForm) (valid : n ∈ nounForms) :
    (meaningOfNoun n).isSome := by
  have check : nounForms.all fun a => (meaningOfNoun a).isSome := by decide
  exact List.all_eq_true.mp check n valid

theorem preserves {D : Type} (m : Model D) (x y : D) {c : Bool} {ws : Words}
    (cut : compact c ws ≠ ws) :
    ∃ p, ((full ws).bind Group.sense).map (denotes m x y) = some p ∧
      ((read c (compact c ws)).bind Group.sense).map (denotes m x y) = some p := by
  obtain ⟨g,f,r,_⟩ := restore cut
  have valid : g.head ∈ nouns ∧ g.landmark.stem ∈ nouns := by
    unfold full at f
    split at f
    · simp [bind,Option.bind] at f
      repeat first | split at f | simp_all [guard, Pure.pure] | subst_vars
    · contradiction
  have loc : g.landmark ∈ nounForms := by
    obtain ⟨h,⟨n,k⟩⟩ := g
    cases k <;> simp [nounForms] at * <;> exact valid.2
  have head : NounForm.mk g.head .plural ∈ nounForms := by
    simp [nounForms,valid.1]
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (interpretable _ head)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (interpretable _ loc)
  exact ⟨denotes m x y (a,b),by simp [f,Group.sense,ha,hb],by simp [r,Group.sense,ha,hb]⟩

example : allCodes.Nodup ∧ ending = "ман" ∧
    compact true ["ирам","ин","там"] = ["ирман","там"] ∧
    compact true ["ирам","ин","тивам"] = ["ирман","тивам"] ∧
    compact true ["ирам","эн","там"] = ["ирам","эн","там"] ∧
    compact true ["ир","ин","там"] = ["ир","ин","там"] ∧
    read false ["ирман","там"] = none ∧ read true ["ирман"] = none ∧
    read true ["ирман","ну"] = none ∧ read true ["ирман","ил"] = none ∧
    read true ["тамман","тив"] = none ∧ read true ["ирман","там","ин"] = none := by
  native_decide

end Laiu.PluralInside
