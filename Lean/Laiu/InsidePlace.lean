import Laiu.ClauseLink
import Laiu.PluralInside

namespace Laiu.InsidePlace
open Morphology MorphemeSemantics Phonology

abbrev Words := List String

/-- Only the locative suffix of a verb is eligible. A lexical noun
    ending in the same letters is not a derived place. -/
def place (n : String) : Option String := do
  let [a] := nounAnalyses n | none
  guard (a.suffix == some locationSuffix && a.number == .singular &&
    verbs.contains a.root && a.root ++ locationSuffix == n)
  return a.root

def mark (n : String) := (n.take 2).toString ++ "н" ++ (n.drop 2).toString

def proposals := verbs.filterMap fun v => Id.run do
  let n := v ++ locationSuffix
  let k := mark n
  if place n == some v && hasSyllableShape k && withoutSoundLength k == k &&
      (unwantedResemblance [k]).isNone then return some (k,"ин",n)
  return none

def prior := (PluralInside.allCodes ++ DialogueTrial.proposed).foldl
  (fun st w => st.insert (withoutSoundLength w)) ClauseLink.stock
/-- Only locations with an established reading in the derivation guide.
    A possible derivation alone never reserves a new form. -/
def established := ["ноив","вуив","коив","митив","киив"]

def eligible := PhaseJoin.eligible prior proposals
def table := eligible.filter fun (k,_,n) =>
  established.contains n && syllableCount k == syllableCount n
def stock := table.foldl (fun st item => st.insert item.1) prior

structure Group where
  head : NounForm
  base : String
  deriving DecidableEq, Repr

def Group.words (g : Group) : Words := [g.head.word,"ин",g.base ++ locationSuffix]

def full : Words → Option Group
  | [h,"ин",n] => do
    let x ← readNounForm h
    guard (nouns.contains x.stem && x.word == h)
    return ⟨x,← place n⟩
  | _ => none

def read (closed : Bool) : Words → Option Group
  | [h,k] => do
    guard (closed && PhaseJoin.clear stock h k && (unwantedResemblance [h,k]).isNone)
    let [(_,rel,n)] := table.filter (·.1 == k) | none
    full [h,rel,n]
  | _ => none

def Group.sense (g : Group) : Option (AnyMeaning × AnyMeaning) := do
  let h ← PluralInside.meaningOfNoun g.head
  let loc ← Operator.location.apply (← lexicalRootMeaning g.base)
  return (h,loc)

def compact (closed : Bool) (xs : Words) : Words :=
  match full xs with
  | none => xs
  | some g =>
    let ys := [g.head.word,mark (g.base ++ locationSuffix)]
    if g.words = xs ∧ g.sense.isSome = true ∧ read closed ys = some g ∧
        Coordination.syllables ys + 1 = Coordination.syllables xs then ys else xs

theorem restore {xs : Words} {c : Bool} (cut : compact c xs ≠ xs) :
    ∃ g, full xs = some g ∧ read c (compact c xs) = some g ∧ g.words = xs ∧
      g.sense.isSome = true ∧ Coordination.syllables (compact c xs) + 1 = Coordination.syllables xs := by
  unfold compact at *
  split <;> rename_i h
  · simp [h] at cut
  · dsimp only
    split
    · exact ⟨_,h,by simp_all⟩
    · simp_all

theorem preserves {D : Type} (m : PluralInside.Model D) (x y : D) {xs : Words} {c : Bool}
    (cut : compact c xs ≠ xs) :
    ∃ q, ((full xs).bind Group.sense).map (PluralInside.denotes m x y) = some q ∧
      ((read c (compact c xs)).bind Group.sense).map (PluralInside.denotes m x y) = some q := by
  obtain ⟨g,f,r,_,ok,_⟩ := restore cut
  obtain ⟨pair,defined⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨PluralInside.denotes m x y pair,by simp [f,defined],by simp [r,defined]⟩

example : compact true ["ир","ин","ноив"] = ["ир","нонив"] ∧
    compact true ["ил","ин","вуив"] = ["ил","вунив"] ∧
    compact false ["ир","ин","ноив"] = ["ир","ин","ноив"] ∧
    full ["ир","ин","тив"] = none ∧ full ["ир","куа","ноив"] = none ∧
    read true ["ир","кэнив"] = none ∧ read true ["ир","мунив"] = none ∧
    read true ["ир","пинив"] = none ∧ read true ["ир","мунтив"] = none ∧
    full ["ир","эн","ноив"] = none ∧ read true ["ир","ноив"] = none := by native_decide

end Laiu.InsidePlace
