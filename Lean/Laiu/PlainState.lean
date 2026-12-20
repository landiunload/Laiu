import Laiu.ShortJoin

namespace Laiu.PlainState
open Syntax ShortJoin

/-- Only standalone assertions with an unmarked state and a plain adjective.
    Read clear pronouns so a distinction never relies on vowel length. -/
structure State where
  who : Person
  quality : String
  deriving DecidableEq, Repr

def reading (adjs : List String) (p a : String) : Option State := do
  let who ← readClearPerson p
  guard (adjs.contains a && !Morphology.verbs.contains a)
  return ⟨who,a⟩

def parseWith (adjs : List String) (standalone : Bool) : List String → Option State
  | [p,"ри",a] => reading adjs p a
  | [p,a] => if standalone && clearJoin p a then reading adjs p a else none
  | _ => none

def parse := parseWith Morphology.adjectives

def compact (words : List String) : List String :=
  match words with
  | [p,"ри",a] => if (parse true [p,a]).isSome then [p,a] else words
  | _ => words

structure Model (A : Type) where
  person : Person → A
  holds : Time → String → A → Prop

def State.meaning {A : Type} (s : State) (m : Model A) : Prop :=
  m.holds .implicit s.quality (m.person s.who)

theorem restore {adjs : List String} {p a : String} {s : State}
    (ok : parseWith adjs true [p,a] = some s) :
    parseWith adjs true [p,"ри",a] = some s := by
  simp only [parseWith] at ok ⊢
  split at ok
  · exact ok
  · contradiction

theorem preserves {p a : String} {s : State} (ok : parse true [p,a] = some s)
    {A : Type} (m : Model A) :
    ∃ full, parse true [p,"ри",a] = some full ∧ (full.meaning m ↔ s.meaning m) :=
  ⟨s, restore ok, Iff.rfl⟩

example : parse false ["и","лик"] = none ∧ parse true ["и","ли","лик"] = none ∧
    parse true ["и","лик","ка"] = none ∧ parse true ["и","аал"] = none ∧
    parse true ["ии","лик"] = none ∧ parse true ["а","ал"] = none ∧
    parse true ["и","лик","там"] = none ∧ parse true ["и","лик","ло"] = none ∧
    parse true ["и","лик","эм"] = none ∧ parse true ["и","ки"] = none := by native_decide

end Laiu.PlainState