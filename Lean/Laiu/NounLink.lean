import Laiu.ActionPair
import Laiu.MorphemeSemantics

namespace Laiu.NounLink
open Morphology MorphemeSemantics
abbrev Words := List String

/-- An isolated nominal group. Neither a personal possessor nor a proper name
    is a lexical noun here. No bare genitive chains or shared gaps. -/
structure Pair where
  head : NounAnalysis
  owner : NounAnalysis
  deriving DecidableEq, Repr

private def noun (w : String) : Option NounAnalysis := do
  let [n] := nounAnalyses w | none
  guard (n.form.word == w && !verbs.contains w && !adjectives.contains w)
  return n

def pair (x y : String) : Option Pair := do
  return ⟨← noun x, ← noun y⟩

def clear (x y : String) : Bool :=
  x != y && ActionPair.seam ShortJoin.occupied x y &&
  (Phonology.unwantedResemblance [x,y]).isNone &&
  (readNounPhrase [x,y]).isNone && (Possessives.parseGroup [x,y]).isNone

def read (isolated : Bool) : Words → Option Pair
  | [x,"си",y] => pair x y
  | [x,y] => if isolated && clear x y then pair x y else none
  | _ => none

def compact (isolated : Bool) : Words → Words
  | [x,"си",y] => if (read isolated [x,y]).isSome then [x,y] else [x,"си",y]
  | words => words

theorem restore {isolated : Bool} {x y : String} {p : Pair}
    (ok : read isolated [x,y] = some p) :
    isolated = true ∧ read false [x,"си",y] = some p := by
  simp only [read] at *
  split at ok
  · exact ⟨(Bool.and_eq_true _ _).mp ‹_› |>.1, ok⟩
  · contradiction

/-- Both nouns retain their productive operators and grammatical number. -/
def interpret (p : Pair) : Option (Meaning .noun × Meaning .noun) := do
  let ⟨.noun,x⟩ ← nounMeaning p.head | none
  let ⟨.noun,y⟩ ← nounMeaning p.owner | none
  return (x,y)

/-- The possessor is a restriction on the head, not its replacement.
    The contextual relation may be ownership, a part/whole link, etc. -/
def denotes {A : Type} (kind : Meaning .noun → A → Prop) (rel : A → A → Prop)
    (sense : Meaning .noun × Meaning .noun) (item : A) : Prop :=
  kind sense.1 item ∧ ∃ owner, kind sense.2 owner ∧ rel item owner

theorem same_relation {x y : String} {p : Pair} {s : Meaning .noun × Meaning .noun}
    (ok : read true [x,y] = some p) (meaning : interpret p = some s)
    {A : Type} (kind : Meaning .noun → A → Prop) (rel : A → A → Prop) (item : A) :
    ∃ full, (read false [x,"си",y]).bind interpret = some full ∧
      (denotes kind rel full item ↔ denotes kind rel s item) := by
  exact ⟨s,by rw [(restore ok).2]; exact meaning,Iff.rfl⟩

example : compact true ["мон","си","иру"] = ["мон","иру"] ∧
    compact false ["мон","си","иру"] = ["мон","си","иру"] ∧
    (read true ["мон","ируам"]).bind interpret =
      some (.nounRoot "мон",.plural (.nounRoot "иру")) ∧
    read true ["мон","у"] = none ∧ read true ["мон","мон"] = none ∧
    read true ["мон","ир","у"] = none ∧ read true ["мон","ир","там"] = none ∧
    read true ["там","сула"] = none ∧ read true ["там","ки"] = none ∧
    read true ["там","си","ир","си","а"] = none := by native_decide
end Laiu.NounLink
