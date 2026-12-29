import Laiu.ActionPair
import Laiu.MeToo
import Laiu.SharedObject

/-! Two unmarked affirmative verbs point to one explicitly shared noun phrase.
    A repeated noun in separate clauses does not establish a shared referent. -/
namespace Laiu.OneObject

open Syntax
abbrev Words := List String

structure Reading where
  actor : Person
  first : String
  second : String
  target : Words
  deriving DecidableEq, Repr

private def actor (s : String) : Option Person := readPerson s <|> readClearPerson s

private def verb (v : String) : Bool := ["пи","би","бис","мил","ро","мэло"].contains v

private def object (xs : Words) : Bool :=
  -- Unlike a reply by the other speaker, this keeps the observer of «мэли».
  MeToo.object xs || match xs with
    | ["мэли",n] => MeToo.object [n]
    | _ => false

/-- The full frame names the object once, after its closing marker. -/
def frame : Words → Option Reading
  | who :: "тэ" :: a :: "на" :: b :: "эт" :: np => do
    let p ← actor who
    guard (verb a && verb b && object np)
    return ⟨p,a,b,np⟩
  | _ => none

private def clear (pool : Std.HashSet String) : Words → Bool
  | x :: y :: rest => ActionPair.seam pool x y && clear pool (y :: rest)
  | _ => true

/-- Retain the exact pronoun spelling. Only the frame is shortened. -/
def expand (pool : Std.HashSet String) (xs : Words) : Option (Reading × Words) := do
  let who :: a :: b :: target := xs | none
  let p ← actor who
  guard (verb a && verb b && a != b && object target)
  guard (clear pool xs && (Phonology.unwantedResemblance xs).isNone)
  return (⟨p,a,b,target⟩, [who,"тэ",a,"на",b,"эт"] ++ target)

def beats (xs : Words) := (xs.map Phonology.vowelBeats).sum

theorem restored {pool xs r full} (h : expand pool xs = some (r,full)) :
    frame full = some r ∧ beats xs + 3 = beats full := by
  match xs with
  | who :: a :: b :: np =>
    cases e : actor who with
    | none => simp [expand,e] at h
    | some p =>
      by_cases good : verb a && verb b && a != b && object np
      · by_cases sound : clear pool (who :: a :: b :: np) &&
          (Phonology.unwantedResemblance (who :: a :: b :: np)).isNone
        · simp [expand,e,good,sound,guard] at h
          rcases h with ⟨rfl,rfl⟩
          simp only [Bool.and_eq_true] at good
          obtain ⟨⟨⟨x,y⟩,_⟩,z⟩ := good
          have t : Phonology.vowelBeats "тэ" = 1 := by decide
          have n : Phonology.vowelBeats "на" = 1 := by decide
          have k : Phonology.vowelBeats "эт" = 1 := by decide
          simp [frame,e,x,y,z,guard,beats,t,n,k]
          <;> omega
        · simp [expand,e,good,sound,guard,failure] at h
      · simp [expand,e,good,guard,failure] at h
  | [] | [_] | [_,_] => simp [expand] at h

/-- Both predicates hold of the very same referent, even if a different
    object elsewhere would have the same description. -/
def Reading.holds {α : Type} (r : Reading) (pick : Person → Words → α)
    (fact : Person → String → α → Prop) : Prop :=
  let target := pick r.actor r.target
  fact r.actor r.first target ∧ fact r.actor r.second target

theorem same_meaning {pool xs r full} {α : Type} (pick : Person → Words → α)
    (fact : Person → String → α → Prop) (h : expand pool xs = some (r,full)) :
    (∃ q, frame full = some q ∧ q.holds pick fact) ↔
    fact r.actor r.first (pick r.actor r.target) ∧ fact r.actor r.second (pick r.actor r.target) := by
  rw [(restored h).1]
  simp [Reading.holds]

#guard (SharedObject.parse ["о","тэ","би","на","бис","эт","мэли","мон"]).isSome
#guard frame ["о","тэ","би","на","бис","эт","мэли","мон"] ==
  some ⟨.woman,"би","бис",["мэли","мон"]⟩
#guard frame ["и","пи","мон","на","би","мон"] == none

end Laiu.OneObject
