import Laiu.ActionPair
import Laiu.DialogueTrial
import Laiu.PlainState

namespace Laiu.HighDegree
open Syntax Morphology Phonology

abbrev Words := List String

/-- Only one modifier, with no comparison set or dependent clause. -/
inductive Head where
  | state (person : Person)
  | group (noun : NounForm)
  deriving DecidableEq, Repr

structure Reading where
  head : Head
  adjective : String
  deriving DecidableEq, Repr

def state (p a : String) : Option Reading := do
  let s ← PlainState.reading adjectives p a
  return ⟨.state s.who, s.quality⟩

def group (a n : String) : Option Reading := do
  guard (adjectives.contains a && !verbs.contains a)
  return ⟨.group (← readNounForm n), a⟩

def long : Words → Option Reading
  | [p, "ри", "ааму", a] => state p a
  | ["ааму", a, n] => group a n
  | _ => none

def Reading.short (r : Reading) : Words :=
  match r.head with
  | .state p => [p.clearWord, r.adjective, "мав"]
  | .group n => [r.adjective, "мав", n.word]

def Reading.full (r : Reading) : Words :=
  match r.head with
  | .state p => [p.clearWord, "ри", "ааму", r.adjective]
  | .group n => ["ааму", r.adjective, n.word]

def words := ShortJoin.occupied.insert "мав"

def eligible : Bool :=
  !ShortJoin.occupied.contains "мав" && !DialogueTrial.canSplit ShortJoin.occupied "мав" true &&
  !reservedForms.any (fun w => (withoutSoundLength w).contains "мав")

def seam (a b : String) : Bool :=
  let hard := fun c => "пткбсв".toList.contains c
  let other := (words.erase (withoutSoundLength a)).erase (withoutSoundLength b)
  ActionPair.seam words a b &&
    !(a.toList.getLast?.any hard && b.toList.head?.any hard) &&
    !DialogueTrial.canSplit other (withoutSoundLength (a ++ b)) true

def short (closed : Bool) (ws : Words) : Option Reading := do
  let [x,y,z] := ws | none
  guard (closed && eligible && seam x y && seam y z && (unwantedResemblance ws).isNone)
  let r ← match ws with
    | [p,a,"мав"] => state p a
    | [a,"мав",n] => group a n
    | _ => none
  guard (r.short == ws)
  return r

def compact (closed : Bool) (ws : Words) : Words := Id.run do
  let some r := long ws | return ws
  if r.full == ws && short closed r.short == some r then return r.short
  return ws

theorem recover {ws : Words} {c : Bool} (changed : compact c ws ≠ ws) :
    ∃ r, long ws = some r ∧ short c (compact c ws) = some r ∧ r.full = ws := by
  cases h : long ws with
  | none => simp [compact, h] at changed
  | some r =>
    by_cases ok : r.full = ws ∧ short c r.short = some r
    · have eq : compact c ws = r.short := by simp [compact,h,ok.1,ok.2]
      exact ⟨r,rfl,eq.symm ▸ ok.2,ok.1⟩
    · simp [compact,h,ok] at changed

/-- Degree thresholds depend on the adjective and on the supplied context.
    A noun phrase restricts possible referents. It makes no assertion of existence. -/
structure Scale (D : Type) where
  person : Person → D
  member : NounForm → D → Prop
  level : String → D → Nat
  high : String → Nat

def denotes {D : Type} (m : Scale D) (x : D) (r : Reading) : Prop :=
  let high := fun d => m.high r.adjective ≤ m.level r.adjective d
  match r.head with
  | .state p => high (m.person p)
  | .group n => m.member n x ∧ high x

theorem meaning {D : Type} (m : Scale D) (x : D) {ws : Words} {c : Bool}
    (changed : compact c ws ≠ ws) :
    ∃ p : Prop, (long ws).map (denotes m x) = some p ∧
      (short c (compact c ws)).map (denotes m x) = some p := by
  obtain ⟨r,h,g,_⟩ := recover changed
  exact ⟨denotes m x r,by rw [h]; rfl,by rw [g]; rfl⟩

example : eligible ∧ compact true ["и","ри","ааму","ал"] = ["и","ал","мав"] ∧
    compact true ["ааму","ва","мон"] = ["ва","мав","мон"] ∧
    short false ["и","ал","мав"] = none ∧ short true ["и","сим","мав"] = none ∧
    short true ["а","ал","мав"] = none ∧ short true ["и","ув","лик","мав"] = none ∧
    short true ["и","ваа","мав"] = none ∧ short true ["и","ли","ал","мав"] = none ∧
    short true ["и","ал","мав","эм"] = none := by native_decide

end Laiu.HighDegree
