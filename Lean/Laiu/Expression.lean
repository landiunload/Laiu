import Laiu.EmotionalContent

/-! EXPR. Experimental, deliberately separate from the utterance parser. -/
namespace Laiu.Expression
open Syntax (Person readPerson readPerson_word Time)
open EmotionalContent

abbrev Words := List String

structure Joint where
  who : Person
  first : ContentVerb
  second : ContentVerb
  child : Statement
  deriving DecidableEq, Repr

def eligible (a b : ContentVerb) : Bool :=
  let allowed := [ContentVerb.hope, .fear, .remember, .believe, .understand, .know]
  a != b && allowed.contains a && allowed.contains b

def head (p : Person) (v : ContentVerb) : Header :=
  ⟨p, v, false, .neutral, .present, false⟩

def Joint.short (j : Joint) : Words :=
  [j.who.word, "лэ", j.first.word, "на", j.second.word, "тэ"] ++ j.child.render ++ ["эт"]

def readShort : Words → Option Joint
  | p :: "лэ" :: a :: "на" :: b :: "тэ" :: rest => do
    let who ← readPerson p
    let x ← readContentVerb a
    let y ← readContentVerb b
    guard (eligible x y && rest.getLast? == some "эт")
    return ⟨who, x, y, ← parse rest.dropLast⟩
  | _ => none

def Joint.expand (j : Joint) : Statement × Statement :=
  (.content (head j.who j.first) j.child, .content (head j.who j.second) j.child)

/-- Full input has two independently delimited clauses. No inherited roles. -/
def readFull (xs ys : Words) : Option Joint := do
  let .content a x ← parse xs | none
  let .content b y ← parse ys | none
  if eligible a.verb b.verb ∧ a = head a.subject a.verb ∧ b = head a.subject b.verb ∧ x = y then
    return ⟨a.subject, a.verb, b.verb, x⟩
  else none

private theorem read_word (v : ContentVerb) : readContentVerb v.word = some v := by
  cases v <;> rfl

theorem roundtrip (j : Joint) (ok : eligible j.first j.second = true)
    (child : parse j.child.render = some j.child) : readShort j.short = some j := by
  simp [Joint.short, readShort, readPerson_word, read_word, ok, child, guard]

def both {W : Type} (m : Model W) (w : W) (pair : Statement × Statement) :=
  pair.1.meaning m w ∧ pair.2.meaning m w

/-- The two attitudes are evaluated at the same world, about one intension.
    No truth of the shared child in that world is required. -/
theorem preserves {W : Type} (m : Model W) (w : W) {xs ys : Words} {j : Joint}
    (full : readFull xs ys = some j) (child : parse j.child.render = some j.child) :
    readShort j.short = some j ∧
    (parse xs).map (fun s => s.meaning m w) = some (j.expand.1.meaning m w) ∧
    (parse ys).map (fun s => s.meaning m w) = some (j.expand.2.meaning m w) := by
  unfold readFull at full
  cases hx : parse xs with
  | none => simp [hx] at full
  | some x =>
    cases x <;> simp [hx] at full
    cases hy : parse ys with
    | none => simp [hy] at full
    | some y =>
      cases y <;> simp [hy] at full
      obtain ⟨⟨ok, ha, hb, rfl⟩, rfl⟩ := full
      refine ⟨roundtrip _ ok child, ?_, ?_⟩
      · exact congrArg (fun h => some ((Statement.content h _).meaning m w)) ha
      · exact congrArg (fun h => some ((Statement.content h _).meaning m w)) hb

/-- Observation, feeling and event clocks stay independent on a viewpoint shift. -/
structure View where
  event : Time
  observer : Time
  feeling : Time

def project (v : View) (t : Time) := {v with observer := t}

theorem projection (v : View) (t : Time) :
    (project v t).event = v.event ∧ (project v t).feeling = v.feeling := ⟨rfl, rfl⟩

structure Recall (E R : Type) where
  event : E
  trace : R

def revise {E R : Type} (r : Recall E R) (f : R → R) := {r with trace := f r.trace}

theorem protected_event {E R : Type} (r : Recall E R) (f : R → R) (changes : f r.trace ≠ r.trace) :
    (revise r f).event = r.event ∧ revise r f ≠ r :=
  ⟨rfl, fun h => changes (congrArg Recall.trace h)⟩

private def left := ["и","мэу","лэ","тэ","а","роки","лу","эт"]
private def right := ["и","нэм","лэ","тэ","а","роки","лу","эт"]
private def short := ["и","лэ","мэу","на","нэм","тэ","а","роки","лу","эт"]

example : (readShort short).isSome ∧ readFull left right = readShort short ∧
    (readShort short).map (fun j => (j.expand.1.render, j.expand.2.render)) = some (left, right) ∧
    readFull left (right.set 0 "о") = none ∧ readFull left (right.set 2 "ло") = none ∧
    readFull left ["и","нэм","лэ","тэ","а","ли","роки","лу","эт"] = none ∧
    readShort short.dropLast = none ∧ parse short = none := by native_decide

/- Separate model probes. No automatic translation from the broader speech
   prototype is assumed. The desired world need not itself be actual. -/
def wants {W : Type} (next : W → W) (p : W → Prop) (w : W) := p (next w)

example : ∃ p : Bool → Prop, wants (!·) (wants (!·) p) false ∧ ¬ wants (!·) p false := by
  exact ⟨fun w => w = false, rfl, Bool.noConfusion⟩

/-- Two existential reports within a period do not entail overlap. -/
def together {T : Type} (a b : T → Prop) := ∃ t, a t ∧ b t

theorem separate : ∃ a b : Bool → Prop, (∃ t, a t) ∧ (∃ t, b t) ∧ ¬ together a b := by
  refine ⟨(· = true), (· = false), ⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  rintro ⟨_, rfl, h⟩
  contradiction

/-- Equality under a chosen projection is weaker than equality of situations. -/
def analogous {S A : Type} (feature : S → A) (a b : S) := feature a = feature b

example : analogous Prod.snd (false, true) (true, true) ∧
    ¬ analogous Prod.fst (false, true) (true, true) := by
  exact ⟨rfl, Bool.noConfusion⟩

/-- An immutable, scoped reference. Substitution does not change the
    intension even under operators that inspect other worlds. -/
inductive Term (W : Type) where
  | atom (p : W → Prop)
  | ref
  | under (op : (W → Prop) → W → Prop) (child : Term W)
  | pair (x y : Term W)

variable {W : Type}

def Term.eval (binding : W → Prop) : Term W → W → Prop
  | .atom p => p
  | .ref => binding
  | .under op x => op (x.eval binding)
  | .pair x y => fun w => x.eval binding w ∧ y.eval binding w

def Term.inline (p : W → Prop) : Term W → Term W
  | .atom q => .atom q
  | .ref => .atom p
  | .under op x => .under op (x.inline p)
  | .pair x y => .pair (x.inline p) (y.inline p)

theorem substitute (p other : W → Prop) (x : Term W) :
    (x.inline p).eval other = x.eval p := by
  induction x <;> simp_all [Term.eval, Term.inline]

end Laiu.Expression
