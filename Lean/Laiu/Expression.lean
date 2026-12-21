import Laiu.EventTime
import Laiu.FlatSpeech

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
    let who ← readPerson (Pronouns.normalizeWord p)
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
  simp [Joint.short, readShort, Pronouns.normalize_standard, readPerson_word, read_word, ok, child, guard]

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

/-- A speech-only matrix, constructed separately from the Python implementation. -/
private def sample : List (Words × Words × Words) := Id.run do
  let mut rows := []
  let verbs := ["мэу", "нэм", "та", "ро", "тим", "ра"]
  for p in ["и","о","у","а"] do
    for x in verbs do
      for y in verbs do
        if x == y then continue
        for action in ["но","ру","ки","роки"] do
          for time in ["ло","лэ","лу"] do
            for neg in [[], ["ли"]] do
              let tail := ["тэ","а"] ++ neg ++ [action,time,"эт"]
              rows := ([p,x,"лэ"] ++ tail, [p,y,"лэ"] ++ tail,
                [p,"лэ",x,"на",y] ++ tail) :: rows
  return rows

def readPair (input : Words) : Option Joint := do
  let c ← FlatSpeech.parseFinished input
  guard (c.connector.word == "на" && c.rest.isEmpty)
  readFull c.first.render c.second.render

/-- In the experimental register the initial adverb scopes over both clauses. -/
def readMarked : Words → Option Joint
  | "лэлэ" :: rest => readPair rest
  | _ => none

private def agrees (row : Words × Words × Words) : Bool :=
  let full := "лэлэ" :: (row.1 ++ ["на"] ++ row.2.1)
  match readShort row.2.2, readMarked full with
  | some a, some b => a == b && a.expand.1.render == row.1 &&
      a.expand.2.render == row.2.1 && b.short == row.2.2
  | _, _ => false

example : sample.length = 2880 ∧ sample.all agrees := by native_decide

/-- Evidence concerns these two particular episodes, not just tense labels. -/
def overlaps (span : Statement → Option EventTime.Span) (j : Joint) : Bool :=
  match span j.expand.1, span j.expand.2 with
  | some a, some b => decide (b.start < a.stop ∧ a.start < b.stop)
  | _, _ => false

def compact? (span : Statement → Option EventTime.Span) (input : Words) : Option Words := do
  let j ← readPair input
  guard (overlaps span j)
  return j.short

theorem overlap_sound {span : Statement → Option EventTime.Span} {j : Joint}
    (ok : overlaps span j) :
    ∃ a b, span j.expand.1 = some a ∧ span j.expand.2 = some b ∧ EventTime.relates .during a b := by
  unfold overlaps at ok
  split at ok
  · rename_i a b ha hb
    have h := of_decide_eq_true ok
    exact ⟨a, b, ha, hb, h⟩
  · contradiction

private def plain := left ++ ["на"] ++ right
private def usual := ["и","мэу","лэ","тэ","а","роки","лу","эт","на","нэм","лэ","тэ","а","роки","лу"]

example : (FlatSpeech.parse plain).bind FlatSpeech.Chain.compact? = some usual ∧
    readMarked plain = none ∧ readMarked ("лэлэ" :: plain) = readShort short ∧
    compact? (fun _ => some ⟨0,2,by decide⟩) usual = some short ∧
    compact? (fun _ => none) plain = none ∧
    compact? (fun s => if s.render == left then some ⟨0,1,by decide⟩ else some ⟨1,2,by decide⟩)
      plain = none ∧
    FlatSpeech.parseFinished short = none ∧
    (FlatSpeech.parseFinished (short.eraseIdx 1)).map FlatSpeech.Chain.renderFull =
      some ["и","мэу","на","и","нэм","тэ","а","роки","лу","эт"] := by native_decide

/-- EXPR-04 keeps two time–strength pairs in spoken order. No interpolation. -/
inductive Strength where
  | strong | weak
  deriving DecidableEq, Repr

def Strength.word : Strength → String
  | .strong => "ааму"
  | .weak => "ооу"

def readStrength : String → Option Strength
  | "ааму" => some .strong
  | "ооу" => some .weak
  | _ => none

structure Point where
  time : Time
  level : Strength
  deriving DecidableEq, Repr

def Point.words (p : Point) := p.time.words ++ [p.level.word]

def readPoint (xs : Words) : Option (Point × Words) := do
  let (time, y :: rest) := Syntax.takeTime xs | none
  guard (time != .implicit)
  return (⟨time, ← readStrength y⟩, rest)

structure Change where
  who : Person
  verb : ContentVerb
  first : Point
  second : Point
  child : Statement
  deriving DecidableEq, Repr

def Change.valid (c : Change) : Bool :=
  (c.verb == .hope || c.verb == .fear) &&
  c.first.time != .implicit && c.second.time != .implicit &&
  c.first.time != c.second.time && c.first.level != c.second.level

def Change.short (c : Change) :=
  [c.who.word, c.verb.word] ++ c.first.words ++ ["на"] ++ c.second.words ++
    ["тэ"] ++ c.child.render ++ ["эт"]

def readChange (xs : Words) : Option Change := do
  let p :: v :: rest := xs | none
  let (a, "на" :: tail) ← readPoint rest | none
  let (b, "тэ" :: child) ← readPoint tail | none
  guard (child.getLast? == some "эт")
  let c : Change := ⟨← readPerson (Pronouns.normalizeWord p), ← readContentVerb v, a, b, ← parse child.dropLast⟩
  guard c.valid
  return c

private theorem readPoint_words (p : Point) (rest : Words) (h : p.time ≠ .implicit) :
    readPoint (p.words ++ rest) = some (p, rest) := by
  obtain ⟨t, l⟩ := p
  cases t <;> cases l <;> first | rfl | exact False.elim (h rfl)

theorem change_roundtrip (c : Change) (ok : c.valid)
    (child : parse c.child.render = some c.child) : readChange c.short = some c := by
  have ha : c.first.time ≠ .implicit := by simp [Change.valid] at ok; exact ok.1.1.1.2
  have hb : c.second.time ≠ .implicit := by simp [Change.valid] at ok; exact ok.1.1.2
  simp [Change.short, readChange, readPoint_words _ _ ha, readPoint_words _ _ hb,
    List.append_assoc, child, guard, Pronouns.normalize_standard, readPerson_word, read_word, ok]

/-- At each point the model receives the same intensional target. -/
def Change.atPoint (c : Change) (m : Model W)
    (feel : Person → ContentVerb → Point → (W → Prop) → Prop) (pt : Point) :=
  feel c.who c.verb pt (c.child.meaning m)

def Change.meaning (c : Change) (m : Model W)
    (feel : Person → ContentVerb → Point → (W → Prop) → Prop) :=
  c.atPoint m feel c.first ∧ c.atPoint m feel c.second

theorem change_semantics (c : Change) (m : Model W)
    (feel : Person → ContentVerb → Point → (W → Prop) → Prop)
    (ok : c.valid) (child : parse c.child.render = some c.child) :
    (readChange c.short).map (fun d => d.meaning m feel) =
      some (feel c.who c.verb c.first (c.child.meaning m) ∧
        feel c.who c.verb c.second (c.child.meaning m)) := by
  rw [change_roundtrip c ok child]
  rfl

example : (readChange ["о","нэм","ло","ааму","на","лэ","ооу","тэ","а","ки","лу","эт"]).isSome ∧
    readChange ["о","нэм","ло","ааму","на","ло","ооу","тэ","а","ки","лу","эт"] = none := by
  native_decide

private def graded (xs : Words) : Option (Header × Strength × Statement) := do
  let p :: v :: time :: degree :: rest := xs | none
  let .content h child ← parse (p :: v :: time :: rest) | none
  guard (h.time != .implicit && h == {head h.subject h.verb with time := h.time})
  return (h, ← readStrength degree, child)

def readChangeFull (xs ys : Words) : Option Change := do
  let (a, x, one) ← graded xs
  let (b, y, two) ← graded ys
  guard (a.subject == b.subject && a.verb == b.verb && one == two)
  let c : Change := ⟨a.subject, a.verb, ⟨a.time,x⟩, ⟨b.time,y⟩, one⟩
  guard c.valid
  return c

private def changeCount : Option Nat := do
  let mut count := 0
  for p in ["и","о","у","а"] do
    for v in ["мэу","нэм"] do
      for t in ["ло","лэ","лу"] do
        for u in ["ло","лэ","лу"] do
          if t == u then continue
          for (x,y) in [("ааму","ооу"), ("ооу","ааму")] do
            for act in ["но","ки","ру"] do
              let tail := ["тэ","и","ли",act,"лу","эт"]
              let form := [p,v,t,x,"на",u,y] ++ tail
              let a ← readChangeFull ([p,v,t,x] ++ tail) ([p,v,u,y] ++ tail)
              let b ← readChange form
              guard (a == b && a.short == form)
              count := count + 1
  return count

example : changeCount = some 288 ∧
    readChangeFull ["о","нэм","ло","ааму","тэ","а","ки","лу","эт"]
      ["о","нэм","лэ","ооу","тэ","а","ли","ки","лу","эт"] = none := by native_decide

end Laiu.Expression
