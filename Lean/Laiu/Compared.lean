import Laiu.HighDegree
import Laiu.Arguments

namespace Laiu.Compared
open Syntax Modality Morphology

abbrev Words := List String

inductive Subject where
  | pronoun (p : Person)
  | this (noun : String)
  deriving DecidableEq, Repr

def Subject.words : Subject → Words
  | .pronoun p => [p.clearWord]
  | .this n => ["то",n]

structure Comparison where
  subject : Subject
  adjective : String
  degree : Ordering
  reference : Person
  deriving DecidableEq, Repr

def Comparison.render (r : Comparison) (short : Bool) :=
  let deg : AdjectiveDegree := match r.degree with
    | .gt => .more
    | .lt => .less
    | .eq => .equative
  r.subject.words ++ (if short then [] else ["ри"]) ++
    deg.words r.adjective (some [r.reference.clearWord])

/-- Only a closed assertion with an explicit personal standard. In particular,
    no trailing noun can turn the degree phrase into an attribute. -/
def parse (short : Bool) (ws : Words) : Option Comparison := do
  let (subject,tail) ← match ws with
    | "то" :: n :: rest => do
      guard (nouns.contains n)
      pure (Subject.this n,rest)
    | x :: rest => do pure (Subject.pronoun (← readClearPerson x),rest)
    | _ => none
  let body ← if short then some tail else do
    let "ри" :: rest := tail | none
    pure rest
  let marker :: _ := body | none
  guard (["ув","ов","нал"].contains marker)
  let caller := match subject with
    | .pronoun p => p
    | .this _ => Person.speaker
  let [.property prop] ← readArguments caller "ри" .implicit body | none
  let some (.person p) := prop.reference | none
  guard (prop.meaning.isSome && prop.degree.isSome)
  let order ← match prop.degree with
    | some .more => some Ordering.gt
    | some .less => some Ordering.lt
    | some .equative => some Ordering.eq
    | _ => none
  let r : Comparison := ⟨subject,prop.adjective,order,p⟩
  guard (r.render short == ws)
  if short then
    let some x := subject.words.getLast? | none
    guard (HighDegree.seam x marker && (Phonology.unwantedResemblance ws).isNone)
  return r

def compact (closed : Bool) (ws : Words) : Words :=
  match parse false ws with
  | none => ws
  | some r =>
    let ys := r.render true
    if closed = true ∧ parse true ys = some r ∧ Coordination.syllables ys + 1 = Coordination.syllables ws
    then ys else ws

structure Scale (D : Type) where
  person : Person → D
  pointed : String → D
  level : String → D → Int

def meaning {D : Type} (m : Scale D) (r : Comparison) : Prop :=
  let x := match r.subject with
    | .pronoun q => m.person q
    | .this n => m.pointed n
  let level := m.level r.adjective
  let y := m.person r.reference
  match r.degree with
  | .gt => level x > level y
  | .lt => level x < level y
  | .eq => level x = level y

theorem restore {xs : Words} {c : Bool} (cut : compact c xs ≠ xs) :
    ∀ {D : Type} (m : Scale D), ∃ p,
      (parse false xs).map (meaning m) = some p ∧ (parse true (compact c xs)).map (meaning m) = some p ∧
      c = true ∧ Coordination.syllables (compact c xs) + 1 = Coordination.syllables xs := by
  intro D m
  unfold compact at *
  split <;> rename_i h
  · simp [h] at cut
  · dsimp only
    split
    · rename_i r ok
      obtain ⟨hc,hs,len⟩ := ok
      rw [h,hs]
      exact ⟨meaning m r,rfl,rfl,hc,len⟩
    · simp_all

example : compact true ["то","ур","ри","ув","ол","эн","у"] = ["то","ур","ув","ол","эн","у"] ∧
  parse true ["у","ув","ол","эн","а"] = none ∧
  parse true ["и","ув","ва"] = none ∧
  parse true ["и","ув","ва","эн","а","ир"] = none ∧
  parse true ["и","ли","ув","ва","эн","а"] = none ∧
  parse true ["и","ув","ва","эн","а","эм"] = none := by native_decide

end Laiu.Compared
