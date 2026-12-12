import Laiu.Voice
import Laiu.Pronouns

namespace Laiu.Binding

open Syntax

/-- An independent object, a reference to the subject and a reciprocal
    relation have different argument structures. -/
inductive Link where
  | self | eachOther
  deriving DecidableEq, Repr

def Link.word : Link → String
  | .self => "сии"
  | .eachOther => "наа"

def plural : Person → Bool
  | .we | .inclusive | .exclusive | .youPlural | .men | .women | .neutralPlural => true
  | _ => false

/-- In direct, one-to-one speech a repeated first or second person cannot
    denote somebody else. Two third-person tokens can, as in у пи у. -/
def independent (agent patient : String) : Bool :=
  !(agent == patient && ["и", "а"].contains agent)

structure Clause where
  subject : Person
  predicate : Voice.Predicate
  link : Link
  deriving DecidableEq, Repr

def Clause.render (clause : Clause) : List String :=
  [clause.subject.clearWord] ++ Voice.predicateWords clause.predicate false ++
    [clause.link.word] ++ spatialWords clause.predicate.spatial

def readLink (subject : Person) : String → Option Link
  | "сии" => some .self
  | "наа" => if plural subject then some .eachOther else none
  | _ => none

def parse (words : List String) : Option Clause := do
  let first :: body := words | none
  let subject ← readPerson (Pronouns.normalizeWord first)
  let (false, predicate, rest) ← Voice.readPredicate body | none
  let (_, core) := takeFlag Voice.patientMarker rest
  let marker :: tail := core | none
  let link ← readLink subject marker
  let spatial ← readSpatial tail
  return ⟨subject, { predicate with spatial }, link⟩

/-- Formal interpretation for an explicitly specified pair only. A larger
    group can have other reciprocal readings and requires a separate model. -/
def relates {α : Type} (link : Link) (members : α → Prop) (action : α → α → Prop) : Prop :=
  match link with
  | .self => (∃ x, members x) ∧ ∀ x, members x → action x x
  | .eachOther =>
    (∃ x y, members x ∧ members y ∧ x ≠ y) ∧
      ∀ x y, members x → members y → x ≠ y → action x y

theorem self_single {α : Type} (x : α) (action : α → α → Prop) :
    relates .self (· = x) action ↔ action x x := by simp [relates]

theorem reciprocal_pair {α : Type} {x y : α} (distinct : x ≠ y) (action : α → α → Prop) :
    relates .eachOther (fun p => p = x ∨ p = y) action ↔ action x y ∧ action y x := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨h x y (.inl rfl) (.inr rfl) distinct, h y x (.inr rfl) (.inl rfl) distinct.symm⟩
  · rintro ⟨xy, yx⟩
    refine ⟨⟨x, y, .inl rfl, .inr rfl, distinct⟩, ?_⟩
    rintro a b (rfl | rfl) (rfl | rfl) ne <;> first | contradiction | assumption

theorem singleton_not_reciprocal {α : Type} (x : α) (action : α → α → Prop) :
    ¬ relates .eachOther (· = x) action := by
  rintro ⟨⟨a, b, rfl, rfl, ne⟩, _⟩
  exact ne rfl

/-- Changing perspective changes both pronoun referents. One utterance
    cannot establish reciprocity, even when both turns have identical text. -/
theorem one_direction_insufficient :
    let loves := fun x y : Bool => x = false ∧ y = true
    loves false true ∧ ¬ relates .eachOther (fun x => x = false ∨ x = true) loves := by
  dsimp only
  rw [reciprocal_pair (by decide : false ≠ true)]
  simp

example : (parse ["ила", "мил", "наа"]).map Clause.render = some ["ила", "мил", "наа"] := by decide
example : (parse ["аа", "мил", "наа"]).map Clause.render = some ["амэ", "мил", "наа"] := by decide
example : (parse ["у", "та", "сии"]).map Clause.link = some .self := by decide
example : parse ["а", "мил", "наа"] = none := by decide
example : parse ["и", "сэ", "мил", "сии"] = none := by decide

end Laiu.Binding
