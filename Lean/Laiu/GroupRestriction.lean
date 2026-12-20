import Laiu.Restriction

/-! A trial reading of бу after a coordinated object of сум.
    Alternatives are individual kinds of item available in the given context.
    There is no assumption that the inventory covers everything in the world. -/
namespace Laiu.GroupRestriction

open Syntax

def onlyItems {α : Type} (relevant holds : α → Prop) (items : List α) : Prop :=
  (∀ x ∈ items, holds x) ∧ ∀ x, relevant x → x ∉ items → ¬ holds x

theorem singleton {α : Type} (relevant holds : α → Prop) (x : α) :
    onlyItems relevant holds [x] ↔ Restriction.Only relevant holds x := by
  simp [onlyItems, Restriction.Only]

theorem pair {α : Type} (relevant holds : α → Prop) (x y : α) :
    onlyItems relevant holds [x,y] ↔
      holds x ∧ holds y ∧ ∀ z, relevant z → z ≠ x → z ≠ y → ¬ holds z := by
  simp [onlyItems, and_assoc]

theorem swap {α : Type} (relevant holds : α → Prop) (x y : α) :
    onlyItems relevant holds [x,y] ↔ onlyItems relevant holds [y,x] := by
  have members : ∀ z, z ∈ [x,y] ↔ z ∈ [y,x] := by
    intro z
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact or_comm
  simp only [onlyItems, members]

/-- Treating each conjunct as individually exclusive rejects even the other
    named member. A shared focus cannot be distributed this way. -/
theorem cannot_distribute {α : Type} {relevant holds : α → Prop} {x y : α}
    (different : x ≠ y) (inDomain : relevant x)
    (both : onlyItems relevant holds [x,y]) : ¬ Restriction.Only relevant holds y := by
  intro one
  exact Restriction.alternative_excluded one inDomain different ((pair ..).mp both).1

/-- Only under an explicit context condition can the negative half of the
    contrast be inferred from the positive half. -/
theorem excluded_items {α : Type} {relevant holds : α → Prop} {items excluded : List α}
    (both : onlyItems relevant holds items) (known : ∀ x ∈ excluded, relevant x ∧ x ∉ items) :
    ∀ x ∈ excluded, ¬ holds x := by
  intro x member
  exact both.2 x (known x member).1 (known x member).2

theorem context_matters :
    ∃ relevant holds : Nat → Prop, onlyItems relevant holds [1,2] ∧ holds 3 ∧ ¬ relevant 3 := by
  exact ⟨(· ≤ 2), (· ≠ 0), by rw [pair]; exact ⟨by decide, by decide, by omega⟩,
    by decide, by decide⟩

structure Reading where
  holder : Person
  first : String
  second : String
  deriving DecidableEq, Repr

def Reading.meaning (r : Reading) (relevant : String → Prop) (owns : Person → String → Prop) :=
  onlyItems relevant (owns r.holder) [r.first,r.second]

def Reading.words (r : Reading) (clear : Bool) : List String :=
  [if clear then r.holder.clearWord else r.holder.word,
    "сум", "тэ", r.first, "на", r.second, "эт", Restriction.marker]

/-- This fragment accepts only an explicit frame, two distinct simple nouns
    and a personal pronoun. A rejected input may have a different reading. -/
def parse (noun : String → Bool) : List String → Option Reading
  | [holder,"сум","тэ",x,"на",y,"эт",mark] => do
    guard (mark == Restriction.marker && noun x && noun y && x != y)
    return ⟨← readPerson (Pronouns.normalizeWord holder), x, y⟩
  | _ => none

theorem roundtrip (noun : String → Bool) (r : Reading) (clear : Bool)
    (left : noun r.first = true) (right : noun r.second = true) (distinct : r.first ≠ r.second) :
    parse noun (r.words clear) = some r := by
  cases clear <;> simp [parse, Reading.words, left, right, distinct, guard,
    Pronouns.normalize_clear, Pronouns.normalize_standard, readPerson_word]

end Laiu.GroupRestriction
