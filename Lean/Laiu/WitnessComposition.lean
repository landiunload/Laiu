import Std

/- Experimental semantic boundary for compact conjunctions of positive
   binary predicates. Domains may be empty; domain restrictions can be
   represented by subtypes. No claim about parser coverage, negation, or
   collective participation (see Laiu.Quantifiers). -/
namespace Laiu.WitnessComposition
variable {A : Type u} {B : Type v} (R S : A → B → Prop)

theorem all_all_equiv :
    ((∀ x y, R x y) ∧ (∀ x y, S x y)) ↔ (∀ x y, R x y ∧ S x y) := by
  constructor
  · intro h x y
    exact ⟨h.1 x y, h.2 x y⟩
  · intro h
    exact ⟨fun x y => (h x y).1, fun x y => (h x y).2⟩

theorem all_some_subject_equiv :
    ((∀ x, ∃ y, R x y) ∧ (∀ x, ∃ y, S x y)) ↔
    (∀ x, (∃ y, R x y) ∧ (∃ y, S x y)) := by
  constructor
  · intro h x
    exact ⟨h.1 x, h.2 x⟩
  · intro h
    exact ⟨fun x => (h x).1, fun x => (h x).2⟩

theorem all_some_shared_object_implies :
    (∀ x, ∃ y, R x y ∧ S x y) →
    (∀ x, (∃ y, R x y) ∧ (∃ y, S x y)) := by
  intro h x
  obtain ⟨y, hr, hs⟩ := h x
  exact ⟨⟨y, hr⟩, ⟨y, hs⟩⟩

theorem some_all_shared_object_equiv :
    (∃ x, (∀ y, R x y) ∧ (∀ y, S x y)) ↔
    (∃ x, ∀ y, R x y ∧ S x y) := by
  constructor
  · intro ⟨x, hr, hs⟩
    exact ⟨x, fun y => ⟨hr y, hs y⟩⟩
  · intro ⟨x, h⟩
    exact ⟨x, fun y => (h y).1, fun y => (h y).2⟩

theorem some_all_shared_subject_implies :
    (∃ x, (∀ y, R x y) ∧ (∀ y, S x y)) →
    ((∃ x, ∀ y, R x y) ∧ (∃ x, ∀ y, S x y)) := by
  intro ⟨x, hr, hs⟩
  exact ⟨⟨x, hr⟩, ⟨x, hs⟩⟩

theorem some_some_shared_both_implies_subject :
    (∃ x y, R x y ∧ S x y) →
    (∃ x, (∃ y, R x y) ∧ (∃ y, S x y)) := by
  intro ⟨x, y, hr, hs⟩
  exact ⟨x, ⟨y, hr⟩, ⟨y, hs⟩⟩

theorem some_some_shared_subject_implies_independent :
    (∃ x, (∃ y, R x y) ∧ (∃ y, S x y)) →
    ((∃ x y, R x y) ∧ (∃ x y, S x y)) := by
  intro ⟨x, ⟨y, hr⟩, ⟨z, hs⟩⟩
  exact ⟨⟨x, y, hr⟩, ⟨x, z, hs⟩⟩

-- Explicit two-element countermodels for every non-equivalence.
theorem all_some_object_countermodel :
    (∀ _x : Bool, (∃ y : Bool, y = false) ∧ (∃ y : Bool, y = true)) ∧
    ¬ (∀ _x : Bool, ∃ y : Bool, y = false ∧ y = true) := by
  constructor
  · intro _
    exact ⟨⟨false, rfl⟩, ⟨true, rfl⟩⟩
  · intro h
    obtain ⟨y, h0, h1⟩ := h false
    cases h0
    contradiction

theorem some_all_subject_countermodel :
    ((∃ x : Bool, ∀ _y : Bool, x = false) ∧ (∃ x : Bool, ∀ _y : Bool, x = true)) ∧
    ¬ (∃ x : Bool, (∀ _y : Bool, x = false) ∧ (∀ _y : Bool, x = true)) := by
  constructor
  · exact ⟨⟨false, fun _ => rfl⟩, ⟨true, fun _ => rfl⟩⟩
  · intro ⟨x, h0, h1⟩
    have he := h0 false
    cases he
    exact Bool.noConfusion (h1 false)

theorem some_some_subject_countermodel :
    ((∃ x y : Bool, x = false ∧ y = false) ∧
     (∃ x y : Bool, x = true ∧ y = false)) ∧
    ¬ (∃ x : Bool, (∃ y : Bool, x = false ∧ y = false) ∧
                    (∃ y : Bool, x = true ∧ y = false)) := by
  constructor
  · exact ⟨⟨false, false, rfl, rfl⟩, ⟨true, false, rfl, rfl⟩⟩
  · intro ⟨x, ⟨_, hx, _⟩, ⟨_, hxt, _⟩⟩
    cases hx
    contradiction

theorem some_some_object_countermodel :
    (∃ x : Bool, (∃ y : Bool, x = false ∧ y = false) ∧
                 (∃ y : Bool, x = false ∧ y = true)) ∧
    ¬ (∃ x y : Bool, (x = false ∧ y = false) ∧ (x = false ∧ y = true)) := by
  constructor
  · exact ⟨false, ⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩⟩
  · intro ⟨_, y, ⟨_, h0⟩, ⟨_, h1⟩⟩
    cases h0
    contradiction

end Laiu.WitnessComposition
