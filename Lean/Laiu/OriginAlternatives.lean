import Laiu.OriginRefinement

/-! ORIGIN-37: explicit families of compatible interpretations.
Agreement concerns only the supplied family, not all imaginable worlds.
An empty family cannot establish truth; unknown results prevent consensus. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
universe u v w z d

inductive Consensus where
  | empty
  | unresolved
  | agreed (value : Bool)
  deriving DecidableEq, Repr

def consensus : List (Option Bool) → Consensus
  | [] => .empty
  | none :: _ => .unresolved
  | some value :: rest =>
    if rest.all (· == some value) then .agreed value else .unresolved

theorem consensus_empty_iff (results : List (Option Bool)) :
    consensus results = .empty ↔ results = [] := by
  cases results with
  | nil => simp [consensus]
  | cons head tail =>
    cases head <;> simp [consensus] <;> split <;> simp

theorem consensus_agreed_iff (results : List (Option Bool)) (b : Bool) :
    consensus results = .agreed b ↔
      results ≠ [] ∧ ∀ x ∈ results, x = some b := by
  cases results with
  | nil => simp [consensus]
  | cons head tail =>
    cases head with
    | none => simp [consensus]
    | some a =>
      simp only [consensus, List.mem_cons]
      by_cases works : tail.all (· == some a) = true
      · have all : ∀ x ∈ tail, x = some a := by
          simpa only [List.all_eq_true, beq_iff_eq] using works
        simp only [works, ↓reduceIte]
        constructor
        · intro h
          cases h
          refine ⟨by simp, ?_⟩
          intro x hx
          rcases hx with rfl | hx
          · rfl
          · exact all x hx
        · intro h
          have ab : some a = some b := h.2 _ (Or.inl rfl)
          cases ab
          rfl
      · simp only [works]
        constructor
        · intro h
          contradiction
        · intro h
          have ab : some a = some b := h.2 _ (Or.inl rfl)
          cases ab
          have all : ∀ x ∈ tail, x = some b := fun x hx => h.2 x (Or.inr hx)
          exact False.elim (works (by simpa only [List.all_eq_true, beq_iff_eq] using all))

/-- Every supplied interpretation has a proof of consistent refinement.
Nothing here requires that the family enumerate every compatible model. -/
structure Alternative {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (free₀ : V → Option E) (domains₀ : Domains E D)
    (model₀ : Atom E R F → Option Bool) where
  free : V → Option E
  domains : Domains E D
  model : Atom E R F → Option Bool
  refines : SemanticRefines free₀ free domains₀ domains model₀ model

def Formula.evalAlternatives {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    {free₀ : V → Option E} {domains₀ : Domains E D} {model₀ : Atom E R F → Option Bool}
    (family : List (Alternative free₀ domains₀ model₀)) : Consensus :=
  consensus (family.map fun a => formula.eval bound a.free a.domains a.model)

theorem eval_alternatives_agreed_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    {free₀ : V → Option E} {domains₀ : Domains E D} {model₀ : Atom E R F → Option Bool}
    (family : List (Alternative free₀ domains₀ model₀)) (b : Bool) :
    formula.evalAlternatives bound family = .agreed b ↔ family ≠ [] ∧
      ∀ a ∈ family, formula.eval bound a.free a.domains a.model = some b := by
  unfold Formula.evalAlternatives
  rw [consensus_agreed_iff]
  simp only [List.mem_map]
  constructor
  · intro ⟨nonempty, h⟩
    exact ⟨fun hnil => nonempty (by simp [hnil]), fun a mem => h _ ⟨a,mem,rfl⟩⟩
  · intro ⟨nonempty,h⟩
    refine ⟨?_,?_⟩
    · intro hnil
      cases family <;> simp_all
    · intro x hx
      obtain ⟨a,mem,rfl⟩ := hx
      exact h a mem

theorem eval_alternatives_preserves_known {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    {free₀ : V → Option E} {domains₀ : Domains E D} {model₀ : Atom E R F → Option Bool}
    (family : List (Alternative free₀ domains₀ model₀)) (nonempty : family ≠ [])
    (b : Bool) (known : formula.eval bound free₀ domains₀ model₀ = some b) :
    formula.evalAlternatives bound family = .agreed b := by
  apply (eval_alternatives_agreed_iff formula bound family b).2
  exact ⟨nonempty,fun a _ => eval_refines formula bound a.refines b known⟩

end Laiu.OriginQuantification.Dependent
