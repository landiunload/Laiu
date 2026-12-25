import Laiu.OriginScopedCompletions

/-! ORIGIN-41: explicit correlated constraints on a declared finite set
of Boolean atom slots. A constraint is supplied by the caller, never
inferred from observations or asserted to describe all possible worlds.
Empty accepted family, unresolved result and budget refusal differ. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics
universe u v w z d k

def constrainedCompletions {n : Nat} (old : Fin n → Option Bool)
    (allowed : (Fin n → Bool) → Bool) : List (Fin n → Bool) :=
  (completions old).filter allowed

theorem constrained_completions_exact {n : Nat} (old : Fin n → Option Bool)
    (allowed : (Fin n → Bool) → Bool) (a : Fin n → Bool) :
    a ∈ constrainedCompletions old allowed ↔
      (∀ i, InfoRefines (old i) (some (a i))) ∧ allowed a = true := by
  simp [constrainedCompletions,completions_exact]

theorem constrained_completions_empty_iff {n : Nat} (old : Fin n → Option Bool)
    (allowed : (Fin n → Bool) → Bool) :
    constrainedCompletions old allowed = [] ↔
      ¬ ∃ a : Fin n → Bool, (∀ i, InfoRefines (old i) (some (a i))) ∧ allowed a = true := by
  constructor
  · intro empty existsAllowed
    obtain ⟨a,valid⟩ := existsAllowed
    have mem := (constrained_completions_exact old allowed a).2 valid
    simp [empty] at mem
  · intro forbidden
    cases h : constrainedCompletions old allowed with
    | nil => rfl
    | cons a rest =>
      have mem : a ∈ constrainedCompletions old allowed := by rw [h]; simp
      exact False.elim (forbidden ⟨a,(constrained_completions_exact old allowed a).1 mem⟩)

theorem constrained_count_le {n : Nat} (old : Fin n → Option Bool)
    (allowed : (Fin n → Bool) → Bool) :
    (constrainedCompletions old allowed).length ≤ completionCount old := by
  rw [← completion_count_exact]
  exact List.length_filter_le ..

/-- A scoped candidate is total on the declared slots, and its assignments
satisfy the additional explicitly supplied condition. The getD fallback
is unreachable on these slots by the totality proof. -/
structure ConstrainedCompletion {K : Type k} {n : Nat} (slots : SlotIndex K n)
    (old candidate : K → Option Bool) (allowed : (Fin n → Bool) → Bool) : Prop where
  scopedModel : ScopedCompletion slots old candidate
  admitted : allowed (fun i => (candidate (slots.key i)).getD false) = true

theorem constrained_model_coverage {K : Type k} {n : Nat} (slots : SlotIndex K n)
    (old candidate : K → Option Bool) (allowed : (Fin n → Bool) → Bool) :
    ConstrainedCompletion slots old candidate allowed ↔
      ∃ a ∈ constrainedCompletions (fun i => old (slots.key i)) allowed,
        candidate = slots.complete old a := by
  constructor
  · intro h
    obtain ⟨a,mem,same⟩ := (scoped_model_coverage slots old candidate).1 h.scopedModel
    have read : (fun i => (candidate (slots.key i)).getD false) = a := by
      funext i
      rw [same,completed_slot_exact]
      rfl
    exact ⟨a,(constrained_completions_exact _ _ _).2
      ⟨(completions_exact _ _).1 mem,by simpa only [read] using h.admitted⟩,same⟩
  · rintro ⟨a,mem,rfl⟩
    obtain ⟨compatible,accepted⟩ := (constrained_completions_exact _ _ _).1 mem
    refine ⟨(scoped_model_coverage slots old _).2 ⟨a,(completions_exact _ _).2 compatible,rfl⟩,?_⟩
    have read : (fun i => (slots.complete old a (slots.key i)).getD false) = a := by
      funext i
      rw [completed_slot_exact]
      rfl
    simpa only [read] using accepted

def Formula.evalConstrained {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) (allowed : (Fin m → Bool) → Bool) : Consensus :=
  consensus ((constrainedCompletions (fun i => model (slots.key i)) allowed).map fun a =>
    formula.eval bound free domains (slots.complete model a))

theorem constrained_empty_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) (allowed : (Fin m → Bool) → Bool) :
    formula.evalConstrained bound free domains model slots allowed = .empty ↔
      ¬ ∃ candidate, ConstrainedCompletion slots model candidate allowed := by
  unfold Formula.evalConstrained
  rw [consensus_empty_iff,List.map_eq_nil_iff,constrained_completions_empty_iff]
  constructor
  · intro noAssignment existsModel
    obtain ⟨candidate,h⟩ := existsModel
    obtain ⟨a,mem,_⟩ := (constrained_model_coverage slots model candidate allowed).1 h
    exact noAssignment ⟨a,(constrained_completions_exact _ _ _).1 mem⟩
  · intro noModel existsAssignment
    obtain ⟨a,h⟩ := existsAssignment
    exact noModel ⟨slots.complete model a,(constrained_model_coverage slots model _ allowed).2
      ⟨a,(constrained_completions_exact _ _ _).2 h,rfl⟩⟩

theorem constrained_agreed_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) (allowed : (Fin m → Bool) → Bool) (b : Bool) :
    formula.evalConstrained bound free domains model slots allowed = .agreed b ↔
      (∃ candidate, ConstrainedCompletion slots model candidate allowed) ∧
      ∀ candidate, ConstrainedCompletion slots model candidate allowed →
        formula.eval bound free domains candidate = some b := by
  unfold Formula.evalConstrained
  rw [consensus_agreed_iff]
  constructor
  · intro ⟨nonempty,all⟩
    refine ⟨?_,?_⟩
    · cases h : constrainedCompletions (fun i => model (slots.key i)) allowed with
      | nil => simp [h] at nonempty
      | cons a rest =>
        have mem : a ∈ constrainedCompletions (fun i => model (slots.key i)) allowed := by rw [h]; simp
        exact ⟨_,(constrained_model_coverage slots model _ allowed).2 ⟨a,mem,rfl⟩⟩
    · intro candidate accepted
      obtain ⟨a,mem,rfl⟩ := (constrained_model_coverage slots model candidate allowed).1 accepted
      exact all _ (List.mem_map.mpr ⟨a,mem,rfl⟩)
  · intro ⟨⟨candidate,accepted⟩,all⟩
    obtain ⟨a,mem,_⟩ := (constrained_model_coverage slots model candidate allowed).1 accepted
    refine ⟨?_,?_⟩
    · intro empty
      have originalEmpty := List.map_eq_nil_iff.mp empty
      simp [originalEmpty] at mem
    · intro value inside
      obtain ⟨a,mem,rfl⟩ := List.mem_map.mp inside
      exact all _ ((constrained_model_coverage slots model _ allowed).2 ⟨a,mem,rfl⟩)

theorem constrained_unrestricted_eq {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) :
    formula.evalConstrained bound free domains model slots (fun _ => true) =
      formula.evalScopedCompletions bound free domains model slots := by
  have identity : ∀ xs : List (Fin m → Bool), xs.filter (fun _ => true) = xs := by
    intro xs
    induction xs <;> simp_all
  simp [Formula.evalConstrained,Formula.evalScopedCompletions,constrainedCompletions,identity]

theorem constrained_preserves_known {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) (allowed : (Fin m → Bool) → Bool) (b : Bool)
    (nonempty : ∃ candidate, ConstrainedCompletion slots model candidate allowed)
    (known : formula.eval bound free domains model = some b) :
    formula.evalConstrained bound free domains model slots allowed = .agreed b := by
  apply (constrained_agreed_iff formula bound free domains model slots allowed b).2
  exact ⟨nonempty,fun candidate valid =>
    eval_refines formula bound ⟨fun _ => info_refines_refl _,fun _ _ => info_refines_refl _,
      valid.scopedModel.refines⟩ b known⟩

/-- Strengthening a condition preserves an agreed result only when the new
family still has a member. An inconsistent condition instead yields empty. -/
theorem constrained_strengthening_preserves {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) (weaker stronger : (Fin m → Bool) → Bool) (b : Bool)
    (implies : ∀ a, stronger a = true → weaker a = true)
    (nonempty : ∃ candidate, ConstrainedCompletion slots model candidate stronger)
    (known : formula.evalConstrained bound free domains model slots weaker = .agreed b) :
    formula.evalConstrained bound free domains model slots stronger = .agreed b := by
  apply (constrained_agreed_iff formula bound free domains model slots stronger b).2
  refine ⟨nonempty,fun candidate h => ?_⟩
  exact ((constrained_agreed_iff formula bound free domains model slots weaker b).1 known).2
    candidate ⟨h.scopedModel,implies _ h.admitted⟩

/-- The budget bounds candidates examined before applying an arbitrary
condition, not the number accepted. Even a condition accepting no candidate
may be refused before search. This is not a time bound for the predicate. -/
def Formula.evalConstrainedBounded {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) (allowed : (Fin m → Bool) → Bool)
    (budget : Nat) : Option Consensus :=
  if completionCount (fun i => model (slots.key i)) ≤ budget then
    some (formula.evalConstrained bound free domains model slots allowed)
  else none

theorem constrained_bounded_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) (allowed : (Fin m → Bool) → Bool) (budget : Nat) :
    formula.evalConstrainedBounded bound free domains model slots allowed budget =
      if (completions (fun i => model (slots.key i))).length ≤ budget then
        some (formula.evalConstrained bound free domains model slots allowed)
      else none := by
  rw [completion_count_exact]
  rfl

end Laiu.OriginQuantification.Dependent
