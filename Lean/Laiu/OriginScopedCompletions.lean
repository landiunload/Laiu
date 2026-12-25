import Laiu.OriginAlternatives

/-! ORIGIN-40: scoped coverage of compatible Boolean assignments.
Exactly the declared, distinct atom keys are completed; free assignments,
complete dependent domain answers and every outside atom remain fixed.
No global completeness or independence assumption about the world. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics
universe u v w z d k

private def choices : Option Bool → List Bool
  | none => [false,true]
  | some b => [b]

private theorem choices_exact (old : Option Bool) (b : Bool) :
    b ∈ choices old ↔ InfoRefines old (some b) := by
  cases old with
  | none => cases b <;> simp [choices,InfoRefines]
  | some a => simp [choices,InfoRefines]

/-- Every compatible assignment of the supplied finite Boolean slots. -/
def completions : {n : Nat} → (Fin n → Option Bool) → List (Fin n → Bool)
  | 0, _ => [Fin.elim0]
  | n+1, old => (choices (old 0)).flatMap fun b =>
    (completions (n := n) (fun i => old i.succ)).map (Fin.cases b)

theorem completions_exact {n : Nat} (old : Fin n → Option Bool) (a : Fin n → Bool) :
    a ∈ completions old ↔ ∀ i, InfoRefines (old i) (some (a i)) := by
  induction n with
  | zero =>
    have same : a = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp [completions,same]
  | succ n ih =>
    simp only [completions,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨b,head,tail,mem,rfl⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using (choices_exact (old 0) b).1 head
      · simpa using (ih (fun x => old x.succ) tail).1 mem j
    · intro valid
      refine ⟨a 0,(choices_exact _ _).2 (valid 0),fun i => a i.succ, ?_, ?_⟩
      · exact (ih _ _).2 (fun i => valid i.succ)
      · funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem completions_nonempty {n : Nat} (old : Fin n → Option Bool) :
    completions old ≠ [] := by
  let a := fun i => (old i).getD false
  have valid : ∀ i, InfoRefines (old i) (some (a i)) := by
    intro i b known
    simp [a,known]
  have mem := (completions_exact old a).2 valid
  intro empty
  simp [empty] at mem

/-- Exact cardinality computed before enumerating the assignments. -/
def completionCount : {n : Nat} → (Fin n → Option Bool) → Nat
  | 0, _ => 1
  | n+1, old => (choices (old 0)).length * completionCount (n := n) (fun i => old i.succ)

theorem completion_count_exact {n : Nat} (old : Fin n → Option Bool) :
    (completions old).length = completionCount old := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : old 0 <;>
      simp [completions,completionCount,h,choices,ih,Nat.two_mul]

/-- Two-sided correspondence between explicit finite slot indices and
complete keys. No aliasing, no hidden extra key in the inverse map. -/
structure SlotIndex (K : Type k) (n : Nat) where
  key : Fin n → K
  index : K → Option (Fin n)
  index_key : ∀ i, index (key i) = some i
  key_index : ∀ key' i, index key' = some i → key i = key'

def SlotIndex.complete {K : Type k} {n : Nat} (slots : SlotIndex K n)
    (old : K → Option Bool) (a : Fin n → Bool) (key : K) : Option Bool :=
  match slots.index key with
  | none => old key
  | some i => some (a i)

theorem completed_slot_exact {K : Type k} {n : Nat} (slots : SlotIndex K n)
    (old : K → Option Bool) (a : Fin n → Bool) (i : Fin n) :
    slots.complete old a (slots.key i) = some (a i) := by
  simp [SlotIndex.complete,slots.index_key]

theorem outside_slot_exact {K : Type k} {n : Nat} (slots : SlotIndex K n)
    (old : K → Option Bool) (a : Fin n → Bool) (key : K) (outside : slots.index key = none) :
    slots.complete old a key = old key := by
  simp [SlotIndex.complete,outside]

theorem completed_model_refines {K : Type k} {n : Nat} (slots : SlotIndex K n)
    (old : K → Option Bool) (a : Fin n → Bool)
    (compatible : ∀ i, InfoRefines (old (slots.key i)) (some (a i))) (key : K) :
    InfoRefines (old key) (slots.complete old a key) := by
  cases found : slots.index key with
  | none => rw [outside_slot_exact slots old a key found]; exact info_refines_refl _
  | some i =>
    have same := slots.key_index key i found
    simpa [SlotIndex.complete,found,same] using compatible i

/-- The model class quantified over is exactly this scoped class.
Outside answers must be identical, including missing answers. -/
structure ScopedCompletion {K : Type k} {n : Nat} (slots : SlotIndex K n)
    (old candidate : K → Option Bool) : Prop where
  total : ∀ i, ∃ b, candidate (slots.key i) = some b
  outside : ∀ key, slots.index key = none → candidate key = old key
  refines : ∀ key, InfoRefines (old key) (candidate key)

theorem scoped_model_coverage {K : Type k} {n : Nat} (slots : SlotIndex K n)
    (old candidate : K → Option Bool) :
    ScopedCompletion slots old candidate ↔
      ∃ a ∈ completions (fun i => old (slots.key i)), candidate = slots.complete old a := by
  constructor
  · intro coverage
    let a := fun i => (candidate (slots.key i)).getD false
    have read : ∀ i, candidate (slots.key i) = some (a i) := by
      intro i
      obtain ⟨b,h⟩ := coverage.total i
      simp [a,h]
    have compatible : ∀ i, InfoRefines (old (slots.key i)) (some (a i)) := by
      intro i
      rw [← read i]
      exact coverage.refines _
    refine ⟨a,(completions_exact _ _).2 compatible,?_⟩
    funext key
    cases index : slots.index key with
    | none => rw [outside_slot_exact slots old a key index]; exact coverage.outside key index
    | some i =>
      have same := slots.key_index key i index
      rw [← same,completed_slot_exact]
      exact read i
  · rintro ⟨a,mem,rfl⟩
    exact ⟨fun i => ⟨a i,completed_slot_exact slots old a i⟩,
      outside_slot_exact slots old a,
      completed_model_refines slots old a ((completions_exact _ _).1 mem)⟩

/-- Agreement over all compatible assignments of precisely the selected
Boolean atom slots. Unknown free values, domains and outside atoms remain
unknown; a formula may therefore remain unresolved even in every member. -/
def Formula.evalScopedCompletions {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) : Consensus :=
  consensus ((completions (fun i => model (slots.key i))).map fun a =>
    formula.eval bound free domains (slots.complete model a))

theorem scoped_agreed_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) (b : Bool) :
    formula.evalScopedCompletions bound free domains model slots = .agreed b ↔
      ∀ a : Fin m → Bool, (∀ i, InfoRefines (model (slots.key i)) (some (a i))) →
        formula.eval bound free domains (slots.complete model a) = some b := by
  unfold Formula.evalScopedCompletions
  rw [consensus_agreed_iff]
  constructor
  · intro ⟨_,all⟩ a valid
    exact all _ (List.mem_map.mpr ⟨a,(completions_exact _ _).2 valid,rfl⟩)
  · intro all
    refine ⟨?_,?_⟩
    · intro empty
      have nonempty := completions_nonempty (fun i => model (slots.key i))
      exact nonempty (List.map_eq_nil_iff.mp empty)
    · intro x mem
      obtain ⟨a,valid,rfl⟩ := List.mem_map.mp mem
      exact all a ((completions_exact _ _).1 valid)

theorem scoped_agreed_models_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) (b : Bool) :
    formula.evalScopedCompletions bound free domains model slots = .agreed b ↔
      ∀ candidate, ScopedCompletion slots model candidate →
        formula.eval bound free domains candidate = some b := by
  rw [scoped_agreed_iff]
  constructor
  · intro all candidate coverage
    obtain ⟨a,mem,rfl⟩ := (scoped_model_coverage slots model candidate).1 coverage
    exact all a ((completions_exact _ _).1 mem)
  · intro all a valid
    exact all _ ((scoped_model_coverage slots model _).2
      ⟨a,(completions_exact _ _).2 valid,rfl⟩)

/-- A caller may set a strict assignment-count budget. A refusal is none,
not an empty model class or an unresolved truth value. The guard checks the
exact number before materialization; it is not a time or memory guarantee
for evaluating arbitrary formulas. -/
def Formula.evalScopedBounded {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) (budget : Nat) : Option Consensus :=
  if completionCount (fun i => model (slots.key i)) ≤ budget then
    some (formula.evalScopedCompletions bound free domains model slots)
  else none

theorem scoped_bounded_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) (budget : Nat) :
    formula.evalScopedBounded bound free domains model slots budget =
      if (completions (fun i => model (slots.key i))).length ≤ budget then
        some (formula.evalScopedCompletions bound free domains model slots)
      else none := by
  rw [completion_count_exact]
  rfl

theorem scoped_preserves_known {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n m : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (slots : SlotIndex (Atom E R F) m) (b : Bool)
    (known : formula.eval bound free domains model = some b) :
    formula.evalScopedCompletions bound free domains model slots = .agreed b := by
  apply (scoped_agreed_iff formula bound free domains model slots b).2
  intro a valid
  exact eval_refines formula bound
    ⟨fun _ => info_refines_refl _,fun _ _ => info_refines_refl _,
      completed_model_refines slots model a valid⟩ b known

end Laiu.OriginQuantification.Dependent
