import Laiu.OriginQuantification

/-! ORIGIN-34: information refinement of the actual partial evaluator.
Known values are immutable; missing values may remain missing or be supplied.
A resolved domain is a complete ordered list for this request, not a lower
bound on its possible members. No closed-world assumption or human rule. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment someTruth allTruth some_true_iff)
universe u v w z d k

/-- Only new information may be supplied. A known value cannot be changed
or erased. In particular known [] and none are different. -/
def InfoRefines {A : Type u} (first second : Option A) : Prop :=
  ∀ value, first = some value → second = some value

theorem info_refines_refl {A : Type u} (value : Option A) : InfoRefines value value :=
  fun _ h => h

theorem info_refines_trans {A : Type u} {a b c : Option A}
    (first : InfoRefines a b) (second : InfoRefines b c) : InfoRefines a c :=
  fun v h => second v (first v h)

private theorem none_refines {A : Type u} (value : Option A) :
    InfoRefines none value := by simp [InfoRefines]

private theorem info_refines_bind {A : Type u} {B : Type v}
    {a b : Option A} {f g : A → Option B}
    (h : InfoRefines a b) (next : ∀ x, InfoRefines (f x) (g x)) :
    InfoRefines (a.bind f) (b.bind g) := by
  cases a with
  | none => exact none_refines _
  | some x =>
    have same := h x rfl
    subst b
    exact next x

private theorem info_refines_map {A : Type u} {B : Type v}
    {a b : Option A} (h : InfoRefines a b) (f : A → B) :
    InfoRefines (a.map f) (b.map f) := by
  cases a with
  | none => exact none_refines _
  | some x =>
    have same := h x rfl
    subst b
    exact info_refines_refl _

private theorem argument_refines {E : Type u} {V : Type v}
    (a : Argument E V) {first second : V → Option E}
    (h : ∀ v, InfoRefines (first v) (second v)) :
    InfoRefines (a.resolve first) (a.resolve second) := by
  cases a with
  | entity e => exact info_refines_refl _
  | «variable» v => exact h v

theorem resolve_args_refines {E : Type u} {V : Type v}
    (args : List (Argument E V)) {first second : V → Option E}
    (h : ∀ v, InfoRefines (first v) (second v)) :
    InfoRefines (resolveArgs first args) (resolveArgs second args) := by
  induction args with
  | nil => exact info_refines_refl _
  | cons a rest ih =>
    simp only [resolveArgs]
    apply info_refines_bind (argument_refines a h)
    intro e
    apply info_refines_bind ih
    intro es
    exact info_refines_refl _

theorem ground_refines {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    (c : OpenClaim E V R F) {first second : V → Option E}
    (h : ∀ v, InfoRefines (first v) (second v)) :
    InfoRefines (c.ground first) (c.ground second) := by
  intro g known
  have agree : ∀ v, Argument.variable v ∈ c.atom.arguments → first v = second v := by
    intro v used
    cases value : first v with
    | none =>
      have missing := (ground_missing_variable c first).2 ⟨v,used,value⟩
      rw [known] at missing
      contradiction
    | some e => exact (h v e value).symm
  rw [← ground_assignment_agreement c first second agree]
  exact known

theorem domain_refines {E : Type u} {V : Type v} {D : Type d}
    (domain : Domain E V D) {first second : V → Option E}
    {old new : Domains E D}
    (h : ∀ v, InfoRefines (first v) (second v))
    (domains : ∀ key args, InfoRefines (old key args) (new key args)) :
    InfoRefines (domain.resolve first old) (domain.resolve second new) := by
  cases domain with
  | fixed members => exact info_refines_refl _
  | request key params =>
    exact info_refines_bind (resolve_args_refines params h) (domains key)

private theorem environment_refines {E : Type u} {V : Type v} {n : Nat}
    (bound : Fin n → E) {first second : V → Option E}
    (h : ∀ v, InfoRefines (first v) (second v)) (key : Sum (Fin n) V) :
    InfoRefines (environment bound first key) (environment bound second key) := by
  cases key with
  | inl i => exact info_refines_refl _
  | inr v => exact h v

private theorem truth_refines {E : Type u} {R : Type w} {F : Type z}
    (c : Claim E R F) {old new : Atom E R F → Option Bool}
    (h : ∀ atom, InfoRefines (old atom) (new atom)) :
    InfoRefines (c.truth old) (c.truth new) :=
  info_refines_map (h c.atom) _

private theorem neg_refines {a b : Option Bool} (h : InfoRefines a b) :
    InfoRefines (negTruth a) (negTruth b) :=
  info_refines_map h _

private theorem conj_refines {a b c d : Option Bool}
    (h : InfoRefines a c) (k : InfoRefines b d) :
    InfoRefines (conjTruth a b) (conjTruth c d) := by
  rcases a with _ | a <;> rcases b with _ | b <;>
    rcases c with _ | c <;> rcases d with _ | d
  all_goals try cases a
  all_goals try cases b
  all_goals try cases c
  all_goals try cases d
  all_goals simp_all [InfoRefines,conjTruth]

private theorem disj_refines {a b c d : Option Bool}
    (h : InfoRefines a c) (k : InfoRefines b d) :
    InfoRefines (disjTruth a b) (disjTruth c d) := by
  have refined := neg_refines (conj_refines (neg_refines h) (neg_refines k))
  simpa only [de_morgan_conj,double_negation] using refined

private theorem some_map_refines {A : Type k} (members : List A)
    {first second : A → Option Bool}
    (h : ∀ x ∈ members, InfoRefines (first x) (second x)) :
    InfoRefines (someTruth (members.map first)) (someTruth (members.map second)) := by
  intro value known
  cases value with
  | true =>
    obtain ⟨x,mem,yes⟩ := List.mem_map.mp ((some_true_iff _).1 known)
    exact (some_true_iff _).2 (List.mem_map.mpr ⟨x,mem,h x mem true yes⟩)
  | false =>
    have eachFalse : ∀ x ∈ members, first x = some false := by
      intro x mem
      cases v : first x with
      | none =>
        have missing : none ∈ members.map first := List.mem_map.mpr ⟨x,mem,v⟩
        by_cases yes : some true ∈ members.map first <;> simp [someTruth,missing,yes] at known
      | some b =>
        cases b with
        | false => rfl
        | true =>
          have yes : some true ∈ members.map first := List.mem_map.mpr ⟨x,mem,v⟩
          simp [someTruth,yes] at known
    have noYes : some true ∉ members.map second := by
      intro yes
      obtain ⟨x,mem,v⟩ := List.mem_map.mp yes
      rw [h x mem false (eachFalse x mem)] at v
      contradiction
    have noUnknown : none ∉ members.map second := by
      intro missing
      obtain ⟨x,mem,v⟩ := List.mem_map.mp missing
      rw [h x mem false (eachFalse x mem)] at v
      contradiction
    simp [someTruth,noYes,noUnknown]

private theorem all_map_refines {A : Type k} (members : List A)
    {first second : A → Option Bool}
    (h : ∀ x ∈ members, InfoRefines (first x) (second x)) :
    InfoRefines (allTruth (members.map first)) (allTruth (members.map second)) := by
  have refined := neg_refines (some_map_refines members
    (first := fun x => negTruth (first x)) (second := fun x => negTruth (second x))
    (fun x mem => neg_refines (h x mem)))
  rw [neg_some_truth,neg_some_truth] at refined
  simpa only [List.map_map,Function.comp_def,double_negation] using refined

/-- A semantic information update is not a correction of any known value.
Each of the three stores may independently become more informative. -/
structure SemanticRefines {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (free₀ free₁ : V → Option E) (domains₀ domains₁ : Domains E D)
    (model₀ model₁ : Atom E R F → Option Bool) : Prop where
  free : ∀ v, InfoRefines (free₀ v) (free₁ v)
  domains : ∀ key args, InfoRefines (domains₀ key args) (domains₁ key args)
  model : ∀ atom, InfoRefines (model₀ atom) (model₁ atom)

/-- Adding consistent information cannot invalidate a previously decisive
result of the actual dependent evaluator. No completeness claim for unknown. -/
theorem eval_refines {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    {free₀ free₁ : V → Option E} {domains₀ domains₁ : Domains E D}
    {model₀ model₁ : Atom E R F → Option Bool}
    (h : SemanticRefines free₀ free₁ domains₀ domains₁ model₀ model₁) :
    InfoRefines (formula.eval bound free₀ domains₀ model₀)
      (formula.eval bound free₁ domains₁ model₁) := by
  induction formula with
  | claim c =>
    exact info_refines_bind (ground_refines c (environment_refines bound h.free))
      (fun g => truth_refines g h.model)
  | negated body ih => exact neg_refines (ih bound)
  | andAlso left right ihl ihr => exact conj_refines (ihl bound) (ihr bound)
  | orElse left right ihl ihr => exact disj_refines (ihl bound) (ihr bound)
  | any domain body ih =>
    apply info_refines_bind (domain_refines domain (environment_refines bound h.free) h.domains)
    intro members
    exact some_map_refines members (fun e _ => ih (Fin.cases e bound))
  | every domain body ih =>
    apply info_refines_bind (domain_refines domain (environment_refines bound h.free) h.domains)
    intro members
    exact all_map_refines members (fun e _ => ih (Fin.cases e bound))

/-- Use an already computed result only with evidence that it is the result
of this formula and old environment, and that all stores refine. Both proofs
are erased. Unknown results must be evaluated again. -/
def Formula.evalAfterRefinement {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    {free₀ free₁ : V → Option E} {domains₀ domains₁ : Domains E D}
    {model₀ model₁ : Atom E R F → Option Bool}
    (previous : Option Bool)
    (_checked : previous = formula.eval bound free₀ domains₀ model₀)
    (_update : SemanticRefines free₀ free₁ domains₀ domains₁ model₀ model₁) : Option Bool :=
  match previous with
  | some value => some value
  | none => formula.eval bound free₁ domains₁ model₁

theorem eval_after_refinement_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    {free₀ free₁ : V → Option E} {domains₀ domains₁ : Domains E D}
    {model₀ model₁ : Atom E R F → Option Bool}
    (previous : Option Bool) (checked : previous = formula.eval bound free₀ domains₀ model₀)
    (update : SemanticRefines free₀ free₁ domains₀ domains₁ model₀ model₁) :
    formula.evalAfterRefinement bound previous checked update =
      formula.eval bound free₁ domains₁ model₁ := by
  unfold Formula.evalAfterRefinement
  cases previous with
  | none => rfl
  | some value =>
    have known := eval_refines formula bound update value checked.symm
    exact known.symm

/-- Opposite known decisions cannot both be preserved by a common update. -/
theorem conflicting_decisions_no_common_refinement (third : Option Bool)
    (yes : InfoRefines (some true) third) (no : InfoRefines (some false) third) : False := by
  have t := yes true rfl
  have f := no false rfl
  rw [t] at f
  contradiction

end Laiu.OriginQuantification.Dependent
