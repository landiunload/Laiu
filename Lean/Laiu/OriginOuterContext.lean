import Laiu.OriginSemanticTrace

namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment someTruth allTruth)
universe u v w z d k

private def shiftKey {U : Type k} {m : Nat} :
    Sum (Fin m) U → Sum (Fin (m+1)) U
  | .inl i => .inl i.succ
  | .inr v => .inr v

def liftContext {V : Type v} {U : Type k} {n m : Nat}
    (rename : Sum (Fin n) V → Sum (Fin m) U) :
    Sum (Fin (n+1)) V → Sum (Fin (m+1)) U
  | .inl i => Fin.cases (.inl 0) (fun j => shiftKey (rename (.inl j))) i
  | .inr v => shiftKey (rename (.inr v))

def Formula.reindexContext {E : Type u} {V : Type v} {U : Type k}
    {R : Type w} {F : Type z} {D : Type d} {n m : Nat}
    (formula : Formula E V R F D n) (rename : Sum (Fin n) V → Sum (Fin m) U) :
    Formula E U R F D m :=
  match formula with
  | .claim c => .claim (c.substitute (fun key => .variable (rename key)))
  | .negated body => .negated (body.reindexContext rename)
  | .andAlso l r => .andAlso (l.reindexContext rename) (r.reindexContext rename)
  | .orElse l r => .orElse (l.reindexContext rename) (r.reindexContext rename)
  | .any domain body => .any (domain.substitute (fun key => .variable (rename key)))
      (body.reindexContext (liftContext rename))
  | .every domain body => .every (domain.substitute (fun key => .variable (rename key)))
      (body.reindexContext (liftContext rename))

private theorem shift_context_read {E : Type u} {U : Type k} {m : Nat}
    (key : Sum (Fin m) U) (value : E) (bound : Fin m → E) (free : U → Option E) :
    environment (Fin.cases value bound) free (shiftKey key) = environment bound free key := by
  cases key <;> simp [shiftKey,environment]

theorem lift_context_agrees {E : Type u} {V : Type v} {U : Type k} {n m : Nat}
    (rename : Sum (Fin n) V → Sum (Fin m) U)
    (oldBound : Fin n → E) (newBound : Fin m → E)
    (oldFree : V → Option E) (newFree : U → Option E)
    (agrees : ∀ key, environment newBound newFree (rename key) = environment oldBound oldFree key)
    (value : E) (key : Sum (Fin (n+1)) V) :
    environment (Fin.cases value newBound) newFree (liftContext rename key) =
      environment (Fin.cases value oldBound) oldFree key := by
  cases key with
  | inl i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [liftContext,environment]
    · simp only [liftContext,Fin.cases_succ,shift_context_read]
      exact agrees (.inl j)
  | inr v =>
    simp only [liftContext,shift_context_read]
    exact agrees (.inr v)

theorem reindex_context_eval {E : Type u} {V : Type v} {U : Type k}
    {R : Type w} {F : Type z} {D : Type d} {n m : Nat}
    (formula : Formula E V R F D n) (rename : Sum (Fin n) V → Sum (Fin m) U)
    (oldBound : Fin n → E) (newBound : Fin m → E)
    (oldFree : V → Option E) (newFree : U → Option E)
    (domains : Domains E D) (model : Atom E R F → Option Bool)
    (agrees : ∀ key, environment newBound newFree (rename key) = environment oldBound oldFree key) :
    (formula.reindexContext rename).eval newBound newFree domains model =
      formula.eval oldBound oldFree domains model := by
  induction formula generalizing m with
  | claim c =>
    simp only [Formula.reindexContext,Formula.eval,ground_truth_substitution,Argument.resolve]
    rw [funext agrees]
  | negated body ih =>
    simp only [Formula.reindexContext,Formula.eval,ih rename oldBound newBound agrees]
  | andAlso left right ihl ihr =>
    simp only [Formula.reindexContext,Formula.eval,ihl rename oldBound newBound agrees,
      ihr rename oldBound newBound agrees]
  | orElse left right ihl ihr =>
    simp only [Formula.reindexContext,Formula.eval,ihl rename oldBound newBound agrees,
      ihr rename oldBound newBound agrees]
  | any domain body ih | every domain body ih =>
    simp only [Formula.reindexContext,Formula.eval,domain_substitution,Argument.resolve]
    rw [funext agrees]
    cases h : domain.resolve (environment oldBound oldFree) domains with
    | none => rfl
    | some members =>
      simp only [Option.bind_some]
      congr 1
      apply List.map_congr_left
      intro value _
      exact ih (liftContext rename) (Fin.cases value oldBound) (Fin.cases value newBound)
        (lift_context_agrees rename oldBound newBound oldFree newFree agrees value)

def Formula.exposeOuter {E : Type u} {V : Type v}
    {R : Type w} {F : Type z} {D : Type d} {n : Nat}
    (formula : Formula E V R F D n) : Formula E (Sum (Fin n) V) R F D 0 :=
  formula.reindexContext Sum.inr

def exposeOuterState {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d} {n : Nat}
    (bound : Fin n → E) (state : KnowledgeState E V R F D) :
    KnowledgeState E (Sum (Fin n) V) R F D :=
  ⟨environment bound state.free,state.domains,state.model⟩

theorem expose_outer_eval {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d} {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (state : KnowledgeState E V R F D) :
    formula.exposeOuter.eval Fin.elim0 (exposeOuterState bound state).free state.domains state.model =
      formula.eval bound state.free state.domains state.model :=
  reindex_context_eval formula Sum.inr bound Fin.elim0 state.free (environment bound state.free)
    state.domains state.model (fun _ => rfl)

theorem outer_trace_agreement {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d} {n : Nat}
    (formula : Formula E V R F D n) (oldBound newBound : Fin n → E)
    (old new : KnowledgeState E V R F D)
    (agree : SemanticAgreement (formula.exposeOuter.semanticTrace Fin.elim0 (exposeOuterState oldBound old))
      (exposeOuterState oldBound old) (exposeOuterState newBound new)) :
    formula.exposeOuter.semanticTrace Fin.elim0 (exposeOuterState oldBound old) =
      formula.exposeOuter.semanticTrace Fin.elim0 (exposeOuterState newBound new) ∧
    formula.eval oldBound old.free old.domains old.model =
      formula.eval newBound new.free new.domains new.model := by
  have same := semantic_trace_agreement formula.exposeOuter Fin.elim0
    (exposeOuterState oldBound old) (exposeOuterState newBound new) agree
  exact ⟨same.1,(expose_outer_eval formula oldBound old).symm.trans
    (same.2.trans (expose_outer_eval formula newBound new))⟩

end Laiu.OriginQuantification.Dependent
