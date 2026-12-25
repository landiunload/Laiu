import Laiu.OriginReportedKnowledge

/-! ORIGIN-39: accepting different reports is not automatically refinement.
Compare both successful semantic projections of the same raw report history.
Losses are exact former known facts which are no longer preserved, whether
withdrawn or replaced. New supporting sources may preserve an old fact. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics
universe u v w z d k s i

def SelectionExpands {S : Type s} {I : Type i} (before after : S → I → Bool) : Prop :=
  ∀ source event, before source event = true → after source event = true

theorem expanded_selection_supports {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    {before after : S → I → Bool} (expanded : SelectionExpands before after)
    (reports : List (FactReport S I K A)) (key : K) (value : A)
    (known : supports before reports key value) : supports after reports key value := by
  obtain ⟨r,mem,accepted,keyEq,val⟩ := known
  exact ⟨r,mem,expanded _ _ accepted,keyEq,val⟩

/-- Precisely the former known values no longer read unchanged. Order is the
old checked table's physical order, not the reporting chronology. -/
def lostKnown {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (before after : CheckedFacts K A) : List (K × A) :=
  before.rows.filter fun row => decide (after.read row.1 ≠ some row.2)

theorem lost_known_exact {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (before after : CheckedFacts K A) (key : K) (value : A) :
    (key,value) ∈ lostKnown before after ↔
      before.read key = some value ∧ after.read key ≠ some value := by
  simp [lostKnown,checked_facts_read_iff]

theorem lost_known_empty_iff {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (before after : CheckedFacts K A) :
    lostKnown before after = [] ↔ ∀ key, InfoRefines (before.read key) (after.read key) := by
  constructor
  · intro empty key value old
    by_cases preserved : after.read key = some value
    · exact preserved
    · have mem := (lost_known_exact before after key value).2 ⟨old,preserved⟩
      simp [empty] at mem
  · intro refined
    cases h : lostKnown before after with
    | nil => rfl
    | cons row rest =>
      have mem : row ∈ lostKnown before after := by rw [h]; simp
      rcases row with ⟨key,value⟩
      obtain ⟨old,changed⟩ := (lost_known_exact before after key value).1 mem
      exact False.elim (changed (refined key value old))

structure KnownLosses (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) where
  free : List (V × E)
  domains : List ((D × List E) × List E)
  atoms : List (Atom E R F × Bool)

def KnownLosses.noneLost {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (losses : KnownLosses E V R F D) : Bool :=
  losses.free.isEmpty && losses.domains.isEmpty && losses.atoms.isEmpty

def FiniteKnowledge.losses {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (before after : FiniteKnowledge E V R F D) : KnownLosses E V R F D :=
  ⟨lostKnown before.free after.free,lostKnown before.domains after.domains,
    lostKnown before.atoms after.atoms⟩

/-- This finite check is exact for semantic refinement, not merely a
sufficient syntactic test on the source-selection predicate. -/
theorem finite_no_loss_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (before after : FiniteKnowledge E V R F D) :
    (before.losses after).noneLost = true ↔
      SemanticRefines before.state.free after.state.free before.state.domains after.state.domains
        before.state.model after.state.model := by
  simp only [FiniteKnowledge.losses,KnownLosses.noneLost,Bool.and_eq_true,List.isEmpty_iff,
    lost_known_empty_iff]
  constructor
  · rintro ⟨⟨free,domains⟩,atoms⟩
    exact ⟨free,fun k a => domains (k,a),atoms⟩
  · intro h
    exact ⟨⟨h.free,fun key => h.domains key.1 key.2⟩,h.model⟩

theorem expanded_selection_refines {S : Type s} {I : Type i} {E : Type u} {V : Type v}
    {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (reports : ReportedKnowledge S I E V R F D) {old new : S → I → Bool}
    (expanded : SelectionExpands old new) (before after : FiniteKnowledge E V R F D)
    (oldOk : reports.project old = .ok before) (newOk : reports.project new = .ok after) :
    SemanticRefines before.state.free after.state.free before.state.domains after.state.domains
      before.state.model after.state.model := by
  have previous := reported_knowledge_exact reports old before oldOk
  have current := reported_knowledge_exact reports new after newOk
  exact ⟨fun k v h => (current.1 k v).2
      (expanded_selection_supports expanded _ _ _ ((previous.1 k v).1 h)),
    fun k a v h => (current.2.1 k a v).2
      (expanded_selection_supports expanded _ _ _ ((previous.2.1 k a v).1 h)),
    fun k v h => (current.2.2 k v).2
      (expanded_selection_supports expanded _ _ _ ((previous.2.2 k v).1 h))⟩

inductive RevisionConflict (C : Type u) where
  | before (conflict : C)
  | after (conflict : C)
  deriving DecidableEq, Repr

/-- Both projections must be accepted. If either is refused, there is no
successful revision to which a reuse guard may be applied. -/
def ReportedKnowledge.revise {S : Type s} {I : Type i} {E : Type u} {V : Type v}
    {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (reports : ReportedKnowledge S I E V R F D) (old new : S → I → Bool) :
    Except (RevisionConflict (KnowledgeConflict E V R F D))
      (FiniteKnowledge E V R F D × FiniteKnowledge E V R F D) :=
  match reports.project old with
  | .error c => .error (.before c)
  | .ok before =>
    match reports.project new with
    | .error c => .error (.after c)
    | .ok after => .ok (before,after)

theorem revision_success_iff {S : Type s} {I : Type i} {E : Type u} {V : Type v}
    {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (reports : ReportedKnowledge S I E V R F D) (old new : S → I → Bool)
    (before after : FiniteKnowledge E V R F D) :
    reports.revise old new = .ok (before,after) ↔
      reports.project old = .ok before ∧ reports.project new = .ok after := by
  unfold ReportedKnowledge.revise
  cases h : reports.project old <;> cases j : reports.project new <;> simp_all

theorem revision_conflict_before {S : Type s} {I : Type i} {E : Type u} {V : Type v}
    {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (reports : ReportedKnowledge S I E V R F D) (old new : S → I → Bool)
    (c : KnowledgeConflict E V R F D) :
    reports.revise old new = .error (.before c) ↔ reports.project old = .error c := by
  unfold ReportedKnowledge.revise
  cases h : reports.project old <;> cases j : reports.project new <;> simp_all

theorem revision_conflict_after {S : Type s} {I : Type i} {E : Type u} {V : Type v}
    {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (reports : ReportedKnowledge S I E V R F D) (old new : S → I → Bool)
    (c : KnowledgeConflict E V R F D) :
    reports.revise old new = .error (.after c) ↔
      (∃ before, reports.project old = .ok before) ∧ reports.project new = .error c := by
  unfold ReportedKnowledge.revise
  cases h : reports.project old <;> cases j : reports.project new <;> simp_all

/-- Reusing a prior result is justified by the exact no-loss check on
accepted states and evidence of the original evaluation, never source labels
alone. A loss does not necessarily change this formula; reevaluate it. -/
theorem revision_preserves_known {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (before after : FiniteKnowledge E V R F D) (formula : Formula E V R F D n)
    (bound : Fin n → E) (noLoss : (before.losses after).noneLost = true) (b : Bool)
    (known : formula.eval bound before.state.free before.state.domains before.state.model = some b) :
    formula.eval bound after.state.free after.state.domains after.state.model = some b :=
  eval_refines formula bound ((finite_no_loss_iff before after).1 noLoss) b known

end Laiu.OriginQuantification.Dependent
