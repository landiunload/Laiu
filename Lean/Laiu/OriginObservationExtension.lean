import Laiu.OriginObservationReplay

/-! ORIGIN-44: mathematical extension of detached observations. A present
optional answer is preserved exactly, even when it records unknown.
Compatible extension preserves a completed replay independently of the
identity of the source; it establishes no external truth. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics
universe u v w z d k

private def extendsRows {K : Type k} {A : Type u} [DecidableEq K]
    (old new : List (K × A)) : Prop :=
  ∀ key value, readFact key old = some value → readFact key new = some value

def ObservationRows.extends {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (old new : ObservationRows E V R F D) : Prop :=
  extendsRows old.free new.free ∧ extendsRows old.domains new.domains ∧ extendsRows old.atoms new.atoms

theorem observation_extension_refl {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (rows : ObservationRows E V R F D) : rows.extends rows :=
  ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩

theorem observation_extension_trans {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (a b c : ObservationRows E V R F D) (ab : a.extends b) (bc : b.extends c) : a.extends c :=
  ⟨fun key value known => bc.1 key value (ab.1 key value known),
   fun key value known => bc.2.1 key value (ab.2.1 key value known),
   fun key value known => bc.2.2 key value (ab.2.2 key value known)⟩

theorem observation_extension_preserves_read {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (old new : ObservationRows E V R F D) (extension : old.extends new)
    (token : SemanticRead E V R F D) (covered : old.covers token = true) :
    token.agrees old.asState new.asState ∧ new.covers token = true := by
  cases token with
  | free key =>
    cases found : readFact key old.free with
    | none => simp [ObservationRows.covers,found] at covered
    | some value =>
      have same := extension.1 key value found
      simp [SemanticRead.agrees,ObservationRows.asState,ObservationRows.covers,found,same]
  | domain key args =>
    cases found : readFact (key,args) old.domains with
    | none => simp [ObservationRows.covers,found] at covered
    | some value =>
      have same := extension.2.1 (key,args) value found
      simp [SemanticRead.agrees,ObservationRows.asState,ObservationRows.covers,found,same]
  | atom key =>
    cases found : readFact key old.atoms with
    | none => simp [ObservationRows.covers,found] at covered
    | some value =>
      have same := extension.2.2 key value found
      simp [SemanticRead.agrees,ObservationRows.asState,ObservationRows.covers,found,same]

theorem replay_observations_ok_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (rows : ObservationRows E V R F D) (value : Option Bool)
    (trace : List (SemanticRead E V R F D)) :
    replayObservations formula bound rows = .ok (value,trace) ↔
      rows.consistent = true ∧
      rows.firstOmitted (formula.semanticTrace bound rows.asState) = none ∧
      formula.eval bound rows.asState.free rows.asState.domains rows.asState.model = value ∧
      formula.semanticTrace bound rows.asState = trace := by
  cases hc : rows.consistent <;>
    cases hm : rows.firstOmitted (formula.semanticTrace bound rows.asState) <;>
    simp [replayObservations,hc,hm]

theorem observation_extension_preserves_replay {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (old new : ObservationRows E V R F D)
    (extension : old.extends new) (consistent : new.consistent = true)
    (value : Option Bool) (trace : List (SemanticRead E V R F D))
    (accepted : replayObservations formula bound old = .ok (value,trace)) :
    replayObservations formula bound new = .ok (value,trace) := by
  obtain ⟨_,covered,actualValue,actualTrace⟩ :=
    (replay_observations_ok_iff formula bound old value trace).mp accepted
  have known := (first_omitted_none_iff old _).mp covered
  have preserves (token : SemanticRead E V R F D) (mem : token ∈ formula.semanticTrace bound old.asState) :=
    observation_extension_preserves_read old new extension token (known token mem)
  have same := semantic_trace_agreement formula bound old.asState new.asState
    (fun token mem => (preserves token mem).1)
  have newCovered : new.firstOmitted (formula.semanticTrace bound new.asState) = none := by
    rw [← same.1]
    exact (first_omitted_none_iff new _).mpr (fun token mem => (preserves token mem).2)
  exact (replay_observations_ok_iff formula bound new value trace).mpr
    ⟨consistent,newCovered,same.2.symm.trans actualValue,same.1.symm.trans actualTrace⟩

def ObservationRows.append {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (a b : ObservationRows E V R F D) : ObservationRows E V R F D :=
  ⟨a.free ++ b.free,a.domains ++ b.domains,a.atoms ++ b.atoms⟩

private theorem read_fact_append_left {K : Type k} {A : Type u} [DecidableEq K]
    (left right : List (K × A)) :
    extendsRows left (left ++ right) := by
  intro key value known
  induction left with
  | nil => simp [readFact] at known
  | cons row rest ih =>
    rcases row with ⟨other,response⟩
    by_cases same : key = other
    · simp [readFact,same] at known ⊢
      exact known
    · simp [readFact,same] at known ⊢
      exact ih known

theorem observation_append_extends_left {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (a b : ObservationRows E V R F D) : a.extends (a.append b) :=
  ⟨read_fact_append_left a.free b.free,read_fact_append_left a.domains b.domains,
    read_fact_append_left a.atoms b.atoms⟩

private theorem read_fact_append_right {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (left right : List (K × A))
    (consistent : (left ++ right).all
      (fun row => decide (readFact row.1 (left ++ right) = some row.2)) = true) :
    extendsRows right (left ++ right) := by
  intro key value known
  have mem := read_fact_member right key value known
  have checked := List.all_eq_true.mp consistent (key,value) (List.mem_append.mpr (Or.inr mem))
  simpa using checked

theorem observation_append_extends_right {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (a b : ObservationRows E V R F D) (consistent : (a.append b).consistent = true) :
    b.extends (a.append b) := by
  have h : ((a.append b).consistent) = true := consistent
  simp only [ObservationRows.consistent,Bool.and_eq_true] at h
  exact ⟨read_fact_append_right a.free b.free h.1.1,
    read_fact_append_right a.domains b.domains h.1.2,
    read_fact_append_right a.atoms b.atoms h.2⟩

/-- Different sources can be combined only as compatible observations:
the exact recorded responses on each side survive. This theorem does not
assert that the two sources describe one actual world. -/
theorem observation_append_preserves_both {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n m : Nat} (f : Formula E V R F D n) (bf : Fin n → E)
    (g : Formula E V R F D m) (bg : Fin m → E) (a b : ObservationRows E V R F D)
    (consistent : (a.append b).consistent = true)
    (x y : Option Bool) (xs ys : List (SemanticRead E V R F D))
    (left : replayObservations f bf a = .ok (x,xs))
    (right : replayObservations g bg b = .ok (y,ys)) :
    replayObservations f bf (a.append b) = .ok (x,xs) ∧
      replayObservations g bg (a.append b) = .ok (y,ys) :=
  ⟨observation_extension_preserves_replay f bf a (a.append b)
      (observation_append_extends_left a b) consistent x xs left,
    observation_extension_preserves_replay g bg b (a.append b)
      (observation_append_extends_right a b consistent) consistent y ys right⟩

end Laiu.OriginQuantification.Dependent
