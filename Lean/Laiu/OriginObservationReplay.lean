import Laiu.OriginSemanticTrace
import Laiu.OriginFiniteKnowledge

/-! ORIGIN-43: detached typed observation rows for pure finite semantic
evaluation. An omitted observation is distinct from an observed unknown.
A replay is confined to the supplied observations; it establishes no fact
about the world outside them. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics
universe u v w z d k

structure ObservationRows (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) where
  free : List (V × Option E)
  domains : List ((D × List E) × Option (List E))
  atoms : List (Atom E R F × Option Bool)

private def captureRows {K : Type k} {A : Type u}
    (keys : List K) (source : K → A) : List (K × A) :=
  keys.map fun key => (key,source key)

private theorem capture_read {K : Type k} {A : Type u} [DecidableEq K]
    (keys : List K) (source : K → A) (key : K) :
    readFact key (captureRows keys source) =
      if key ∈ keys then some (source key) else none := by
  induction keys with
  | nil => simp [captureRows,readFact]
  | cons other rest ih =>
    by_cases same : key = other
    · subst other
      simp [captureRows,readFact]
    · simpa [captureRows,readFact,same] using ih

private def rowsConsistent {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (rows : List (K × A)) : Bool :=
  rows.all fun row => decide (readFact row.1 rows = some row.2)

private theorem capture_consistent {K : Type k} {A : Type u} [DecidableEq K] [DecidableEq A]
    (keys : List K) (source : K → A) :
    rowsConsistent (captureRows keys source) = true := by
  apply List.all_eq_true.mpr
  intro entry mem
  obtain ⟨key,inside,eq⟩ := List.mem_map.mp mem
  subst entry
  simp [capture_read,inside]

private def freeKeys {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (trace : List (SemanticRead E V R F D)) : List V :=
  trace.filterMap fun token => match token with
    | .free key => some key
    | _ => none

private def domainKeys {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (trace : List (SemanticRead E V R F D)) : List (D × List E) :=
  trace.filterMap fun token => match token with
    | .domain key args => some (key,args)
    | _ => none

private def atomKeys {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (trace : List (SemanticRead E V R F D)) : List (Atom E R F) :=
  trace.filterMap fun token => match token with
    | .atom key => some key
    | _ => none

def captureObservations {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (trace : List (SemanticRead E V R F D)) (state : KnowledgeState E V R F D) :
    ObservationRows E V R F D :=
  ⟨captureRows (freeKeys trace) state.free,
   captureRows (domainKeys trace) (fun key => state.domains key.1 key.2),
   captureRows (atomKeys trace) state.model⟩

def ObservationRows.asState {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (rows : ObservationRows E V R F D) : KnowledgeState E V R F D :=
  ⟨fun key => (readFact key rows.free).getD none,
   fun key args => (readFact (key,args) rows.domains).getD none,
   fun key => (readFact key rows.atoms).getD none⟩

def ObservationRows.covers {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (rows : ObservationRows E V R F D) (token : SemanticRead E V R F D) : Bool :=
  match token with
  | .free key => (readFact key rows.free).isSome
  | .domain key args => (readFact (key,args) rows.domains).isSome
  | .atom key => (readFact key rows.atoms).isSome

def ObservationRows.consistent {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (rows : ObservationRows E V R F D) : Bool :=
  rowsConsistent rows.free && rowsConsistent rows.domains && rowsConsistent rows.atoms

theorem captured_observations_consistent {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (trace : List (SemanticRead E V R F D)) (state : KnowledgeState E V R F D) :
    (captureObservations trace state).consistent = true := by
  simp [ObservationRows.consistent,captureObservations,capture_consistent]

theorem captured_observation_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (trace : List (SemanticRead E V R F D)) (state : KnowledgeState E V R F D)
    (token : SemanticRead E V R F D) (mem : token ∈ trace) :
    token.agrees state (captureObservations trace state).asState ∧
      (captureObservations trace state).covers token = true := by
  cases token with
  | free key =>
    have inside : key ∈ freeKeys trace := List.mem_filterMap.mpr ⟨.free key,mem,rfl⟩
    simp [SemanticRead.agrees,ObservationRows.asState,ObservationRows.covers,
      captureObservations,capture_read,inside]
  | domain key args =>
    have inside : (key,args) ∈ domainKeys trace := List.mem_filterMap.mpr ⟨.domain key args,mem,rfl⟩
    simp [SemanticRead.agrees,ObservationRows.asState,ObservationRows.covers,
      captureObservations,capture_read,inside]
  | atom key =>
    have inside : key ∈ atomKeys trace := List.mem_filterMap.mpr ⟨.atom key,mem,rfl⟩
    simp [SemanticRead.agrees,ObservationRows.asState,ObservationRows.covers,
      captureObservations,capture_read,inside]

theorem captured_observation_coverage_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (trace : List (SemanticRead E V R F D)) (state : KnowledgeState E V R F D)
    (token : SemanticRead E V R F D) :
    (captureObservations trace state).covers token = true ↔ token ∈ trace := by
  constructor
  · intro covered
    cases token with
    | free key =>
      simp only [ObservationRows.covers,captureObservations,capture_read] at covered
      by_cases inside : key ∈ freeKeys trace
      · obtain ⟨entry,mem,eq⟩ := List.mem_filterMap.mp inside
        cases entry <;> simp_all
      · simp [inside] at covered
    | domain key args =>
      simp only [ObservationRows.covers,captureObservations,capture_read] at covered
      by_cases inside : (key,args) ∈ domainKeys trace
      · obtain ⟨entry,mem,eq⟩ := List.mem_filterMap.mp inside
        cases entry <;> simp_all
      · simp [inside] at covered
    | atom key =>
      simp only [ObservationRows.covers,captureObservations,capture_read] at covered
      by_cases inside : key ∈ atomKeys trace
      · obtain ⟨entry,mem,eq⟩ := List.mem_filterMap.mp inside
        cases entry <;> simp_all
      · simp [inside] at covered
  · intro mem
    exact (captured_observation_exact trace state token mem).2

def ObservationRows.firstOmitted {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (rows : ObservationRows E V R F D) : List (SemanticRead E V R F D) → Option (SemanticRead E V R F D)
  | [] => none
  | token::rest => if rows.covers token then rows.firstOmitted rest else some token

theorem first_omitted_none_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (rows : ObservationRows E V R F D) (trace : List (SemanticRead E V R F D)) :
    rows.firstOmitted trace = none ↔ ∀ token ∈ trace, rows.covers token = true := by
  induction trace with
  | nil => simp [ObservationRows.firstOmitted]
  | cons token rest ih =>
    cases known : rows.covers token <;> simp [ObservationRows.firstOmitted,known,ih]

theorem first_omitted_prefix {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (rows : ObservationRows E V R F D) (trace : List (SemanticRead E V R F D))
    (token : SemanticRead E V R F D) (found : rows.firstOmitted trace = some token) :
    ∃ before after, trace = before ++ token::after ∧
      (∀ read ∈ before, rows.covers read = true) ∧ rows.covers token = false := by
  induction trace with
  | nil => simp [ObservationRows.firstOmitted] at found
  | cons head tail ih =>
    cases known : rows.covers head
    · simp [ObservationRows.firstOmitted,known] at found
      subst head
      exact ⟨[],tail,rfl,by simp,known⟩
    · simp [ObservationRows.firstOmitted,known] at found
      obtain ⟨before,after,eq,all,missing⟩ := ih found
      refine ⟨head::before,after,by simp [eq],?_,missing⟩
      intro read mem
      rcases List.mem_cons.mp mem with same | inside
      · subst read
        exact known
      · exact all read inside

inductive ObservationRefusal (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) where
  | conflict
  | omitted (token : SemanticRead E V R F D)

/-- No source state is retained or consulted. The projected state is only
used for this checked traversal, so a missing record cannot masquerade as
an explicitly captured unknown response. -/
def replayObservations {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (rows : ObservationRows E V R F D) :
    Except (ObservationRefusal E V R F D) (Option Bool × List (SemanticRead E V R F D)) :=
  if !rows.consistent then .error .conflict else
    let state := rows.asState
    let trace := formula.semanticTrace bound state
    match rows.firstOmitted trace with
    | some token => .error (.omitted token)
    | none => .ok (formula.eval bound state.free state.domains state.model,trace)

/-- A captured trace can replay another formula when all its actual source
dependencies are included. No claim is made for omitted dependencies. -/
theorem captured_observations_replay {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (source : KnowledgeState E V R F D) (captured : List (SemanticRead E V R F D))
    (covers : ∀ token ∈ formula.semanticTrace bound source, token ∈ captured) :
    replayObservations formula bound (captureObservations captured source) =
      .ok (formula.eval bound source.free source.domains source.model,formula.semanticTrace bound source) := by
  have same := semantic_trace_agreement formula bound source
    (captureObservations captured source).asState
    (fun token mem => (captured_observation_exact captured source token (covers token mem)).1)
  have noMissing : (captureObservations captured source).firstOmitted (formula.semanticTrace bound source) = none :=
    (first_omitted_none_iff _ _).mpr
      (fun token mem => (captured_observation_exact captured source token (covers token mem)).2)
  simp [replayObservations,captured_observations_consistent,← same.1,← same.2,noMissing]

end Laiu.OriginQuantification.Dependent
