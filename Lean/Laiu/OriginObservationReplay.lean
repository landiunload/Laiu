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

/-- Validate recorded optional responses directly against a revised state.
No old interpreter is called. A captured unknown is checked like any other
answer, so filling a previously missing value invalidates that cache. -/
def ObservationRows.matchesState {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] (rows : ObservationRows E V R F D)
    (current : KnowledgeState E V R F D) : Bool :=
  rows.free.all (fun row => decide (row.2 = current.free row.1)) &&
  rows.domains.all (fun row => decide (row.2 = current.domains row.1.1 row.1.2)) &&
  rows.atoms.all (fun row => decide (row.2 = current.model row.1))

/-- The first recorded observation whose optional answer differs from
the revised state. Both answers are retained, so observed unknown,
withdrawal, and replacement are distinguishable. This explains a cache
miss, not a contradiction in the revised state or a changed truth. -/
inductive ObservationChange (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) where
  | free (key : V) (previous current : Option E)
  | domain (key : D) (args : List E) (previous current : Option (List E))
  | atom (key : Atom E R F) (previous current : Option Bool)
  deriving DecidableEq

private def firstChangedRow {K : Type k} {A : Type u} [DecidableEq A]
    (read : K → A) : List (K × A) → Option (K × A × A)
  | [] => none
  | (key,previous)::rest =>
    let current := read key
    if previous = current then firstChangedRow read rest
    else some (key,previous,current)

private theorem first_changed_row_none_iff {K : Type k} {A : Type u} [DecidableEq A]
    (read : K → A) (rows : List (K × A)) :
    firstChangedRow read rows = none ↔
      rows.all (fun row => decide (row.2 = read row.1)) = true := by
  induction rows with
  | nil => simp [firstChangedRow]
  | cons row rest ih =>
    rcases row with ⟨key,value⟩
    by_cases h : value = read key <;> simp [firstChangedRow,h,ih]

/-- Exact first mismatch in the supplied row ordering, not a minimum
explanation or a claim that omitted reads have no value. -/
def FirstChangedObservation {K : Type k} {A : Type u} [DecidableEq A]
    (read : K → A) (rows : List (K × A)) (key : K) (previous current : A) : Prop :=
  ∃ before after, rows = before ++ (key,previous)::after ∧
    before.all (fun row => decide (row.2 = read row.1)) = true ∧
    current = read key ∧ previous ≠ current

private theorem first_changed_row_sound {K : Type k} {A : Type u} [DecidableEq A]
    (read : K → A) (rows : List (K × A)) (key : K) (previous current : A)
    (found : firstChangedRow read rows = some (key,previous,current)) :
    FirstChangedObservation read rows key previous current := by
  induction rows with
  | nil => simp [firstChangedRow] at found
  | cons row rest ih =>
    rcases row with ⟨other,value⟩
    by_cases h : value = read other
    · simp [firstChangedRow,h] at found
      obtain ⟨before,after,eq,agrees,now,neq⟩ := ih found
      exact ⟨(other,value)::before,after,by simp [eq],by simp [h,agrees],now,neq⟩
    · simp [firstChangedRow,h] at found
      rcases found with ⟨rfl,rfl,rfl⟩
      exact ⟨[],rest,rfl,by simp,rfl,h⟩

/-- Check recorded observations without retaining or calling an old
interpreter. The first changed row is selected in free/domain/atom
store order, then in the actual order within that store. -/
def ObservationRows.firstChange {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] (rows : ObservationRows E V R F D)
    (state : KnowledgeState E V R F D) : Option (ObservationChange E V R F D) :=
  match firstChangedRow state.free rows.free with
  | some (key,old,new) => some (.free key old new)
  | none =>
    match firstChangedRow (fun key => state.domains key.1 key.2) rows.domains with
    | some ((key,args),old,new) => some (.domain key args old new)
    | none =>
      match firstChangedRow state.model rows.atoms with
      | some (key,old,new) => some (.atom key old new)
      | none => none

theorem first_observation_change_none_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] (rows : ObservationRows E V R F D) (state : KnowledgeState E V R F D) :
    rows.firstChange state = none ↔ rows.matchesState state = true := by
  have domIff : firstChangedRow (fun key : D × List E => state.domains key.1 key.2) rows.domains = none ↔
      rows.domains.all (fun row => decide (row.2 = state.domains row.1.1 row.1.2)) = true :=
    first_changed_row_none_iff _ _
  simp only [ObservationRows.matchesState,Bool.and_eq_true,← domIff,← first_changed_row_none_iff]
  cases free : firstChangedRow state.free rows.free with
  | some row =>
    rcases row with ⟨key,old,new⟩
    simp [ObservationRows.firstChange,free]
  | none =>
    cases dom : firstChangedRow (fun key => state.domains key.1 key.2) rows.domains with
    | some row =>
      rcases row with ⟨⟨key,args⟩,old,new⟩
      simp [ObservationRows.firstChange,free,dom]
    | none =>
      cases atom : firstChangedRow state.model rows.atoms with
      | some row =>
        rcases row with ⟨key,old,new⟩
        simp [ObservationRows.firstChange,free,dom,atom]
      | none => simp [ObservationRows.firstChange,free,dom,atom]

def ObservationChange.isFirst {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] (rows : ObservationRows E V R F D) (state : KnowledgeState E V R F D) :
    ObservationChange E V R F D → Prop
  | .free key old new => FirstChangedObservation state.free rows.free key old new
  | .domain key args old new =>
    rows.free.all (fun row => decide (row.2 = state.free row.1)) = true ∧
    FirstChangedObservation (fun key => state.domains key.1 key.2) rows.domains (key,args) old new
  | .atom key old new =>
    rows.free.all (fun row => decide (row.2 = state.free row.1)) = true ∧
    rows.domains.all (fun row => decide (row.2 = state.domains row.1.1 row.1.2)) = true ∧
    FirstChangedObservation state.model rows.atoms key old new

theorem first_observation_change_sound {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] (rows : ObservationRows E V R F D) (state : KnowledgeState E V R F D)
    (reason : ObservationChange E V R F D) (found : rows.firstChange state = some reason) :
    ObservationChange.isFirst rows state reason := by
  cases free : firstChangedRow state.free rows.free with
  | some row =>
    rcases row with ⟨key,old,new⟩
    simp only [ObservationRows.firstChange,free,Option.some.injEq] at found
    subst reason
    exact first_changed_row_sound _ _ _ _ _ free
  | none =>
    have freeOK := (first_changed_row_none_iff _ _).1 free
    cases dom : firstChangedRow (fun key => state.domains key.1 key.2) rows.domains with
    | some row =>
      rcases row with ⟨⟨key,args⟩,old,new⟩
      simp only [ObservationRows.firstChange,free,dom,Option.some.injEq] at found
      subst reason
      exact ⟨freeOK,first_changed_row_sound _ _ _ _ _ dom⟩
    | none =>
      have domainOK := (first_changed_row_none_iff _ _).1 dom
      cases atom : firstChangedRow state.model rows.atoms with
      | none => simp [ObservationRows.firstChange,free,dom,atom] at found
      | some row =>
        rcases row with ⟨key,old,new⟩
        simp only [ObservationRows.firstChange,free,dom,atom,Option.some.injEq] at found
        subst reason
        exact ⟨freeOK,domainOK,first_changed_row_sound _ _ _ _ _ atom⟩

private theorem capture_matches {K : Type k} {A : Type u} [DecidableEq A]
    (keys : List K) (old new : K → A) :
    (captureRows keys old).all (fun row => decide (row.2 = new row.1)) = true ↔
      ∀ key ∈ keys, old key = new key := by
  simp only [captureRows,List.all_eq_true,List.mem_map,decide_eq_true_eq]
  constructor
  · intro h key mem
    exact h (key,old key) ⟨key,mem,rfl⟩
  · rintro h row ⟨key,mem,rfl⟩
    exact h key mem

theorem captured_matches_state_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] (trace : List (SemanticRead E V R F D))
    (old new : KnowledgeState E V R F D) :
    (captureObservations trace old).matchesState new = true ↔ SemanticAgreement trace old new := by
  have dom := capture_matches (domainKeys trace)
    (fun key => old.domains key.1 key.2) (fun key => new.domains key.1 key.2)
  simp only [ObservationRows.matchesState,captureObservations,Bool.and_eq_true,dom,capture_matches]
  constructor
  · rintro ⟨⟨hf,hd⟩,ha⟩ token mem
    cases token with
    | free key => exact hf key (List.mem_filterMap.mpr ⟨.free key,mem,rfl⟩)
    | domain key args => exact hd (key,args) (List.mem_filterMap.mpr ⟨.domain key args,mem,rfl⟩)
    | atom key => exact ha key (List.mem_filterMap.mpr ⟨.atom key,mem,rfl⟩)
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro key mem
      obtain ⟨token,inside,eq⟩ := List.mem_filterMap.mp mem
      cases token <;> simp_all
      exact h (.free key) inside
    · rintro ⟨key,args⟩ mem
      obtain ⟨token,inside,eq⟩ := List.mem_filterMap.mp mem
      cases token <;> simp_all
      exact h (.domain key args) inside
    · intro key mem
      obtain ⟨token,inside,eq⟩ := List.mem_filterMap.mp mem
      cases token <;> simp_all
      exact h (.atom key) inside

/-- Compact only the dependency keys of a pure evaluation. Its original
ordered traversal remains separate from this reusable set of observations. -/
def captureCompactObservations {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (trace : List (SemanticRead E V R F D)) (old : KnowledgeState E V R F D) :
    ObservationRows E V R F D :=
  captureObservations trace.eraseDups old

theorem compact_matches_state_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (trace : List (SemanticRead E V R F D)) (old new : KnowledgeState E V R F D) :
    (captureCompactObservations trace old).matchesState new = true ↔ SemanticAgreement trace old new := by
  rw [captureCompactObservations,captured_matches_state_iff]
  simp [SemanticAgreement]

/-- Prepared dependency observations and a checked prior result may survive
an arbitrary revision, even one that is not a refinement. The old state is
needed only as an erased proof index. If a visited response changes, evaluate
anew; no assertion that the result must change is made. -/
def Formula.evalAfterObservations {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    {old : KnowledgeState E V R F D} (new : KnowledgeState E V R F D)
    (rows : ObservationRows E V R F D) (previous : Option Bool)
    (_rowsChecked : rows = captureCompactObservations (formula.semanticTrace bound old) old)
    (_resultChecked : previous = formula.eval bound old.free old.domains old.model) : Option Bool :=
  if rows.matchesState new then previous
  else formula.eval bound new.free new.domains new.model

theorem eval_after_observations_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    {old : KnowledgeState E V R F D} (new : KnowledgeState E V R F D)
    (rows : ObservationRows E V R F D) (previous : Option Bool)
    (rowsChecked : rows = captureCompactObservations (formula.semanticTrace bound old) old)
    (resultChecked : previous = formula.eval bound old.free old.domains old.model) :
    formula.evalAfterObservations bound new rows previous rowsChecked resultChecked =
      formula.eval bound new.free new.domains new.model := by
  unfold Formula.evalAfterObservations
  split
  · rename_i h
    rw [rowsChecked] at h
    exact resultChecked.trans (semantic_trace_agreement formula bound old new
      ((compact_matches_state_iff _ old new).1 h)).2
  · rfl

private abbrev RevisionFm := Formula Bool Nat Nat Nat Nat 0
private abbrev RevisionState := KnowledgeState Bool Nat Nat Nat Nat
private def revisionAtom {n : Nat} (args : List (OriginBinding.Argument Bool (Sum (Fin n) Nat))) :
    Formula Bool Nat Nat Nat Nat n :=
  .claim ⟨⟨⟨0,args.length⟩,args,0,rfl⟩,false⟩
private def revisionFixture : RevisionFm :=
  .every (.request 0 [.variable (.inr 0)])
    (.orElse (revisionAtom [.variable (.inl 0)])
      (.negated (revisionAtom [.variable (.inl 0)])))
private def revisionState (free : Option Bool) (domain : Option (List Bool))
    (truth outside : Option Bool) : RevisionState :=
  ⟨fun key => if key = 0 then free else outside,
    fun key _ => if key = 0 then domain else none,
    fun atom => if atom.relation.key = 0 then truth else outside⟩
private def revisionOptions : List (Option Bool) := [none,some false,some true]
private def revisionStates : List RevisionState :=
  revisionOptions.flatMap fun free =>
  ([none,some [],some [false],some [true,false,true]] : List (Option (List Bool))).flatMap fun domain =>
  revisionOptions.flatMap fun truth =>
  revisionOptions.map fun outside => revisionState free domain truth outside

private def revisionCase (old new : RevisionState) : Bool :=
  let trace := revisionFixture.semanticTrace Fin.elim0 old
  let rows := captureCompactObservations trace old
  let previous := revisionFixture.eval Fin.elim0 old.free old.domains old.model
  (rows.matchesState new == checkSemanticTrace trace old new) &&
  (revisionFixture.evalAfterObservations Fin.elim0 new rows previous rfl rfl ==
    revisionFixture.eval Fin.elim0 new.free new.domains new.model)

#guard revisionStates.length == 108
#guard revisionStates.all (fun old => revisionStates.all (revisionCase old))
-- A revision may withdraw an unrelated formerly known free key and
-- still preserve all visited observations, including an unknown atom.
private def revisionOld := revisionState (some true) (some [true,true]) none (some false)
private def revisionNew := revisionState (some true) (some [true,true]) none none
#guard (captureCompactObservations (revisionFixture.semanticTrace Fin.elim0 revisionOld)
  revisionOld).matchesState revisionNew
#guard (captureCompactObservations (revisionFixture.semanticTrace Fin.elim0 revisionOld)
  revisionOld).atoms.length == 1
-- Filling a missing visited read invalidates reuse even if later
-- evaluation still returns a coincidentally equal result.
#guard !(captureCompactObservations (revisionFixture.semanticTrace Fin.elim0 revisionOld)
  revisionOld).matchesState (revisionState (some true) (some [true,true]) (some true) none)
#guard !(captureCompactObservations (revisionFixture.semanticTrace Fin.elim0 revisionOld)
  revisionOld).matchesState (revisionState none (some [true,true]) none none)

/-- Detached sufficient observations with a certified result for one
formula and binding. There is no retained old interpreter or proof index
for a particular old state: the certificate applies to every matching
state, including non-refining revisions. -/
structure DecisionCache {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E) where
  rows : ObservationRows E V R F D
  result : Option Bool
  sound : ∀ current : KnowledgeState E V R F D, rows.matchesState current = true →
    result = formula.eval bound current.free current.domains current.model

/-- Prepare one certified cache from the fused value and sufficient trace.
Only the compact observed keys and their optional answers are retained. -/
def Formula.prepareDecisionCache {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (source : KnowledgeState E V R F D) : DecisionCache formula bound :=
  let pair := formula.evalWithDecisionTrace bound source
  let rows := captureCompactObservations pair.2 source
  ⟨rows,pair.1,fun current h => fused_decision_agreement formula bound source current
    ((compact_matches_state_iff pair.2 source current).1 h)⟩

theorem prepared_decision_cache_matches {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (source : KnowledgeState E V R F D) :
    (formula.prepareDecisionCache bound source).rows.matchesState source = true := by
  apply (compact_matches_state_iff _ source source).2
  intro token mem
  cases token <;> rfl

theorem prepared_decision_cache_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (source : KnowledgeState E V R F D) :
    (formula.prepareDecisionCache bound source).result =
      formula.eval bound source.free source.domains source.model :=
  (formula.prepareDecisionCache bound source).sound source
    (prepared_decision_cache_matches formula bound source)

/-- On a matching revision preserve the actual existing cache, not a
newly ordered witness chosen under that revision. Otherwise compute a
fresh certified cache. Both cases can be refreshed again without the
historical source, even if a different decisive member now comes first. -/
def DecisionCache.refresh {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (current : KnowledgeState E V R F D) :
    DecisionCache formula bound :=
  if cache.rows.matchesState current then cache else formula.prepareDecisionCache bound current

theorem refreshed_decision_cache_matches {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (current : KnowledgeState E V R F D) :
    (cache.refresh current).rows.matchesState current = true := by
  unfold DecisionCache.refresh
  split
  · assumption
  · exact prepared_decision_cache_matches formula bound current

theorem refreshed_decision_cache_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (current : KnowledgeState E V R F D) :
    (cache.refresh current).result = formula.eval bound current.free current.domains current.model :=
  (cache.refresh current).sound current (refreshed_decision_cache_matches cache current)

theorem refreshed_decision_cache_retained {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (current : KnowledgeState E V R F D)
    (valid : cache.rows.matchesState current = true) : cache.refresh current = cache := by
  simp [DecisionCache.refresh,valid]

theorem refreshed_decision_cache_rebuilt {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (current : KnowledgeState E V R F D)
    (invalid : cache.rows.matchesState current = false) :
    cache.refresh current = formula.prepareDecisionCache bound current := by
  simp [DecisionCache.refresh,invalid]

private abbrev CacheFm := Formula Bool Nat Nat Nat Nat
private def cacheAtom {n : Nat} (arg : OriginBinding.Argument Bool (Sum (Fin n) Nat)) : CacheFm n :=
  .claim ⟨⟨⟨0,1⟩,[arg],0,rfl⟩,false⟩
private def cacheState (free : Option Bool) (domain : Option (List Bool))
    (no yes : Option Bool) : RevisionState :=
  ⟨fun _ => free,fun _ _ => domain,
   fun atom => if atom.arguments.head? = some false then no else yes⟩
private def cacheStates : List RevisionState :=
  revisionOptions.flatMap fun free =>
  ([none,some [],some [false],some [true,false,true]] : List (Option (List Bool))).flatMap fun domain =>
  revisionOptions.flatMap fun no => revisionOptions.map fun yes => cacheState free domain no yes
private def cacheFormulas : List (CacheFm 0) :=
  let no : CacheFm 0 := cacheAtom (.entity false)
  let yes : CacheFm 0 := cacheAtom (.entity true)
  let body : CacheFm 1 := cacheAtom (.variable (.inl 0))
  let request := Domain.request 0 [.variable (.inr 0)]
  [.andAlso no yes,.orElse no yes,.any (.fixed [false,true]) body,.every (.fixed [false,true]) body,
   .any request body,.every request body]
private def cacheCases (formula : CacheFm 0) (old : RevisionState) : Bool :=
  let prepared := formula.prepareDecisionCache Fin.elim0 old
  prepared.rows.matchesState old && cacheStates.all fun current =>
    let refreshed := prepared.refresh current
    refreshed.rows.matchesState current &&
    (refreshed.result == formula.eval Fin.elim0 current.free current.domains current.model)
#guard cacheStates.length == 108
#guard cacheFormulas.length == 6
#guard cacheFormulas.all (fun f => cacheStates.all (cacheCases f))

private def cacheAny : CacheFm 0 :=
  .any (.fixed [false,true]) (cacheAtom (.variable (.inl 0)))
private def cacheStart := cacheState none none none (some true)
private def cacheEarlier := cacheState none none (some true) (some true)
private def cacheLost := cacheState none none (some true) (some false)
private def cacheNone := cacheState none none (some false) (some false)
private def cachePrepared := cacheAny.prepareDecisionCache Fin.elim0 cacheStart
private def cacheRetained := cachePrepared.refresh cacheEarlier
private def cacheRebuilt := cacheRetained.refresh cacheLost
-- A still-valid witness may differ from the first witness of the new state.
#guard decide (cacheRetained.rows.atoms = cachePrepared.rows.atoms)
#guard decide (cacheRetained.rows.atoms ≠ (cacheAny.prepareDecisionCache Fin.elim0 cacheEarlier).rows.atoms)
-- Then remove the old witness, retain the newly certified one, and remove it.
#guard !cacheRetained.rows.matchesState cacheLost
#guard cacheRebuilt.rows.matchesState cacheLost
#guard cacheRebuilt.result == some true
#guard (cacheRebuilt.refresh cacheNone).result == some false

/-- Scan a prefix with at most the supplied number of equality tests.
`none` means the answer was not established within the remaining budget,
not that the key was absent. The second component is unused fuel. -/
private def budgetContains {A : Type u} [DecidableEq A] (key : A) :
    List A → Nat → Option Bool × Nat
  | [], fuel => (some false,fuel)
  | _::_, 0 => (none,0)
  | other::rest, fuel+1 =>
    if key = other then (some true,fuel) else budgetContains key rest fuel

private theorem budget_contains_spec {A : Type u} [DecidableEq A]
    (key : A) (seen : List A) (fuel : Nat) :
    (budgetContains key seen fuel).2 ≤ fuel ∧
    ((budgetContains key seen fuel).1 = some true → key ∈ seen) ∧
    ((budgetContains key seen fuel).1 = some false → key ∉ seen) := by
  induction seen generalizing fuel with
  | nil => simp [budgetContains]
  | cons other rest ih =>
    cases fuel with
    | zero => simp [budgetContains]
    | succ fuel =>
      by_cases same : key = other
      · simp [budgetContains,same]
      · simp [budgetContains,same]
        have h := ih fuel
        exact ⟨Nat.le_trans h.1 (Nat.le_succ fuel),h.2⟩

/-- Eliminate only established duplicate reads. If a scan exhausts its
budget, retain the entire unprocessed suffix in original order.
The retained prefix is accumulated in reverse order. -/
private def boundedCompactFrom {A : Type u} [DecidableEq A]
    (seen : List A) (fuel : Nat) : List A → List A × Nat
  | [] => (seen.reverse,fuel)
  | key::rest =>
    let scan := budgetContains key seen fuel
    match scan.1 with
    | none => (seen.reverse ++ key::rest,scan.2)
    | some true => boundedCompactFrom seen scan.2 rest
    | some false => boundedCompactFrom (key::seen) scan.2 rest

private theorem bounded_compact_from_spec {A : Type u} [DecidableEq A]
    (seen rest : List A) (fuel : Nat) (token : A) :
    (boundedCompactFrom seen fuel rest).2 ≤ fuel ∧
    (token ∈ (boundedCompactFrom seen fuel rest).1 ↔ token ∈ seen ∨ token ∈ rest) := by
  induction rest generalizing seen fuel with
  | nil => simp [boundedCompactFrom]
  | cons key rest ih =>
    cases h : budgetContains key seen fuel with
    | mk choice remaining =>
      have scan := budget_contains_spec key seen fuel
      rw [h] at scan
      rcases scan with ⟨le,yes,no⟩
      cases choice with
      | none =>
        simp [boundedCompactFrom,h,le]
      | some found =>
        cases found with
        | false =>
          have restProof := ih (key::seen) remaining
          refine ⟨?_,?_⟩
          · simpa [boundedCompactFrom,h] using Nat.le_trans restProof.1 le
          · rw [boundedCompactFrom,h]
            simp only [restProof.2,List.mem_cons]
            constructor
            · intro member
              rcases member with head | last
              · rcases head with equal | within
                · exact Or.inr (Or.inl equal)
                · exact Or.inl within
              · exact Or.inr (Or.inr last)
            · intro member
              rcases member with within | remainingMember
              · exact Or.inl (Or.inr within)
              · rcases remainingMember with equal | last
                · exact Or.inl (Or.inl equal)
                · exact Or.inr last
        | true =>
          have restProof := ih seen remaining
          have inside := yes rfl
          refine ⟨?_,?_⟩
          · simpa [boundedCompactFrom,h] using Nat.le_trans restProof.1 le
          · rw [boundedCompactFrom,h]
            simp only [restProof.2,List.mem_cons]
            constructor
            · intro member
              rcases member with within | last
              · exact Or.inl within
              · exact Or.inr (Or.inr last)
            · intro member
              rcases member with within | remainingMember
              · exact Or.inl within
              · rcases remainingMember with equal | last
                · subst token
                  exact Or.inl inside
                · exact Or.inr last

/-- Caller-selected equality-test budget for duplicate elimination.
The output retains every distinct key; the second component reports
unused comparison fuel (not elapsed time or a memory bound). -/
def compactReadsBounded {A : Type u} [DecidableEq A]
    (budget : Nat) (trace : List A) : List A × Nat :=
  boundedCompactFrom [] budget trace

theorem bounded_compact_mem {A : Type u} [DecidableEq A]
    (budget : Nat) (trace : List A) (token : A) :
    token ∈ (compactReadsBounded budget trace).1 ↔ token ∈ trace := by
  simpa [compactReadsBounded] using (bounded_compact_from_spec [] trace budget token).2

theorem bounded_compact_remaining_le {A : Type u} [DecidableEq A]
    (budget : Nat) (trace : List A) : (compactReadsBounded budget trace).2 ≤ budget := by
  cases trace with
  | nil => simp [compactReadsBounded,boundedCompactFrom]
  | cons token rest => exact (bounded_compact_from_spec [] (token::rest) budget token).1

/-- Choice of representation for a sufficient observation certificate.
Raw capture avoids duplicate search during preparation. Compact capture
omits duplicate reads, which may save repeated validation work. The
semantic contract is identical; no automatic size threshold is assumed. -/
inductive ObservationCapturePolicy where
  | raw
  | compact
  | bounded (budget : Nat)
  deriving DecidableEq, Repr

def captureObservationsWith {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (policy : ObservationCapturePolicy) (trace : List (SemanticRead E V R F D))
    (source : KnowledgeState E V R F D) : ObservationRows E V R F D :=
  match policy with
  | .raw => captureObservations trace source
  | .compact => captureCompactObservations trace source
  | .bounded budget => captureObservations (compactReadsBounded budget trace).1 source

theorem capture_policy_matches_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (policy : ObservationCapturePolicy) (trace : List (SemanticRead E V R F D))
    (source current : KnowledgeState E V R F D) :
    (captureObservationsWith policy trace source).matchesState current = true ↔
      SemanticAgreement trace source current := by
  cases policy with
  | raw => exact captured_matches_state_iff trace source current
  | compact => exact compact_matches_state_iff trace source current
  | bounded budget =>
    rw [captureObservationsWith,captured_matches_state_iff]
    simp [SemanticAgreement,bounded_compact_mem]

/-- Different physical row lists do not change acceptance of a revision. -/
theorem capture_policies_same_acceptance {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (trace : List (SemanticRead E V R F D)) (source current : KnowledgeState E V R F D) :
    (captureObservationsWith .raw trace source).matchesState current =
      (captureObservationsWith .compact trace source).matchesState current := by
  have a := capture_policy_matches_iff .raw trace source current
  have b := capture_policy_matches_iff .compact trace source current
  cases x : (captureObservationsWith .raw trace source).matchesState current <;>
    cases y : (captureObservationsWith .compact trace source).matchesState current <;> simp_all

def Formula.prepareDecisionCacheWith {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (policy : ObservationCapturePolicy) (source : KnowledgeState E V R F D) : DecisionCache formula bound :=
  let pair := formula.evalWithDecisionTrace bound source
  let rows := captureObservationsWith policy pair.2 source
  ⟨rows,pair.1,fun current h => fused_decision_agreement formula bound source current
    ((capture_policy_matches_iff policy pair.2 source current).1 h)⟩

theorem prepare_compact_policy_default {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (source : KnowledgeState E V R F D) :
    formula.prepareDecisionCacheWith bound .compact source =
      formula.prepareDecisionCache bound source := rfl

theorem prepare_policy_matches {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (policy : ObservationCapturePolicy) (source : KnowledgeState E V R F D) :
    (formula.prepareDecisionCacheWith bound policy source).rows.matchesState source = true := by
  apply (capture_policy_matches_iff policy _ source source).2
  intro token mem
  cases token <;> rfl

theorem prepare_policy_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (policy : ObservationCapturePolicy) (source : KnowledgeState E V R F D) :
    (formula.prepareDecisionCacheWith bound policy source).result =
      formula.eval bound source.free source.domains source.model :=
  (formula.prepareDecisionCacheWith bound policy source).sound source
    (prepare_policy_matches formula bound policy source)

/-- The policy selects representation on a rebuild. A matching existing
certificate is retained without recapturing or changing its representation.
Use explicit preparation to change representation even on a hit. -/
def DecisionCache.refreshWith {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (policy : ObservationCapturePolicy)
    (current : KnowledgeState E V R F D) : DecisionCache formula bound :=
  if cache.rows.matchesState current then cache
  else formula.prepareDecisionCacheWith bound policy current

theorem refresh_compact_policy_default {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (current : KnowledgeState E V R F D) :
    cache.refreshWith .compact current = cache.refresh current := rfl

theorem refresh_policy_matches {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (policy : ObservationCapturePolicy)
    (current : KnowledgeState E V R F D) :
    (cache.refreshWith policy current).rows.matchesState current = true := by
  unfold DecisionCache.refreshWith
  split
  · assumption
  · exact prepare_policy_matches formula bound policy current

theorem refresh_policy_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (policy : ObservationCapturePolicy)
    (current : KnowledgeState E V R F D) :
    (cache.refreshWith policy current).result = formula.eval bound current.free current.domains current.model :=
  (cache.refreshWith policy current).sound current (refresh_policy_matches cache policy current)

theorem refresh_policy_retained {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (policy : ObservationCapturePolicy)
    (current : KnowledgeState E V R F D) (valid : cache.rows.matchesState current = true) :
    cache.refreshWith policy current = cache := by
  simp [DecisionCache.refreshWith,valid]

theorem refresh_policy_rebuilt {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (policy : ObservationCapturePolicy)
    (current : KnowledgeState E V R F D) (invalid : cache.rows.matchesState current = false) :
    cache.refreshWith policy current = formula.prepareDecisionCacheWith bound policy current := by
  simp [DecisionCache.refreshWith,invalid]

private def policyCases (formula : CacheFm 0) (old : RevisionState) : Bool :=
  let raw := formula.prepareDecisionCacheWith Fin.elim0 .raw old
  let compact := formula.prepareDecisionCacheWith Fin.elim0 .compact old
  cacheStates.all (fun current =>
    let nextRaw := raw.refreshWith .raw current
    let nextCompact := compact.refreshWith .compact current
    (raw.rows.matchesState current == compact.rows.matchesState current) &&
    nextRaw.rows.matchesState current && nextCompact.rows.matchesState current &&
    (nextRaw.result == nextCompact.result) &&
    (nextRaw.result == formula.eval Fin.elim0 current.free current.domains current.model))
#guard cacheFormulas.all (fun f => cacheStates.all (policyCases f))

private def policyRepeat : CacheFm 0 :=
  .any (.fixed (List.replicate 8 false)) (cacheAtom (.variable (.inl 0)))
private def policyUnknown := cacheState none none none (some true)
private def policyRaw := policyRepeat.prepareDecisionCacheWith Fin.elim0 .raw policyUnknown
private def policyCompact := policyRepeat.prepareDecisionCacheWith Fin.elim0 .compact policyUnknown
#guard policyRaw.rows.atoms.length == 8
#guard policyCompact.rows.atoms.length == 1
#guard policyRaw.result == none && policyCompact.result == none
-- Changing policy on a hit does not silently rebuild representation.
#guard (policyRaw.refreshWith .compact policyUnknown).rows.atoms.length == 8
-- Unknown to false is a real miss; then rebuild using selected policy.
private def policyFalse := cacheState none none (some false) (some true)
#guard !policyRaw.rows.matchesState policyFalse
#guard (policyRaw.refreshWith .compact policyFalse).rows.atoms.length == 1
#guard (policyRaw.refreshWith .compact policyFalse).result == some false


-- Independent reference: determine the scan length and its answer using
-- ordinary whole-prefix list operations, not the budgeted scanner.
private def budgetReference (seen : List Nat) (fuel : Nat) :
    List Nat → List Nat × Nat
  | [] => (seen.reverse,fuel)
  | key::rest =>
    let used := min seen.length ((seen.takeWhile (· != key)).length+1)
    if fuel < used then (seen.reverse ++ key::rest,0)
    else if seen.contains key then budgetReference seen (fuel-used) rest
    else budgetReference (key::seen) (fuel-used) rest

private def budgetLists : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [] :: (([0,1,2] : List Nat).flatMap fun key =>
    (budgetLists n).map (key::·))

#guard (budgetLists 6).length == 1093
#guard (budgetLists 6).all (fun trace => (List.range 17).all fun fuel =>
  compactReadsBounded fuel trace == budgetReference [] fuel trace)
#guard compactReadsBounded 0 ([0,0,1,0] : List Nat) == ([0,0,1,0],0)
#guard compactReadsBounded 1 ([0,0,1,0] : List Nat) == ([0,1,0],0)
#guard compactReadsBounded 6 ([0,0,1,0] : List Nat) == ([0,1],2)
#guard compactReadsBounded 4 ([0,1,2,3,4] : List Nat) == ([0,1,2,3,4],0)

private def boundedPolicyCase (formula : CacheFm 0) (old : RevisionState) : Bool :=
  let raw := formula.prepareDecisionCacheWith Fin.elim0 .raw old
  ([0,2,16] : List Nat).all fun budget =>
    let policy := ObservationCapturePolicy.bounded budget
    let bounded := formula.prepareDecisionCacheWith Fin.elim0 policy old
    bounded.rows.matchesState old && cacheStates.all (fun current =>
      let next := bounded.refreshWith policy current
      (raw.rows.matchesState current == bounded.rows.matchesState current) &&
      next.rows.matchesState current &&
      (next.result == formula.eval Fin.elim0 current.free current.domains current.model))
#guard cacheFormulas.all (fun f => cacheStates.all (boundedPolicyCase f))
#guard (policyRepeat.prepareDecisionCacheWith Fin.elim0 (.bounded 0) policyUnknown).rows.atoms.length == 8
#guard (policyRepeat.prepareDecisionCacheWith Fin.elim0 (.bounded 7) policyUnknown).rows.atoms.length == 1
-- A retained cache does not recapture when someone changes the budget.
#guard (policyRaw.refreshWith (.bounded 7) policyUnknown).rows.atoms.length == 8
#guard (policyRaw.refreshWith (.bounded 7) policyFalse).rows.atoms.length == 1


-- Independent reference uses find? over each physical row sequence and
-- then rereads the found key, rather than the direct single-pass helper.
private def firstChangeReference (rows : ObservationRows Bool Nat Nat Nat Nat)
    (state : RevisionState) : Option (ObservationChange Bool Nat Nat Nat Nat) :=
  match rows.free.find? (fun row => decide (row.2 ≠ state.free row.1)) with
  | some (key,old) => some (.free key old (state.free key))
  | none =>
    match rows.domains.find? (fun row => decide (row.2 ≠ state.domains row.1.1 row.1.2)) with
    | some ((key,args),old) => some (.domain key args old (state.domains key args))
    | none =>
      match rows.atoms.find? (fun row => decide (row.2 ≠ state.model row.1)) with
      | some (key,old) => some (.atom key old (state.model key))
      | none => none

private def firstChangeCase (formula : CacheFm 0) (old : RevisionState) : Bool :=
  ([ObservationCapturePolicy.raw,.compact,.bounded 2]).all fun policy =>
    let rows := (formula.prepareDecisionCacheWith Fin.elim0 policy old).rows
    cacheStates.all (fun current =>
      decide (rows.firstChange current = firstChangeReference rows current) &&
      (rows.firstChange current).isNone == rows.matchesState current)
#guard cacheFormulas.all (fun f => cacheStates.all (firstChangeCase f))

private def changedFreeRows : ObservationRows Bool Nat Nat Nat Nat :=
  ⟨[(1,none),(0,some false),(1,some true)], [((0,[true]),none)], []⟩
private def changedAll := cacheState (some true) (some []) none none
-- Preserve recorded unknown rather than treating it as an omitted row.
#guard decide (changedFreeRows.firstChange changedAll = some (.free 1 none (some true)))
#guard decide ((⟨[(0,some true)],[],[]⟩ : ObservationRows Bool Nat Nat Nat Nat).firstChange
  (cacheState none none none none) = some (.free 0 (some true) none))
-- Domain argument lists are part of the key, even with a shared domain ID.
private def domainChangeState : RevisionState :=
  ⟨fun _ => none,fun _ args => if args = [true] then some [false] else none,fun _ => none⟩
#guard decide ((⟨[],[((0,[false]),none),((0,[true]),none)],[]⟩ :
    ObservationRows Bool Nat Nat Nat Nat).firstChange domainChangeState =
  some (.domain 0 [true] none (some [false])))
-- Changes outside the observed keys do not invalidate this certificate.
#guard (captureCompactObservations (revisionFixture.semanticTrace Fin.elim0 revisionOld)
  revisionOld).firstChange revisionNew |>.isNone


private def changeAtom : Atom Bool Nat Nat := ⟨⟨0,1⟩,[false],0,rfl⟩
#guard decide ((⟨[],[],[(changeAtom,some false)]⟩ : ObservationRows Bool Nat Nat Nat Nat).firstChange
  (cacheState none none (some true) none) = some (.atom changeAtom (some false) (some true)))
#guard decide ((⟨[],[((0,[true]),none)],[(changeAtom,some true)]⟩ :
    ObservationRows Bool Nat Nat Nat Nat).firstChange domainChangeState =
  some (.domain 0 [true] none (some [false])))
-- A selected witness changes, but a different member preserves the same
-- truth. A reason for a cache miss is not a reason for truth to change.
#guard !(cacheRetained.rows.firstChange cacheLost).isNone
#guard cacheRetained.result == cacheRebuilt.result

/-- Refresh and explain a miss together, using the same single change
scan. None denotes reuse of the exact old certificate; a change triggers
a certified rebuild, even if the resulting truth happens to be equal. -/
def DecisionCache.refreshDiagnosed {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (policy : ObservationCapturePolicy)
    (current : KnowledgeState E V R F D) :
    DecisionCache formula bound × Option (ObservationChange E V R F D) :=
  match cache.rows.firstChange current with
  | none => (cache,none)
  | some reason => (formula.prepareDecisionCacheWith bound policy current,some reason)

theorem diagnosed_refresh_cache_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (policy : ObservationCapturePolicy)
    (current : KnowledgeState E V R F D) :
    (cache.refreshDiagnosed policy current).1 = cache.refreshWith policy current := by
  cases h : cache.rows.firstChange current with
  | none =>
    have valid := (first_observation_change_none_iff _ _).1 h
    simp [DecisionCache.refreshDiagnosed,DecisionCache.refreshWith,h,valid]
  | some reason =>
    have invalid : cache.rows.matchesState current = false := by
      cases valid : cache.rows.matchesState current with
      | false => rfl
      | true =>
        have noChange := (first_observation_change_none_iff _ _).2 valid
        simp [h] at noChange
    simp [DecisionCache.refreshDiagnosed,DecisionCache.refreshWith,h,invalid]

theorem diagnosed_refresh_reason_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} {formula : Formula E V R F D n} {bound : Fin n → E}
    (cache : DecisionCache formula bound) (policy : ObservationCapturePolicy)
    (current : KnowledgeState E V R F D) :
    (cache.refreshDiagnosed policy current).2 = cache.rows.firstChange current := by
  cases h : cache.rows.firstChange current <;> simp [DecisionCache.refreshDiagnosed,h]

/-- Queries can have different binder depths and environments. A typed
batch is indexed by the exact ordered query list, including repeats;
no result can be relabelled as belonging to another query. -/
structure DecisionQuery (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) where
  depth : Nat
  formula : Formula E V R F D depth
  bound : Fin depth → E

def DecisionQuery.evaluate {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (query : DecisionQuery E V R F D) (state : KnowledgeState E V R F D) : Option Bool :=
  query.formula.eval query.bound state.free state.domains state.model

inductive DecisionBatch {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] : List (DecisionQuery E V R F D) → Type (max u v w z d) where
  | nil : DecisionBatch []
  | cons {query : DecisionQuery E V R F D} {rest : List (DecisionQuery E V R F D)} :
    DecisionCache query.formula query.bound → DecisionBatch rest → DecisionBatch (query::rest)

def DecisionBatch.prepare {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (policy : ObservationCapturePolicy) (state : KnowledgeState E V R F D) :
    (queries : List (DecisionQuery E V R F D)) → DecisionBatch queries
  | [] => .nil
  | query::rest => .cons (query.formula.prepareDecisionCacheWith query.bound policy state)
    (DecisionBatch.prepare policy state rest)

def DecisionBatch.results {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {queries : List (DecisionQuery E V R F D)} (batch : DecisionBatch queries) :
    List (Option Bool) :=
  match batch with
  | .nil => []
  | .cons head rest => head.result::rest.results

def DecisionBatch.matchesAll {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {queries : List (DecisionQuery E V R F D)} (batch : DecisionBatch queries)
    (current : KnowledgeState E V R F D) : Bool :=
  match batch with
  | .nil => true
  | .cons head rest => head.rows.matchesState current && rest.matchesAll current

def DecisionBatch.firstChanges {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {queries : List (DecisionQuery E V R F D)} (batch : DecisionBatch queries)
    (current : KnowledgeState E V R F D) : List (Option (ObservationChange E V R F D)) :=
  match batch with
  | .nil => []
  | .cons head rest => head.rows.firstChange current::rest.firstChanges current

/-- Revise a heterogeneous batch, retaining each matching certificate
and rebuilding only the mismatching ones. The query index is unchanged.
The accompanying list has one explanation slot at each original query. -/
def DecisionBatch.refreshDiagnosed {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {queries : List (DecisionQuery E V R F D)} (batch : DecisionBatch queries)
    (policy : ObservationCapturePolicy) (current : KnowledgeState E V R F D) :
    DecisionBatch queries × List (Option (ObservationChange E V R F D)) :=
  match batch with
  | .nil => (.nil,[])
  | .cons head rest =>
    let next := head.refreshDiagnosed policy current
    let tail := rest.refreshDiagnosed policy current
    (.cons next.1 tail.1,next.2::tail.2)

theorem batch_prepare_results_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (queries : List (DecisionQuery E V R F D)) (policy : ObservationCapturePolicy)
    (state : KnowledgeState E V R F D) :
    (DecisionBatch.prepare policy state queries).results = queries.map (·.evaluate state) := by
  induction queries with
  | nil => rfl
  | cons query rest ih =>
    simp [DecisionBatch.prepare,DecisionBatch.results,DecisionQuery.evaluate,prepare_policy_exact,ih]

theorem batch_results_length {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {queries : List (DecisionQuery E V R F D)} (batch : DecisionBatch queries) :
    batch.results.length = queries.length := by
  induction batch with
  | nil => rfl
  | cons head rest ih => simp [DecisionBatch.results,ih]

theorem batch_refresh_results_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {queries : List (DecisionQuery E V R F D)} (batch : DecisionBatch queries)
    (policy : ObservationCapturePolicy) (current : KnowledgeState E V R F D) :
    (batch.refreshDiagnosed policy current).1.results = queries.map (·.evaluate current) := by
  induction batch with
  | nil => rfl
  | cons head rest ih =>
    simp [DecisionBatch.refreshDiagnosed,DecisionBatch.results,diagnosed_refresh_cache_exact,
      refresh_policy_exact,DecisionQuery.evaluate,ih]

theorem batch_refresh_matches_all {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {queries : List (DecisionQuery E V R F D)} (batch : DecisionBatch queries)
    (policy : ObservationCapturePolicy) (current : KnowledgeState E V R F D) :
    (batch.refreshDiagnosed policy current).1.matchesAll current = true := by
  induction batch with
  | nil => rfl
  | cons head rest ih =>
    simp [DecisionBatch.refreshDiagnosed,DecisionBatch.matchesAll,diagnosed_refresh_cache_exact,
      refresh_policy_matches,ih]

theorem batch_refresh_reasons_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {queries : List (DecisionQuery E V R F D)} (batch : DecisionBatch queries)
    (policy : ObservationCapturePolicy) (current : KnowledgeState E V R F D) :
    (batch.refreshDiagnosed policy current).2 = batch.firstChanges current := by
  induction batch with
  | nil => rfl
  | cons head rest ih =>
    simp [DecisionBatch.refreshDiagnosed,DecisionBatch.firstChanges,diagnosed_refresh_reason_exact,ih]

theorem batch_refresh_reasons_length {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {queries : List (DecisionQuery E V R F D)} (batch : DecisionBatch queries)
    (policy : ObservationCapturePolicy) (current : KnowledgeState E V R F D) :
    (batch.refreshDiagnosed policy current).2.length = queries.length := by
  rw [batch_refresh_reasons_exact]
  induction batch with
  | nil => rfl
  | cons head rest ih => simp [DecisionBatch.firstChanges,ih]

private abbrev BatchQuery := DecisionQuery Bool Nat Nat Nat Nat
private def batchQueries : List BatchQuery :=
  [⟨0,cacheAny,Fin.elim0⟩,
   ⟨1,cacheAtom (.variable (.inl 0)),fun _ => false⟩,
   ⟨1,cacheAtom (.variable (.inl 0)),fun _ => true⟩,
   ⟨0,cacheAny,Fin.elim0⟩]

private def batchReferenceChanges {queries : List BatchQuery} (batch : DecisionBatch queries)
    (current : RevisionState) : List (Option (ObservationChange Bool Nat Nat Nat Nat)) :=
  match batch with
  | .nil => []
  | .cons head rest => firstChangeReference head.rows current::batchReferenceChanges rest current

private def batchCase (old : RevisionState) : Bool :=
  ([ObservationCapturePolicy.raw,.compact,.bounded 2]).all fun policy =>
    let batch := DecisionBatch.prepare policy old batchQueries
    batch.results == batchQueries.map (·.evaluate old) &&
    cacheStates.all (fun current =>
      let next := batch.refreshDiagnosed policy current
      next.1.results == batchQueries.map (·.evaluate current) &&
      next.1.matchesAll current &&
      next.2.length == batchQueries.length &&
      decide (next.2 = batchReferenceChanges batch current))
#guard cacheStates.all batchCase

private def batchStart := DecisionBatch.prepare .raw cacheStart batchQueries
private def batchStep := batchStart.refreshDiagnosed .compact cacheEarlier
#guard batchStep.1.results == [some true,some true,some true,some true]
#guard batchStep.2.map Option.isSome == [false,true,false,false]
private def batchNext := batchStep.1.refreshDiagnosed (.bounded 2) cacheLost
#guard batchNext.1.results == [some true,some true,some false,some true]
#guard batchNext.2.map Option.isSome == [true,false,true,true]
#guard (DecisionBatch.prepare .raw cacheStart ([] : List BatchQuery)).results == []
#guard decide (((DecisionBatch.prepare .raw cacheStart ([] : List BatchQuery)).refreshDiagnosed
  .compact cacheLost).2 = [])

/-- Compose independently prepared query plans without evaluating their
formulas again. Exact query indices and certificates (including duplicate
queries and different origin states) are retained; agreement with a
particular state must still be checked by the caller. -/
def DecisionBatch.append {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {left right : List (DecisionQuery E V R F D)}
    (first : DecisionBatch left) (second : DecisionBatch right) :
    DecisionBatch (left ++ right) :=
  match first with
  | .nil => second
  | .cons head tail => .cons head (tail.append second)

/-- Split at the typed query-prefix boundary, not by truth value or
query equality. Duplicate slots and their exact certificates remain
distinguishable. -/
def DecisionBatch.split {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {right : List (DecisionQuery E V R F D)} :
    (left : List (DecisionQuery E V R F D)) → DecisionBatch (left ++ right) →
    DecisionBatch left × DecisionBatch right
  | [], batch => (.nil,batch)
  | _::rest, .cons head tail =>
    let parts := DecisionBatch.split rest tail
    (.cons head parts.1,parts.2)

theorem batch_split_append {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {left right : List (DecisionQuery E V R F D)}
    (first : DecisionBatch left) (second : DecisionBatch right) :
    (first.append second).split left = (first,second) := by
  induction first with
  | nil => rfl
  | cons head tail ih =>
    simp [DecisionBatch.append,DecisionBatch.split,ih]

theorem batch_append_split {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {right : List (DecisionQuery E V R F D)}
    (left : List (DecisionQuery E V R F D)) (batch : DecisionBatch (left ++ right)) :
    let parts := batch.split left
    parts.1.append parts.2 = batch := by
  induction left with
  | nil => rfl
  | cons query rest ih =>
    cases batch with
    | cons head tail =>
      simp [DecisionBatch.split,DecisionBatch.append,ih]

theorem batch_append_results {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {left right : List (DecisionQuery E V R F D)}
    (first : DecisionBatch left) (second : DecisionBatch right) :
    (first.append second).results = first.results ++ second.results := by
  induction first with
  | nil => rfl
  | cons head tail ih => simp [DecisionBatch.append,DecisionBatch.results,ih]

theorem batch_append_matches {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {left right : List (DecisionQuery E V R F D)}
    (first : DecisionBatch left) (second : DecisionBatch right)
    (state : KnowledgeState E V R F D) :
    (first.append second).matchesAll state = (first.matchesAll state && second.matchesAll state) := by
  induction first with
  | nil => rfl
  | cons head tail ih =>
    simp [DecisionBatch.append,DecisionBatch.matchesAll,ih,Bool.and_assoc]

theorem batch_append_changes {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] {left right : List (DecisionQuery E V R F D)}
    (first : DecisionBatch left) (second : DecisionBatch right)
    (state : KnowledgeState E V R F D) :
    (first.append second).firstChanges state =
      first.firstChanges state ++ second.firstChanges state := by
  induction first with
  | nil => rfl
  | cons head tail ih =>
    simp [DecisionBatch.append,DecisionBatch.firstChanges,ih]

theorem batch_prepare_append {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (left right : List (DecisionQuery E V R F D))
    (policy : ObservationCapturePolicy) (state : KnowledgeState E V R F D) :
    DecisionBatch.prepare policy state (left ++ right) =
      (DecisionBatch.prepare policy state left).append (DecisionBatch.prepare policy state right) := by
  induction left with
  | nil => rfl
  | cons head tail ih => simp [DecisionBatch.prepare,DecisionBatch.append,ih]

theorem batch_refresh_append {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {left right : List (DecisionQuery E V R F D)}
    (first : DecisionBatch left) (second : DecisionBatch right)
    (policy : ObservationCapturePolicy) (state : KnowledgeState E V R F D) :
    (first.append second).refreshDiagnosed policy state =
      ((first.refreshDiagnosed policy state).1.append (second.refreshDiagnosed policy state).1,
       (first.refreshDiagnosed policy state).2 ++ (second.refreshDiagnosed policy state).2) := by
  induction first with
  | nil => rfl
  | cons head tail ih =>
    simp [DecisionBatch.append,DecisionBatch.refreshDiagnosed,ih]

private def batchLeft : List BatchQuery :=
  [⟨0,cacheAny,Fin.elim0⟩,⟨1,cacheAtom (.variable (.inl 0)),fun _ => false⟩]
private def batchRight : List BatchQuery :=
  [⟨1,cacheAtom (.variable (.inl 0)),fun _ => true⟩,⟨0,cacheAny,Fin.elim0⟩]

private abbrev BatchStoredRow :=
    List (Nat × Option Bool) × List ((Nat × List Bool) × Option (List Bool)) ×
      List (Atom Bool Nat Nat × Option Bool)

private def storedRowsEqual : List BatchStoredRow → List BatchStoredRow → Bool
  | [],[] => true
  | x::xs,y::ys => decide (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 = y.2.2) && storedRowsEqual xs ys
  | _,_ => false

private def batchStoredRows {queries : List BatchQuery} (batch : DecisionBatch queries) :
    List BatchStoredRow :=
  match batch with
  | .nil => []
  | .cons head rest => (head.rows.free,head.rows.domains,head.rows.atoms)::batchStoredRows rest

private def batchComposeCase (old : RevisionState) : Bool :=
  ([ObservationCapturePolicy.raw,.compact,.bounded 2]).all fun policy =>
    let first := DecisionBatch.prepare policy old batchLeft
    cacheStates.all (fun current =>
      let second := DecisionBatch.prepare policy current batchRight
      let combined := first.append second
      let parts := combined.split batchLeft
      let refreshed := combined.refreshDiagnosed policy current
      let a := first.refreshDiagnosed policy current
      let b := second.refreshDiagnosed policy current
      combined.results == first.results ++ second.results &&
      storedRowsEqual (batchStoredRows combined) (batchStoredRows first ++ batchStoredRows second) &&
      storedRowsEqual (batchStoredRows parts.1) (batchStoredRows first) &&
      storedRowsEqual (batchStoredRows parts.2) (batchStoredRows second) &&
      (combined.matchesAll current == (first.matchesAll current && second.matchesAll current)) &&
      decide (combined.firstChanges current = first.firstChanges current ++ second.firstChanges current) &&
      refreshed.1.results == (a.1.results ++ b.1.results) &&
      storedRowsEqual (batchStoredRows refreshed.1) (batchStoredRows a.1 ++ batchStoredRows b.1) &&
      decide (refreshed.2 = a.2 ++ b.2))
#guard cacheStates.all batchComposeCase

-- Identical query slots prepared against distinct states can record
-- different observations; concatenation is not a proof of agreement.
private def repeatedQuery : List BatchQuery := [⟨0,cacheAny,Fin.elim0⟩]
private def independentA := DecisionBatch.prepare .raw cacheStart repeatedQuery
private def independentB := DecisionBatch.prepare .compact cacheLost repeatedQuery
private def independentBoth := independentA.append independentB
#guard !(independentBoth.matchesAll cacheLost)
#guard (independentBoth.firstChanges cacheLost).map Option.isSome == [true,false]
#guard (independentBoth.refreshDiagnosed .raw cacheLost).1.matchesAll cacheLost
#guard storedRowsEqual (batchStoredRows (independentBoth.split repeatedQuery).1)
  (batchStoredRows independentA)
#guard storedRowsEqual (batchStoredRows (independentBoth.split repeatedQuery).2)
  (batchStoredRows independentB)
#guard ((DecisionBatch.prepare .raw cacheStart ([] : List BatchQuery)).append independentB).results ==
  independentB.results

end Laiu.OriginQuantification.Dependent
