import Laiu.OriginFillComparisonCost

/-! ORIGIN-32: reuse the proof of absence already established by a lookup
or stopped coverage scan on the same immutable checked snapshot. Do not
repeat that lookup in observe. Present unknown/empty answers are not absent.
The existing entry points remain available unchanged. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

/-- Only callable with a proof about this exact snapshot and full token.
The proof is erased at runtime; the data operation is only list append. -/
def CheckedSnapshot.appendAbsent {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) (token : RequestToken E D) (answer : Option (List E))
    (absent : ResponseTable.lookup snapshot.rows token = none) : CheckedSnapshot E D :=
  let rows := snapshot.rows ++ [(token,answer)]
  have accepted : checkedCompact rows = some rows := by
    change checkedCompact (snapshot.rows ++ [(token,answer)]) = some (snapshot.rows ++ [(token,answer)])
    rw [checked_compact_snoc,snapshot_fixed,Option.bind_some,absent]
  ⟨rows,(checked_compact_properties rows rows accepted).1,(checked_compact_properties rows rows accepted).2.1⟩

theorem append_absent_rows {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) (token : RequestToken E D) (answer : Option (List E))
    (absent : ResponseTable.lookup snapshot.rows token = none) :
    (snapshot.appendAbsent token answer absent).rows = snapshot.rows ++ [(token,answer)] := rfl

private theorem snapshot_eq_of_rows {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (a b : CheckedSnapshot E D) (same : a.rows = b.rows) : a = b := by
  cases a
  cases b
  cases same
  rfl

theorem observe_equals_append_absent {E : Type u} {D : Type d}
    [DecidableEq E] [DecidableEq D] (snapshot : CheckedSnapshot E D)
    (token : RequestToken E D) (answer : Option (List E))
    (absent : ResponseTable.lookup snapshot.rows token = none) :
    snapshot.observe (token,answer) = some (snapshot.appendAbsent token answer absent) := by
  obtain ⟨updated,observed,rows⟩ := observe_absent_appends snapshot token answer absent
  rw [observed]
  congr 1
  apply snapshot_eq_of_rows
  rw [rows,append_absent_rows]

/-- Linear walk with a proof from the same local lookup immediately above
the insertion; no extra validation or second lookup is performed. -/
def fillTraceAtAbsent {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (reference : CheckedSnapshot E D) :
    List (RequestToken E D) → Nat → Nat → CheckedSnapshot E D →
      Except (FillFailure E D) (CheckedSnapshot E D × ResponseTable E D)
  | [], _, _, snapshot => .ok (snapshot,[])
  | token :: rest, index, fuel, snapshot =>
    match absent : ResponseTable.lookup snapshot.rows token with
    | some _ => fillTraceAtAbsent reference rest (index+1) fuel snapshot
    | none =>
      match fuel with
      | 0 => .error (.budget (index,token))
      | fuel+1 =>
        match ResponseTable.lookup reference.rows token with
        | none => .error (.unavailable (index,token))
        | some answer =>
          let updated := snapshot.appendAbsent token answer absent
          (fillTraceAtAbsent reference rest (index+1) fuel updated).map
            (fun result => (result.1,(token,answer)::result.2))

theorem fill_trace_at_absent_exact {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (reference : CheckedSnapshot E D) (tokens : List (RequestToken E D))
    (index fuel : Nat) (snapshot : CheckedSnapshot E D) :
    fillTraceAtAbsent reference tokens index fuel snapshot =
      fillTraceAt reference tokens index fuel snapshot := by
  induction tokens generalizing index fuel snapshot with
  | nil => rfl
  | cons token rest ih =>
    cases absent : ResponseTable.lookup snapshot.rows token with
    | some answer => simp [fillTraceAtAbsent,fillTraceAt,absent,ih] <;> split <;> first | rfl | (try simp_all)
    | none =>
      cases fuel with
      | zero => simp [fillTraceAtAbsent,fillTraceAt,absent] <;> split <;> first | rfl | (try simp_all)
      | succ fuel =>
        cases found : ResponseTable.lookup reference.rows token with
        | none => simp [fillTraceAtAbsent,fillTraceAt,absent,found] <;> split <;> first | rfl | (try simp_all)
        | some answer =>
          simp [fillTraceAtAbsent,fillTraceAt,absent,found,
            observe_equals_append_absent snapshot token answer absent,ih] <;> split <;> first | rfl | (try simp_all)

/-- Restarted coverage scan already proves the exact reported gap absent. -/
def fillCoverageAbsent {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) :
    Nat → CheckedSnapshot E D → Except (FillFailure E D) (CheckedSnapshot E D × ResponseTable E D)
  | 0, snapshot =>
    match formula.scanCoverage bound free snapshot.rows with
    | .ok _ => .ok (snapshot,[])
    | .error gap => .error (.budget gap)
  | fuel+1, snapshot =>
    match gap : formula.scanCoverage bound free snapshot.rows with
    | .ok _ => .ok (snapshot,[])
    | .error (i,token) =>
      match ResponseTable.lookup reference.rows token with
      | none => .error (.unavailable (i,token))
      | some answer =>
        let updated := snapshot.appendAbsent token answer
          (coverage_gap_absent snapshot formula bound free i token gap)
        (fillCoverageAbsent formula bound free reference fuel updated).map
          (fun result => (result.1,(token,answer)::result.2))

theorem fill_coverage_absent_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    fillCoverageAbsent formula bound free reference fuel snapshot =
      fillCoverage formula bound free reference fuel snapshot := by
  induction fuel generalizing snapshot with
  | zero => rfl
  | succ fuel ih =>
    cases gap : formula.scanCoverage bound free snapshot.rows with
    | ok count => simp [fillCoverageAbsent,fillCoverage,gap] <;> split <;> first | rfl | (try simp_all)
    | error g =>
      rcases g with ⟨i,token⟩
      cases found : ResponseTable.lookup reference.rows token with
      | none => simp [fillCoverageAbsent,fillCoverage,gap,found] <;> split <;> first | rfl | (try simp_all)
      | some answer =>
        simp [fillCoverageAbsent,fillCoverage,gap,found,
          observe_equals_append_absent snapshot token answer (coverage_gap_absent snapshot formula bound free i token gap),ih] <;> split <;> try simp_all
        rename_i j key actual
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.error.inj (actual.symm.trans gap))
        simp [found]

def fillFromReferenceAbsent {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    Except (FillFailure E D) (CheckedSnapshot E D × ResponseTable E D) :=
  if referenceCompatible snapshot reference then
    fillCoverageAbsent formula bound free reference fuel snapshot
  else .error .incompatible

def fillFromReferenceTraceAbsent {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    Except (FillFailure E D) (CheckedSnapshot E D × ResponseTable E D) :=
  if referenceCompatible snapshot reference then
    fillTraceAtAbsent reference (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)) 0 fuel snapshot
  else .error .incompatible

def fillFromReferenceHybridAbsent {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    Except (FillFailure E D) (CheckedSnapshot E D × ResponseTable E D) :=
  if referenceCompatible snapshot reference then
    match gap : formula.scanCoverage bound free snapshot.rows with
    | .ok _ => .ok (snapshot,[])
    | .error (i,token) =>
      match fuel with
      | 0 => .error (.budget (i,token))
      | fuel+1 =>
        match ResponseTable.lookup reference.rows token with
        | none => .error (.unavailable (i,token))
        | some answer =>
          let updated := snapshot.appendAbsent token answer
            (coverage_gap_absent snapshot formula bound free i token gap)
          let trace := formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)
          (fillTraceAtAbsent reference (trace.drop (i+1)) (i+1) fuel updated).map
            (fun result => (result.1,(token,answer)::result.2))
  else .error .incompatible

theorem fill_reference_absent_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    fillFromReferenceAbsent formula bound free reference fuel snapshot =
      fillFromReference formula bound free reference fuel snapshot := by
  simp [fillFromReferenceAbsent,fillFromReference,fill_coverage_absent_exact]

theorem fill_reference_trace_absent_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    fillFromReferenceTraceAbsent formula bound free reference fuel snapshot =
      fillFromReferenceTrace formula bound free reference fuel snapshot := by
  simp [fillFromReferenceTraceAbsent,fillFromReferenceTrace,fill_trace_at_absent_exact]

theorem fill_reference_hybrid_absent_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    fillFromReferenceHybridAbsent formula bound free reference fuel snapshot =
      fillFromReferenceHybrid formula bound free reference fuel snapshot := by
  cases compatible : referenceCompatible snapshot reference with
  | false => simp [fillFromReferenceHybridAbsent,fillFromReferenceHybrid,compatible]
  | true =>
    cases gap : formula.scanCoverage bound free snapshot.rows with
    | ok count => simp [fillFromReferenceHybridAbsent,fillFromReferenceHybrid,compatible,gap] <;> split <;> first | rfl | (try simp_all)
    | error g =>
      rcases g with ⟨i,token⟩
      cases fuel with
      | zero => simp [fillFromReferenceHybridAbsent,fillFromReferenceHybrid,compatible,gap] <;> split <;> first | rfl | (try simp_all)
      | succ fuel =>
        cases found : ResponseTable.lookup reference.rows token with
        | none => simp [fillFromReferenceHybridAbsent,fillFromReferenceHybrid,compatible,gap,found] <;> split <;> first | rfl | (try simp_all)
        | some answer =>
          simp [fillFromReferenceHybridAbsent,fillFromReferenceHybrid,compatible,gap,found,
            observe_equals_append_absent snapshot token answer (coverage_gap_absent snapshot formula bound free i token gap),
            fill_trace_at_absent_exact] <;> split <;> try simp_all
          rename_i j key actual
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.error.inj (actual.symm.trans gap))
          simp [found]

/-- A missing full token tests every existing row exactly once. -/
theorem lookup_comparisons_of_absent {E : Type u} {D : Type d}
    [DecidableEq E] [DecidableEq D] (rows : ResponseTable E D) (token : RequestToken E D)
    (absent : ResponseTable.lookup rows token = none) :
    ResponseTable.lookupComparisons rows token = rows.length := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨key,answer⟩
    by_cases same : key = token
    · simp [ResponseTable.lookup,same] at absent
    · have h : ResponseTable.lookup rest token = none := by
        simpa [ResponseTable.lookup,same] using absent
      simp [ResponseTable.lookupComparisons,same,ih h,Nat.add_comm]

/-- Operational accounting (not part of any fill): retained vs removed
complete-key comparisons, excluding answer equality and allocations. -/
structure AbsentComparisonCharge where
  kept : Nat
  removed : Nat
  deriving Repr, DecidableEq

def AbsentComparisonCharge.add (charge : AbsentComparisonCharge) (kept removed : Nat) :
    AbsentComparisonCharge :=
  ⟨kept+charge.kept,removed+charge.removed⟩

def AbsentComparisonCharge.total (charge : AbsentComparisonCharge) : Nat :=
  charge.kept + charge.removed

theorem absence_charge_add_total (charge : AbsentComparisonCharge) (kept removed : Nat) :
    (charge.add kept removed).total = kept+removed+charge.total := by
  unfold AbsentComparisonCharge.add AbsentComparisonCharge.total
  simp only
  omega

def traceAbsentComparisonCharge {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (reference : CheckedSnapshot E D) :
    List (RequestToken E D) → Nat → CheckedSnapshot E D → AbsentComparisonCharge
  | [], _, _ => ⟨0,0⟩
  | token :: rest, fuel, snapshot =>
    let checked := ResponseTable.lookupComparisons snapshot.rows token
    match absent : ResponseTable.lookup snapshot.rows token with
    | some _ => (traceAbsentComparisonCharge reference rest fuel snapshot).add checked 0
    | none =>
      match fuel with
      | 0 => ⟨checked,0⟩
      | fuel+1 =>
        let fetched := ResponseTable.lookupComparisons reference.rows token
        match ResponseTable.lookup reference.rows token with
        | none => ⟨checked+fetched,0⟩
        | some answer =>
          let updated := snapshot.appendAbsent token answer absent
          (traceAbsentComparisonCharge reference rest fuel updated).add
            (checked+fetched) snapshot.rows.length

theorem trace_absent_comparison_total {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (reference : CheckedSnapshot E D) (tokens : List (RequestToken E D))
    (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    (traceAbsentComparisonCharge reference tokens fuel snapshot).total =
      traceFillComparisonCharge reference tokens fuel snapshot := by
  induction tokens generalizing fuel snapshot with
  | nil => rfl
  | cons token rest ih =>
    cases absent : ResponseTable.lookup snapshot.rows token with
    | some answer =>
      simp only [traceAbsentComparisonCharge,traceFillComparisonCharge,absent]
      split <;> simp_all [absence_charge_add_total]
    | none =>
      cases fuel with
      | zero =>
        simp only [traceAbsentComparisonCharge,traceFillComparisonCharge,absent]
        split <;> simp_all [AbsentComparisonCharge.total]
      | succ fuel =>
        cases found : ResponseTable.lookup reference.rows token with
        | none =>
          simp only [traceAbsentComparisonCharge,traceFillComparisonCharge,absent,found]
          split <;> simp_all [AbsentComparisonCharge.total]
        | some answer =>
          simp only [traceAbsentComparisonCharge,traceFillComparisonCharge,absent,found,
            observe_equals_append_absent snapshot token answer absent]
          split <;> simp_all [absence_charge_add_total,lookup_comparisons_of_absent snapshot.rows token absent,Nat.add_assoc]

def restartedAbsentComparisonCharge {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) :
    Nat → CheckedSnapshot E D → AbsentComparisonCharge
  | 0, snapshot => ⟨scanComparisonCharge formula bound free snapshot.rows,0⟩
  | fuel+1, snapshot =>
    let checked := scanComparisonCharge formula bound free snapshot.rows
    match gap : formula.scanCoverage bound free snapshot.rows with
    | .ok _ => ⟨checked,0⟩
    | .error (i,token) =>
      let fetched := ResponseTable.lookupComparisons reference.rows token
      match ResponseTable.lookup reference.rows token with
      | none => ⟨checked+fetched,0⟩
      | some answer =>
        let updated := snapshot.appendAbsent token answer (coverage_gap_absent snapshot formula bound free i token gap)
        (restartedAbsentComparisonCharge formula bound free reference fuel updated).add
          (checked+fetched) snapshot.rows.length

theorem restarted_absent_comparison_total {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    (restartedAbsentComparisonCharge formula bound free reference fuel snapshot).total =
      restartedComparisonCharge formula bound free reference fuel snapshot := by
  induction fuel generalizing snapshot with
  | zero => simp [restartedAbsentComparisonCharge,restartedComparisonCharge,AbsentComparisonCharge.total]
  | succ fuel ih =>
    cases gap : formula.scanCoverage bound free snapshot.rows with
    | ok count =>
      simp only [restartedAbsentComparisonCharge,restartedComparisonCharge,gap]
      split <;> simp_all [AbsentComparisonCharge.total]
    | error g =>
      rcases g with ⟨i,token⟩
      have absent := coverage_gap_absent snapshot formula bound free i token gap
      cases found : ResponseTable.lookup reference.rows token with
      | none =>
        simp only [restartedAbsentComparisonCharge,restartedComparisonCharge,gap,found]
        split <;> simp_all [AbsentComparisonCharge.total]
      | some answer =>
        simp only [restartedAbsentComparisonCharge,restartedComparisonCharge,gap,found,
          observe_equals_append_absent snapshot token answer absent]
        split <;> simp_all [absence_charge_add_total,lookup_comparisons_of_absent snapshot.rows token absent,Nat.add_assoc]

def linearAbsentComparisonCharge {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    AbsentComparisonCharge :=
  (traceAbsentComparisonCharge reference
    (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)) fuel snapshot).add
      (referenceTraceComparisonCharge formula bound free reference) 0

theorem linear_absent_comparison_total {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    (linearAbsentComparisonCharge formula bound free reference fuel snapshot).total =
      linearComparisonCharge formula bound free reference fuel snapshot := by
  simp [linearAbsentComparisonCharge,linearComparisonCharge,absence_charge_add_total,trace_absent_comparison_total]

def hybridAbsentComparisonCharge {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    AbsentComparisonCharge :=
  let checked := scanComparisonCharge formula bound free snapshot.rows
  match gap : formula.scanCoverage bound free snapshot.rows with
  | .ok _ => ⟨checked,0⟩
  | .error (i,token) =>
    match fuel with
    | 0 => ⟨checked,0⟩
    | fuel+1 =>
      let fetched := ResponseTable.lookupComparisons reference.rows token
      match ResponseTable.lookup reference.rows token with
      | none => ⟨checked+fetched,0⟩
      | some answer =>
        let updated := snapshot.appendAbsent token answer (coverage_gap_absent snapshot formula bound free i token gap)
        (traceAbsentComparisonCharge reference
          ((formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)).drop (i+1)) fuel updated).add
            (checked+fetched+referenceTraceComparisonCharge formula bound free reference) snapshot.rows.length

theorem hybrid_absent_comparison_total {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    (hybridAbsentComparisonCharge formula bound free reference fuel snapshot).total =
      hybridComparisonCharge formula bound free reference fuel snapshot := by
  cases gap : formula.scanCoverage bound free snapshot.rows with
  | ok count =>
    cases fuel <;>
      simp only [hybridAbsentComparisonCharge,hybridComparisonCharge,gap] <;> split <;> simp_all [AbsentComparisonCharge.total]
  | error g =>
    rcases g with ⟨i,token⟩
    have absent := coverage_gap_absent snapshot formula bound free i token gap
    cases fuel with
    | zero =>
      simp only [hybridAbsentComparisonCharge,hybridComparisonCharge,gap]
      split <;> simp_all [AbsentComparisonCharge.total]
    | succ fuel =>
      cases found : ResponseTable.lookup reference.rows token with
      | none =>
        simp only [hybridAbsentComparisonCharge,hybridComparisonCharge,gap,found]
        split <;> simp_all [AbsentComparisonCharge.total]
      | some answer =>
        simp only [hybridAbsentComparisonCharge,hybridComparisonCharge,gap,found,
          observe_equals_append_absent snapshot token answer absent]
        split <;> simp_all [absence_charge_add_total,trace_absent_comparison_total,
          lookup_comparisons_of_absent snapshot.rows token absent,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        exact Nat.add_comm _ _

def fillAbsentComparisonCharge {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (mode : FillCostMode) (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (reference : CheckedSnapshot E D) (fuel : Nat)
    (snapshot : CheckedSnapshot E D) : AbsentComparisonCharge :=
  let guardCharge := compatibilityComparisonCharge reference.rows snapshot.rows
  if referenceCompatible snapshot reference then
    (match mode with
    | .restarted => restartedAbsentComparisonCharge formula bound free reference fuel snapshot
    | .linear => linearAbsentComparisonCharge formula bound free reference fuel snapshot
    | .hybrid => hybridAbsentComparisonCharge formula bound free reference fuel snapshot).add guardCharge 0
  else ⟨guardCharge,0⟩

/-- Each removed comparison is exactly an absent-key scan of the same
snapshot before the append, including inserts before an eventual refusal. -/
theorem fill_absent_comparison_total {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (mode : FillCostMode) (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    (fillAbsentComparisonCharge mode formula bound free reference fuel snapshot).total =
      fillComparisonCharge mode formula bound free reference fuel snapshot := by
  cases compatible : referenceCompatible snapshot reference with
  | false => simp [fillAbsentComparisonCharge,fillComparisonCharge,compatible,AbsentComparisonCharge.total]
  | true =>
    cases mode <;> simp [fillAbsentComparisonCharge,fillComparisonCharge,compatible,absence_charge_add_total,
      restarted_absent_comparison_total,linear_absent_comparison_total,hybrid_absent_comparison_total]

theorem fill_absent_comparison_le {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (mode : FillCostMode) (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    (fillAbsentComparisonCharge mode formula bound free reference fuel snapshot).kept ≤
      fillComparisonCharge mode formula bound free reference fuel snapshot := by
  rw [← fill_absent_comparison_total mode formula bound free reference fuel snapshot]
  exact Nat.le_add_right _ _

end Laiu.OriginQuantification.Dependent
