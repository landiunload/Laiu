import Laiu.OriginHybridTraceFill

/-! ORIGIN-31: full-key comparison accounting for the existing three bounded
fills, including compatibility, reference trace construction and the repeated
lookup in observe. The unit is a tested complete key in a list; response
value comparisons, argument resolution, list allocations and elapsed time
are outside this model. These analysis functions do not replace the fills. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

def tokenComparisonCharge {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (tokens : List (RequestToken E D)) : Nat :=
  (tokens.map (ResponseTable.lookupComparisons table)).sum

theorem token_comparison_append {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (before after : List (RequestToken E D)) :
    tokenComparisonCharge table (before ++ after) =
      tokenComparisonCharge table before + tokenComparisonCharge table after := by
  simp [tokenComparisonCharge,List.sum_append]

/-- Short-circuit the same compatibility check as the three fill entry points.
Only complete-key comparisons are charged, not equality of returned answers. -/
def compatibilityComparisonCharge {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (reference : ResponseTable E D) : ResponseTable E D → Nat
  | [] => 0
  | row :: rest => ResponseTable.lookupComparisons reference row.1 +
      if ResponseTable.lookup reference row.1 = some row.2 then
        compatibilityComparisonCharge reference rest else 0

theorem compatibility_comparison_complete {E : Type u} {D : Type d}
    [DecidableEq E] [DecidableEq D] (reference old : ResponseTable E D)
    (accepted : old.all (fun row => decide (ResponseTable.lookup reference row.1 = some row.2)) = true) :
    compatibilityComparisonCharge reference old = tokenComparisonCharge reference (old.map Prod.fst) := by
  induction old with
  | nil => rfl
  | cons row rest ih =>
    have h : ResponseTable.lookup reference row.1 = some row.2 ∧
        rest.all (fun x => decide (ResponseTable.lookup reference x.1 = some x.2)) = true := by
      simpa using accepted
    simp [compatibilityComparisonCharge,tokenComparisonCharge,h.1,ih h.2]

/-- An independent token-level stopped scan counts the missing request once. -/
def stoppedTokenComparisonCharge {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) : List (RequestToken E D) → Nat
  | [] => 0
  | token :: rest => ResponseTable.lookupComparisons table token +
      if (ResponseTable.lookup table token).isSome then stoppedTokenComparisonCharge table rest else 0

theorem stopped_token_comparison_exact {E : Type u} {D : Type d}
    [DecidableEq E] [DecidableEq D] (table : ResponseTable E D)
    (tokens : List (RequestToken E D)) :
    stoppedTokenComparisonCharge table tokens = tokenComparisonCharge table (reachedTokens table tokens) := by
  induction tokens with
  | nil => rfl
  | cons token rest ih =>
    cases found : ResponseTable.lookup table token <;>
      simp [stoppedTokenComparisonCharge,reachedTokens,tokenComparisonCharge,found,ih]

/-- Charge the visited prefix, using existing exact stopped-trace proofs.
Constructing this diagnostic trace is not part of the measured fill itself. -/
def scanComparisonCharge {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (table : ResponseTable E D) : Nat :=
  tokenComparisonCharge table (reachedTokens table (formula.lookupTrace bound free (ResponseTable.asDomains table)))

theorem scan_comparison_visited_prefix {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (table : ResponseTable E D) :
    scanComparisonCharge formula bound free table =
      tokenComparisonCharge table ((formula.lookupTrace bound free (ResponseTable.asDomains table)).take
        (scanVisits (formula.scanCoverage bound free table))) := by
  rw [scanComparisonCharge,reached_tokens_take,scan_coverage_exact]

/-- The full eager reference trace makes one resolved-domain lookup per
recorded token (including a missing record). -/
def referenceTraceComparisonCharge {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (reference : CheckedSnapshot E D) : Nat :=
  tokenComparisonCharge reference.rows (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows))

/-- Actual fillTraceAt control flow: test local table, then optional
reference fetch and observe. Observe itself repeats the absent lookup. -/
def traceFillComparisonCharge {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (reference : CheckedSnapshot E D) :
    List (RequestToken E D) → Nat → CheckedSnapshot E D → Nat
  | [], _, _ => 0
  | token :: rest, fuel, snapshot =>
    ResponseTable.lookupComparisons snapshot.rows token +
      match ResponseTable.lookup snapshot.rows token with
      | some _ => traceFillComparisonCharge reference rest fuel snapshot
      | none =>
        match fuel with
        | 0 => 0
        | fuel+1 =>
          ResponseTable.lookupComparisons reference.rows token +
            match ResponseTable.lookup reference.rows token with
            | none => 0
            | some answer =>
              ResponseTable.lookupComparisons snapshot.rows token +
                match snapshot.observe (token,answer) with
                | none => 0
                | some updated => traceFillComparisonCharge reference rest fuel updated

theorem covered_prefix_comparison {E : Type u} {D : Type d}
    [DecidableEq E] [DecidableEq D] (reference snapshot : CheckedSnapshot E D)
    (before after : List (RequestToken E D)) (fuel : Nat)
    (covered : ResponseTable.completeOn snapshot.rows before = true) :
    traceFillComparisonCharge reference (before ++ after) fuel snapshot =
      tokenComparisonCharge snapshot.rows before + traceFillComparisonCharge reference after fuel snapshot := by
  induction before with
  | nil => simp [tokenComparisonCharge]
  | cons token rest ih =>
    cases found : ResponseTable.lookup snapshot.rows token with
    | none => simp [ResponseTable.completeOn,found] at covered
    | some answer =>
      have tail : ResponseTable.completeOn snapshot.rows rest = true := by
        simpa [ResponseTable.completeOn,found] using covered
      simp only [List.cons_append,traceFillComparisonCharge,found,ih tail,
        tokenComparisonCharge,List.map_cons,List.sum_cons]
      simp [Nat.add_assoc]

/-- Actual restarted fillCoverage repeats the stopped scan on each new
snapshot; the compatibility guard belongs to the entry point, not here. -/
def restartedComparisonCharge {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) :
    Nat → CheckedSnapshot E D → Nat
  | 0, snapshot => scanComparisonCharge formula bound free snapshot.rows
  | fuel+1, snapshot =>
    scanComparisonCharge formula bound free snapshot.rows +
      match formula.scanCoverage bound free snapshot.rows with
      | .ok _ => 0
      | .error (_,token) =>
        ResponseTable.lookupComparisons reference.rows token +
          match ResponseTable.lookup reference.rows token with
          | none => 0
          | some answer =>
            ResponseTable.lookupComparisons snapshot.rows token +
              match snapshot.observe (token,answer) with
              | none => 0
              | some updated => restartedComparisonCharge formula bound free reference fuel updated

def linearComparisonCharge {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) : Nat :=
  referenceTraceComparisonCharge formula bound free reference +
    traceFillComparisonCharge reference
      (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)) fuel snapshot

def hybridNeedsReferenceTrace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) : Bool :=
  match formula.scanCoverage bound free snapshot.rows, fuel with
  | .error (_,token), _+1 =>
    match ResponseTable.lookup reference.rows token with
    | none => false
    | some answer => (snapshot.observe (token,answer)).isSome
  | _, _ => false

def hybridComparisonCharge {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) : Nat :=
  scanComparisonCharge formula bound free snapshot.rows +
    match formula.scanCoverage bound free snapshot.rows, fuel with
    | .error (i,token), fuel+1 =>
      ResponseTable.lookupComparisons reference.rows token +
        match ResponseTable.lookup reference.rows token with
        | none => 0
        | some answer =>
          ResponseTable.lookupComparisons snapshot.rows token +
            match snapshot.observe (token,answer) with
            | none => 0
            | some updated =>
              referenceTraceComparisonCharge formula bound free reference +
                traceFillComparisonCharge reference
                  ((formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)).drop (i+1)) fuel updated
    | _, _ => 0

private theorem reached_reference_same {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (old reference : ResponseTable E D) (retain : RetainsRecords old reference) :
    reachedTokens old (formula.lookupTrace bound free (ResponseTable.asDomains old)) =
      reachedTokens old (formula.lookupTrace bound free (ResponseTable.asDomains reference)) := by
  let xs := formula.lookupTrace bound free (ResponseTable.asDomains old)
  let ys := formula.lookupTrace bound free (ResponseTable.asDomains reference)
  change reachedTokens old xs = reachedTokens old ys
  have progress : TraceProgress old xs ys := formula_trace_progress old reference retain formula bound free
  cases found : firstMissing old xs with
  | none =>
    rw [progress.2 ((first_missing_none_iff old xs).mp found)]
  | some gap =>
    rcases gap with ⟨i,token⟩
    obtain ⟨before,after,hs,_,covered,absent⟩ := first_missing_witness old xs i token found
    have pref := progress.1
    rw [hs,reached_gap_prefix old before after token covered absent] at pref
    obtain ⟨tail,ht⟩ := pref
    rw [hs,reached_gap_prefix old before after token covered absent,← ht,List.append_assoc]
    simpa using (reached_gap_prefix old before tail token covered absent).symm

private theorem reached_complete {E : Type u} {D : Type d}
    [DecidableEq E] [DecidableEq D] (table : ResponseTable E D)
    (tokens : List (RequestToken E D)) (covered : ResponseTable.completeOn table tokens = true) :
    reachedTokens table tokens = tokens := by
  have h := reached_tokens_append table tokens []
  simpa [covered,reachedTokens] using h

/-- Exact savings: hybrid and linear perform the same complete-key
comparisons except that hybrid may skip the entire eager reference trace.
This is a cost-model theorem, not a latency or allocation claim. -/
theorem hybrid_comparison_savings {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D)
    (retain : RetainsRecords snapshot.rows reference.rows) :
    hybridComparisonCharge formula bound free reference fuel snapshot +
      (if hybridNeedsReferenceTrace formula bound free reference fuel snapshot then 0
        else referenceTraceComparisonCharge formula bound free reference) =
      linearComparisonCharge formula bound free reference fuel snapshot := by
  have gapExact := reference_first_missing_exact snapshot reference formula bound free retain
  have scanCost : scanComparisonCharge formula bound free snapshot.rows =
      tokenComparisonCharge snapshot.rows
        (reachedTokens snapshot.rows (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows))) := by
    rw [scanComparisonCharge,reached_reference_same formula bound free snapshot.rows reference.rows retain]
  cases scan : formula.scanCoverage bound free snapshot.rows with
  | ok count =>
    rw [scan] at gapExact
    have covered := (first_missing_none_iff _ _).mp gapExact
    rw [reached_complete _ _ covered] at scanCost
    have walk := covered_prefix_comparison reference snapshot
      (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)) [] fuel covered
    simp [traceFillComparisonCharge] at walk
    cases fuel <;>
      simp [hybridComparisonCharge,linearComparisonCharge,hybridNeedsReferenceTrace,scan,scanCost,walk,Nat.add_comm]
  | error gap =>
    rcases gap with ⟨i,token⟩
    rw [scan] at gapExact
    obtain ⟨before,after,hs,size,covered,absent⟩ := first_missing_witness _ _ i token gapExact
    have dropped : (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)).drop (i+1) = after := by
      rw [hs,← size]
      simp [List.drop_append]
    have droppedPrefix : (before ++ token :: after).drop (i+1) = after := by
      rw [← hs]
      exact dropped
    rw [hs,reached_gap_prefix _ before after token covered absent,token_comparison_append] at scanCost
    cases fuel with
    | zero =>
      simp only [hybridComparisonCharge,hybridNeedsReferenceTrace,linearComparisonCharge,scan,scanCost,
        Bool.false_eq_true,ite_false,hs,covered_prefix_comparison reference snapshot before (token::after) 0 covered,
        traceFillComparisonCharge,absent,tokenComparisonCharge,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
      omega
    | succ fuel =>
      cases found : ResponseTable.lookup reference.rows token with
      | none =>
        simp only [hybridComparisonCharge,hybridNeedsReferenceTrace,linearComparisonCharge,scan,scanCost,
          Bool.false_eq_true,ite_false,hs,covered_prefix_comparison reference snapshot before (token::after) (fuel+1) covered,
          traceFillComparisonCharge,absent,found,tokenComparisonCharge,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
        omega
      | some answer =>
        cases observed : snapshot.observe (token,answer) with
        | none =>
          simp only [hybridComparisonCharge,hybridNeedsReferenceTrace,linearComparisonCharge,scan,scanCost,
            Option.isSome_none,Bool.false_eq_true,ite_false,hs,
            covered_prefix_comparison reference snapshot before (token::after) (fuel+1) covered,
            traceFillComparisonCharge,absent,found,observed,tokenComparisonCharge,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
          omega
        | some updated =>
          simp only [hybridComparisonCharge,hybridNeedsReferenceTrace,linearComparisonCharge,scan,scanCost,
            Option.isSome_some,ite_true,hs,droppedPrefix,
            covered_prefix_comparison reference snapshot before (token::after) (fuel+1) covered,
            traceFillComparisonCharge,absent,found,observed,tokenComparisonCharge,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
          simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

inductive FillCostMode where
  | restarted | linear | hybrid
  deriving DecidableEq, Repr

/-- Total analysis charge for the actual entry point, including its
short-circuiting compatibility check. -/
def fillComparisonCharge {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (mode : FillCostMode) (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (reference : CheckedSnapshot E D) (fuel : Nat)
    (snapshot : CheckedSnapshot E D) : Nat :=
  compatibilityComparisonCharge reference.rows snapshot.rows +
    if referenceCompatible snapshot reference then
      match mode with
      | .restarted => restartedComparisonCharge formula bound free reference fuel snapshot
      | .linear => linearComparisonCharge formula bound free reference fuel snapshot
      | .hybrid => hybridComparisonCharge formula bound free reference fuel snapshot
    else 0

theorem hybrid_total_comparison_le_linear {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    fillComparisonCharge .hybrid formula bound free reference fuel snapshot ≤
      fillComparisonCharge .linear formula bound free reference fuel snapshot := by
  cases compatible : referenceCompatible snapshot reference with
  | false => simp [fillComparisonCharge,compatible]
  | true =>
    have retain := (reference_compatible_iff snapshot reference).mp compatible
    have savings := hybrid_comparison_savings formula bound free reference fuel snapshot retain
    simp only [fillComparisonCharge,compatible,ite_true]
    omega

end Laiu.OriginQuantification.Dependent
