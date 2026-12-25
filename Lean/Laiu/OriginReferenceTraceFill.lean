import Laiu.OriginFiniteReplayFill

/-! ORIGIN-29: one directed walk of the complete finite reference trace.
No repeated formula traversal is needed between missing records. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

/-- Only use a complete compatible reference for equivalence to the
formula-based bounded fill. Absolute positions are preserved on refusal. -/
def fillTraceAt {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (reference : CheckedSnapshot E D) :
    List (RequestToken E D) → Nat → Nat → CheckedSnapshot E D →
      Except (FillFailure E D) (CheckedSnapshot E D × ResponseTable E D)
  | [], _, _, snapshot => .ok (snapshot,[])
  | token :: rest, index, fuel, snapshot =>
    match ResponseTable.lookup snapshot.rows token with
    | some _ => fillTraceAt reference rest (index+1) fuel snapshot
    | none =>
      match fuel with
      | 0 => .error (.budget (index,token))
      | fuel+1 =>
        match ResponseTable.lookup reference.rows token with
        | none => .error (.unavailable (index,token))
        | some answer =>
          match snapshot.observe (token,answer) with
          | none => .error (.conflict (index,token))
          | some updated =>
            (fillTraceAt reference rest (index+1) fuel updated).map
              (fun result => (result.1,(token,answer)::result.2))

theorem fill_trace_skip_prefix {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (reference snapshot : CheckedSnapshot E D) (prefixTokens rest : List (RequestToken E D))
    (index fuel : Nat) (complete : ResponseTable.completeOn snapshot.rows prefixTokens = true) :
    fillTraceAt reference (prefixTokens ++ rest) index fuel snapshot =
      fillTraceAt reference rest (index+prefixTokens.length) fuel snapshot := by
  induction prefixTokens generalizing index with
  | nil => simp
  | cons token tail ih =>
    cases found : ResponseTable.lookup snapshot.rows token with
    | none => simp [ResponseTable.completeOn,found] at complete
    | some answer =>
      have covered : ResponseTable.completeOn snapshot.rows tail = true := by
        simpa [ResponseTable.completeOn,found] using complete
      simp only [List.cons_append,fillTraceAt,found,List.length_cons,ih (index+1) covered]
      congr 1
      omega

theorem reached_gap_prefix {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (before after : List (RequestToken E D))
    (token : RequestToken E D) (covered : ResponseTable.completeOn table before = true)
    (absent : ResponseTable.lookup table token = none) :
    reachedTokens table (before ++ token :: after) = before ++ [token] := by
  simp [reached_tokens_append,covered,reachedTokens,absent]

theorem reference_first_missing_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot reference : CheckedSnapshot E D) (formula : Formula E V R F D n)
    (bound : Fin n → E) (free : V → Option E)
    (retain : RetainsRecords snapshot.rows reference.rows) :
    firstMissing snapshot.rows (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)) =
      scanView (formula.scanCoverage bound free snapshot.rows) := by
  let xs := formula.lookupTrace bound free (ResponseTable.asDomains snapshot.rows)
  let ys := formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)
  have progress : TraceProgress snapshot.rows xs ys :=
    formula_trace_progress snapshot.rows reference.rows retain formula bound free
  have exactMissing : scanView (formula.scanCoverage bound free snapshot.rows) = firstMissing snapshot.rows xs := by
    rw [scan_coverage_exact,scan_tokens_missing]
  change firstMissing snapshot.rows ys = scanView (formula.scanCoverage bound free snapshot.rows)
  rw [exactMissing]
  cases found : firstMissing snapshot.rows xs with
  | none =>
    have covered := (first_missing_none_iff snapshot.rows xs).mp found
    rw [progress.2 covered,found]
  | some gap =>
    rcases gap with ⟨i,token⟩
    obtain ⟨before,after,hs,size,covered,absent⟩ := first_missing_witness snapshot.rows xs i token found
    have pref := progress.1
    rw [hs,reached_gap_prefix snapshot.rows before after token covered absent] at pref
    obtain ⟨tail,ht⟩ := pref
    rw [← ht,List.append_assoc]
    simpa [size] using first_missing_at_prefix snapshot.rows before tail token covered absent

/-- Reference trace reuse, retaining the original fill's exact successes
and refusal positions under the compatibility premise. -/
theorem fill_trace_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D)
    (retain : RetainsRecords snapshot.rows reference.rows) :
    fillTraceAt reference (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)) 0 fuel snapshot =
      fillCoverage formula bound free reference fuel snapshot := by
  induction fuel generalizing snapshot with
  | zero =>
    have gapExact := reference_first_missing_exact snapshot reference formula bound free retain
    cases scan : formula.scanCoverage bound free snapshot.rows with
    | ok count =>
      rw [scan] at gapExact
      have covered := (first_missing_none_iff _ _).mp gapExact
      rw [← List.append_nil (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)),
        fill_trace_skip_prefix reference snapshot _ [] 0 0 covered]
      simp [fillTraceAt,fillCoverage,scan]
    | error gap =>
      rcases gap with ⟨i,token⟩
      rw [scan] at gapExact
      obtain ⟨before,after,hs,size,covered,absent⟩ := first_missing_witness _ _ i token gapExact
      rw [hs,fill_trace_skip_prefix reference snapshot before (token::after) 0 0 covered]
      simp [fillTraceAt,fillCoverage,scan,size,absent]
  | succ fuel ih =>
    have gapExact := reference_first_missing_exact snapshot reference formula bound free retain
    cases scan : formula.scanCoverage bound free snapshot.rows with
    | ok count =>
      rw [scan] at gapExact
      have covered := (first_missing_none_iff _ _).mp gapExact
      rw [← List.append_nil (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)),
        fill_trace_skip_prefix reference snapshot _ [] 0 (fuel+1) covered]
      simp [fillTraceAt,fillCoverage,scan]
    | error gap =>
      rcases gap with ⟨i,token⟩
      rw [scan] at gapExact
      obtain ⟨before,after,hs,size,covered,absent⟩ := first_missing_witness _ _ i token gapExact
      rw [hs,fill_trace_skip_prefix reference snapshot before (token::after) 0 (fuel+1) covered]
      cases found : ResponseTable.lookup reference.rows token with
      | none => simp [fillTraceAt,fillCoverage,scan,size,absent,found]
      | some answer =>
        obtain ⟨updated,observe,rows⟩ := observe_absent_appends snapshot token answer absent
        have extension : snapshot.extend [(token,answer)] = some updated := by simp [CheckedSnapshot.extend,observe]
        have preserves := snapshot_extend_existing snapshot updated [(token,answer)] extension
        have present := snapshot_extend_observed snapshot updated [(token,answer)] extension (token,answer) (by simp)
        have nextRetain : RetainsRecords updated.rows reference.rows := by
          rw [rows]
          exact append_retains_reference snapshot.rows reference.rows token answer retain found
        have prefixCovered : ResponseTable.completeOn updated.rows (before ++ [token]) = true := by
          apply List.all_eq_true.mpr
          intro t mem
          obtain previous | singleton := List.mem_append.mp mem
          · have old := List.all_eq_true.mp covered t previous
            cases oldAnswer : ResponseTable.lookup snapshot.rows t with
            | none => simp [oldAnswer] at old
            | some a => simp [preserves t a oldAnswer]
          · have eq := List.mem_singleton.mp singleton
            subst t
            simp [present]
        have same := ih updated nextRetain
        have splitTrace : before ++ token :: after = (before ++ [token]) ++ after := by simp [List.append_assoc]
        rw [hs,splitTrace] at same
        rw [fill_trace_skip_prefix reference updated (before ++ [token]) after 0 fuel prefixCovered] at same
        simp [fillTraceAt,fillCoverage,scan,absent,found,observe,size,← same,List.length_append]

/-- Compatibility is checked before using the reusable reference trace.
The original fill's budget and incomplete-reference errors are preserved. -/
def fillFromReferenceTrace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    Except (FillFailure E D) (CheckedSnapshot E D × ResponseTable E D) :=
  if referenceCompatible snapshot reference then
    fillTraceAt reference (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)) 0 fuel snapshot
  else .error .incompatible

theorem reference_trace_fill_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    fillFromReferenceTrace formula bound free reference fuel snapshot =
      fillFromReference formula bound free reference fuel snapshot := by
  cases compatible : referenceCompatible snapshot reference with
  | false => simp [fillFromReferenceTrace,fillFromReference,compatible]
  | true =>
    simp [fillFromReferenceTrace,fillFromReference,compatible,
      fill_trace_exact formula bound free reference fuel snapshot ((reference_compatible_iff snapshot reference).mp compatible)]

private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev Token := RequestToken Bool Nat
private abbrev Table := ResponseTable Bool Nat
private abbrev Snapshot := CheckedSnapshot Bool Nat
private def atom {n : Nat} (arg : Argument Bool (Sum (Fin n) Nat)) : Fm n :=
  .claim ⟨⟨⟨0,1⟩,[arg],0,rfl⟩,false⟩
private def leaf : Fm 1 := atom (.variable (.inl 0))
private def nested : Fm 1 :=
  .every (.request 1 [.variable (.inl 0)]) (atom (.variable (.inl 0)))
private def rootA : Domain Bool (Sum (Fin 0) Nat) Nat := .request 0 [.entity false,.entity true]
private def rootB : Domain Bool (Sum (Fin 0) Nat) Nat := .request 0 [.entity true,.entity false]
private def unbound : Domain Bool (Sum (Fin 0) Nat) Nat := .request 0 [.variable (.inr 1)]
private def forms : List (Fm 0) :=
  [.any rootA leaf, .every rootB leaf, .any rootA nested,
    .andAlso (.any rootA nested) (.every rootB leaf),
    .orElse (.every rootB leaf) (.negated (.any rootA nested)),
    .every (.fixed [false,true,false]) nested, .any unbound leaf]
private def t0 : Token := (0,[false,true])
private def t1 : Token := (0,[true,false])
private def t2 : Token := (1,[false])
private def t3 : Token := (1,[true])
private def keys : List Token := [t0,t1,t2,t3]
private def answers : List (Option (List Bool)) := [none,some [],some [false,true,false]]
private def allReferences : List Token → List Table
  | [] => [[]]
  | t::ts => answers.flatMap (fun a => (allReferences ts).map (fun rows => (t,a)::rows))
private def subsets : Table → List Table
  | [] => [[]]
  | row::rest => subsets rest ++ (subsets rest).map (fun xs => row::xs)
private def casesForFill :=
  (allReferences keys).flatMap (fun ref => (subsets ref).map (fun rows => (ref,rows)))
private def snapshot (rows : Table) : Snapshot :=
  (CheckedSnapshot.fromRaw rows).getD ⟨[],rfl,.nil⟩
private def refLookup (table : Table) (token : Token) :=
  (table.find? (fun row => row.1 == token)).map Prod.snd
private def refTrace (table : Table) (tag : Nat) : List Token :=
  let dependent := t0 :: (((refLookup table t0).getD none).getD []).map (fun x => (1,[x]))
  match tag with
  | 0 => [t0]
  | 1 => [t1]
  | 2 => dependent
  | 3 => dependent ++ [t1]
  | 4 => t1 :: dependent
  | 5 => [t2,t3,t2]
  | _ => []
private def refAdds (reference old : Table) (tag : Nat) : Table :=
  (refTrace reference tag).foldl (fun acc t =>
    if (refLookup (old ++ acc) t).isSome then acc
    else match refLookup reference t with
      | none => acc
      | some a => acc ++ [(t,a)]) []
private def model (mode : Bool) (a : Atom Bool Nat Nat) : Option Bool :=
  if mode then a.arguments.head? else none
private def refFill (reference old : Table) (tag : Nat) (f : Fm 0) : Bool :=
  let target := snapshot reference
  let start := snapshot old
  let expected := refAdds reference old tag
  let budget := reference.length - old.length
  let success := fillFromReferenceTrace f Fin.elim0 (fun _ => none) target budget start
  let exactBudget := fillFromReferenceTrace f Fin.elim0 (fun _ => none) target expected.length start
  let valid : Except (FillFailure Bool Nat) (Snapshot × Table) → Bool := fun out =>
    match out with
    | .error _ => false
    | .ok (result,added) =>
      added == expected && result.rows == old ++ expected &&
      (formulaCoverage f result).isNone &&
      [false,true].all (fun mode =>
        diagnosticValue (diagnoseReplayStopped result f Fin.elim0 (fun _ => none) (model mode)) ==
        diagnosticValue (diagnoseReplayStopped target f Fin.elim0 (fun _ => none) (model mode)))
  let short := if expected.isEmpty then true else
    match fillFromReferenceTrace f Fin.elim0 (fun _ => none) target (expected.length-1) start with
    | .error (.budget (_,t)) => expected.getLast?.map Prod.fst == some t
    | _ => false
  missingRecordCount reference old == budget && valid success && valid exactBudget && short
where
  formulaCoverage (f : Fm 0) (s : Snapshot) :=
    scanView (f.scanCoverage Fin.elim0 (fun _ => none) s.rows)

private def checkCase (reference old : Table) : Bool :=
  forms.zipIdx.all (fun (f,i) => refFill reference old i f)
example : casesForFill.length = 1296 := by native_decide
example : casesForFill.all (fun (ref,old) => checkCase ref old) = true := by native_decide

private def oldVisits (f : Fm 0) (ref : Snapshot) : Nat → Snapshot → Nat
  | 0, old => scanVisits (f.scanCoverage Fin.elim0 (fun _ => none) old.rows)
  | fuel+1, old =>
    let scan := f.scanCoverage Fin.elim0 (fun _ => none) old.rows
    scanVisits scan + match scan with
      | .ok _ => 0
      | .error (_,token) =>
        match ResponseTable.lookup ref.rows token with
        | none => 0
        | some answer =>
          match old.observe (token,answer) with
          | none => 0
          | some updated => oldVisits f ref fuel updated

private def counts := casesForFill.foldl (fun (before,after) (ref,old) =>
  let target := snapshot ref
  let start := snapshot old
  (before + (forms.map (fun f => oldVisits f target ref.length start)).sum,
   after + (forms.map (fun f => 2 * (f.lookupTrace Fin.elim0 (fun _ => none)
      (ResponseTable.asDomains ref)).length)).sum)) (0,0)
example : counts = (28944,33696) := by native_decide
#eval counts

private def many : Nat → Fm 0
  | 0 => atom (.entity false)
  | n+1 => .andAlso (.any (.request n []) leaf) (many n)
private def manyRows (n : Nat) : Table := (List.range n).map (fun k => ((k,[]),some [true]))
private def manyCost (n : Nat) : Nat × Nat :=
  let f := many n
  let ref := snapshot (manyRows n)
  (oldVisits f ref n (snapshot []),2*(f.lookupTrace Fin.elim0 (fun _ => none)
    (ResponseTable.asDomains ref.rows)).length)
example : [1,4,16,64].map manyCost = [(2,2),(14,8),(152,32),(2144,128)] := by native_decide
#eval [1,4,16,64].map manyCost

private def fillView (x : Except (FillFailure Bool Nat) (Snapshot × Table)) :
    Except (FillFailure Bool Nat) Table := x.map Prod.snd
theorem trace_fill_boundaries :
    fillView (fillFromReferenceTrace (.any rootA nested) Fin.elim0 (fun _ => none)
      (snapshot [(t0,some [false,true])]) 3 (snapshot [])) = .error (.unavailable (1,t2)) ∧
    fillView (fillFromReferenceTrace (.any rootA nested) Fin.elim0 (fun _ => none)
      (snapshot [(t0,some [false,true]),(t2,none),(t3,none)]) 1 (snapshot [(t0,some [false,true])])) =
      .error (.budget (2,t3)) ∧
    fillView (fillFromReferenceTrace (.any unbound leaf) Fin.elim0 (fun _ => none)
      (snapshot [(t0,some [])]) 1 (snapshot [(t0,none)])) = .error .incompatible := by
  exact ⟨rfl,rfl,rfl⟩

end Laiu.OriginQuantification.Dependent
