import Laiu.OriginReferenceTraceFill

/-! ORIGIN-30: perform the first coverage check before constructing a
reference trace. A complete snapshot, exhausted budget or unavailable
first answer does not need the reference trace. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

def fillFromReferenceHybrid {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    Except (FillFailure E D) (CheckedSnapshot E D × ResponseTable E D) :=
  if referenceCompatible snapshot reference then
    match formula.scanCoverage bound free snapshot.rows with
    | .ok _ => .ok (snapshot,[])
    | .error (i,token) =>
      match fuel with
      | 0 => .error (.budget (i,token))
      | fuel+1 =>
        match ResponseTable.lookup reference.rows token with
        | none => .error (.unavailable (i,token))
        | some answer =>
          match snapshot.observe (token,answer) with
          | none => .error (.conflict (i,token))
          | some updated =>
            let trace := formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)
            (fillTraceAt reference (trace.drop (i+1)) (i+1) fuel updated).map
              (fun result => (result.1,(token,answer)::result.2))
  else .error .incompatible

theorem hybrid_fill_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    fillFromReferenceHybrid formula bound free reference fuel snapshot =
      fillFromReferenceTrace formula bound free reference fuel snapshot := by
  cases compatible : referenceCompatible snapshot reference with
  | false => simp [fillFromReferenceHybrid,fillFromReferenceTrace,compatible]
  | true =>
    have retain := (reference_compatible_iff snapshot reference).mp compatible
    have gapExact := reference_first_missing_exact snapshot reference formula bound free retain
    cases scan : formula.scanCoverage bound free snapshot.rows with
    | ok count =>
      rw [scan] at gapExact
      have covered := (first_missing_none_iff _ _).mp gapExact
      simp only [fillFromReferenceHybrid,fillFromReferenceTrace,compatible,ite_true,scan]
      rw [← List.append_nil (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)),
        fill_trace_skip_prefix reference snapshot _ [] 0 fuel covered]
      rfl
    | error gap =>
      rcases gap with ⟨i,token⟩
      rw [scan] at gapExact
      obtain ⟨before,after,hs,size,covered,absent⟩ := first_missing_witness _ _ i token gapExact
      have dropped : (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)).drop (i+1) = after := by
        rw [hs,← size]
        simp [List.drop_append]
      rw [hs] at dropped
      simp only [fillFromReferenceHybrid,fillFromReferenceTrace,compatible,ite_true,scan]
      rw [hs,fill_trace_skip_prefix reference snapshot before (token::after) 0 fuel covered]
      cases fuel with
      | zero => simp [fillTraceAt,absent,size]
      | succ fuel =>
        cases found : ResponseTable.lookup reference.rows token with
        | none => simp [fillTraceAt,absent,size,found]
        | some answer =>
          cases observed : snapshot.observe (token,answer) with
          | none => simp [fillTraceAt,absent,size,found,observed]
          | some updated =>
            simp [fillTraceAt,absent,size,found,observed,dropped]

theorem hybrid_original_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    fillFromReferenceHybrid formula bound free reference fuel snapshot =
      fillFromReference formula bound free reference fuel snapshot :=
  (hybrid_fill_exact formula bound free reference fuel snapshot).trans
    (reference_trace_fill_exact formula bound free reference fuel snapshot)

/-- Modeled structural traversal calls for a successful, sufficiently
funded fill from a complete compatible reference. Excludes common
compatibility and insertion work, and is not elapsed time. -/
def hybridTraversalCharge {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference snapshot : CheckedSnapshot E D) : Nat :=
  match formula.scanCoverage bound free snapshot.rows with
  | .ok count => count
  | .error _ => 2 * (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)).length

theorem hybrid_charge_le_linear {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference snapshot : CheckedSnapshot E D)
    (retain : RetainsRecords snapshot.rows reference.rows) :
    hybridTraversalCharge formula bound free reference snapshot ≤
      2 * (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows)).length := by
  cases scan : formula.scanCoverage bound free snapshot.rows with
  | error gap => simp [hybridTraversalCharge,scan]
  | ok count =>
    have exactCount := scan_tokens_count snapshot.rows
      (formula.lookupTrace bound free (ResponseTable.asDomains snapshot.rows)) count
      (by rw [← scan_coverage_exact,scan])
    have oldMissing := scan_tokens_missing snapshot.rows
      (formula.lookupTrace bound free (ResponseTable.asDomains snapshot.rows))
    rw [← scan_coverage_exact,scan] at oldMissing
    have covered := (first_missing_none_iff _ _).mp oldMissing.symm
    have same := (formula_trace_progress snapshot.rows reference.rows retain formula bound free).2 covered
    simp [hybridTraversalCharge,scan]
    rw [same,← exactCount]
    omega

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
  let success := fillFromReferenceHybrid f Fin.elim0 (fun _ => none) target budget start
  let exactBudget := fillFromReferenceHybrid f Fin.elim0 (fun _ => none) target expected.length start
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
    match fillFromReferenceHybrid f Fin.elim0 (fun _ => none) target (expected.length-1) start with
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

private def hybridVisits (f : Fm 0) (ref old : Snapshot) : Nat :=
  hybridTraversalCharge f Fin.elim0 (fun _ => none) ref old

private def counts := casesForFill.foldl (fun (before,linear,hybrid) (ref,old) =>
  let target := snapshot ref
  let start := snapshot old
  (before + (forms.map (fun f => oldVisits f target ref.length start)).sum,
   linear + (forms.map (fun f => 2 * (f.lookupTrace Fin.elim0 (fun _ => none)
      (ResponseTable.asDomains ref)).length)).sum,
   hybrid + (forms.map (fun f => hybridVisits f target start)).sum)) (0,0,0)
example : counts = (28944,33696,29646) := by native_decide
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
theorem hybrid_fill_boundaries :
    fillView (fillFromReferenceHybrid (.any rootA nested) Fin.elim0 (fun _ => none)
      (snapshot [(t0,some [false,true])]) 3 (snapshot [])) = .error (.unavailable (1,t2)) ∧
    fillView (fillFromReferenceHybrid (.any rootA nested) Fin.elim0 (fun _ => none)
      (snapshot [(t0,some [false,true]),(t2,none),(t3,none)]) 1 (snapshot [(t0,some [false,true])])) =
      .error (.budget (2,t3)) ∧
    fillView (fillFromReferenceHybrid (.any unbound leaf) Fin.elim0 (fun _ => none)
      (snapshot [(t0,some [])]) 1 (snapshot [(t0,none)])) = .error .incompatible := by
  exact ⟨rfl,rfl,rfl⟩

private def manyHybridCost (n : Nat) : Nat × Nat :=
  let f := many n
  let ref := snapshot (manyRows n)
  (hybridVisits f ref (snapshot []),hybridVisits f ref ref)
example : [1,4,16,64].map manyHybridCost = [(2,1),(8,4),(32,16),(128,64)] := by native_decide

end Laiu.OriginQuantification.Dependent
