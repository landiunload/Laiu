import Laiu.OriginReplayProgress

/-! ORIGIN-28: explicitly bounded local completion from a finite reference
snapshot. This is not a request to an external source. The reference must
retain prior complete answers and cover this formula to guarantee success. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

theorem coverage_gap_absent {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot : CheckedSnapshot E D) (formula : Formula E V R F D n)
    (bound : Fin n → E) (free : V → Option E) (i : Nat) (token : RequestToken E D)
    (gap : formula.scanCoverage bound free snapshot.rows = .error (i,token)) :
    ResponseTable.lookup snapshot.rows token = none := by
  have eq := scan_tokens_missing snapshot.rows (formula.lookupTrace bound free (ResponseTable.asDomains snapshot.rows))
  rw [← scan_coverage_exact,gap] at eq
  obtain ⟨_,_,_,_,_,absent⟩ := first_missing_witness _ _ i token eq.symm
  exact absent

private theorem found_row {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (token : RequestToken E D) (answer : Option (List E))
    (h : ResponseTable.lookup table token = some answer) : (token,answer) ∈ table := by
  induction table with
  | nil => simp [ResponseTable.lookup] at h
  | cons entry rest ih =>
    rcases entry with ⟨key,value⟩
    by_cases same : key = token
    · subst key
      have eq : value = answer := by simpa [ResponseTable.lookup] using h
      subst value
      exact List.mem_cons_self
    · have tail : ResponseTable.lookup rest token = some answer := by
        simpa [ResponseTable.lookup,same] using h
      exact List.mem_cons_of_mem _ (ih tail)

theorem observe_absent_appends {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) (token : RequestToken E D) (answer : Option (List E))
    (absent : ResponseTable.lookup snapshot.rows token = none) :
    ∃ updated, snapshot.observe (token,answer) = some updated ∧
      updated.rows = snapshot.rows ++ [(token,answer)] := by
  have h := snapshot_observe_rows snapshot (token,answer)
  rw [checked_compact_snoc,snapshot_fixed,Option.bind_some] at h
  simp only [absent] at h
  cases result : snapshot.observe (token,answer) with
  | none => simp [result] at h
  | some updated =>
    exact ⟨updated,rfl,by simpa [result] using h⟩

private theorem lookup_append_one {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (row : RequestToken E D × Option (List E))
    (token : RequestToken E D) :
    ResponseTable.lookup (table ++ [row]) token =
      (ResponseTable.lookup table token).orElse (fun _ => ResponseTable.lookup [row] token) := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key,value⟩
    by_cases same : key = token <;> simp [ResponseTable.lookup,same,ih]

theorem append_retains_reference {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table reference : ResponseTable E D) (token : RequestToken E D) (answer : Option (List E))
    (retain : RetainsRecords table reference)
    (offered : ResponseTable.lookup reference token = some answer) :
    RetainsRecords (table ++ [(token,answer)]) reference := by
  intro key value known
  rw [lookup_append_one] at known
  cases old : ResponseTable.lookup table key with
  | some previous =>
    have eq : previous = value := by simpa [old] using known
    subst value
    exact retain key previous old
  | none =>
    have single : ResponseTable.lookup [(token,answer)] key = some value := by simpa [old] using known
    have eq := List.mem_singleton.mp (found_row _ _ _ single)
    have same := congrArg Prod.fst eq
    have av := congrArg Prod.snd eq
    change key = token at same
    change value = answer at av
    subst key
    subst value
    exact offered

def missingRecordCount {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (reference current : ResponseTable E D) : Nat :=
  (reference.filter (fun row => (ResponseTable.lookup current row.1).isNone)).length

private theorem filter_length_le_of_imp {A : Type u} (xs : List A) (p q : A → Bool)
    (h : ∀ a, q a = true → p a = true) :
    (xs.filter q).length ≤ (xs.filter p).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    have head := h a
    cases pa : p a <;> cases qa : q a <;> simp [pa,qa] at head <;>
      simp [pa,qa] <;> omega

private theorem filter_length_lt_of_witness {A : Type u} (xs : List A) (p q : A → Bool)
    (h : ∀ a, q a = true → p a = true)
    (a : A) (mem : a ∈ xs) (before : p a = true) (after : q a = false) :
    (xs.filter q).length < (xs.filter p).length := by
  induction xs with
  | nil => simp at mem
  | cons x rest ih =>
    obtain same | tail := List.mem_cons.mp mem
    · subst x
      have le := filter_length_le_of_imp rest p q h
      simp [before,after]
      omega
    · have lt := ih tail
      have head := h x
      cases px : p x <;> cases qx : q x <;> simp [px,qx] at head <;>
        simp [px,qx] <;> omega

theorem missing_count_decreases {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (reference old updated : ResponseTable E D) (token : RequestToken E D) (answer : Option (List E))
    (offered : ResponseTable.lookup reference token = some answer)
    (absent : ResponseTable.lookup old token = none)
    (present : ResponseTable.lookup updated token = some answer)
    (retain : RetainsRecords old updated) :
    missingRecordCount reference updated < missingRecordCount reference old := by
  refine filter_length_lt_of_witness reference
    (fun row => (ResponseTable.lookup old row.1).isNone)
    (fun row => (ResponseTable.lookup updated row.1).isNone)
    ?_ (token,answer) (found_row reference token answer offered) ?_ ?_
  · intro row stillMissing
    cases found : ResponseTable.lookup old row.1 with
    | none => rfl
    | some value =>
      have known := retain row.1 value found
      simp [known] at stillMissing
  · simp [absent]
  · simp [present]

theorem complete_reference_has_gap {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot reference : CheckedSnapshot E D) (formula : Formula E V R F D n)
    (bound : Fin n → E) (free : V → Option E)
    (retain : RetainsRecords snapshot.rows reference.rows)
    (i count : Nat) (token : RequestToken E D)
    (gap : formula.scanCoverage bound free snapshot.rows = .error (i,token))
    (complete : formula.scanCoverage bound free reference.rows = .ok count) :
    ∃ answer, ResponseTable.lookup reference.rows token = some answer := by
  have h := scan_coverage_progress snapshot.rows reference.rows retain formula bound free
  rw [gap,complete] at h
  cases found : ResponseTable.lookup reference.rows token with
  | none => simp [ScanProgress,found] at h
  | some answer => exact ⟨answer,rfl⟩

inductive FillFailure (E : Type u) (D : Type d) where
  | budget (gap : MissingRequest E D)
  | unavailable (gap : MissingRequest E D)
  | conflict (gap : MissingRequest E D)
  | incompatible
  deriving DecidableEq

/-- A success returns the completed snapshot and the exact ordered rows
added by this invocation. Failure returns no replacement snapshot.
The caller supplies the finite reference and a budget; no network/source
query or inferred answer is performed. -/
def fillCoverage {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) :
    Nat → CheckedSnapshot E D → Except (FillFailure E D) (CheckedSnapshot E D × ResponseTable E D)
  | 0, snapshot =>
    match formula.scanCoverage bound free snapshot.rows with
    | .ok _ => .ok (snapshot,[])
    | .error gap => .error (.budget gap)
  | fuel+1, snapshot =>
    match formula.scanCoverage bound free snapshot.rows with
    | .ok _ => .ok (snapshot,[])
    | .error gap =>
      let token := gap.2
      match ResponseTable.lookup reference.rows token with
      | none => .error (.unavailable gap)
      | some answer =>
        match snapshot.observe (token,answer) with
        | none => .error (.conflict gap)
        | some updated =>
          (fillCoverage formula bound free reference fuel updated).map
            (fun result => (result.1,(token,answer)::result.2))

theorem fill_coverage_sound {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat)
    (snapshot result : CheckedSnapshot E D) (added : ResponseTable E D)
    (ok : fillCoverage formula bound free reference fuel snapshot = .ok (result,added)) :
    result.rows = snapshot.rows ++ added ∧ added.length ≤ fuel ∧
      (∀ row ∈ added, ResponseTable.lookup reference.rows row.1 = some row.2) ∧
      ∃ count, formula.scanCoverage bound free result.rows = .ok count := by
  induction fuel generalizing snapshot result added with
  | zero =>
    cases scan : formula.scanCoverage bound free snapshot.rows with
    | error gap => simp [fillCoverage,scan] at ok
    | ok count =>
      have eq : (snapshot,([] : ResponseTable E D)) = (result,added) := Except.ok.inj (ε := FillFailure E D) (by simpa [fillCoverage,scan] using ok)
      cases eq
      exact ⟨by simp,by simp,by simp,⟨count,scan⟩⟩
  | succ fuel ih =>
    cases scan : formula.scanCoverage bound free snapshot.rows with
    | ok count =>
      have eq : (snapshot,([] : ResponseTable E D)) = (result,added) := Except.ok.inj (ε := FillFailure E D) (by simpa [fillCoverage,scan] using ok)
      cases eq
      exact ⟨by simp,by simp,by simp,⟨count,scan⟩⟩
    | error gap =>
      rcases gap with ⟨i,token⟩
      cases found : ResponseTable.lookup reference.rows token with
      | none => simp [fillCoverage,scan,found] at ok
      | some answer =>
        have absent := coverage_gap_absent snapshot formula bound free i token scan
        obtain ⟨updated,observe,rows⟩ := observe_absent_appends snapshot token answer absent
        cases step : fillCoverage formula bound free reference fuel updated with
        | error why => simp [fillCoverage,scan,found,observe,step,Except.map] at ok
        | ok pair =>
          rcases pair with ⟨final,tail⟩
          have eq : (final,(token,answer)::tail) = (result,added) :=
            Except.ok.inj (ε := FillFailure E D) (by simpa [fillCoverage,scan,found,observe,step,Except.map] using ok)
          obtain ⟨endRows,le,offered,complete⟩ := ih updated final tail step
          cases eq
          refine ⟨by rw [endRows,rows,List.append_assoc]; rfl,by simp; omega,?_,complete⟩
          intro row mem
          obtain first | later := List.mem_cons.mp mem
          · subst row
            exact found
          · exact offered row later

theorem fill_coverage_sufficient {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (count : Nat)
    (complete : formula.scanCoverage bound free reference.rows = .ok count)
    (fuel : Nat) (snapshot : CheckedSnapshot E D)
    (retain : RetainsRecords snapshot.rows reference.rows)
    (enough : missingRecordCount reference.rows snapshot.rows ≤ fuel) :
    ∃ result added, fillCoverage formula bound free reference fuel snapshot = .ok (result,added) := by
  induction fuel generalizing snapshot with
  | zero =>
    cases scan : formula.scanCoverage bound free snapshot.rows with
    | ok count => exact ⟨snapshot,[],by simp [fillCoverage,scan]⟩
    | error gap =>
      rcases gap with ⟨i,token⟩
      obtain ⟨answer,found⟩ := complete_reference_has_gap snapshot reference formula bound free retain i count token scan complete
      have absent := coverage_gap_absent snapshot formula bound free i token scan
      obtain ⟨updated,observe,rows⟩ := observe_absent_appends snapshot token answer absent
      have extension : snapshot.extend [(token,answer)] = some updated := by simp [CheckedSnapshot.extend,observe]
      have present := snapshot_extend_observed snapshot updated [(token,answer)] extension (token,answer) (by simp)
      have preserves := snapshot_extend_existing snapshot updated [(token,answer)] extension
      have decrease := missing_count_decreases reference.rows snapshot.rows updated.rows token answer found absent present preserves
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le decrease enough))
  | succ fuel ih =>
    cases scan : formula.scanCoverage bound free snapshot.rows with
    | ok count => exact ⟨snapshot,[],by simp [fillCoverage,scan]⟩
    | error gap =>
      rcases gap with ⟨i,token⟩
      obtain ⟨answer,found⟩ := complete_reference_has_gap snapshot reference formula bound free retain i count token scan complete
      have absent := coverage_gap_absent snapshot formula bound free i token scan
      obtain ⟨updated,observe,rows⟩ := observe_absent_appends snapshot token answer absent
      have extension : snapshot.extend [(token,answer)] = some updated := by simp [CheckedSnapshot.extend,observe]
      have present := snapshot_extend_observed snapshot updated [(token,answer)] extension (token,answer) (by simp)
      have preserves := snapshot_extend_existing snapshot updated [(token,answer)] extension
      have decrease := missing_count_decreases reference.rows snapshot.rows updated.rows token answer found absent present preserves
      have nextRetain : RetainsRecords updated.rows reference.rows := by
        rw [rows]
        exact append_retains_reference snapshot.rows reference.rows token answer retain found
      obtain ⟨result,added,ok⟩ := ih updated nextRetain (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le decrease enough))
      exact ⟨result,(token,answer)::added,by simp [fillCoverage,scan,found,observe,ok,Except.map]⟩

/-- The additions contain no duplicate keys or keys from the old snapshot. -/
theorem fill_coverage_distinct {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat)
    (snapshot result : CheckedSnapshot E D) (added : ResponseTable E D)
    (ok : fillCoverage formula bound free reference fuel snapshot = .ok (result,added)) :
    added.Pairwise (fun a b => a.1 ≠ b.1) ∧
      ∀ a ∈ snapshot.rows, ∀ b ∈ added, a.1 ≠ b.1 := by
  have rows := (fill_coverage_sound formula bound free reference fuel snapshot result added ok).1
  have unique := result.unique
  rw [rows,List.pairwise_append] at unique
  exact unique.2

def referenceCompatible {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot reference : CheckedSnapshot E D) : Bool :=
  snapshot.rows.all (fun row => decide (ResponseTable.lookup reference.rows row.1 = some row.2))

theorem reference_compatible_iff {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot reference : CheckedSnapshot E D) :
    referenceCompatible snapshot reference = true ↔ RetainsRecords snapshot.rows reference.rows := by
  constructor
  · intro h token answer old
    have mem := found_row snapshot.rows token answer old
    exact of_decide_eq_true (List.all_eq_true.mp h (token,answer) mem)
  · intro h
    apply List.all_eq_true.mpr
    intro row mem
    have old := of_decide_eq_true (List.all_eq_true.mp snapshot.consistent row mem)
    exact decide_eq_true (h row.1 row.2 old)

def fillFromReference {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    Except (FillFailure E D) (CheckedSnapshot E D × ResponseTable E D) :=
  if referenceCompatible snapshot reference then
    fillCoverage formula bound free reference fuel snapshot
  else .error .incompatible

theorem fill_reference_guaranteed {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (count : Nat)
    (complete : formula.scanCoverage bound free reference.rows = .ok count)
    (fuel : Nat) (snapshot : CheckedSnapshot E D)
    (retain : RetainsRecords snapshot.rows reference.rows)
    (enough : missingRecordCount reference.rows snapshot.rows ≤ fuel) :
    ∃ result added, fillFromReference formula bound free reference fuel snapshot = .ok (result,added) := by
  have compatible := (reference_compatible_iff snapshot reference).mpr retain
  simpa [fillFromReference,compatible] using
    fill_coverage_sufficient formula bound free reference count complete fuel snapshot retain enough

/-- A simple upper budget needs no preliminary count of missing rows. -/
theorem fill_reference_row_bound {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (count : Nat)
    (complete : formula.scanCoverage bound free reference.rows = .ok count)
    (snapshot : CheckedSnapshot E D) (retain : RetainsRecords snapshot.rows reference.rows) :
    ∃ result added, fillFromReference formula bound free reference reference.rows.length snapshot = .ok (result,added) :=
  fill_reference_guaranteed formula bound free reference count complete reference.rows.length snapshot retain
    (List.length_filter_le _ _)

theorem fill_reference_value_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (model : Atom E R F → Option Bool)
    (reference : CheckedSnapshot E D) (fuel : Nat)
    (snapshot result : CheckedSnapshot E D) (added : ResponseTable E D)
    (ok : fillFromReference formula bound free reference fuel snapshot = .ok (result,added)) :
    diagnoseReplayStopped result formula bound free model =
      .ok (formula.eval bound free (ResponseTable.asDomains reference.rows) model) := by
  cases compatible : referenceCompatible snapshot reference with
  | false => simp [fillFromReference,compatible] at ok
  | true =>
    have retain := (reference_compatible_iff snapshot reference).mp compatible
    have inner : fillCoverage formula bound free reference fuel snapshot = .ok (result,added) := by
      simpa [fillFromReference,compatible] using ok
    obtain ⟨rows,_,offered,count,complete⟩ := fill_coverage_sound formula bound free reference fuel snapshot result added inner
    have resultRetain : RetainsRecords result.rows reference.rows := by
      intro token answer known
      have mem := found_row result.rows token answer known
      rw [rows] at mem
      obtain old | new := List.mem_append.mp mem
      · have oldLookup := of_decide_eq_true (List.all_eq_true.mp snapshot.consistent (token,answer) old)
        exact retain token answer oldLookup
      · exact offered (token,answer) new
    let tokens := formula.lookupTrace bound free (ResponseTable.asDomains result.rows)
    have h := scan_tokens_missing result.rows tokens
    dsimp [tokens] at h
    rw [← scan_coverage_exact,complete] at h
    have covered := (first_missing_none_iff result.rows tokens).mp h.symm
    have agrees : AgreesOn tokens (ResponseTable.asDomains result.rows) (ResponseTable.asDomains reference.rows) := by
      intro token mem
      have present := List.all_eq_true.mp covered token mem
      cases found : ResponseTable.lookup result.rows token with
      | none => simp [found] at present
      | some answer =>
        have same := resultRetain token answer found
        rcases token with ⟨key,args⟩
        simp [ResponseTable.asDomains,found,same]
    have same := lookup_eval_snapshot_agreement formula bound free
      (ResponseTable.asDomains result.rows) (ResponseTable.asDomains reference.rows) model agrees
    simp [diagnoseReplayStopped,complete,same.2]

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
  let success := fillFromReference f Fin.elim0 (fun _ => none) target budget start
  let exactBudget := fillFromReference f Fin.elim0 (fun _ => none) target expected.length start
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
    match fillFromReference f Fin.elim0 (fun _ => none) target (expected.length-1) start with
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

private def counts := casesForFill.foldl (fun (copied,added) (ref,old) =>
  (copied + (ref.length-old.length)*forms.length,
   added + ((forms.zipIdx).map (fun (_,i) => (refAdds ref old i).length)).sum)) (0,0)
example : counts = (18144,7128) := by native_decide
#eval counts

private def fillView (x : Except (FillFailure Bool Nat) (Snapshot × Table)) :
    Except (FillFailure Bool Nat) Table :=
  x.map Prod.snd

theorem finite_fill_boundary :
    fillView (fillFromReference (.any rootA leaf) Fin.elim0 (fun _ => none)
      (snapshot []) 1 (snapshot [])) = .error (.unavailable (0,t0)) ∧
    fillView (fillFromReference (.any rootA leaf) Fin.elim0 (fun _ => none)
      (snapshot [(t0,some [])]) 0 (snapshot [])) = .error (.budget (0,t0)) ∧
    fillView (fillFromReference (.any unbound leaf) Fin.elim0 (fun _ => none)
      (snapshot [(t0,some [])]) 1 (snapshot [(t0,none)])) = .error .incompatible ∧
    fillView (fillFromReference (.any rootA leaf) Fin.elim0 (fun _ => none)
      (snapshot [(t0,none)]) 1 (snapshot [])) = .ok [(t0,none)] ∧
    fillView (fillFromReference (.any rootA leaf) Fin.elim0 (fun _ => none)
      (snapshot [(t0,some [])]) 1 (snapshot [])) = .ok [(t0,some [])] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Laiu.OriginQuantification.Dependent
