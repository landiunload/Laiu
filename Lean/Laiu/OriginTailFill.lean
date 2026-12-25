import Laiu.OriginAbsentFill

/-! ORIGIN-33: accumulate the added rows in reverse order, then reverse once
on successful completion. Refusal discards the accumulator. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
universe u v w z d

def fillTraceAtTail {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (reference : CheckedSnapshot E D) :
    List (RequestToken E D) → Nat → Nat → CheckedSnapshot E D →
    ResponseTable E D → Except (FillFailure E D) (CheckedSnapshot E D × ResponseTable E D)
  | [], _, _, snapshot, added => .ok (snapshot,added.reverse)
  | token :: rest, index, fuel, snapshot, added =>
    match absent : ResponseTable.lookup snapshot.rows token with
    | some _ => fillTraceAtTail reference rest (index+1) fuel snapshot added
    | none =>
      match fuel with
      | 0 => .error (.budget (index,token))
      | fuel+1 =>
        match ResponseTable.lookup reference.rows token with
        | none => .error (.unavailable (index,token))
        | some answer =>
          fillTraceAtTail reference rest (index+1) fuel
            (snapshot.appendAbsent token answer absent) ((token,answer)::added)

private theorem prepend_map {E : Type u} {D : Type d}
    [DecidableEq E] [DecidableEq D]
    (result : Except (FillFailure E D) (CheckedSnapshot E D × ResponseTable E D))
    (added : ResponseTable E D) (row : RequestToken E D × Option (List E)) :
    result.map (fun x => (x.1,(row::added).reverse ++ x.2)) =
      (result.map (fun x => (x.1,row::x.2))).map (fun x => (x.1,added.reverse ++ x.2)) := by
  cases result <;> simp [Except.map,List.reverse_cons,List.append_assoc]

theorem fill_trace_tail_accumulator {E : Type u} {D : Type d}
    [DecidableEq E] [DecidableEq D] (reference : CheckedSnapshot E D)
    (tokens : List (RequestToken E D)) (index fuel : Nat)
    (snapshot : CheckedSnapshot E D) (added : ResponseTable E D) :
    fillTraceAtTail reference tokens index fuel snapshot added =
      (fillTraceAtAbsent reference tokens index fuel snapshot).map
        (fun x => (x.1,added.reverse ++ x.2)) := by
  induction tokens generalizing index fuel snapshot added with
  | nil => simp [fillTraceAtTail,fillTraceAtAbsent,Except.map]
  | cons token rest ih =>
    cases absent : ResponseTable.lookup snapshot.rows token with
    | some answer =>
      simp only [fillTraceAtTail,fillTraceAtAbsent]
      split <;> split <;> simp_all
    | none =>
      cases fuel with
      | zero =>
        simp only [fillTraceAtTail,fillTraceAtAbsent]
        split <;> split <;> simp_all [Except.map]
      | succ fuel =>
        cases found : ResponseTable.lookup reference.rows token with
        | none =>
          simp only [fillTraceAtTail,fillTraceAtAbsent,found]
          split <;> split <;> simp_all [Except.map]
        | some answer =>
          simp only [fillTraceAtTail,fillTraceAtAbsent,found]
          split <;> split <;> simp_all
          exact (by simpa [List.reverse_cons,List.append_assoc] using
            (prepend_map (fillTraceAtAbsent reference rest (index+1) fuel
              (snapshot.appendAbsent token answer (by assumption))) added (token,answer)))

theorem fill_trace_tail_exact {E : Type u} {D : Type d}
    [DecidableEq E] [DecidableEq D] (reference : CheckedSnapshot E D)
    (tokens : List (RequestToken E D)) (index fuel : Nat)
    (snapshot : CheckedSnapshot E D) :
    fillTraceAtTail reference tokens index fuel snapshot [] =
      fillTraceAtAbsent reference tokens index fuel snapshot := by
  rw [fill_trace_tail_accumulator]
  cases fillTraceAtAbsent reference tokens index fuel snapshot <;> simp [Except.map]

def fillFromReferenceTail {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    Except (FillFailure E D) (CheckedSnapshot E D × ResponseTable E D) :=
  if referenceCompatible snapshot reference then
    fillTraceAtTail reference (formula.lookupTrace bound free (ResponseTable.asDomains reference.rows))
      0 fuel snapshot []
  else .error .incompatible

theorem fill_reference_tail_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (reference : CheckedSnapshot E D) (fuel : Nat) (snapshot : CheckedSnapshot E D) :
    fillFromReferenceTail formula bound free reference fuel snapshot =
      fillFromReferenceTrace formula bound free reference fuel snapshot := by
  simp [fillFromReferenceTail,fillFromReferenceTraceAbsent,←fill_reference_trace_absent_exact,
    fill_trace_tail_exact]

end Laiu.OriginQuantification.Dependent
