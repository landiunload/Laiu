import Laiu.OriginReportedKnowledge

/-! Compare the exact ordered evidence history of one supplied origin pair.
This is not a comparison of accepted semantic states, support sets, or
authenticated event identity. The same label can occur more than once,
with different keys, unknown values, incompatible values, or repeats. -/
namespace Laiu.OriginQuantification.Dependent
universe s i k u

private def reportPayloadAt {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] (origin : S × I) (report : FactReport S I K A) :
    Option (K × Option A) :=
  if report.source == origin.1 && report.event == origin.2 then
    some (report.key,report.value)
  else none

/-- All occurrences at this supplied pair, in reported order, including
unknown values and duplicates. No selection policy is applied. -/
def originHistoryPayloads {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] (origin : S × I)
    (reports : List (FactReport S I K A)) : List (K × Option A) :=
  reports.filterMap (reportPayloadAt origin)

theorem origin_history_payloads_exact {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] (origin : S × I)
    (reports : List (FactReport S I K A)) (payload : K × Option A) :
    payload ∈ originHistoryPayloads origin reports ↔
      ∃ r ∈ reports, r.source = origin.1 ∧ r.event = origin.2 ∧
        (r.key,r.value) = payload := by
  simp only [originHistoryPayloads,List.mem_filterMap,reportPayloadAt]
  constructor
  · rintro ⟨r,mem,eq⟩
    by_cases h : (r.source == origin.1 && r.event == origin.2) = true
    · have pair : r.source = origin.1 ∧ r.event = origin.2 := by simpa using h
      exact ⟨r,mem,pair.1,pair.2,by simpa [h] using eq⟩
    · simp [h] at eq
  · rintro ⟨r,mem,source,event,eq⟩
    exact ⟨r,mem,by simp [source,event,eq]⟩

/-- A position in the pair's filtered occurrence sequence, not a global
report index or a claim that two physical reporting events are identical.
Outer none is an absent occurrence. Some (key,none) is a present report
whose value is unknown. The first mismatch may be due to insertion,
deletion, reordering or a changed payload, not necessarily replacement. -/
structure OriginHistoryMismatch (K : Type k) (A : Type u) where
  index : Nat
  before : Option (K × Option A)
  after : Option (K × Option A)
  deriving DecidableEq, Repr

private def firstPayloadMismatchFrom {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (index : Nat) :
    List (K × Option A) → List (K × Option A) → Option (OriginHistoryMismatch K A)
  | [],[] => none
  | [],y::_ => some ⟨index,none,some y⟩
  | x::_,[] => some ⟨index,some x,none⟩
  | x::xs,y::ys =>
    if x == y then firstPayloadMismatchFrom (index+1) xs ys
    else some ⟨index,some x,some y⟩

/-- Compare two already materialized ordered payload sequences. -/
def firstHistoryPayloadChange {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (before after : List (K × Option A)) :
    Option (OriginHistoryMismatch K A) :=
  firstPayloadMismatchFrom 0 before after

private def compareHistoryStreamFrom {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (origin : S × I) (index : Nat) (old : List (K × Option A)) :
    List (FactReport S I K A) → Option (OriginHistoryMismatch K A)
  | [] => firstPayloadMismatchFrom index old []
  | r::rest =>
    match reportPayloadAt origin r with
    | none => compareHistoryStreamFrom origin index old rest
    | some y =>
      match old with
      | [] => some ⟨index,none,some y⟩
      | x::xs =>
        if x == y then compareHistoryStreamFrom origin (index+1) xs rest
        else some ⟨index,some x,some y⟩

/-- Report the first changed pair-local occurrence between two raw histories.
Materialize the previous pair's sequence once, then stream the revised
history. Stop immediately at the first mismatch; do not materialize the
revised tail. This does not certify projection equivalence or causal identity. -/
def firstOriginHistoryChange {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (origin : S × I) (before after : List (FactReport S I K A)) :
    Option (OriginHistoryMismatch K A) :=
  compareHistoryStreamFrom origin 0 (originHistoryPayloads origin before) after

private theorem compare_history_stream_exact {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (origin : S × I) (index : Nat) (old : List (K × Option A))
    (after : List (FactReport S I K A)) :
    compareHistoryStreamFrom origin index old after =
      firstPayloadMismatchFrom index old (originHistoryPayloads origin after) := by
  induction after generalizing index old with
  | nil => rfl
  | cons r rest ih =>
    cases h : reportPayloadAt origin r with
    | none => simpa [compareHistoryStreamFrom,originHistoryPayloads,h] using ih index old
    | some payload =>
      cases old with
      | nil => simp [compareHistoryStreamFrom,originHistoryPayloads,h,firstPayloadMismatchFrom]
      | cons x xs =>
        by_cases eq : x = payload
        · simpa [compareHistoryStreamFrom,originHistoryPayloads,h,firstPayloadMismatchFrom,eq] using
            ih (index+1) xs
        · simp [compareHistoryStreamFrom,originHistoryPayloads,h,firstPayloadMismatchFrom,eq]

theorem origin_history_change_exact {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (origin : S × I) (before after : List (FactReport S I K A)) :
    firstOriginHistoryChange origin before after =
      firstHistoryPayloadChange (originHistoryPayloads origin before) (originHistoryPayloads origin after) :=
  compare_history_stream_exact origin 0 _ after

private theorem first_payload_mismatch_none_iff {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (index : Nat) (before after : List (K × Option A)) :
    firstPayloadMismatchFrom index before after = none ↔ before = after := by
  induction before generalizing index after with
  | nil => cases after <;> simp [firstPayloadMismatchFrom]
  | cons x xs ih =>
    cases after with
    | nil => simp [firstPayloadMismatchFrom]
    | cons y ys =>
      by_cases eq : x = y <;> simp [firstPayloadMismatchFrom,eq,ih]

theorem origin_history_change_none_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (origin : S × I) (before after : List (FactReport S I K A)) :
    firstOriginHistoryChange origin before after = none ↔
      originHistoryPayloads origin before = originHistoryPayloads origin after := by
  rw [origin_history_change_exact,firstHistoryPayloadChange,first_payload_mismatch_none_iff]

private theorem first_payload_mismatch_sound {K : Type k} {A : Type u}
    [DecidableEq K] [DecidableEq A] (index : Nat) (before after : List (K × Option A))
    (change : OriginHistoryMismatch K A)
    (found : firstPayloadMismatchFrom index before after = some change) :
    ∃ offset : Nat, change.index = index + offset ∧
      before[offset]? = change.before ∧ after[offset]? = change.after ∧
      change.before ≠ change.after ∧
      ∀ j < offset, before[j]? = after[j]? := by
  induction before generalizing index after change with
  | nil =>
    cases after with
    | nil => simp [firstPayloadMismatchFrom] at found
    | cons y ys =>
      simp only [firstPayloadMismatchFrom,Option.some.injEq] at found
      subst change
      refine ⟨0,by simp,by simp,by simp,by simp,?_⟩
      intro j hj
      omega
  | cons x xs ih =>
    cases after with
    | nil =>
      simp only [firstPayloadMismatchFrom,Option.some.injEq] at found
      subst change
      refine ⟨0,by simp,by simp,by simp,by simp,?_⟩
      intro j hj
      omega
    | cons y ys =>
      by_cases eq : x = y
      · subst y
        simp [firstPayloadMismatchFrom] at found
        obtain ⟨i,idx,oldAt,newAt,diff,prior⟩ := ih (index+1) ys change found
        refine ⟨i+1,by omega,by simpa using oldAt,by simpa using newAt,diff,?_⟩
        intro j hj
        cases j with
        | zero => rfl
        | succ j =>
          simpa using prior j (by omega)
      · simp only [firstPayloadMismatchFrom,beq_iff_eq,eq,ite_false,Option.some.injEq] at found
        subst change
        refine ⟨0,by simp,by simp,by simp,by simpa using eq,?_⟩
        intro j hj
        omega

/-- Returned position is the first unequal optional occurrence in the
filtered pair-local sequences, including a possible missing occurrence. -/
theorem origin_history_change_sound {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (origin : S × I) (before after : List (FactReport S I K A))
    (change : OriginHistoryMismatch K A)
    (found : firstOriginHistoryChange origin before after = some change) :
    (originHistoryPayloads origin before)[change.index]? = change.before ∧
    (originHistoryPayloads origin after)[change.index]? = change.after ∧
    change.before ≠ change.after ∧
    ∀ j < change.index,
      (originHistoryPayloads origin before)[j]? = (originHistoryPayloads origin after)[j]? := by
  rw [origin_history_change_exact,firstHistoryPayloadChange] at found
  obtain ⟨offset,idx,oldAt,newAt,diff,prior⟩ := first_payload_mismatch_sound 0 _ _ change found
  have eq : change.index = offset := by simpa using idx
  simpa [eq] using And.intro oldAt (And.intro newAt (And.intro diff prior))

/-- The selected support of this supplied label factors into actual
known-payload occurrence and selection; even a present unknown value is
not support for any known value. -/
theorem origin_history_support_iff {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (approve : S → I → Bool) (origin : S × I)
    (reports : List (FactReport S I K A)) (key : K) (value : A) :
    origin ∈ supportingOrigins approve reports key value ↔
      approve origin.1 origin.2 = true ∧ (key,some value) ∈ originHistoryPayloads origin reports := by
  rw [supporting_origins_exact,origin_history_payloads_exact]
  constructor
  · rintro ⟨r,mem,accepted,k,v,rfl⟩
    exact ⟨accepted,r,mem,rfl,rfl,by simp [k,v]⟩
  · rintro ⟨accepted,r,mem,source,event,payload⟩
    have eq : origin = (r.source,r.event) := Prod.ext source.symm event.symm
    exact ⟨r,mem,by simpa [eq] using accepted,congrArg Prod.fst payload,
      congrArg Prod.snd payload,eq⟩

/-- An unchanged local history preserves all known-payload support at this
label under the same policy. Other labels and the global projection may
nevertheless change, including acceptance and first conflict. -/
theorem unchanged_origin_history_preserves_support {S : Type s} {I : Type i} {K : Type k} {A : Type u}
    [DecidableEq S] [DecidableEq I] [DecidableEq K] [DecidableEq A]
    (approve : S → I → Bool) (origin : S × I)
    (before after : List (FactReport S I K A))
    (unchanged : firstOriginHistoryChange origin before after = none)
    (key : K) (value : A) :
    origin ∈ supportingOrigins approve before key value ↔
      origin ∈ supportingOrigins approve after key value := by
  rw [origin_history_support_iff,origin_history_support_iff,
    (origin_history_change_none_iff origin before after).1 unchanged]

private abbrev TestReport := FactReport Nat Nat Nat Nat
private def historyReportChoices : List TestReport :=
  [0,1].flatMap fun s => [0,1].flatMap fun i =>
    [0,1].flatMap fun k => [none,some 0,some 1].map fun v => ⟨s,i,k,v⟩

private def historyCheck (origin : Nat × Nat) (before after : List TestReport) : Bool :=
  let old := originHistoryPayloads origin before
  let new := originHistoryPayloads origin after
  -- Independent indexed reference, not the recursive materialized comparator.
  let expected := ((List.range (max old.length new.length)).find? fun i => old[i]? != new[i]?).map
    fun i => (⟨i,old[i]?,new[i]?⟩ : OriginHistoryMismatch Nat Nat)
  decide (firstOriginHistoryChange origin before after = expected)

#guard historyReportChoices.all (fun a => historyReportChoices.all (fun b =>
  historyReportChoices.all (fun c =>
    [(0,0),(0,1),(1,0),(1,1)].all fun origin =>
      historyCheck origin [a,b] [b,c] && historyCheck origin [a,b,c] [a,c] &&
      historyCheck origin [a] [b,c])))

-- Same support label and accepted fact but an extra repeated occurrence.
#guard
  let r : TestReport := ⟨0,1,0,some 7⟩
  decide (firstOriginHistoryChange (0,1) [r] [r,r] =
    some (⟨1,none,some (0,some 7)⟩ : OriginHistoryMismatch Nat Nat)) &&
  supportingOrigins (fun _ _ => true) [r] 0 7 ==
    supportingOrigins (fun _ _ => true) [r,r] 0 7 &&
  (match projectReports (fun _ _ => true) [r],projectReports (fun _ _ => true) [r,r] with
    | .ok old,.ok new => old.read 0 == some 7 && new.read 0 == some 7
    | _,_ => false)

-- Absent occurrence differs from present unknown, and full keys matter.
#guard
  let unknown : TestReport := ⟨0,1,0,none⟩
  let changedKey : TestReport := ⟨0,1,1,none⟩
  decide (firstOriginHistoryChange (0,1) [] [unknown] =
    some (⟨0,none,some (0,none)⟩ : OriginHistoryMismatch Nat Nat)) &&
  decide (firstOriginHistoryChange (0,1) [unknown] [changedKey] =
    some (⟨0,some (0,none),some (1,none)⟩ : OriginHistoryMismatch Nat Nat))

-- Other labels may change, with no change in this pair's occurrence stream.
#guard
  let r : TestReport := ⟨0,1,0,some 7⟩
  let another : TestReport := ⟨0,2,0,some 8⟩
  decide (firstOriginHistoryChange (0,1) [another,r] [r] = none) &&
  (match projectReports (fun _ _ => true) [another,r],projectReports (fun _ _ => true) [r] with
    | .error 0,.ok new => new.read 0 == some 7
    | _,_ => false)

end Laiu.OriginQuantification.Dependent
