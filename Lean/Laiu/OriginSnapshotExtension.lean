import Laiu.OriginFusedCompaction

/-! ORIGIN-24: extend a previously validated immutable response snapshot
without rechecking its complete history. Proof fields enforce consistency
and unique full tokens; they say nothing about external provenance. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

structure CheckedSnapshot (E : Type u) (D : Type d) [DecidableEq E] [DecidableEq D] where
  rows : ResponseTable E D
  consistent : ResponseTable.consistent rows = true
  unique : rows.Pairwise (fun a b => a.1 ≠ b.1)

private def snapshotOfResult {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (source rows : ResponseTable E D) (h : checkedCompact source = some rows) :
    CheckedSnapshot E D :=
  ⟨rows, (checked_compact_properties source rows h).1, (checked_compact_properties source rows h).2.1⟩

def CheckedSnapshot.fromRaw {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) : Option (CheckedSnapshot E D) :=
  match h : fusedCompact table with
  | none => none
  | some rows => some (snapshotOfResult table rows ((fused_compact_exact table).symm.trans h))

theorem snapshot_from_raw_rows {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) :
    (CheckedSnapshot.fromRaw table).map CheckedSnapshot.rows = checkedCompact table := by
  unfold CheckedSnapshot.fromRaw
  split
  · rename_i h
    exact h.symm.trans (fused_compact_exact table)
  · rename_i rows h
    exact h.symm.trans (fused_compact_exact table)

theorem snapshot_fixed {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) :
    checkedCompact snapshot.rows = some snapshot.rows :=
  checked_compact_of_unique snapshot.rows snapshot.consistent snapshot.unique

/-- An equal observed answer is a no-op, a conflicting answer is refusal,
    and an absent record is appended. In particular observed unknown
    cannot be replaced by known empty or vice versa. -/
def CheckedSnapshot.observe {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) (entry : RequestToken E D × Option (List E)) :
    Option (CheckedSnapshot E D) :=
  match h : ResponseTable.lookup snapshot.rows entry.1 with
  | none =>
      some (snapshotOfResult (snapshot.rows ++ [entry]) (snapshot.rows ++ [entry]) (by
        rw [checked_compact_snoc, snapshot_fixed, Option.bind_some, h]))
  | some answer => if answer = entry.2 then some snapshot else none

theorem snapshot_observe_rows {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) (entry : RequestToken E D × Option (List E)) :
    (snapshot.observe entry).map CheckedSnapshot.rows = checkedCompact (snapshot.rows ++ [entry]) := by
  rw [checked_compact_snoc, snapshot_fixed, Option.bind_some]
  unfold CheckedSnapshot.observe
  split
  · rename_i h
    change some (snapshot.rows ++ [entry]) = _
    rw [h]
  · rename_i answer h
    rw [h]
    by_cases same : answer = entry.2 <;> simp [same]

def CheckedSnapshot.extend {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) : ResponseTable E D → Option (CheckedSnapshot E D)
  | [] => some snapshot
  | entry :: rest => (snapshot.observe entry).bind (fun updated => updated.extend rest)

theorem snapshot_extend_rows {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) (observations : ResponseTable E D) :
    (snapshot.extend observations).map CheckedSnapshot.rows =
      checkedCompact (snapshot.rows ++ observations) := by
  induction observations generalizing snapshot with
  | nil => simp [CheckedSnapshot.extend, snapshot_fixed]
  | cons entry rest ih =>
    have appended : snapshot.rows ++ entry :: rest = (snapshot.rows ++ [entry]) ++ rest := by
      simp [List.append_assoc]
    rw [appended]
    simp only [CheckedSnapshot.extend]
    cases h : snapshot.observe entry with
    | none =>
      have refused := snapshot_observe_rows snapshot entry
      rw [h] at refused
      exact (checked_compact_append_rejected _ rest refused.symm).symm
    | some updated =>
      have accepted := snapshot_observe_rows snapshot entry
      rw [h] at accepted
      have same : checkedCompact updated.rows = checkedCompact (snapshot.rows ++ [entry]) := by
        simpa [snapshot_fixed] using accepted
      exact (ih updated).trans (checked_compact_append_congr _ _ rest same)

theorem checked_compact_prepend_congr {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (first second pre : ResponseTable E D)
    (same : checkedCompact first = checkedCompact second) :
    checkedCompact (pre ++ first) = checkedCompact (pre ++ second) := by
  induction pre with
  | nil => exact same
  | cons entry rest ih =>
    simp only [List.cons_append, checked_compact_cons, ih]

/-- Merge two previously validated snapshots, preserving first appearance
    in the left history and refusing contradictions before returning a
    replacement. Neither input is mutated. -/
def CheckedSnapshot.merge {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (left right : CheckedSnapshot E D) : Option (CheckedSnapshot E D) :=
  left.extend right.rows

theorem snapshot_merge_histories {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (left right : ResponseTable E D) (a b : CheckedSnapshot E D)
    (ha : CheckedSnapshot.fromRaw left = some a) (hb : CheckedSnapshot.fromRaw right = some b) :
    (a.merge b).map CheckedSnapshot.rows = fusedCompact (left ++ right) := by
  have la := snapshot_from_raw_rows left
  have rb := snapshot_from_raw_rows right
  rw [ha] at la
  rw [hb] at rb
  have leftEq : checkedCompact a.rows = checkedCompact left := by
    simpa [snapshot_fixed] using la
  have rightEq : checkedCompact b.rows = checkedCompact right := by
    simpa [snapshot_fixed] using rb
  rw [CheckedSnapshot.merge, snapshot_extend_rows, fused_compact_exact]
  exact (checked_compact_append_congr _ _ b.rows leftEq).trans
    (checked_compact_prepend_congr _ _ left rightEq)

private theorem lookup_append_known {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table rest : ResponseTable E D) (token : RequestToken E D) (answer : Option (List E))
    (known : ResponseTable.lookup table token = some answer) :
    ResponseTable.lookup (table ++ rest) token = some answer := by
  induction table with
  | nil => simp [ResponseTable.lookup] at known
  | cons entry tail ih =>
    rcases entry with ⟨key,value⟩
    by_cases same : key = token
    · simpa [ResponseTable.lookup, same] using known
    · simp [ResponseTable.lookup, same] at known ⊢
      exact ih known

theorem snapshot_extend_existing {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot updated : CheckedSnapshot E D) (observations : ResponseTable E D)
    (h : snapshot.extend observations = some updated) (token : RequestToken E D)
    (answer : Option (List E)) (known : ResponseTable.lookup snapshot.rows token = some answer) :
    ResponseTable.lookup updated.rows token = some answer := by
  have exactRows := snapshot_extend_rows snapshot observations
  rw [h] at exactRows
  have accepted : checkedCompact (snapshot.rows ++ observations) = some updated.rows := exactRows.symm
  rw [(checked_compact_properties _ _ accepted).2.2.2.1]
  exact lookup_append_known snapshot.rows observations token answer known

theorem snapshot_extend_observed {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot updated : CheckedSnapshot E D) (observations : ResponseTable E D)
    (h : snapshot.extend observations = some updated) (entry : RequestToken E D × Option (List E))
    (mem : entry ∈ observations) :
    ResponseTable.lookup updated.rows entry.1 = some entry.2 := by
  have exactRows := snapshot_extend_rows snapshot observations
  rw [h] at exactRows
  have accepted : checkedCompact (snapshot.rows ++ observations) = some updated.rows := exactRows.symm
  have valid := checked_compact_accepted (snapshot.rows ++ observations)
  rw [accepted] at valid
  rw [(checked_compact_properties _ _ accepted).2.2.2.1]
  exact of_decide_eq_true (List.all_eq_true.mp valid.symm entry (List.mem_append.mpr (Or.inr mem)))

theorem snapshot_conflict_refused {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) (observations : ResponseTable E D)
    (token : RequestToken E D) (old new : Option (List E))
    (known : ResponseTable.lookup snapshot.rows token = some old) (mem : (token,new) ∈ observations)
    (different : old ≠ new) : snapshot.extend observations = none := by
  cases h : snapshot.extend observations with
  | none => rfl
  | some updated =>
    have before := snapshot_extend_existing snapshot updated observations h token old known
    have after := snapshot_extend_observed snapshot updated observations h (token,new) mem
    exact False.elim (different (Option.some.inj (before.symm.trans after)))

/-- Accepted replay can be reused after a compatible extension: there is
    no change in any visited answer, so no additional dependency becomes
    necessary for that formula. No completeness claim for other formulas. -/
theorem snapshot_replay_preserved {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (snapshot updated : CheckedSnapshot E D) (observations : ResponseTable E D)
    (h : snapshot.extend observations = some updated)
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (model : Atom E R F → Option Bool) (value : Option Bool)
    (accepted : checkedReplay formula bound free snapshot.rows model = some value) :
    checkedReplay formula bound free updated.rows model = some value := by
  have conditions := (checked_replay_acceptance formula bound free snapshot.rows model value).mp accepted
  have retained (token : RequestToken E D)
      (mem : token ∈ formula.lookupTrace bound free (ResponseTable.asDomains snapshot.rows)) :
      ResponseTable.lookup updated.rows token = ResponseTable.lookup snapshot.rows token := by
    have present := List.all_eq_true.mp conditions.2.1 token mem
    cases found : ResponseTable.lookup snapshot.rows token with
    | none => simp [found] at present
    | some answer => exact snapshot_extend_existing snapshot updated observations h token answer found
  have agreement : AgreesOn (formula.lookupTrace bound free (ResponseTable.asDomains snapshot.rows))
      (ResponseTable.asDomains snapshot.rows) (ResponseTable.asDomains updated.rows) := by
    intro token mem
    rcases token with ⟨key,args⟩
    simp [ResponseTable.asDomains, retained (key,args) mem]
  have same := lookup_eval_snapshot_agreement formula bound free _ _ model agreement
  apply (checked_replay_acceptance formula bound free updated.rows model value).mpr
  refine ⟨updated.consistent, ?_, same.2.symm.trans conditions.2.2⟩
  rw [← same.1]
  apply List.all_eq_true.mpr
  intro token mem
  rw [retained token mem]
  exact List.all_eq_true.mp conditions.2.1 token mem

/-- Count only comparisons of complete keys for new observations,
    including an observation that causes failure. No old history scan. -/
def snapshotExtensionComparisons {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (snapshot : CheckedSnapshot E D) : ResponseTable E D → Nat
  | [] => 0
  | entry :: rest =>
    let charge := ResponseTable.lookupComparisons snapshot.rows entry.1
    match snapshot.observe entry with
    | none => charge
    | some updated => charge + snapshotExtensionComparisons updated rest


private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev Token := RequestToken Bool Nat
private abbrev Table := ResponseTable Bool Nat
private abbrev Snapshot := CheckedSnapshot Bool Nat
private abbrev Entry := Token × Option (List Bool)

private def t0 : Token := (0, [false,true])
private def t1 : Token := (0, [true,false])
private def t2 : Token := (1, [false])
private def answers : List (Option (List Bool)) := [none, some [], some [false,true,false]]
private def keys := [t0,t1,t2]
private def entries : Table := keys.flatMap (fun key => answers.map (fun answer => (key,answer)))

-- Independent stable forward scan and pairwise reference, not the proof-
-- carrying constructor, extension or prior compaction implementation.
private def refLookup (table : Table) (token : Token) : Option (Option (List Bool)) :=
  (table.find? (fun entry => entry.1 == token)).map Prod.snd
private def refConsistent (table : Table) : Bool :=
  table.all (fun a => table.all (fun b => a.1 != b.1 || a.2 == b.2))
private def refUnique (table : Table) : Table :=
  table.foldl (fun acc entry => if acc.any (fun old => old.1 == entry.1) then acc else acc ++ [entry]) []
private def refCompact (table : Table) : Option Table :=
  if refConsistent table then some (refUnique table) else none
private def refComparisons (table : Table) (token : Token) : Nat :=
  match (table.map Prod.fst).idxOf? token with
  | none => table.length
  | some i => i + 1
private def refExtend (table : Table) : Table → Option Table × Nat
  | [] => (some table, 0)
  | entry :: rest =>
    let charge := refComparisons table entry.1
    match refLookup table entry.1 with
    | none =>
      let (next,cost) := refExtend (table ++ [entry]) rest
      (next,charge + cost)
    | some answer =>
      if answer == entry.2 then
        let (next,cost) := refExtend table rest
        (next,charge + cost)
      else (none,charge)

/-- Independent reference cost of the old right-to-left fused rebuild. -/
private def refFused (table : Table) : Option Table × Nat :=
  match table with
  | [] => (some [],0)
  | entry :: rest =>
    let (prior,cost) := refFused rest
    match prior with
    | none => (none,cost)
    | some compact =>
      let charge := refComparisons compact entry.1
      let result := match refLookup compact entry.1 with
        | none => some (entry :: compact)
        | some answer => if answer == entry.2 then some (refUnique (entry :: compact)) else none
      (result,cost + charge)

private def atom {n : Nat} (arg : Argument Bool (Sum (Fin n) Nat)) : Fm n :=
  .claim ⟨⟨⟨0, 1⟩, [arg], 0, rfl⟩, false⟩
private def model (mode : Bool) (a : Atom Bool Nat Nat) : Option Bool :=
  if mode then a.arguments.head? else none
private def rootA : Domain Bool (Sum (Fin 0) Nat) Nat := .request 0 [.entity false, .entity true]
private def rootB : Domain Bool (Sum (Fin 0) Nat) Nat := .request 0 [.entity true, .entity false]
private def body : Fm 1 := atom (.variable (.inl 0))
private def nested : Fm 1 := .every (.request 1 [.variable (.inl 0)]) (atom (.variable (.inl 0)))
private def form (tag : Nat) : Fm 0 :=
  match tag with
  | 0 => .any rootA body
  | 1 => .every rootB body
  | _ => .any rootA nested
private def run (formula : Fm 0) (table : Table) (mode : Bool) : Option (Option Bool) :=
  checkedReplay formula Fin.elim0 (fun _ => none) table (model mode)

private def test (history incoming : Table) : Bool :=
  let expected := refCompact (history ++ incoming)
  let original := CheckedSnapshot.fromRaw history
  let extended := original.bind (fun snapshot => snapshot.extend incoming)
  let merged := original.bind (fun a => (CheckedSnapshot.fromRaw incoming).bind (fun b => a.merge b))
  original.map CheckedSnapshot.rows == refCompact history &&
  extended.map CheckedSnapshot.rows == expected &&
  merged.map CheckedSnapshot.rows == expected &&
  (match original with
    | none => expected.isNone
    | some snapshot =>
      let (refResult,refCost) := refExtend snapshot.rows incoming
      refResult == expected &&
      snapshotExtensionComparisons snapshot incoming == refCost &&
      match extended with
      | none => expected.isNone
      | some updated =>
        keys.all (fun token =>
          match refLookup snapshot.rows token with
          | none => true
          | some answer => ResponseTable.lookup updated.rows token == some answer) &&
        incoming.all (fun entry => ResponseTable.lookup updated.rows entry.1 == some entry.2) &&
        [0,1,2].all (fun tag => [false,true].all (fun mode =>
          match run (form tag) snapshot.rows mode with
          | none => true
          | some value => run (form tag) updated.rows mode == some value)))

private def tables : Nat → List Table
  | 0 => [[]]
  | n+1 => entries.flatMap (fun entry => (tables n).map (fun rest => entry :: rest))
private def matrix := [0,1,2].flatMap tables
example : matrix.length = 91 := by native_decide
example : matrix.all (fun history => matrix.all (test history)) = true := by native_decide

private def longHistory : Table := [(t0,some [false,true,false]),(t2,none),(t0,some [false,true,false]),(t1,some [])]
example : test longHistory [(t2,none),(t1,some [])] = true := by decide
example : test longHistory [(t2,some [])] = true := by decide
example : test longHistory [(t0,some [true,false,false])] = true := by decide
example : test [(t0,some [false])] [(t2,some [true])] = true := by decide

private def fixtureFormula (repeats : Nat) (ex : Bool) : Fm 0 :=
  let domain : Domain Bool (Sum (Fin 1) Nat) Nat := .request 0 [.variable (.inl 0)]
  let l : Fm 2 := .any (.request 1 [.variable (.inl 0), .variable (.inl 1)]) (atom (.variable (.inl 0)))
  let r : Fm 2 := .any (.request 2 [.variable (.inl 1), .variable (.inl 0)]) (atom (.variable (.inl 0)))
  .every (.fixed (List.replicate repeats false ++ [true])) (separatePair ex domain domain l r)
private def fixtureResolver (answer : Option (List Bool)) : Domains Bool Nat := fun key args =>
  if key = 0 then answer else if key = 1 then some args else none
private def trace (formula : Fm 0) (domains : Domains Bool Nat) : List Token :=
  formula.lookupTrace Fin.elim0 (fun _ => none) domains

-- Established accepted prefix is a sunk cost. Compare full history
-- rebuild, rebuild from the unique prefix, and only new observations.
private def benchmark (repeats : Nat) (ex : Bool) (answer : Option (List Bool)) :
    Nat × Nat × Nat × Nat × Nat × Bool :=
  let f := fixtureFormula repeats ex
  let src := fixtureResolver answer
  let table := captureResponses (trace f src) src
  let portion := table.length / 2
  let history := table.take portion
  let incoming := table.drop portion
  match CheckedSnapshot.fromRaw history with
  | none => (0,0,0,0,0,false)
  | some prior =>
    let extended := prior.extend incoming
    let rebuildFull := fusedPreparationComparisons table
    let rebuildCompact := fusedPreparationComparisons (prior.rows ++ incoming)
    let incremental := snapshotExtensionComparisons prior incoming
    (history.length, incoming.length, rebuildFull, rebuildCompact, incremental,
      extended.map CheckedSnapshot.rows == refCompact table &&
      rebuildFull == (refFused table).2 &&
      rebuildCompact == (refFused (prior.rows ++ incoming)).2 &&
      incremental == (refExtend prior.rows incoming).2)

private def samples :=
  [1,2,4,8].flatMap (fun repeats => [false,true].flatMap (fun ex =>
    [none,some [],some [false,true,false],some [true,false]].map (benchmark repeats ex)))
example : samples.length = 32 := by native_decide
example : samples.all (fun r => r.2.2.2.2.2) = true := by native_decide
example : (samples.map Prod.fst).sum = 342 := by native_decide
example : (samples.map (fun r => r.2.1)).sum = 342 := by native_decide
example : (samples.map (fun r => r.2.2.1)).sum = 2204 := by native_decide
example : (samples.map (fun r => r.2.2.2.1)).sum = 1456 := by native_decide
example : (samples.map (fun r => r.2.2.2.2.1)).sum = 1324 := by native_decide

private def uniqueTable (n : Nat) : Table := (List.range n).map (fun key => ((key, []), some []))
private def established : Snapshot := (CheckedSnapshot.fromRaw (uniqueTable 16)).getD ⟨[],rfl,.nil⟩

example : snapshotExtensionComparisons established [((16,[]),some [])] = 16 ∧
    fusedPreparationComparisons (established.rows ++ [((16,[]),some [])]) = 136 := by decide

/-- Extending many equal observations of the last key repeatedly scans a
    long prefix whereas right-to-left rebuild finds that key immediately. -/
theorem extension_can_cost_more :
    snapshotExtensionComparisons established (List.replicate 32 ((15,[]),some [])) = 512 ∧
    fusedPreparationComparisons (established.rows ++ List.replicate 32 ((15,[]),some [])) = 152 := by decide

private def oldPartial : Snapshot := (CheckedSnapshot.fromRaw [(t0,some [false])]).getD ⟨[],rfl,.nil⟩
/-- Additional valid observations can enable a previously refused replay.
    Only previously accepted replays are guaranteed to remain unchanged. -/
theorem extension_can_complete_replay :
    run (form 2) oldPartial.rows true = none ∧
    ((oldPartial.extend [(t2,some [true])]).map (fun next => run (form 2) next.rows true)) =
      some (some (some true)) := by decide

end Laiu.OriginQuantification.Dependent
