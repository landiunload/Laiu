import Laiu.OriginTableCompaction

/-! ORIGIN-23: combine contradiction checking and stable compaction.
Scan the already validated unique suffix once for the current full key.
Move the earliest observation to the front, rejecting unequal answers.
The unchanged two-phase checked constructor remains a reference. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

private def removeCompatible {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (entry : RequestToken E D × Option (List E)) :
    ResponseTable E D → Option (ResponseTable E D)
  | [] => some []
  | other :: rest =>
    if other.1 = entry.1 then
      if other.2 = entry.2 then some rest else none
    else (removeCompatible entry rest).map (fun tail => other :: tail)

/-- The scan is valid only on a suffix with unique full tokens. A found
    equal answer removes that record; a found different answer refuses.
    Uniqueness means no further occurrence can survive in the suffix. -/
private theorem remove_compatible_exact {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (entry : RequestToken E D × Option (List E)) (table : ResponseTable E D)
    (unique : table.Pairwise (fun a b => a.1 ≠ b.1)) :
    removeCompatible entry table =
      if headCompatible entry table then
        some (table.filter (fun other => decide (other.1 ≠ entry.1)))
      else none := by
  induction table with
  | nil => simp [removeCompatible, headCompatible, ResponseTable.lookup]
  | cons other rest ih =>
    have pair := List.pairwise_cons.mp unique
    by_cases same : other.1 = entry.1
    · have unchanged : rest.filter (fun x => decide (x.1 ≠ entry.1)) = rest := by
        apply List.filter_eq_self.mpr
        intro x mem
        have different : x.1 ≠ entry.1 := by rw [← same]; exact Ne.symm (pair.1 x mem)
        simpa using different
      rcases other with ⟨key,answer⟩
      change key = entry.1 at same
      simp only [ne_eq, decide_not] at unchanged
      simp [removeCompatible, headCompatible, ResponseTable.lookup, same, unchanged]
    · rcases other with ⟨key,answer⟩
      change key ≠ entry.1 at same
      have compatible : headCompatible entry ((key,answer) :: rest) = headCompatible entry rest := by
        simp [headCompatible, ResponseTable.lookup, same]
      rw [show removeCompatible entry ((key,answer) :: rest) =
        (removeCompatible entry rest).map (fun tail => (key,answer) :: tail) by simp [removeCompatible, same],
        ih pair.2, compatible]
      cases headCompatible entry rest <;> simp [same]

def fusedCompact {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D] :
    ResponseTable E D → Option (ResponseTable E D)
  | [] => some []
  | entry :: rest =>
    (fusedCompact rest).bind (fun compact =>
      (removeCompatible entry compact).map (fun remaining => entry :: remaining))

theorem fused_compact_exact {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) :
    fusedCompact table = checkedCompact table := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    rw [fusedCompact, ih, checked_compact_cons]
    cases h : checkedCompact rest with
    | none => rfl
    | some compact =>
      have unique := (checked_compact_properties rest compact h).2.1
      simp only [Option.bind_some, remove_compatible_exact entry compact unique]
      cases headCompatible entry compact <;> rfl

/-- Count full-key comparisons, not response comparisons or allocation.
    Only count a step if the previous suffix was accepted; the removal scan
    and ResponseTable.lookupComparisons stop at the same first matching key. -/
def fusedPreparationComparisons {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D] :
    ResponseTable E D → Nat
  | [] => 0
  | entry :: rest =>
    let prior := fusedPreparationComparisons rest
    match fusedCompact rest with
    | none => prior
    | some compact => prior + ResponseTable.lookupComparisons compact entry.1

theorem fused_preparation_comparisons_le {E : Type u} {D : Type d}
    [DecidableEq E] [DecidableEq D] (table : ResponseTable E D) :
    fusedPreparationComparisons table ≤ compactPreparationComparisons table := by
  induction table with
  | nil => exact Nat.le_refl _
  | cons entry rest ih =>
    simp only [fusedPreparationComparisons, fused_compact_exact]
    cases h : checkedCompact rest with
    | none => exact Nat.le_trans ih (compact_preparation_step_ge entry rest)
    | some compact =>
      rw [compact_preparation_step_size entry rest compact h]
      exact Nat.add_le_add ih (lookup_comparisons_le compact entry.1)

def fusedReplay {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (table : ResponseTable E D) (model : Atom E R F → Option Bool) : Option (Option Bool) :=
  (fusedCompact table).bind (fun compact => checkedReplay formula bound free compact model)

theorem fused_replay_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (table : ResponseTable E D) (model : Atom E R F → Option Bool) :
    fusedReplay formula bound free table model = checkedReplay formula bound free table model := by
  simpa [fusedReplay, fused_compact_exact, compactReplay] using compact_replay_exact formula bound free table model


private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev Token := RequestToken Bool Nat
private abbrev Table := ResponseTable Bool Nat
private abbrev Entry := Token × Option (List Bool)

private def t0 : Token := (0, [false, true])
private def t1 : Token := (0, [true, false])
private def t2 : Token := (1, [false])
private def t3 : Token := (1, [true])
private def keys := [t0,t1,t2,t3]
private def answers : List (Option (List Bool)) := [none, some [], some [false,true,false], some [true,false]]
private def entries : Table := keys.flatMap (fun key => answers.map (fun answer => (key, answer)))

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

-- Independent reference scans suffixes by index and uses a separate
-- stable left-to-right uniqueness oracle. No call to fusedCompact,
-- checkedCompact, removeCompatible or the actual comparison counters.
private def refFused (table : Table) : Option Table × Nat :=
  match table with
  | [] => (some [], 0)
  | entry :: rest =>
    let (prior, cost) := refFused rest
    match prior with
    | none => (none, cost)
    | some compact =>
      let charge := refComparisons compact entry.1
      let result := match refLookup compact entry.1 with
        | none => some (entry :: compact)
        | some answer =>
          if answer == entry.2 then some (refUnique (entry :: compact)) else none
      (result, cost + charge)

private def oldGuardComparisons (table : Table) : List Entry → Nat
  | [] => 0
  | entry :: rest =>
    ResponseTable.lookupComparisons table entry.1 +
      if ResponseTable.lookup table entry.1 = some entry.2
      then oldGuardComparisons table rest else 0

private def oldCost (table : Table) : Nat :=
  oldGuardComparisons table table +
    if ResponseTable.consistent table then compactPreparationComparisons table else 0

private def refGuard (table : Table) : List Entry → Nat
  | [] => 0
  | entry :: rest =>
    refComparisons table entry.1 +
      if refLookup table entry.1 == some entry.2 then refGuard table rest else 0
private def refPrep : Table → Nat
  | [] => 0
  | _ :: rest => (refUnique rest).length + refPrep rest

private def refOld (table : Table) : Nat :=
  refGuard table table + if refConsistent table then refPrep table else 0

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
  | 2 => .any rootA nested
  | _ => separatePair false rootA rootA body (.negated body)

private def run (formula : Fm 0) (table : Table) (mode : Bool) : Option (Option Bool) :=
  checkedReplay formula Fin.elim0 (fun _ => none) table (model mode)
private def runFused (formula : Fm 0) (table : Table) (mode : Bool) : Option (Option Bool) :=
  fusedReplay formula Fin.elim0 (fun _ => none) table (model mode)

private def test (table : Table) : Bool :=
  fusedCompact table == checkedCompact table &&
  fusedCompact table == refCompact table &&
  fusedCompact table == (refFused table).1 &&
  fusedPreparationComparisons table == (refFused table).2 &&
  oldCost table == refOld table &&
  decide (fusedPreparationComparisons table ≤ compactPreparationComparisons table) &&
  [0,1,2,3].all (fun tag => [false,true].all (fun mode =>
    runFused (form tag) table mode == run (form tag) table mode &&
    runFused (form tag).optimizeNormal table mode == run (form tag).optimizeNormal table mode))

private def tables : Nat → List Table
  | 0 => [[]]
  | n+1 => entries.flatMap (fun entry => (tables n).map (fun rest => entry :: rest))
private def matrix := [0,1,2,3].flatMap tables
example : matrix.length = 4369 := by native_decide
example : matrix.all test = true := by native_decide

private def repeated : Table :=
  [(t0,some [false,true,false]),(t2,none),(t0,some [false,true,false]),(t1,some []),
    (t3,some [true,false]),(t2,none),(t1,some [])]
example : test repeated = true := by decide
example : test (repeated ++ [(t2,some [])]) = true := by decide
example : test (repeated ++ [(t0,some [true,false])]) = true := by decide
example : test (repeated.filter (fun entry => entry.1 != t3)) = true := by decide

private def fixtureFormula (repeats : Nat) (ex : Bool) : Fm 0 :=
  let domain : Domain Bool (Sum (Fin 1) Nat) Nat := .request 0 [.variable (.inl 0)]
  let l : Fm 2 := .any (.request 1 [.variable (.inl 0), .variable (.inl 1)]) (atom (.variable (.inl 0)))
  let r : Fm 2 := .any (.request 2 [.variable (.inl 1), .variable (.inl 0)]) (atom (.variable (.inl 0)))
  .every (.fixed (List.replicate repeats false ++ [true])) (separatePair ex domain domain l r)

private def fixtureResolver (answer : Option (List Bool)) : Domains Bool Nat := fun key args =>
  if key = 0 then answer else if key = 1 then some args else none
private def trace (formula : Fm 0) (domains : Domains Bool Nat) : List Token :=
  formula.lookupTrace Fin.elim0 (fun _ => none) domains

private def replayMetric (table : Table) (tokens : List Token) : Nat :=
  (table.map (fun entry => ResponseTable.lookupComparisons table entry.1)).sum +
    3 * (tokens.map (ResponseTable.lookupComparisons table)).sum
private def refReplayMetric (table : Table) (tokens : List Token) : Nat :=
  (table.map (fun entry => refComparisons table entry.1)).sum +
    3 * (tokens.map (refComparisons table)).sum

private def benchmark (repeats : Nat) (ex : Bool) (answer : Option (List Bool)) :
    Nat × Nat × Nat × Nat × Nat × Bool :=
  let f := fixtureFormula repeats ex
  let src := fixtureResolver answer
  let table := captureResponses (trace f src) src
  let opt := trace f.optimizeNormal src
  let compact := (fusedCompact table).getD []
  let before := oldCost table
  let after := fusedPreparationComparisons table
  let replay := replayMetric compact opt
  (table.length, compact.length, before, after, replay,
    compact == refUnique table &&
    before == refOld table &&
    after == (refFused table).2 &&
    replay == refReplayMetric (refUnique table) opt &&
    runFused f table true == run f table true &&
    runFused f.optimizeNormal table true == run f.optimizeNormal table true)

private def samples :=
  [1,2,4,8].flatMap (fun repeats => [false,true].flatMap (fun ex => answers.map (benchmark repeats ex)))
example : samples.length = 32 := by native_decide
example : samples.all (fun r => r.2.2.2.2.2) = true := by native_decide
example : (samples.map Prod.fst).sum = 684 := by native_decide
example : (samples.map (fun r => r.2.1)).sum = 192 := by native_decide
example : (samples.map (fun r => r.2.2.1)).sum = 9612 := by native_decide
example : (samples.map (fun r => r.2.2.2.1)).sum = 2204 := by native_decide
example : (samples.map (fun r => r.2.2.2.2.1)).sum = 6748 := by native_decide

private def uniqueTable (n : Nat) : Table := (List.range n).map (fun key => ((key, []), some []))
private def earlyConflict : Table := ((0,[]),none) :: uniqueTable 16

/-- On unique input, the fused constructor still scans the unique suffix,
    but no longer performs a separate source-consistency pass. -/
example : oldCost (uniqueTable 16) = 256 ∧
    fusedPreparationComparisons (uniqueTable 16) = 120 := by decide

/-- The scan is right-to-left. A conflict at the start can cost more to
    discover than the original left-to-right consistency guard. -/
theorem invalid_preparation_can_cost_more :
    fusedCompact earlyConflict = none ∧ checkedCompact earlyConflict = none ∧
    oldCost earlyConflict = 2 ∧ fusedPreparationComparisons earlyConflict = 121 := by decide

end Laiu.OriginQuantification.Dependent
