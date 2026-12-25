import Laiu.OriginTailFill

/-! Independent Python fixture values compared to actual optional Lean
fill paths. All three exact old/new outcomes are checked per case. -/
open Laiu OriginSemantics OriginBinding OriginQuantification.Dependent
namespace OriginAbsentFillCheck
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
private def modes : List FillCostMode := [.restarted,.linear,.hybrid]
private def runFill (fresh : Bool) (mode : FillCostMode) (f : Fm 0)
    (reference old : Snapshot) (fuel : Nat) :
    Except (FillFailure Bool Nat) (Snapshot × Table) :=
  if fresh then
    match mode with
    | .restarted => fillFromReferenceAbsent f Fin.elim0 (fun _ => none) reference fuel old
    | .linear => fillFromReferenceTraceAbsent f Fin.elim0 (fun _ => none) reference fuel old
    | .hybrid => fillFromReferenceHybridAbsent f Fin.elim0 (fun _ => none) reference fuel old
  else
    match mode with
    | .restarted => fillFromReference f Fin.elim0 (fun _ => none) reference fuel old
    | .linear => fillFromReferenceTrace f Fin.elim0 (fun _ => none) reference fuel old
    | .hybrid => fillFromReferenceHybrid f Fin.elim0 (fun _ => none) reference fuel old

private def sameOutcome
    (a b : Except (FillFailure Bool Nat) (Snapshot × Table)) : Bool :=
  match a,b with
  | .error first,.error second => decide (first = second)
  | .ok (first,added),.ok (second,other) => decide (first.rows = second.rows ∧ added = other)
  | _,_ => false

private def counts (f : Fm 0) (reference old : Snapshot) (fuel : Nat) : List Nat :=
  if !sameOutcome (runFill true .linear f reference old fuel)
      (fillFromReferenceTail f Fin.elim0 (fun _ => none) reference fuel old) then []
  else modes.flatMap fun mode =>
    if sameOutcome (runFill false mode f reference old fuel) (runFill true mode f reference old fuel) then
      let charge := fillAbsentComparisonCharge mode f Fin.elim0 (fun _ => none) reference fuel old
      if charge.total = fillComparisonCharge mode f Fin.elim0 (fun _ => none) reference fuel old then
        [charge.kept,charge.removed]
      else []
    else []

private def smallCases (allBudgets : Bool) : List (List Nat) :=
  casesForFill.flatMap fun (ref,old) =>
    let target := snapshot ref
    let start := snapshot old
    forms.flatMap fun f => (if allBudgets then List.range 5 else [ref.length - old.length]).map
      fun fuel => counts f target start fuel

private def small (allBudgets : Bool) : List Nat :=
  let rows := smallCases allBudgets
  let totals := rows.foldl (List.zipWith Nat.add) [0,0,0,0,0,0]
  [rows.length] ++ totals ++ [(rows.filter (fun row => row[1]! > 0)).length]

private def many : Nat → Fm 0
  | 0 => atom (.entity false)
  | n+1 => .andAlso (.any (.request n []) leaf) (many n)
private def manyRows (n : Nat) : Table := (List.range n).map (fun k => ((k,[]),some [true]))
private def large : List (List Nat) := [1,4,16,64].map fun n =>
  let ref := snapshot (manyRows n)
  [n] ++ counts (many n) ref (snapshot []) n ++ counts (many n) ref ref 0

private def boundaries : List (List Nat) :=
  [counts (.any rootA nested) (snapshot [(t0,some [false,true])]) (snapshot []) 3,
   counts (.any rootA nested) (snapshot [(t0,some [false,true]),(t2,none),(t3,none)])
     (snapshot [(t0,some [false,true])]) 1,
   counts (.any rootA leaf) (snapshot [(t0,some [])]) (snapshot [(t0,none)]) 1,
   counts (.any rootA leaf) (snapshot [(t0,none)]) (snapshot []) 0,
   counts (.any rootA leaf) (snapshot [(t0,some [])]) (snapshot []) 1,
   counts (.any rootA nested) (snapshot [(t0,some [false,true]),(t2,some [])]) (snapshot []) 4,
   counts (.every rootB leaf) (snapshot [(t0,none),(t1,some [])]) (snapshot [(t0,none)]) 1]

private def reordered : List (List Nat) :=
  let ref : Table := [(t0,some [false,true,false]),(t1,some []),(t2,none),(t3,some [])]
  [ref,ref.reverse].flatMap fun rows =>
    [[(t0,some [false,true,false]),(t2,none)],[(t2,none),(t0,some [false,true,false])]].map fun old =>
      counts (.any rootA nested) (snapshot rows) (snapshot old) 4

private def runBatch (fresh : Bool) (mode : FillCostMode) : Nat :=
  casesForFill.foldl (fun acc (ref,old) =>
    let target := snapshot ref
    let start := snapshot old
    forms.foldl (fun subtotal f =>
      subtotal + match runFill fresh mode f target start (ref.length-old.length) with
      | .error _ => 0
      | .ok (result,added) => 1 + result.rows.length + added.length) acc) 0

private def runLargeBatch (fresh : Bool) (mode : FillCostMode) : Nat :=
  (List.range 32).foldl (fun acc offset =>
    let n := 33+offset
    let ref := snapshot (manyRows n)
    acc + match runFill fresh mode (many n) ref (snapshot []) n with
    | .error _ => 0
    | .ok (result,added) => 1 + result.rows.length + added.length) 0

/-- Accumulator must preserve prior additions, exact order, and typed refusal. -/
private def accumulatorChecks : List Bool :=
  let ref := snapshot [(t0,some []),(t1,none),(t2,some [true])]
  let old := snapshot []
  let prior : Table := [(t3,some [])]
  let pref := fun (x : Snapshot × Table) => (x.1,prior.reverse ++ x.2)
  [[t0,t1,t0,t2],[t2,t1,t0],[t0,t3],[t0,t1],[]].flatMap fun tokens =>
    (List.range 5).map fun fuel =>
      sameOutcome (fillTraceAtTail ref tokens 7 fuel old prior)
        ((fillTraceAtAbsent ref tokens 7 fuel old).map pref)

/-- Direct long trace: independently construct the exact ordered rows and
the last-gap refusal instead of inferring correctness from a checksum. -/
private def stressChecks : List Bool :=
  [64,256,1024].flatMap fun n =>
    let rows := (manyRows n).reverse
    let tokens := rows.map Prod.fst
    let ref := snapshot (manyRows n)
    let old := snapshot []
    let exact := match fillTraceAtTail ref tokens 0 n old [] with
      | .ok (result,added) => decide (result.rows = rows ∧ added = rows)
      | .error _ => false
    let late := match fillTraceAtTail ref tokens 0 (n-1) old [] with
      | .error failure => decide (failure = .budget (n-1,(0,[])))
      | .ok _ => false
    [exact,late,sameOutcome (fillTraceAtTail ref tokens 0 n old [])
      (fillTraceAtAbsent ref tokens 0 n old)]

private def tailRun (fresh : Bool) (f : Fm 0) (target start : Snapshot)
    (fuel : Nat) : Except (FillFailure Bool Nat) (Snapshot × Table) :=
  if fresh then fillFromReferenceTail f Fin.elim0 (fun _ => none) target fuel start
  else runFill true .linear f target start fuel

private def tailBatch (fresh large : Bool) : Nat :=
  if large then
    (List.range 32).foldl (fun acc offset =>
      let n := 33+offset
      let ref := snapshot (manyRows n)
      acc + match tailRun fresh (many n) ref (snapshot []) n with
      | .error _ => 0
      | .ok (result,added) => 1 + result.rows.length + added.length) 0
  else
    casesForFill.foldl (fun acc (ref,old) =>
      let target := snapshot ref
      let start := snapshot old
      forms.foldl (fun subtotal f =>
        subtotal + match tailRun fresh f target start (ref.length-old.length) with
        | .error _ => 0
        | .ok (result,added) => 1 + result.rows.length + added.length) acc) 0

private def benchModes : List (FillCostMode × Bool) :=
  modes.flatMap fun mode => [(mode,false),(mode,true)]

def main (args : List String) : IO Unit := do
  if args.contains "--stress-cases" then
    IO.println (repr (stressChecks.map (fun x => if x then (1 : Nat) else 0)))
    return
  if args.contains "--accumulator-cases" then
    IO.println (repr (accumulatorChecks.map (fun x => if x then (1 : Nat) else 0)))
    return
  if args.contains "--tail-bench" then
    for large in [false,true] do
      for fresh in [false,true] do
        IO.println ("warm " ++ toString large ++ " " ++ toString fresh ++ " " ++ toString (tailBatch fresh large))
      for i in List.range 7 do
        for fresh in (if i % 2 == 0 then [false,true] else [true,false]) do
          let start ← IO.monoNanosNow
          let checksum := tailBatch fresh large
          let elapsed := (← IO.monoNanosNow) - start
          IO.println (toString large ++ " " ++ toString fresh ++ " " ++ toString checksum ++ " " ++ toString elapsed)
    return
  if args.contains "--large-bench" then
    for (mode,fresh) in benchModes do
      IO.println ("warm " ++ repr mode ++ " " ++ toString fresh ++ " " ++ toString (runLargeBatch fresh mode))
    for i in List.range 7 do
      for (mode,fresh) in (if i % 2 == 0 then benchModes else benchModes.reverse) do
        let start ← IO.monoNanosNow
        let checksum := runLargeBatch fresh mode
        let elapsed := (← IO.monoNanosNow) - start
        IO.println (repr mode ++ " " ++ toString fresh ++ " " ++ toString checksum ++ " " ++ toString elapsed)
    return
  if args.contains "--cases" then
    IO.println (repr (smallCases true))
    IO.println (repr large)
    IO.println (repr boundaries)
    IO.println (repr reordered)
    return
  IO.println (repr (small false))
  IO.println (repr (small true))
  IO.println (repr large)
  IO.println (repr boundaries)
  IO.println (repr reordered)
  if args.contains "--bench" then
    for (mode,fresh) in benchModes do
      IO.println ("warm " ++ repr mode ++ " " ++ toString fresh ++ " " ++ toString (runBatch fresh mode))
    for i in List.range 7 do
      for (mode,fresh) in (if i % 2 == 0 then benchModes else benchModes.reverse) do
        let start ← IO.monoNanosNow
        let checksum := runBatch fresh mode
        let elapsed := (← IO.monoNanosNow) - start
        IO.println (repr mode ++ " " ++ toString fresh ++ " " ++ toString checksum ++ " " ++ toString elapsed)

end OriginAbsentFillCheck

def main := OriginAbsentFillCheck.main
