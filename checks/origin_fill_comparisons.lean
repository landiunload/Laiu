import Laiu.OriginFillComparisonCost

/-! Independent Python fixture values are compared to these actual Lean
analysis functions by the offline regression. No new trusted axiom. -/
open Laiu OriginSemantics OriginBinding OriginQuantification.Dependent
namespace OriginFillComparisonCheck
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
private def counts (f : Fm 0) (reference old : Snapshot) (fuel : Nat) : Nat × Nat × Nat :=
  (fillComparisonCharge .restarted f Fin.elim0 (fun _ => none) reference fuel old,
   fillComparisonCharge .linear f Fin.elim0 (fun _ => none) reference fuel old,
   fillComparisonCharge .hybrid f Fin.elim0 (fun _ => none) reference fuel old)

private structure Summary where
  cases : Nat := 0
  restarted : Nat := 0
  linear : Nat := 0
  hybrid : Nat := 0
  savesLinear : Nat := 0
  savesRestarted : Nat := 0
  worseRestarted : Nat := 0
  deriving Repr

private def Summary.add (acc : Summary) (old linear hybrid : Nat) : Summary :=
  ⟨acc.cases+1,acc.restarted+old,acc.linear+linear,acc.hybrid+hybrid,
   acc.savesLinear+(if hybrid < linear then 1 else 0),
   acc.savesRestarted+(if hybrid < old then 1 else 0),
   acc.worseRestarted+(if hybrid > old then 1 else 0)⟩

private def Summary.values (acc : Summary) : List Nat :=
  [acc.cases,acc.restarted,acc.linear,acc.hybrid,acc.savesLinear,acc.savesRestarted,acc.worseRestarted]

private def small (allBudgets : Bool) : List Nat :=
  (casesForFill.foldl (fun acc (ref,old) =>
    let target := snapshot ref
    let start := snapshot old
    forms.foldl (fun accum f =>
      (if allBudgets then List.range 5 else [ref.length - old.length]).foldl (fun result fuel =>
        let (a,b,c) := counts f target start fuel
        result.add a b c) accum) acc) ({} : Summary)).values

private def many : Nat → Fm 0
  | 0 => atom (.entity false)
  | n+1 => .andAlso (.any (.request n []) leaf) (many n)
private def manyRows (n : Nat) : Table := (List.range n).map (fun k => ((k,[]),some [true]))
private def triple (t : Nat × Nat × Nat) : List Nat := [t.1,t.2.1,t.2.2]
private def large : List (List Nat) := [1,4,16,64].map fun n =>
  let ref := snapshot (manyRows n)
  [n] ++ triple (counts (many n) ref (snapshot []) n) ++ triple (counts (many n) ref ref 0)

private def boundaries : List (List Nat) :=
  [triple (counts (.any rootA nested) (snapshot [(t0,some [false,true])]) (snapshot []) 3),
   triple (counts (.any rootA nested) (snapshot [(t0,some [false,true]),(t2,none),(t3,none)])
     (snapshot [(t0,some [false,true])]) 1),
   triple (counts (.any rootA leaf) (snapshot [(t0,some [])]) (snapshot [(t0,none)]) 1),
   triple (counts (.any rootA leaf) (snapshot [(t0,none)]) (snapshot []) 0),
   triple (counts (.any rootA leaf) (snapshot [(t0,some [])]) (snapshot []) 1)]

private def reordered : List (List Nat) :=
  let ref : Table := [(t0,some [false,true,false]),(t1,some []),(t2,none),(t3,some [])]
  [ref,ref.reverse].flatMap fun rows =>
    [[(t0,some [false,true,false]),(t2,none)],[(t2,none),(t0,some [false,true,false])]].map fun old =>
      triple (counts (.any rootA nested) (snapshot rows) (snapshot old) 4)

private def allSmallCounts : List (List Nat) :=
  casesForFill.flatMap fun (ref,old) =>
    let target := snapshot ref
    let start := snapshot old
    forms.flatMap fun f => (List.range 5).map fun fuel => triple (counts f target start fuel)

private def runFill (mode : FillCostMode) (f : Fm 0)
    (reference old : Snapshot) (fuel : Nat) :
    Except (FillFailure Bool Nat) (Snapshot × Table) :=
  match mode with
  | .restarted => fillFromReference f Fin.elim0 (fun _ => none) reference fuel old
  | .linear => fillFromReferenceTrace f Fin.elim0 (fun _ => none) reference fuel old
  | .hybrid => fillFromReferenceHybrid f Fin.elim0 (fun _ => none) reference fuel old

private def runBatch (mode : FillCostMode) : Nat :=
  casesForFill.foldl (fun acc (ref,old) =>
    let target := snapshot ref
    let start := snapshot old
    forms.foldl (fun subtotal f =>
      subtotal + match runFill mode f target start (ref.length-old.length) with
      | .error _ => 0
      | .ok (result,added) => 1 + result.rows.length + added.length) acc) 0

def main (args : List String) : IO Unit := do
  if args.contains "--cases" then
    IO.println (repr allSmallCounts)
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
    for mode in modes do
      IO.println ("warm " ++ repr mode ++ " " ++ toString (runBatch mode))
    for i in List.range 7 do
      for mode in (if i % 2 == 0 then modes else modes.reverse) do
        let start ← IO.monoNanosNow
        let checksum := runBatch mode
        let elapsed := (← IO.monoNanosNow) - start
        IO.println (repr mode ++ " " ++ toString checksum ++ " " ++ toString elapsed)

end OriginFillComparisonCheck

def main := OriginFillComparisonCheck.main
