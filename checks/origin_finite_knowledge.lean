import Laiu.OriginFiniteKnowledge

/-! Independent finite-record import and merge checks.
All data is synthetic; old function-view merge is also compared on the
same proof-covered input views, not assumed equal from a checksum. -/
open Laiu OriginSemantics OriginBinding OriginQuantification.Dependent
namespace OriginFiniteKnowledgeCheck

private def allLists {A : Type} (items : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => [] :: items.flatMap (fun x => (allLists items n).map (fun xs => x::xs))

private def boolCode : Bool → Char
  | false => '0'
  | true => '1'

private def keyCode (key : Nat) : Char := Char.ofNat (48+key)
private def genericRows (rows : List (Nat × Bool)) : String :=
  String.ofList (rows.flatMap fun (k,v) => [keyCode k,boolCode v])
private def genericOutcome : Except Nat (CheckedFacts Nat Bool) → String
  | .error key => "E" ++ String.singleton (keyCode key)
  | .ok facts => "O" ++ genericRows facts.rows

private def records := [0,1,2].flatMap fun k => [false,true].map fun v => (k,v)
private def smallFacts : List (CheckedFacts Nat Bool) :=
  (allLists records 2).filterMap fun rows =>
    match CheckedFacts.fromRecords rows with
    | .error _ => none
    | .ok facts => some facts

private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev AtomKey := Atom Bool Nat Nat
private abbrev State := FiniteKnowledge Bool Nat Nat Nat Nat
private abbrev View := KnowledgeState Bool Nat Nat Nat Nat
private abbrev Conflict := KnowledgeConflict Bool Nat Nat Nat Nat
private def atom0 : AtomKey := ⟨⟨0,1⟩,[false],0,rfl⟩
private def atom1 : AtomKey := ⟨⟨0,1⟩,[true],0,rfl⟩
private def lowKey : Nat × List Bool := (0,[false])
private def highKey : Nat × List Bool := (0,[true])

private structure Raw where
  free : List (Nat × Bool)
  domains : List ((Nat × List Bool) × List Bool)
  atoms : List (AtomKey × Bool)

private def loadRaw (r : Raw) : Except Conflict State :=
  FiniteKnowledge.fromRecords r.free r.domains r.atoms

private def domainKeyCode (key : Nat × List Bool) : Char :=
  if key = lowKey then '0' else if key = highKey then '1' else '?'
private def atomKeyCode (key : AtomKey) : Char :=
  if key = atom0 then '0' else if key = atom1 then '1' else '?'
private def listCode : List Bool → Char
  | [] => '0'
  | [false] => '1'
  | [true] => '2'
  | [false,true] => '3'
  | [true,false] => '4'
  | _ => '?'

private def viewRows (state : State) : String :=
  genericRows state.free.rows ++ "|" ++
    String.ofList (state.domains.rows.flatMap fun (k,v) => [domainKeyCode k,listCode v]) ++ "|" ++
    String.ofList (state.atoms.rows.flatMap fun (k,v) => [atomKeyCode k,boolCode v])

private def conflictCode : Conflict → String
  | .free key => "F" ++ String.singleton (keyCode key)
  | .domain key => "D" ++ String.singleton (domainKeyCode key)
  | .atom key => "A" ++ String.singleton (atomKeyCode key)

private def rawOutcome (r : Raw) : String :=
  match loadRaw r with
  | .error conflict => conflictCode conflict
  | .ok state => "S" ++ viewRows state

private def rawFree := allLists [(0,false),(0,true)] 2
private def rawDomains :=
  allLists ([lowKey,highKey].flatMap fun k =>
    [[],[false],[true],[false,true],[true,false]].map fun v => (k,v)) 2
private def rawAtoms := allLists [(atom0,false),(atom0,true),(atom1,false),(atom1,true)] 2
private def rawStates : List Raw :=
  rawFree.flatMap fun f => rawDomains.flatMap fun d => rawAtoms.map fun a => ⟨f,d,a⟩

private def mergeSeeds : List Raw :=
  [[],[(0,false)],[(0,true)],[(0,false),(0,false)]].flatMap fun f =>
    [[],[(lowKey,[])],[(highKey,[true])],[(lowKey,[true,false])],
     [(lowKey,[false,true]),(lowKey,[false,true])]].flatMap fun d =>
      [[],[(atom0,true)],[(atom1,false)],[(atom0,true),(atom1,true)]].map fun a => ⟨f,d,a⟩

private def finiteStates : List State := mergeSeeds.filterMap fun r =>
  match loadRaw r with
  | .ok state => some state
  | .error _ => none

private def atom {n : Nat} (arg : Argument Bool (Sum (Fin n) Nat)) : Fm n :=
  .claim ⟨⟨⟨0,1⟩,[arg],0,rfl⟩,false⟩
private def freeClaim : Fm 0 := atom (.variable (.inr 0))
private def body : Fm 1 := atom (.variable (.inl 0))
private def nested : Fm 2 := atom (.variable (.inl 0))
private def request {n : Nat} (a : Argument Bool (Sum (Fin n) Nat)) :
    Domain Bool (Sum (Fin n) Nat) Nat := .request 0 [a]
private def query := request (n := 0) (.variable (.inr 0))
private def existsFree : Fm 0 := .any query body
private def allFree : Fm 0 := .every query body
private def forms : List (Fm 0) :=
  [freeClaim,.negated freeClaim,existsFree,allFree,
   .every (.fixed [false,true]) (.any (request (.variable (.inl 0))) nested),
   .any (.fixed [false,true]) (.every (request (.variable (.inl 0))) nested),
   .andAlso existsFree (.negated allFree),.orElse freeClaim (.negated existsFree)]
private def evaluate (formula : Fm 0) (s : View) : Option Bool :=
  formula.eval Fin.elim0 s.free s.domains s.model
private def truthCode : Option Bool → Char
  | none => '0'
  | some false => '1'
  | some true => '2'

private def sameView (a b : View) : Bool :=
  [0,1].all (fun k => a.free k == b.free k) &&
  [lowKey,highKey,(2,[])].all (fun (k,args) => a.domains k args == b.domains k args) &&
  [atom0,atom1,⟨⟨0,1⟩,[false],1,rfl⟩].all (fun k => a.model k == b.model k)

private def mergeOutcome (left right : State) : String :=
  match left.merge right,left.mergeView right with
  | .error conflict,.error _ => conflictCode conflict
  | .ok result,.ok view =>
    if sameView result.state view &&
        forms.all (fun f => evaluate f result.state == evaluate f view) then
      "S" ++ viewRows result ++ "|" ++ String.ofList (forms.flatMap fun f =>
        [truthCode (evaluate f left.state),truthCode (evaluate f right.state),
         truthCode (evaluate f result.state)])
    else "?"
  | _,_ => "?"

private def idempotent : Bool :=
  finiteStates.all fun s => match s.merge s with
    | .ok result => viewRows result == viewRows s
    | .error _ => false

private def fullIdentity : Bool :=
  let a : AtomKey := ⟨⟨4,2⟩,[false,true],2,rfl⟩
  let b : AtomKey := ⟨⟨4,2⟩,[true,false],2,rfl⟩
  let c : AtomKey := ⟨⟨4,2⟩,[false,true],3,rfl⟩
  match CheckedFacts.fromRecords [(a,true),(b,false),(c,false),(a,true)] with
  | .ok facts => facts.rows.length == 3 && facts.read a == some true &&
      facts.read b == some false && facts.read c == some false
  | .error _ => false

private def benchPair (mode n : Nat) : Option (CheckedFacts Nat Bool × CheckedFacts Nat Bool) :=
  let left := (List.range n).map (fun k => (k,k % 2 == 0))
  let right := if mode == 0 then (List.range n).map (fun k => (k+n,k % 2 == 0))
    else (List.range n).map (fun k => (k,if mode == 2 && k == 0 then true == false else k % 2 == 0))
  match CheckedFacts.fromRecords left,CheckedFacts.fromRecords right with
  | .ok l,.ok r => some (l,r)
  | _,_ => none

private def score (read : Nat → Option Bool) (n : Nat) : Nat :=
  (List.range (2*n)).foldl (fun acc k => acc + (truthCode (read k)).toNat) 0

private def benchValue (fresh : Bool) (n : Nat) (left right : CheckedFacts Nat Bool) : Nat :=
  if fresh then
    match left.merge right with
    | .error key => key+1
    | .ok result => score result.read n
  else
    match joinOn left.read right.read (left.rows.map Prod.fst ++ right.rows.map Prod.fst) with
    | .error key => key+1
    | .ok rows => score (fun key => readKnowledge key rows) n

private def benchmarkExact : Bool :=
  [0,1,2].all fun mode => [1,16,64,128,192,256].all fun n =>
    match benchPair mode n with
    | none => false
    | some (left,right) =>
      match left.merge right,
          joinOn left.read right.read (left.rows.map Prod.fst ++ right.rows.map Prod.fst) with
      | .error a,.error b => a == b
      | .ok facts,.ok rows => (List.range (2*n+1)).all fun key =>
          facts.read key == readKnowledge key rows
      | _,_ => false

private def measure (mode : Nat) : IO Unit := do
  let jobs := (List.range 64).filterMap (fun k => (benchPair mode (128+k)).map (fun p => (128+k,p)))
  if jobs.length != 64 then throw (IO.userError "Invalid prepared fixture")
  let checksum := fun fresh => jobs.foldl (fun sum (n,l,r) => sum + benchValue fresh n l r) 0
  for fresh in [false,true] do
    IO.println s!"warm {mode} {fresh} {checksum fresh}"
  for i in List.range 7 do
    for fresh in (if i % 2 == 0 then [false,true] else [true,false]) do
      let start ← IO.monoNanosNow
      let result := checksum fresh
      let elapsed := (← IO.monoNanosNow)-start
      IO.println s!"{mode} {fresh} {result} {elapsed}"

def main (args : List String) : IO Unit := do
  if args.contains "--bench" then
    for mode in [0,1,2] do measure mode
  else
    for raw in allLists records 5 do
      IO.println (genericOutcome (CheckedFacts.fromRecords raw))
    IO.println s!"MERGE {smallFacts.length}"
    for left in smallFacts do
      for right in smallFacts do IO.println (genericOutcome (left.merge right))
    IO.println s!"RAW {rawStates.length}"
    for r in rawStates do IO.println (rawOutcome r)
    IO.println s!"FINITE {finiteStates.length} {idempotent} {fullIdentity} {benchmarkExact}"
    for left in finiteStates do
      for right in finiteStates do IO.println (mergeOutcome left right)

end OriginFiniteKnowledgeCheck

def main := OriginFiniteKnowledgeCheck.main
