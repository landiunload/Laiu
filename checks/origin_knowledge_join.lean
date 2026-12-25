import Laiu.OriginKnowledgeJoin

/-! Compare the actual proof-covered semantic merge to an independent
finite Python oracle. No observations or human judgments are synthesized. -/
open Laiu OriginSemantics OriginBinding OriginQuantification.Dependent
namespace OriginKnowledgeJoinCheck
private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev AtomKey := Atom Bool Nat Nat
private abbrev State := KnowledgeState Bool Nat Nat Nat Nat
private abbrev Inventory := KnowledgeInventory Bool Nat Nat Nat Nat

private def atom0 : AtomKey := ⟨⟨0,1⟩,[false],0,rfl⟩
private def atom1 : AtomKey := ⟨⟨0,1⟩,[true],0,rfl⟩
private def lowKey : Nat × List Bool := (0,[false])
private def highKey : Nat × List Bool := (0,[true])
private def keys : Inventory := ⟨[0],[lowKey,highKey],[atom0,atom1]⟩

private structure Values where
  free : Option Bool
  low : Option (List Bool)
  high : Option (List Bool)
  p0 : Option Bool
  p1 : Option Bool

private def Values.state (v : Values) : State :=
  ⟨fun key => if key = 0 then v.free else none,
   fun key args => if (key,args) = lowKey then v.low else if (key,args) = highKey then v.high else none,
   fun atom => if atom = atom0 then v.p0 else if atom = atom1 then v.p1 else none⟩

private theorem Values.covered (v : Values) : keys.covers v.state := by
  constructor
  · intro key known
    by_cases h : key = 0
    · simp [keys,h]
    · simp [Values.state,h] at known
  · constructor
    · intro key known
      by_cases low : key = lowKey
      · simp [keys,low]
      · by_cases high : key = highKey
        · simp [keys,high]
        · simp [Values.state,low,high] at known
    · intro atom known
      by_cases first : atom = atom0
      · simp [keys,first]
      · by_cases second : atom = atom1
        · simp [keys,second]
        · simp [Values.state,first,second] at known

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
private def formulas : List (Fm 0) :=
  [freeClaim,.negated freeClaim,existsFree,allFree,
   .every (.fixed [false,true]) (.any (request (.variable (.inl 0))) nested),
   .any (.fixed [false,true]) (.every (request (.variable (.inl 0))) nested),
   .andAlso existsFree (.negated allFree),
   .orElse freeClaim (.negated existsFree)]
private def evaluate (formula : Fm 0) (s : State) : Option Bool :=
  formula.eval Fin.elim0 s.free s.domains s.model

private def bools : List (Option Bool) := [none,some false,some true]
private def lists : List (Option (List Bool)) := [none,some [],some [false],some [true]]
private def allValues : List Values :=
  bools.flatMap fun free => lists.flatMap fun low => lists.flatMap fun high =>
    bools.flatMap fun a => bools.map fun b => ⟨free,low,high,a,b⟩

private def code : Option Bool → Char
  | none => '0'
  | some false => '1'
  | some true => '2'
private def domainCode : Option (List Bool) → Char
  | none => '0'
  | some [] => '1'
  | some [false] => '2'
  | some [true] => '3'
  | some [false,true] => '4'
  | some [true,false] => '5'
  | _ => '?'

private def stateCode (s : State) : List Char :=
  [code (s.free 0),domainCode (s.domains 0 [false]),domainCode (s.domains 0 [true]),
   code (s.model atom0),code (s.model atom1)]

private def conflictCode : KnowledgeConflict Bool Nat Nat Nat Nat → Char
  | .free key => if key = 0 then 'F' else '?'
  | .domain key => if key = lowKey then 'L' else if key = highKey then 'H' else '?'
  | .atom a => if a = atom0 then 'P' else if a = atom1 then 'Q' else '?'

private def outcome (a b : Values) : String :=
  match mergeKnowledge keys a.state b.state a.covered b.covered with
  | .error conflict => String.singleton (conflictCode conflict)
  | .ok result =>
    -- Every resulting state and both incoming evaluations are checked,
    -- not only the number of successes.
    String.ofList (stateCode result ++ formulas.flatMap (fun f =>
      [code (evaluate f a.state),code (evaluate f b.state),code (evaluate f result)]))

private def unknown : Values := ⟨none,none,none,none,none⟩
private def leftComplement : Values := ⟨some false,none,some [true],some true,none⟩
private def rightComplement : Values := ⟨none,some [false],none,none,some false⟩
private def empty : Values := {unknown with low := some []}
private def orderA : Values := {unknown with low := some [false,true]}
private def orderB : Values := {unknown with low := some [true,false]}

private def boundary : List String :=
  [outcome leftComplement rightComplement,outcome rightComplement leftComplement,
   outcome unknown empty,outcome empty unknown,outcome orderA orderB,
   outcome {unknown with free := some false, low := some []}
     {unknown with free := some true, low := some [false]},
   outcome {unknown with p0 := some false} {unknown with p0 := some true}]

-- Full inventory may contain repeated keys without changing their answer.
private def repeated : Bool :=
  match joinOn (fun (k : Nat) => if k = 1 then some false else none) (fun _ => none) [1,0,1] with
  | .ok rows => decide (rows = [(1,some false),(0,none),(1,some false)])
  | .error _ => false

private def outside : Bool :=
  match joinOn (fun (k : Nat) => if k = 1 then some false else none)
      (fun _ => none) [0] with
  | .ok rows => readKnowledge 1 rows == none
  | .error _ => false

private def scopedOrder : Bool :=
  let a : AtomKey := ⟨⟨4,2⟩,[false,true],2,rfl⟩
  let b : AtomKey := ⟨⟨4,2⟩,[true,false],2,rfl⟩
  let c : AtomKey := ⟨⟨4,2⟩,[false,true],3,rfl⟩
  match joinOn (fun k => if k = a then some true else if k = c then some false else none)
      (fun k => if k = b then some false else none) [a,b,c] with
  | .ok rows => readKnowledge a rows == some true && readKnowledge b rows == some false &&
      readKnowledge c rows == some false
  | .error _ => false

-- Explicit reference implementation for the timing comparison only.
-- It first scans for a conflict, then constructs the result on success.
private def twoPass (first second : Nat → Option Bool) (inventory : List Nat) :
    Except Nat (List (Nat × Option Bool)) :=
  match inventory.find? (fun key => (joinInfo (first key) (second key)).isNone) with
  | some key => .error key
  | none => .ok (inventory.map (fun k => (k,(joinInfo (first k) (second k)).getD none)))

private def pair (mode n : Nat) : (Nat → Option Bool) × (Nat → Option Bool) :=
  if mode = 0 then
    (fun k => if k % 2 = 0 then some true else none,
     fun k => if k % 2 = 1 then some false else none)
  else
    (fun _ => some false,fun k =>
      if k = (if mode = 1 then 0 else n-1) then some true else none)

private def run (fresh : Bool) (mode n : Nat) : Except Nat (List (Nat × Option Bool)) :=
  let (l,r) := pair mode n
  let inventory := List.range n
  if fresh then joinOn l r inventory else twoPass l r inventory

private def benchmarkCases : List (Nat × Nat) :=
  [0,1,2].flatMap fun mode => [0,1,16,64,256,1024].map fun n =>
    (mode,n)

private def equalityCases : Bool :=
  benchmarkCases.all (fun (mode,n) =>
    match run true mode n,run false mode n with
    | .ok a,.ok b => decide (a = b)
    | .error a,.error b => decide (a = b)
    | _,_ => false)

private def checksum (fresh : Bool) (mode : Nat) : Nat :=
  (List.range 128).foldl (fun acc offset =>
    let n := 256+offset
    acc + match run fresh mode n with
    | .error key => key+1
    | .ok rows => rows.length + rows.countP (fun row => row.2.isSome)) 0

def main (args : List String) : IO Unit := do
  if args.contains "--bench" then
    for mode in [0,1,2] do
      for fresh in [false,true] do
        IO.println s!"warm {mode} {fresh} {checksum fresh mode}"
      for i in List.range 7 do
        for fresh in (if i % 2 == 0 then [false,true] else [true,false]) do
          let start ← IO.monoNanosNow
          let result := checksum fresh mode
          let elapsed := (← IO.monoNanosNow) - start
          IO.println s!"{mode} {fresh} {result} {elapsed}"
  else
    IO.println (String.intercalate "|" boundary)
    IO.println (repr [repeated,outside,scopedOrder,equalityCases])
    for a in allValues do
      for b in allValues do IO.println (outcome a b)

end OriginKnowledgeJoinCheck

def main := OriginKnowledgeJoinCheck.main
