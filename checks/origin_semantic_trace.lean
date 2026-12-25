import Laiu.OriginSemanticTrace

open Laiu OriginSemantics OriginBinding OriginQuantification.Dependent
namespace OriginSemanticTraceCheck
private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev State := KnowledgeState Bool Nat Nat Nat Nat
private abbrev Token := SemanticRead Bool Nat Nat Nat Nat

private structure Raw where
  free0 : Option Bool
  free1 : Option Bool
  low : Option (List Bool)
  p0 : Option Bool
  p1 : Option Bool

private def Raw.state (r : Raw) : State where
  free := fun k => if k = 0 then r.free0 else if k = 1 then r.free1 else none
  domains := fun k args => match k,args with
    | 0,[false] => r.low
    | 0,[true] => some [true,false,true]
    | 1,[false,true] => r.low
    | 1,[true,false] => some [false]
    | _,_ => none
  model := fun a => match a.relation.key,a.relation.arity,a.scope,a.arguments with
    | 0,1,0,[false] => r.p0
    | 0,1,0,[true] => r.p1
    | 0,2,0,[false,true] => r.p0
    | 0,2,0,[true,false] => r.p1
    | 0,2,0,[false,false] => some true
    | 0,2,0,[true,true] => some false
    | _,_,_,_ => none

private def values : List (Option Bool) := [none,some false,some true]
private def rawStates : List Raw :=
  values.flatMap fun f => values.flatMap fun g => [none,some [],some [false,true]].flatMap fun d =>
    values.flatMap fun p => values.map fun q => ⟨f,g,d,p,q⟩

private def unary {n : Nat} (a : Argument Bool (Sum (Fin n) Nat)) (scope : Nat := 0) : Fm n :=
  .claim ⟨⟨⟨0,1⟩,[a],scope,rfl⟩,false⟩
private def binary {n : Nat} (a b : Argument Bool (Sum (Fin n) Nat)) : Fm n :=
  .claim ⟨⟨⟨0,2⟩,[a,b],0,rfl⟩,false⟩
private def f0 {n : Nat} : Argument Bool (Sum (Fin n) Nat) := .variable (.inr 0)
private def f1 {n : Nat} : Argument Bool (Sum (Fin n) Nat) := .variable (.inr 1)
private def body : Fm 1 := unary (.variable (.inl 0))
private def nested : Fm 2 := binary (.variable (.inl 0)) (.variable (.inl 1))
private def forms : List (Fm 0) :=
  [unary f0,binary f0 f1,binary f1 f0,
   .any (.request 0 [f0]) body,
   .every (.request 1 [f0,f1]) body,
   .every (.fixed [false,true]) (.any (.request 0 [.variable (.inl 0)]) nested),
   .andAlso (.negated (unary f0)) (.orElse (binary f0 f1) (unary f1 1)),
   .every (.fixed []) body,
   .any (.request 1 [f1,f0]) body,
   unary (.entity false) 1]

private def code : Option Bool → Char
  | none => 'U'
  | some false => '0'
  | some true => '1'

private def bits (xs : List Bool) : String :=
  String.ofList (xs.map fun x => code (some x))

private def tokenCode : Token → String
  | .free k => s!"F{k}"
  | .domain k args => s!"D{k}:{bits args}"
  | .atom a => s!"A{a.relation.key}:{a.relation.arity}:{a.scope}:{bits a.arguments}"

private structure Prepared where
  old : State
  formula : Fm 0
  trace : List Token
  previous : Option Bool
  traceChecked : trace = formula.semanticTrace Fin.elim0 old
  resultChecked : previous = formula.eval Fin.elim0 old.free old.domains old.model

private def prepare (old : State) (f : Fm 0) : Prepared :=
  ⟨old,f,f.semanticTrace Fin.elim0 old,f.eval Fin.elim0 old.free old.domains old.model,rfl,rfl⟩

private def Prepared.direct (p : Prepared) (new : State) : Option Bool :=
  p.formula.eval Fin.elim0 new.free new.domains new.model

private def Prepared.reuse (p : Prepared) (new : State) : Option Bool :=
  p.formula.evalAfterTrace Fin.elim0 p.old new p.trace p.previous p.traceChecked p.resultChecked

private def Prepared.check (p : Prepared) (new : State) : Bool :=
  checkSemanticTrace p.trace p.old new

private def row (p : Prepared) : String :=
  String.singleton (code p.previous) ++ ":" ++ String.intercalate "," (p.trace.map tokenCode)

private def prepared : List (List Prepared) :=
  rawStates.map fun r => forms.map (prepare r.state)

private def pairs (ps : List Prepared) (new : State) : String :=
  String.ofList (ps.flatMap fun p => [if p.check new then '1' else '0',code (p.reuse new)])

private def checksum (jobs : List (Prepared × State)) (reuse : Bool) : Nat :=
  jobs.foldl (fun acc (p,s) =>
    acc + (code (if reuse then p.reuse s else p.direct s)).toNat) 0

private def bench (jobs : List (Prepared × State)) : IO Unit := do
  IO.println s!"tasks {jobs.length} guarded {jobs.countP (fun (p,s) => p.check s)}"
  for mode in [false,true] do IO.println s!"warm {mode} {checksum jobs mode}"
  for round in List.range 7 do
    for mode in (if round % 2 == 0 then [false,true] else [true,false]) do
      let start ← IO.monoNanosNow
      let result := checksum jobs mode
      let elapsed := (← IO.monoNanosNow) - start
      IO.println s!"{mode} {result} {elapsed}"

def main (args : List String) : IO Unit := do
  if args.contains "--bench" then
    let old := prepared
    let same := (old.zip rawStates).flatMap fun (ps,r) => ps.map fun p => (p,r.state)
    let mixed := (old.zip rawStates.reverse).flatMap fun (ps,r) => ps.map fun p => (p,r.state)
    bench (List.replicate 8 same).flatten
    bench (List.replicate 8 mixed).flatten
  else
    for ps in prepared do IO.println (String.intercalate "|" (ps.map row))
    IO.println "--pairs--"
    for ps in prepared do
      for r in rawStates do IO.println (pairs ps r.state)

end OriginSemanticTraceCheck

def main := OriginSemanticTraceCheck.main
