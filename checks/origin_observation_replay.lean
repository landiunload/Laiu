import Laiu.OriginObservationReplay

open Laiu OriginSemantics OriginBinding OriginQuantification.Dependent
namespace OriginObservationReplayCheck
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


private abbrev Rows := ObservationRows Bool Nat Nat Nat Nat
private def merge (x y : Rows) : Rows :=
  ⟨x.free ++ y.free,x.domains ++ y.domains,x.atoms ++ y.atoms⟩

private def field (f : Fm 0) (rows : Rows) : String :=
  match replayObservations f Fin.elim0 rows with
  | .error .conflict => "C"
  | .error (.omitted t) => "M" ++ tokenCode t
  | .ok (result,trace) => String.singleton (code result) ++ ":" ++ String.intercalate "," (trace.map tokenCode)

example : field (unary f0) ⟨[],[],[]⟩ = "MF0" := by decide
example : field (unary f0) ⟨[(0,none)],[],[]⟩ = "U:F0" := by decide
example : field (unary f0) ⟨[(0,none),(0,some false)],[],[]⟩ = "C" := by decide
example : field (.any (.request 0 [f0]) body) ⟨[(0,some false)],[((0,[false]),some [])],[]⟩ = "0:F0,D0:0" := by decide
example : field (.any (.request 0 [f0]) body) ⟨[(0,some false)],[((0,[false]),none)],[]⟩ = "U:F0,D0:0" := by decide
example : field (.any (.request 0 [f0]) body) ⟨[(0,some false)],[],[]⟩ = "MD0:0" := by decide
example : field (unary (.entity false) 1) ⟨[],[],[]⟩ = "MA0:1:1:0" := by decide

private def tables (state : State) : List Rows :=
  forms.map fun f => captureObservations (f.semanticTrace Fin.elim0 state) state

private def single (rows : List Rows) : List String :=
  rows.flatMap fun r => forms.map fun f => field f r

private def unions : List Rows → List Rows
  | [] => []
  | first::rest => ((first::rest).map (merge first)) ++ unions rest

private def both (state : State) : List String :=
  let rows := tables state
  single rows ++ single (unions rows)

private def directField (f : Fm 0) (state : State) : String :=
  String.singleton (code (f.eval Fin.elim0 state.free state.domains state.model)) ++
    ":" ++ String.intercalate "," ((f.semanticTrace Fin.elim0 state).map tokenCode)

private def bench : IO Unit := do
  let jobs := (List.replicate 8 (rawStates.flatMap fun raw =>
    (forms.zip (tables raw.state)).map fun (f,rows) => (f,raw.state,rows))).flatten
  IO.println s!"tasks {jobs.length}"
  for round in List.range 7 do
    for replay in (if round % 2 == 0 then [false,true] else [true,false]) do
      let start ← IO.monoNanosNow
      let result := jobs.foldl (fun acc (f,state,rows) =>
        acc + (if replay then field f rows else directField f state).length) 0
      let elapsed := (← IO.monoNanosNow) - start
      IO.println s!"{replay} {result} {elapsed}"

def main (args : List String) : IO Unit := do
  if args.contains "--bench" then bench else
    for raw in rawStates do
      IO.println (String.intercalate "|" (both raw.state))
end OriginObservationReplayCheck

def main := OriginObservationReplayCheck.main
