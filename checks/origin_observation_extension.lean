import Laiu.OriginObservationExtension

open Laiu OriginSemantics OriginBinding OriginQuantification.Dependent
namespace OriginObservationExtensionCheck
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
private def selected : List Raw :=
  rawStates.filter fun raw => raw.free1 == none && raw.p1 == some false

private def field (f : Fm 0) (rows : Rows) : String :=
  match replayObservations f Fin.elim0 rows with
  | .error .conflict => "C"
  | .error (.omitted t) => "M" ++ tokenCode t
  | .ok (result,trace) => String.singleton (code result) ++ ":" ++ String.intercalate "," (trace.map tokenCode)

private def prepared (state : State) : List (Fm 0 × Rows) :=
  forms.map fun f => (f,captureObservations (f.semanticTrace Fin.elim0 state) state)

private def pair (left right : Fm 0 × Rows) : String :=
  let appended := left.2.append right.2
  field left.1 appended ++ ";" ++ field right.1 appended

private def examples (a b : Nat) : Rows :=
  ⟨[(a,none),(b,some false)],[],[]⟩

example : field (unary f0) ((⟨[(0,none)],[],[]⟩ : Rows).append ⟨[(1,some true)],[],[]⟩) = "U:F0" := by decide
example : field (unary f0) ((⟨[(0,none)],[],[]⟩ : Rows).append ⟨[(0,some false)],[],[]⟩) = "C" := by decide
example : field (unary f0) ((⟨[(0,none)],[],[]⟩ : Rows).append ⟨[(0,none)],[],[]⟩) = "U:F0" := by decide
example : field (unary f0) ((⟨[(0,none)],[],[]⟩ : Rows).append (examples 1 1)) = "C" := by decide
example : field (.any (.request 0 [f0]) body) ((⟨[(0,some false)],[((0,[false]),none)],[]⟩ : Rows).append
  ⟨[],[((0,[false]),some [])],[]⟩) = "C" := by decide

def main : IO Unit := do
  let states := selected.map (prepared ∘ Raw.state)
  for a in states do
    for b in states do
      IO.println (String.intercalate "|" (a.flatMap fun left => b.map (pair left)))
end OriginObservationExtensionCheck

def main := OriginObservationExtensionCheck.main
