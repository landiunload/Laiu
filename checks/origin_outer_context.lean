import Laiu.OriginOuterContext

open Laiu OriginSemantics OriginBinding OriginQuantification.Dependent
namespace OriginOuterContextCheck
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


private def outer0 {n : Nat} (i : Fin n) : Argument Bool (Sum (Fin n) Nat) := .variable (.inl i)
private def openForms : List (Fm 2) :=
  [unary (outer0 0), unary (outer0 1), binary f0 (outer0 0), binary (outer0 1) f0,
   .any (.request 0 [outer0 0]) (binary (outer0 0) (outer0 1)),
   .every (.fixed [false,true]) (.any (.request 0 [outer0 1]) (binary (outer0 0) (outer0 3))),
   .every (.fixed []) (binary (outer0 1) (outer0 2)),
   .andAlso (binary f0 (outer0 1)) (.orElse (unary (outer0 0)) (unary (outer0 1) 1))]

private def bounds : List (Bool × Bool) :=
  [false,true].flatMap fun a => [false,true].map fun b => (a,b)
private def asBound (b : Bool × Bool) : Fin 2 → Bool := fun i => if i.val = 0 then b.1 else b.2
private abbrev TaggedRead := SemanticRead Bool (Sum (Fin 2) Nat) Nat Nat Nat
private def taggedCode : TaggedRead → String
  | .free (.inl i) => s!"B{i.val}"
  | .free (.inr i) => s!"F{i}"
  | .domain k args => s!"D{k}:{bits args}"
  | .atom a => s!"A{a.relation.key}:{a.relation.arity}:{a.scope}:{bits a.arguments}"

private def result (f : Fm 2) (raw : Raw) (b : Bool × Bool) : String :=
  let state := exposeOuterState (asBound b) raw.state
  let value := f.exposeOuter.eval Fin.elim0 state.free state.domains state.model
  let original := f.eval (asBound b) raw.state.free raw.state.domains raw.state.model
  String.singleton (code original) ++ String.singleton (code value) ++ ":" ++
    String.intercalate "," ((f.exposeOuter.semanticTrace Fin.elim0 state).map taggedCode)

private def guard (f : Fm 2) (old new : Raw) (a b : Bool × Bool) : String :=
  let left := exposeOuterState (asBound a) old.state
  let right := exposeOuterState (asBound b) new.state
  if checkSemanticTrace (f.exposeOuter.semanticTrace Fin.elim0 left) left right then "1" else "0"

def main : IO Unit := do
  for raw in rawStates do
    IO.println (String.intercalate "|" (openForms.flatMap fun f => bounds.map (result f raw)))
  IO.println "--guards--"
  for (old,reverse) in rawStates.zip rawStates.reverse do
    for new in [old,reverse] do
      IO.println (String.intercalate "" (openForms.flatMap fun f => bounds.flatMap fun a => bounds.map (guard f old new a)))

end OriginOuterContextCheck
def main := OriginOuterContextCheck.main
