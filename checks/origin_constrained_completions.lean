import Laiu.OriginConstrainedCompletions

/-! Explicit correlated truth-table constraints and independent oracle. -/
open Laiu OriginSemantics OriginBinding OriginQuantification.Dependent
namespace OriginConstrainedCompletionsCheck
private abbrev Fm := Formula Bool Nat Nat Nat Nat

private structure State where
  free : Option Bool
  low : Option (List Bool)
  high : Option (List Bool)
  p0 : Option Bool
  p1 : Option Bool
  q : Option Bool

private def State.assignment (s : State) (key : Nat) : Option Bool :=
  if key = 0 then s.free else none

private def State.domains (s : State) : Domains Bool Nat
  | 0,[false] => s.low
  | 0,[true] => s.high
  | _,_ => none

private def State.model (s : State) (a : Atom Bool Nat Nat) : Option Bool :=
  match a.relation.key,a.scope,a.arguments with
  | 0,0,[false] => s.p0
  | 0,0,[true] => s.p1
  | 1,1,[_] => s.q
  | _,_,_ => none

private def atom {n : Nat} (arg : Argument Bool (Sum (Fin n) Nat))
    (key : Nat := 0) : Fm n :=
  .claim ⟨⟨⟨key,1⟩,[arg],key,rfl⟩,false⟩

private def freeClaim : Fm 0 := atom (.variable (.inr 0))
private def qFree : Fm 0 := atom (.variable (.inr 0)) 1
private def body : Fm 1 := atom (.variable (.inl 0))
private def pNested : Fm 2 := atom (.variable (.inl 0))
private def qNested : Fm 2 := atom (.variable (.inl 0)) 1
private def request {n : Nat} (a : Argument Bool (Sum (Fin n) Nat)) :
    Domain Bool (Sum (Fin n) Nat) Nat := .request 0 [a]
private def query : Domain Bool (Sum (Fin 0) Nat) Nat := request (.variable (.inr 0))
private def existsFree : Fm 0 := .any query body
private def allFree : Fm 0 := .every query body

private def formulas : List (Fm 0) :=
  [freeClaim,.negated freeClaim,existsFree,allFree,
   .every (.fixed [false,true]) (.any (request (.variable (.inl 0))) pNested),
   .any (.fixed [false,true]) (.every (request (.variable (.inl 0))) qNested),
   .andAlso existsFree (.negated allFree),
   .orElse qFree (.negated existsFree),
   .orElse freeClaim (.negated freeClaim),
   .andAlso qFree allFree,
   .every (.fixed []) body,
   .any (request (.variable (.inr 1))) body,
   .any (.fixed [false,true]) body,
   .every (.fixed [false,true]) body,
   .orElse (.andAlso (atom (.entity false)) (atom (.entity true)))
     (.andAlso (.negated (atom (.entity false))) (.negated (atom (.entity true)))),
   .claim ⟨⟨⟨0,1⟩,[.entity false],1,rfl⟩,false⟩]


private def oldValues : List (Option Bool) := [none,some false,some true]
private def allDomains : List (Option (List Bool)) := [none,some [],some [false],some [true],some [false,true]]

private def states : List State :=
  oldValues.flatMap fun free => allDomains.flatMap fun low =>
  [none,some [],some [false,true]].flatMap fun high =>
  oldValues.flatMap fun p0 => oldValues.flatMap fun p1 =>
  oldValues.map fun q => ⟨free,low,high,p0,p1,q⟩

private abbrev AtomKey := Atom Bool Nat Nat
private def atom0 : AtomKey := ⟨⟨0,1⟩,[false],0,rfl⟩
private def atom1 : AtomKey := ⟨⟨0,1⟩,[true],0,rfl⟩

private def pair (first second : AtomKey) (distinct : first ≠ second) : SlotIndex AtomKey 2 where
  key := fun i => if i.val = 0 then first else second
  index := fun a => if a = first then some 0 else if a = second then some 1 else none
  index_key := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have eq : j = 0 := Subsingleton.elim j 0
      subst j
      simp [Ne.symm distinct]
  key_index := by
    intro a i h
    split at h
    · rename_i eq
      cases h
      simpa using eq.symm
    · split at h
      · rename_i eq
        cases h
        simpa using eq.symm
      · contradiction

private def code : Consensus → Char
  | .empty => 'E'
  | .unresolved => 'U'
  | .agreed false => '0'
  | .agreed true => '1'


private def indexBits {n : Nat} (a : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun x i => 2*x + if a i then 1 else 0) 0
private def allowed {n : Nat} (mask : Nat) (a : Fin n → Bool) : Bool :=
  mask.testBit (indexBits a)

private def comparison {n : Nat} (s : State) (slots : SlotIndex AtomKey n) (mask : Nat) : String :=
  String.ofList (formulas.map fun f =>
    code (f.evalConstrained Fin.elim0 s.assignment s.domains s.model slots (allowed mask))) ++ ";" ++
  String.intercalate ";" ([0,2,4].map fun budget => String.ofList (formulas.map fun f =>
    match f.evalConstrainedBounded Fin.elim0 s.assignment s.domains s.model slots (allowed mask) budget with
    | none => 'N'
    | some result => code result))

private def vectors : (n : Nat) → List (Fin n → Option Bool)
  | 0 => [Fin.elim0]
  | n+1 => oldValues.flatMap fun x => (vectors n).map (Fin.cases x)
private def bits {n : Nat} (a : Fin n → Bool) : String :=
  String.ofList ((List.finRange n).map fun i => if a i then '1' else '0')

private def masks (n : Nat) : List Nat :=
  if n ≤ 2 then List.range (2^(2^n)) else [0,255,170,85,129,126]

private def vectorRows (n : Nat) : IO Unit := do
  for old in vectors n do
    for mask in masks n do
      let filtered := constrainedCompletions old (allowed mask)
      IO.println (toString filtered.length ++ ":" ++ String.intercalate "," (filtered.map bits))

def main : IO Unit := do
  for n in List.range 4 do vectorRows n
  IO.println "--semantic--"
  let both := pair atom0 atom1 (by decide)
  for s in states do
    for mask in List.range 16 do IO.println (comparison s both mask)

end OriginConstrainedCompletionsCheck

def main := OriginConstrainedCompletionsCheck.main
