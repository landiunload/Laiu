import Laiu.OriginAlternatives

/-! Finite explicit alternatives, checked against independent Python truth tables. -/
open Laiu OriginSemantics OriginBinding OriginQuantification.Dependent
namespace OriginAlternativesCheck
private abbrev Fm := Formula Bool Nat Nat Nat Nat

private structure Update (A : Type) where
  old : Option A
  new : Option A
  valid : InfoRefines old new

private def updates {A : Type} (values : List A) : List (Update A) :=
  ⟨none,none,by simp [InfoRefines]⟩ :: values.flatMap (fun x =>
    [⟨none,some x,by simp [InfoRefines]⟩,⟨some x,some x,info_refines_refl _⟩])

private structure State where
  free : Option Bool
  low : Option (List Bool)
  high : Option (List Bool)
  p0 : Option Bool
  p1 : Option Bool
  q : Option Bool

private structure Change where
  free : Update Bool
  low : Update (List Bool)
  high : Update (List Bool)
  p0 : Update Bool
  p1 : Update Bool
  q : Update Bool

private def Change.old (c : Change) : State :=
  ⟨c.free.old,c.low.old,c.high.old,c.p0.old,c.p1.old,c.q.old⟩
private def Change.new (c : Change) : State :=
  ⟨c.free.new,c.low.new,c.high.new,c.p0.new,c.p1.new,c.q.new⟩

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

private theorem Change.sound (c : Change) :
    SemanticRefines c.old.assignment c.new.assignment c.old.domains c.new.domains c.old.model c.new.model := by
  constructor
  · intro key
    unfold State.assignment
    split
    · exact c.free.valid
    · exact info_refines_refl _
  · intro key args
    unfold State.domains
    split
    · exact c.low.valid
    · exact c.high.valid
    · exact info_refines_refl _
  · intro a
    unfold State.model
    split
    · exact c.p0.valid
    · exact c.p1.valid
    · exact c.q.valid
    · exact info_refines_refl _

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
     (.andAlso (.negated (atom (.entity false))) (.negated (atom (.entity true))))]


private def oldValues : List (Option Bool) := [none,some false,some true]
private def allDomains : List (Option (List Bool)) := [none,some [],some [false],some [true],some [false,true]]
private def fixed {A : Type} (x : Option A) : Update A := ⟨x,x,info_refines_refl _⟩
private def alternatives (s : State) :
    List (Alternative s.assignment s.domains s.model) :=
  (updates [false,true]).flatMap fun p0 =>
    (updates [false,true]).filterMap fun p1 =>
      if h : p0.old = s.p0 ∧ p1.old = s.p1 ∧ p0.new.isSome ∧ p1.new.isSome then
        let c : Change := ⟨fixed s.free,fixed s.low,fixed s.high,p0,p1,fixed s.q⟩
        have same : c.old = s := by
          cases s
          simp_all [Change.old,c,fixed]
        some ⟨c.new.assignment,c.new.domains,c.new.model,by simpa only [same] using c.sound⟩
      else none

private def states : List State :=
  oldValues.flatMap fun free => allDomains.flatMap fun low =>
  [none,some [],some [false,true]].flatMap fun high =>
  oldValues.flatMap fun p0 => oldValues.flatMap fun p1 =>
  oldValues.map fun q => ⟨free,low,high,p0,p1,q⟩

private def code : Consensus → Char
  | .empty => 'E'
  | .unresolved => 'U'
  | .agreed false => '0'
  | .agreed true => '1'

private def comparison (s : State) : List String :=
  let alts := alternatives s
  (List.range (2 ^ alts.length)).map fun mask =>
    let subset := (alts.zipIdx).filterMap fun (a,i) =>
      if mask.testBit i then some a else none
    String.ofList (formulas.map fun f => code (f.evalAlternatives Fin.elim0 subset))

private def partialState : State := ⟨some false,none,none,none,none,none⟩
private def selfAlt : Alternative partialState.assignment partialState.domains partialState.model :=
  ⟨partialState.assignment,partialState.domains,partialState.model,(fixedChangeSound)⟩
where
  fixedChangeSound : SemanticRefines partialState.assignment partialState.assignment partialState.domains partialState.domains
      partialState.model partialState.model :=
    ⟨fun _ => info_refines_refl _,fun _ _ => info_refines_refl _,fun _ => info_refines_refl _⟩

def main : IO Unit := do
  IO.println (String.ofList (formulas.map fun f => code (f.evalAlternatives Fin.elim0 [selfAlt])))
  for s in states do
    for result in comparison s do IO.println result

end OriginAlternativesCheck

def main := OriginAlternativesCheck.main
