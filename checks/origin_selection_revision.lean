import Laiu.OriginSelectionRevision

/-! Independent finite comparisons of explicit selection revisions. -/
open Laiu OriginSemantics OriginBinding OriginQuantification.Dependent
namespace OriginSelectionRevisionCheck

private def allLists {A : Type} (items : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => [] :: items.flatMap (fun x => (allLists items n).map (fun xs => x::xs))

private def keyCode (n : Nat) : Char := Char.ofNat (48+n)
private def boolCode (b : Bool) : Char := if b then '1' else '0'
private def valueCode : Option Bool → Char
  | none => 'U'
  | some b => boolCode b

private def approve (mask source event : Nat) : Bool := mask.testBit (source*2+event)
private def genericFacts : List (CheckedFacts Nat Bool) :=
  (allLists ([0,1,2].flatMap fun k => [false,true].map fun b => (k,b)) 2).filterMap fun rows =>
    match CheckedFacts.fromRecords rows with
    | .error _ => none
    | .ok facts => some facts

private def generic (old new : CheckedFacts Nat Bool) : String :=
  String.ofList ((lostKnown old new).flatMap fun (k,b) => [keyCode k,boolCode b])

private abbrev AtomKey := Atom Bool Nat Nat
private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev State := FiniteKnowledge Bool Nat Nat Nat Nat
private abbrev ReportState := ReportedKnowledge Nat Nat Bool Nat Nat Nat Nat
private def atom0 : AtomKey := ⟨⟨0,1⟩,[false],0,rfl⟩
private def atom1 : AtomKey := ⟨⟨0,1⟩,[true],0,rfl⟩
private def lowKey : Nat × List Bool := (0,[false])
private def highKey : Nat × List Bool := (0,[true])

private def options {K A : Type} (key : K) (a b : A) : List (List (FactReport Nat Nat K A)) :=
  [[],[⟨0,0,key,none⟩],[⟨0,0,key,some a⟩],[⟨1,1,key,some b⟩],
    [⟨0,0,key,some a⟩,⟨1,1,key,some b⟩],
    [⟨0,1,key,some a⟩,⟨1,0,key,some a⟩],
    [⟨0,0,key,some a⟩,⟨0,0,key,some b⟩]]

private def states : List ReportState :=
  (options 0 false true).flatMap fun f => (options lowKey ([] : List Bool) [false]).flatMap fun d =>
    (options atom0 false true).map fun a => ⟨f,d,a⟩

private def atom {n : Nat} (arg : Argument Bool (Sum (Fin n) Nat)) : Fm n :=
  .claim ⟨⟨⟨0,1⟩,[arg],0,rfl⟩,false⟩
private def freeClaim : Fm 0 := atom (.variable (.inr 0))
private def body : Fm 1 := atom (.variable (.inl 0))
private def query : Domain Bool (Sum (Fin 0) Nat) Nat := .request 0 [.variable (.inr 0)]
private def existsFree : Fm 0 := .any query body
private def allFree : Fm 0 := .every query body
private def forms : List (Fm 0) :=
  [freeClaim,.negated freeClaim,existsFree,allFree,
   .andAlso existsFree (.negated allFree),.orElse freeClaim (.negated freeClaim)]

private def stateCode (s : State) : String :=
  let view := s.state
  String.ofList [valueCode (view.free 0),valueCode (view.free 1),
    (match view.domains 0 [false] with | none => 'U' | some [] => '0' | some [false] => '1' | _ => '?'),
    (if (view.domains 0 [true]).isNone then 'U' else '?'),
    valueCode (view.model atom0),valueCode (view.model atom1)] ++ "|" ++
    String.ofList (forms.map fun f => valueCode (f.eval Fin.elim0 view.free view.domains view.model))

private def conflictCode : KnowledgeConflict Bool Nat Nat Nat Nat → String
  | .free key => "F" ++ String.singleton (keyCode key)
  | .domain key => if key == lowKey then "D0" else "D?"
  | .atom key => if key == atom0 then "A0" else "A?"

private def lossCode (old new : State) : String :=
  let losses := old.losses new
  String.ofList [
    (if losses.noneLost then '1' else '0'),
    (match losses.free with | [] => '-' | [(0,b)] => boolCode b | _ => '?'),
    (match losses.domains with | [] => '-' | [((0,[false]),[])] => '0' |
      [((0,[false]),[false])] => '1' | _ => '?'),
    (match losses.atoms with | [] => '-' | [(k,b)] => if k == atom0 then boolCode b else '?' | _ => '?')]

private def revised (s : ReportState) (old new : Nat) : String :=
  match s.revise (approve old) (approve new) with
  | .error (.before c) => "B" ++ conflictCode c
  | .error (.after c) => "A" ++ conflictCode c
  | .ok (before,after) => "O" ++ lossCode before after ++ "|" ++
    stateCode before ++ "|" ++ stateCode after

def main : IO Unit := do
  for old in genericFacts do
    for new in genericFacts do IO.println (generic old new)
  IO.println "--typed--"
  for s in states do
    for old in List.range 16 do
      for new in List.range 16 do IO.println (revised s old new)

end OriginSelectionRevisionCheck

def main := OriginSelectionRevisionCheck.main
