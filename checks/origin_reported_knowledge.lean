import Laiu.OriginReportedKnowledge

/-! Independent finite checks of selection, order, support and actual
semantic projection. All source/event labels are synthetic. -/
open Laiu OriginSemantics OriginBinding OriginQuantification.Dependent
namespace OriginReportedKnowledgeCheck

private def allLists {A : Type} (items : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => [] :: items.flatMap (fun x => (allLists items n).map (fun xs => x::xs))

private def keyCode (n : Nat) : Char := Char.ofNat (48+n)
private def boolCode (b : Bool) : Char := if b then '1' else '0'
private def valueCode : Option Bool → Char
  | none => 'U'
  | some b => boolCode b

private def approve (mask source event : Nat) : Bool := mask.testBit (source*2+event)
private abbrev Rpt := FactReport Nat Nat Nat Bool
private def reports : List Rpt :=
  [0,1].flatMap fun s => [0,1].flatMap fun e => [0,1].flatMap fun k =>
    [none,some false,some true].map fun v => ⟨s,e,k,v⟩

private def sourceCodes (rows : List Rpt) : String :=
  String.ofList (rows.flatMap fun r => [keyCode r.source,keyCode r.event])
private def selectedCodes (rows : List (Nat × Bool)) : String :=
  String.ofList (rows.flatMap fun (k,v) => [keyCode k,boolCode v])

private def generic (rows : List Rpt) (mask : Nat) : String :=
  let accepted := approve mask
  let outcome := match projectReports accepted rows with
    | .error key => "E" ++ String.singleton (keyCode key)
    | .ok facts => "O" ++ selectedCodes facts.rows ++ "|" ++
      String.ofList ([0,1,2].map (fun k => valueCode (facts.read k)))
  outcome ++ "|" ++ selectedCodes (selectedRows accepted rows) ++ "|" ++
    String.intercalate ";" ([0,1].flatMap fun k => [false,true].map fun v =>
      sourceCodes (supportingReports accepted rows k v))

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

private def typed (s : ReportState) (mask : Nat) : String :=
  match s.project (approve mask) with
  | .error (.free key) => "F" ++ String.singleton (keyCode key)
  | .error (.domain key) => if key == lowKey then "D0" else "D?"
  | .error (.atom key) => if key == atom0 then "A0" else "A?"
  | .ok facts => "O" ++ stateCode facts

def main : IO Unit := do
  for rows in allLists reports 2 do
    for mask in List.range 16 do IO.println (generic rows mask)
  IO.println "--typed--"
  for s in states do
    for mask in List.range 16 do IO.println (typed s mask)

end OriginReportedKnowledgeCheck

def main := OriginReportedKnowledgeCheck.main
