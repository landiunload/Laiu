import Laiu.OriginRefinement

/-! Independent Python fixture checks actual old/new/cached results.
Every generated update carries evidence of non-replacement of known data. -/
open Laiu OriginSemantics OriginBinding OriginQuantification.Dependent
namespace OriginRefinementCheck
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
   .any (request (.variable (.inr 1))) body]

private def bs := updates [false,true]
private def ds := updates [[],[false],[true],[false,true]]
private def changes : List Change :=
  bs.flatMap (fun free => ds.flatMap (fun low => ds.flatMap (fun high =>
    bs.flatMap (fun p0 => bs.flatMap (fun p1 => bs.map (fun q =>
      ⟨free,low,high,p0,p1,q⟩))))))

private def evaluate (formula : Fm 0) (s : State) : Option Bool :=
  formula.eval Fin.elim0 s.assignment s.domains s.model

private structure Prepared where
  change : Change
  formula : Fm 0
  previous : Option Bool
  checked : previous = evaluate formula change.old

private def prepare (c : Change) (f : Fm 0) : Prepared :=
  ⟨c,f,evaluate f c.old,rfl⟩

private def updated (p : Prepared) (reuse : Bool) : Option Bool :=
  if reuse then p.formula.evalAfterRefinement Fin.elim0 p.previous p.checked p.change.sound
  else evaluate p.formula p.change.new

private def code : Option Bool → Char
  | none => '0'
  | some false => '1'
  | some true => '2'

private def comparison (c : Change) : String :=
  String.ofList <| formulas.flatMap fun f =>
    let p := prepare c f
    [code p.previous,code (updated p false),code (updated p true)]

private def checksum (jobs : List Prepared) (reuse : Bool) : Nat :=
  jobs.foldl (fun acc p => acc + (code (updated p reuse)).toNat) 0

private def benchmark (jobs : List Prepared) : IO Unit := do
  let known := jobs.countP (fun p => p.previous.isSome)
  IO.println s!"tasks {jobs.length} known {known}"
  for reuse in [false,true] do
    IO.println s!"warm {reuse} {checksum jobs reuse}"
  for i in List.range 7 do
    for reuse in (if i % 2 == 0 then [false,true] else [true,false]) do
      let start ← IO.monoNanosNow
      let result := checksum jobs reuse
      let elapsed := (← IO.monoNanosNow) - start
      IO.println s!"{reuse} {result} {elapsed}"

private def queryFixed : Fm 0 := .any (request (.entity false)) body
private def emptyState : State := ⟨none,some [],none,some true,some true,none⟩
private def changedDomain : State := ⟨none,some [false],none,some true,some true,none⟩
private def missingDomain : State := ⟨none,none,none,some true,some true,none⟩
private def unknownState : State := ⟨some false,none,none,none,none,none⟩
private def trueState : State := ⟨some false,none,none,some true,none,none⟩
private def falseState : State := ⟨some false,none,none,some false,none,none⟩

/-- Adding a member to a previously complete domain is a correction, not refinement. -/
example : evaluate queryFixed emptyState = some false ∧
    evaluate queryFixed changedDomain = some true ∧ evaluate queryFixed missingDomain = none := by decide
example : ¬ InfoRefines (some ([] : List Bool)) (some [false]) := by
  intro h
  have wrong := h [] rfl
  contradiction

/-- The conservative evaluator is not complete under all consistent total
truth replacements: a repeated unknown atom and its negation stay unknown. -/
private def excludedMiddle : Fm 0 := .orElse freeClaim (.negated freeClaim)
example : evaluate excludedMiddle unknownState = none ∧
    evaluate excludedMiddle trueState = some true ∧
    evaluate excludedMiddle falseState = some true := by decide

private def boundary : String := String.ofList
  [code (evaluate queryFixed missingDomain),code (evaluate queryFixed emptyState),
   code (evaluate queryFixed changedDomain),code (evaluate excludedMiddle unknownState),
   code (evaluate excludedMiddle trueState),code (evaluate excludedMiddle falseState)]

def main (args : List String) : IO Unit := do
  if args.contains "--bench" then
    -- Prepare outside timing: an existing cached result is an explicit input,
    -- never a claim that computing old and new is cheaper than new alone.
    for set in [changes.take 1500,(changes.reverse.take 1500).reverse] do
      let jobs := set.flatMap fun c => formulas.map (prepare c)
      benchmark jobs
  else
    IO.println boundary
    for c in changes do IO.println (comparison c)

end OriginRefinementCheck

def main := OriginRefinementCheck.main
