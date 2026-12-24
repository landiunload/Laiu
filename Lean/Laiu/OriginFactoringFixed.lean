import Laiu.OriginFactoringPass

/-! ORIGIN-16: a constructive fixed point for the guarded factoring pass.
The number of quantifier nodes is a structural measure, unlike the dynamic
resolver cost, which may remain zero when a rewrite changes the formula.
No decidable equality of claims, relation keys or model scope is required. -/
namespace Laiu.OriginQuantification.Dependent

open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

/-- Count explicit binder nodes, including fixed or unresolved domains.
    This is syntax size, not the number of runtime domain requests. -/
def Formula.quantifierCount {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) : Nat :=
  match formula with
  | .claim _ => 0
  | .negated body => body.quantifierCount
  | .andAlso left right | .orElse left right => left.quantifierCount + right.quantifierCount
  | .any _ body | .every _ body => body.quantifierCount + 1

private def rawConnect {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (existential : Bool) (left right : Formula E V R F D n) : Formula E V R F D n :=
  if existential then .orElse left right else .andAlso left right

private theorem join_measure {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (existential : Bool) (left right : Formula E V R F D n) :
    (factorJoin existential left right).quantifierCount ≤ left.quantifierCount + right.quantifierCount ∧
    ((factorJoin existential left right).quantifierCount = left.quantifierCount + right.quantifierCount →
      factorJoin existential left right = rawConnect existential left right) := by
  cases existential <;> cases left <;> cases right <;>
    simp [factorJoin, rawConnect, Formula.quantifierCount, factorPair, separatePair]
  all_goals split <;> simp [Formula.quantifierCount] <;> omega

/-- Equality of the node count implies exact syntactic equality of the
    formula, even without decidable equality for its atoms. -/
theorem factor_pass_measure {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) :
    formula.factorPass.quantifierCount ≤ formula.quantifierCount ∧
      (formula.factorPass.quantifierCount = formula.quantifierCount → formula.factorPass = formula) := by
  induction formula with
  | claim c => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | negated body ih =>
    simp only [Formula.factorPass, Formula.quantifierCount]
    exact ⟨ih.1, fun h => congrArg Formula.negated (ih.2 h)⟩
  | any domain body ih =>
    simp only [Formula.factorPass, Formula.quantifierCount]
    have le := ih.1
    constructor
    · omega
    · intro h
      rw [ih.2 (by omega)]
  | every domain body ih =>
    simp only [Formula.factorPass, Formula.quantifierCount]
    have le := ih.1
    constructor
    · omega
    · intro h
      rw [ih.2 (by omega)]
  | andAlso left right ihl ihr =>
    simp only [Formula.factorPass, Formula.quantifierCount]
    have jmeasure := join_measure false left.factorPass right.factorPass
    have ll := ihl.1
    have rr := ihr.1
    have jj := jmeasure.1
    constructor
    · omega
    · intro h
      have lh := ihl.2 (by omega)
      have rh := ihr.2 (by omega)
      rw [jmeasure.2 (by omega), lh, rh]
      rfl
  | orElse left right ihl ihr =>
    simp only [Formula.factorPass, Formula.quantifierCount]
    have jmeasure := join_measure true left.factorPass right.factorPass
    have ll := ihl.1
    have rr := ihr.1
    have jj := jmeasure.1
    constructor
    · omega
    · intro h
      have lh := ihl.2 (by omega)
      have rh := ihr.2 (by omega)
      rw [jmeasure.2 (by omega), lh, rh]
      rfl

theorem factor_pass_strict_if_changed {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (changed : formula.factorPass ≠ formula) :
    formula.factorPass.quantifierCount < formula.quantifierCount := by
  have measure := factor_pass_measure formula
  have le := measure.1
  by_cases same : formula.factorPass.quantifierCount = formula.quantifierCount
  · exact False.elim (changed (measure.2 same))
  · omega

private theorem passes_shift {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (steps : Nat) :
    formula.factorPass.factorPasses steps = formula.factorPasses (steps + 1) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    simp only [Formula.factorPasses]
    exact congrArg Formula.factorPass ih

private theorem passes_stable {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (steps : Nat) (stable : formula.factorPass = formula) :
    formula.factorPasses steps = formula := by
  induction steps with
  | zero => rfl
  | succ steps ih => simpa [Formula.factorPasses, ih] using stable

/-- At most the original binder count many passes suffice: if the measure
    does not decrease then the formula is already a fixed point. -/
theorem factor_passes_fixed_bound {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (fuel : Nat) (enough : formula.quantifierCount ≤ fuel) :
    (formula.factorPasses fuel).factorPass = formula.factorPasses fuel := by
  induction fuel generalizing formula with
  | zero =>
    have measure := factor_pass_measure formula
    have le := measure.1
    exact measure.2 (by omega)
  | succ fuel ih =>
    have measure := factor_pass_measure formula
    have le := measure.1
    by_cases same : formula.factorPass.quantifierCount = formula.quantifierCount
    · have stable := measure.2 same
      rw [passes_stable formula (fuel + 1) stable, stable]
    · have nextEnough : formula.factorPass.quantifierCount ≤ fuel := by omega
      have fixed := ih formula.factorPass nextEnough
      rw [passes_shift formula fuel] at fixed
      exact fixed

/-- Check only natural number equality for early termination; no comparison
    of entire claims or model keys, and no evaluator calls. -/
def Formula.factorUntil {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) : Nat → Formula E V R F D n
  | 0 => formula
  | fuel + 1 =>
    let next := formula.factorPass
    if next.quantifierCount = formula.quantifierCount then formula else next.factorUntil fuel

theorem factor_until_equiv {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (fuel : Nat) :
    formula.factorUntil fuel = formula.factorPasses fuel := by
  induction fuel generalizing formula with
  | zero => rfl
  | succ fuel ih =>
    by_cases same : formula.factorPass.quantifierCount = formula.quantifierCount
    · have stable := (factor_pass_measure formula).2 same
      simp [Formula.factorUntil, same, passes_stable formula (fuel + 1) stable]
    · simp [Formula.factorUntil, same, ih, passes_shift]

/-- A fixed point for this deterministic guarded pass, not a global optimum
    among all semantically equivalent formulas. -/
def Formula.factorFixed {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) : Formula E V R F D n :=
  formula.factorUntil formula.quantifierCount

theorem factor_fixed_stable {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) : formula.factorFixed.factorPass = formula.factorFixed := by
  simp only [Formula.factorFixed, factor_until_equiv]
  exact factor_passes_fixed_bound formula formula.quantifierCount (Nat.le_refl _)

theorem factor_fixed_idempotent {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) : formula.factorFixed.factorFixed = formula.factorFixed := by
  rw [show formula.factorFixed.factorFixed =
    formula.factorFixed.factorUntil formula.factorFixed.quantifierCount from rfl, factor_until_equiv]
  exact passes_stable _ _ (factor_fixed_stable formula)

theorem factor_fixed_eval {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool) :
    formula.factorFixed.eval bound free domains model = formula.eval bound free domains model := by
  simp only [Formula.factorFixed, factor_until_equiv, factor_passes_eval]

theorem factor_fixed_cost_le {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) :
    formula.factorFixed.lookupCount bound free domains ≤ formula.lookupCount bound free domains := by
  simp only [Formula.factorFixed, factor_until_equiv]
  exact factor_passes_cost_le formula formula.quantifierCount bound free domains


private abbrev Fm := Formula Bool Nat Nat Nat Nat
private def atom {n : Nat} (key : Nat) (a b : Argument Bool (Sum (Fin n) Nat)) : Fm n :=
  .claim ⟨⟨⟨key, 2⟩, [a, b], 7, rfl⟩, false⟩

private def wrap {n : Nat} (existential : Bool) (domain : Domain Bool (Sum (Fin n) Nat) Nat)
    (body : Fm (n + 1)) : Fm n :=
  if existential then .any domain body else .every domain body
private def combine {n : Nat} (existential : Bool) (left right : Fm n) : Fm n :=
  if existential then .orElse left right else .andAlso left right

private inductive Fixture where
  | same | middleDistinct | innerDistinct | outerDistinct
  deriving DecidableEq, BEq

private def fixtureFormula (fixture : Fixture) (outerQ midQ innerQ : Bool) : Fm 0 :=
  let outer : Domain Bool (Sum (Fin 0) Nat) Nat := .request 0 [.variable (.inr 0)]
  let outerRight : Domain Bool (Sum (Fin 0) Nat) Nat :=
    if fixture = .outerDistinct then .request 0 [.entity true] else outer
  let mid : Domain Bool (Sum (Fin 1) Nat) Nat := .request 1 [.variable (.inl 0)]
  let midRight : Domain Bool (Sum (Fin 1) Nat) Nat :=
    if fixture = .middleDistinct then .request 2 [.variable (.inl 0)] else mid
  let inner : Domain Bool (Sum (Fin 2) Nat) Nat :=
    .request 3 [.variable (.inl 1), .variable (.inl 0)]
  let innerRight : Domain Bool (Sum (Fin 2) Nat) Nat :=
    if fixture = .innerDistinct then .request 3 [.variable (.inl 0), .variable (.inl 1)] else inner
  combine outerQ
    (wrap outerQ outer (wrap midQ mid (wrap innerQ inner
      (atom 0 (.variable (.inl 2)) (.variable (.inl 0))))))
    (wrap outerQ outerRight (wrap midQ midRight (wrap innerQ innerRight
      (atom 1 (.variable (.inl 2)) (.variable (.inl 0))))))

private def resolver (outer a b : Option (List Bool)) : Domains Bool Nat := fun key args =>
  match key, args with
  | 0, [_] => outer
  | 1, [x] => if x then a else b
  | 2, [_] => b
  | 3, [x, _] => if x then b else a
  | _, _ => none

private def closed (formula : Fm 0) (freeValue : Option Bool)
    (domains : Domains Bool Nat) (model : Atom Bool Nat Nat → Option Bool) :=
  formula.eval Fin.elim0 (fun _ => freeValue) domains model
private def cost (formula : Fm 0) (freeValue : Option Bool) (domains : Domains Bool Nat) :=
  formula.lookupCount Fin.elim0 (fun _ => freeValue) domains

-- A separate recursive check for any remaining structurally mergeable pair.
private def noPair {n : Nat} (formula : Fm n) : Bool :=
  match formula with
  | .claim _ => true
  | .negated body => noPair body
  | .any _ body | .every _ body => noPair body
  | .andAlso left right =>
    let separate := match left, right with
      | .every a _, .every b _ => decide (a ≠ b)
      | _, _ => true
    separate && noPair left && noPair right
  | .orElse left right =>
    let separate := match left, right with
      | .any a _, .any b _ => decide (a ≠ b)
      | _, _ => true
    separate && noPair left && noPair right

private def triple := fixtureFormula .same true true true
private def allMembers := some [false, false, true]
private def fullResolver := resolver allMembers allMembers allMembers

example : triple.quantifierCount = 6 := by decide
example : (triple.factorPasses 1).quantifierCount = 5 := by decide
example : (triple.factorPasses 2).quantifierCount = 4 := by decide
example : (triple.factorPasses 3).quantifierCount = 3 := by decide
example : noPair (triple.factorPasses 2) = false := by decide
example : noPair triple.factorFixed = true := by decide
example : cost triple (some true) fullResolver = 26 := by decide
example : cost triple.factorFixed (some true) fullResolver = 13 := by decide
example : cost triple.factorFixed none fullResolver = 0 := by decide
example : triple.factorFixed.quantifierCount = 3 := by decide
example : closed triple.factorFixed (some true) (resolver none none none) (fun _ => none) = none := by decide
example : closed triple.factorFixed (some true) (resolver (some []) none none) (fun _ => none) = some false := by decide

private def fixedPair : Fm 0 := .andAlso
  (.every (.fixed [false, true]) (atom 0 (.variable (.inl 0)) (.variable (.inl 0))))
  (.every (.fixed [false, true]) (atom 1 (.variable (.inl 0)) (.variable (.inl 0))))

/-- Dynamic cost may stay zero despite a genuine structural rewrite. -/
theorem zero_lookup_change :
    cost fixedPair none fullResolver = 0 ∧ cost fixedPair.factorPass none fullResolver = 0 ∧
      fixedPair.factorPass.quantifierCount < fixedPair.quantifierCount := by decide

example : noPair (.negated triple.factorFixed) = true := by decide
example : (Formula.negated triple).factorFixed.quantifierCount = 3 := by decide
example : (fixtureFormula .middleDistinct true true true).factorFixed.quantifierCount = 5 := by decide
example : (fixtureFormula .innerDistinct true true true).factorFixed.quantifierCount = 4 := by decide
example : (fixtureFormula .outerDistinct true true true).factorFixed.quantifierCount = 6 := by decide

-- Independent finite oracle: direct finite truth and closed-form cost
-- of each nesting level, plus the exact number of eliminated binders.
private def options : List (Option Bool) := [none, some false, some true]
private def outerOptions : List (Option (List Bool)) := [none, some [], some [false], allMembers]
private def innerOptions : List (Option (List Bool)) := [none, some [], allMembers]
private def allTables : List (Bool → Bool → Option Bool) :=
  options.flatMap (fun a => options.flatMap (fun b =>
    options.flatMap (fun c => options.map (fun d => fun x y =>
      match x, y with
      | false, false => a | false, true => b
      | true, false => c | true, true => d))))
private def tableModel (table : Bool → Bool → Option Bool) (a : Atom Bool Nat Nat) : Option Bool :=
  if a.scope != 7 then none else
    match a.arguments with
    | [_, y] => if a.relation.key == 0 then table false y else
        if a.relation.key == 1 then table true y else none
    | _ => none

private def refQuant (existential : Bool) (members : Option (List Bool))
    (truth : Bool → Option Bool) : Option Bool :=
  match members with
  | none => none
  | some items =>
    if items.any (fun e => truth e == some existential) then some existential
    else if items.all (fun e => truth e == some (!existential)) then some (!existential)
    else none

private def rank : Option Bool → Nat
  | some false => 0 | none => 1 | some true => 2
private def fromRank (n : Nat) : Option Bool :=
  if n == 0 then some false else if n == 2 then some true else none
private def refCombine (existential : Bool) (a b : Option Bool) : Option Bool :=
  fromRank (if existential then max (rank a) (rank b) else min (rank a) (rank b))

private def refMid (right : Bool) (fixture : Fixture) (x : Bool)
    (a b : Option (List Bool)) : Option (List Bool) :=
  if (right && fixture == .middleDistinct) || !x then b else a
private def refInner (right : Bool) (fixture : Fixture) (x y : Bool)
    (a b : Option (List Bool)) : Option (List Bool) :=
  if (if right && fixture == .innerDistinct then y else x) then b else a

private def refValue (table : Bool → Bool → Option Bool) (fixture : Fixture)
    (outerQ midQ innerQ : Bool) (freeValue : Option Bool) (outer a b : Option (List Bool)) : Option Bool :=
  let branch := fun right =>
    let known := freeValue.isSome || (right && fixture == .outerDistinct)
    let members := if known then outer else none
    refQuant outerQ members (fun x =>
      refQuant midQ (refMid right fixture x a b) (fun y =>
        refQuant innerQ (refInner right fixture x y a b) (table right)))
  refCombine outerQ (branch false) (branch true)

private def refCounts (fixture : Fixture) (outerQ midQ innerQ : Bool) (freeValue : Option Bool)
    (outer a b : Option (List Bool)) : Nat × Nat × Nat :=
  let mergeOuter := fixture != .outerDistinct
  let mergeMid := mergeOuter && fixture != .middleDistinct && outerQ == midQ
  let mergeInner := mergeMid && fixture != .innerDistinct && outerQ == innerQ
  let count := fun p : Bool => if p then 1 else 0
  let leftKnown := freeValue.isSome
  let rightKnown := leftKnown || fixture == .outerDistinct
  let members := outer.getD []
  let nested := fun right => (members.map (fun x => 1 + ((refMid right fixture x a b).getD []).length)).sum
  let initialCost := (if leftKnown then 1 + nested false else 0) +
    (if rightKnown then 1 + nested true else 0)
  let outerSave := if mergeOuter && leftKnown then 1 else 0
  let midSave := if mergeMid && leftKnown then members.length else 0
  let innerSave := if mergeInner && leftKnown then
    (members.map (fun x => ((refMid false fixture x a b).getD []).length)).sum else 0
  (6 - count mergeOuter - count mergeMid - count mergeInner,
    initialCost, initialCost - outerSave - midSave - innerSave)

private def fixedCase (table : Bool → Bool → Option Bool) (fixture : Fixture)
    (outerQ midQ innerQ : Bool) (freeValue : Option Bool) (outer a b : Option (List Bool)) : Bool :=
  let original := fixtureFormula fixture outerQ midQ innerQ
  let fixed := original.factorFixed
  let domains := resolver outer a b
  let model := tableModel table
  let expected := refValue table fixture outerQ midQ innerQ freeValue outer a b
  let (nodes, beforeCost, afterCost) := refCounts fixture outerQ midQ innerQ freeValue outer a b
  (closed original freeValue domains model == expected) &&
    (closed fixed freeValue domains model == expected) &&
    (cost original freeValue domains == beforeCost) &&
    (cost fixed freeValue domains == afterCost) &&
    (fixed.quantifierCount == nodes) &&
    (fixed.factorPass.quantifierCount == nodes) &&
    noPair fixed

private def booleans := [false, true]
private def fixtures := [Fixture.same, .middleDistinct, .innerDistinct, .outerDistinct]
private def fixedMatrix : List Bool := allTables.flatMap (fun table =>
  outerOptions.flatMap (fun outer => innerOptions.flatMap (fun a => innerOptions.flatMap (fun b =>
    fixtures.flatMap (fun fixture => booleans.flatMap (fun outerQ =>
      booleans.flatMap (fun midQ => booleans.flatMap (fun innerQ =>
        options.map (fun freeValue => fixedCase table fixture outerQ midQ innerQ freeValue outer a b)))))))))

example : fixedMatrix.length = 279936 := by native_decide
example : fixedMatrix.all id = true := by native_decide


private def countCase (fixture : Fixture) (outerQ midQ innerQ : Bool) (freeValue : Option Bool)
    (outer a b : Option (List Bool)) : Nat × Nat × Nat × Nat :=
  let original := fixtureFormula fixture outerQ midQ innerQ
  let fixed := original.factorFixed
  let domains := resolver outer a b
  (original.quantifierCount, fixed.quantifierCount, cost original freeValue domains, cost fixed freeValue domains)
private def countMatrix : List (Nat × Nat × Nat × Nat) :=
  outerOptions.flatMap (fun outer => innerOptions.flatMap (fun a => innerOptions.flatMap (fun b =>
    fixtures.flatMap (fun fixture => booleans.flatMap (fun outerQ =>
      booleans.flatMap (fun midQ => booleans.flatMap (fun innerQ =>
        options.map (fun freeValue => countCase fixture outerQ midQ innerQ freeValue outer a b))))))))

example : countMatrix.length = 3456 := by native_decide
example : (countMatrix.map Prod.fst).sum = 20736 := by native_decide
example : (countMatrix.map (fun v => v.2.1)).sum = 17064 := by native_decide
example : (countMatrix.map (fun v => v.2.2.1)).sum = 14688 := by native_decide
example : (countMatrix.map (fun v => v.2.2.2)).sum = 12240 := by native_decide

end Laiu.OriginQuantification.Dependent
