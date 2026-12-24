import Laiu.OriginFactoringFixed

/-! ORIGIN-17: compose explicit-negation normalization with the guarded
domain factoring fixed point. Normalization preserves the dynamic eager
lookup count, not just the static trace. Factoring retains normal form.
The resulting pipeline has a fixed point under these two operations;
this is not a global optimum among all equivalent formulas. -/
namespace Laiu.OriginQuantification.Dependent

open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

/-- Under this pure eager model each binder resolves the same domain in
    the same environment before and after normalization, even when missing.
    Changing polarity never creates or removes a resolver call. -/
theorem normalize_lookup_count {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (inverted : Bool)
    (bound : Fin n → E) (free : V → Option E) (domains : Domains E D) :
    (formula.normalize inverted).lookupCount bound free domains =
      formula.lookupCount bound free domains := by
  induction formula generalizing inverted with
  | claim c => cases inverted <;> rfl
  | negated body ih => cases inverted <;> simp [Formula.normalize, Formula.lookupCount, ih]
  | andAlso left right ihl ihr =>
    cases inverted <;> simp [Formula.normalize, Formula.lookupCount, ihl, ihr]
  | orElse left right ihl ihr =>
    cases inverted <;> simp [Formula.normalize, Formula.lookupCount, ihl, ihr]
  | any domain body ih =>
    cases inverted <;>
      simp only [Formula.normalize, Bool.false_eq_true, ite_false, ite_true, Formula.lookupCount] <;>
      cases domain.resolve (environment bound free) domains <;>
      simp [ih]
  | every domain body ih =>
    cases inverted <;>
      simp only [Formula.normalize, Bool.false_eq_true, ite_false, ite_true, Formula.lookupCount] <;>
      cases domain.resolve (environment bound free) domains <;>
      simp [ih]

/-- A formula already in this normal form is structurally unchanged by
    positive normalization. This does not compare the underlying claims. -/
theorem normalize_normal_identity {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (normal : formula.isNormal = true) :
    formula.normalize false = formula := by
  induction formula with
  | claim c => rfl
  | negated body ih => cases body <;> simp_all [Formula.isNormal, Formula.normalize]
  | andAlso left right ihl ihr => simp_all [Formula.isNormal, Formula.normalize]
  | orElse left right ihl ihr => simp_all [Formula.isNormal, Formula.normalize]
  | any domain body ih => simp_all [Formula.isNormal, Formula.normalize]
  | every domain body ih => simp_all [Formula.isNormal, Formula.normalize]

private theorem join_normal {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (existential : Bool) (left right : Formula E V R F D n)
    (ln : left.isNormal = true) (rn : right.isNormal = true) :
    (factorJoin existential left right).isNormal = true := by
  cases existential <;> cases left <;> cases right <;>
    simp_all [factorJoin, factorPair, separatePair, Formula.isNormal]
  all_goals split <;> simp_all [Formula.isNormal]

theorem factor_pass_preserves_normal {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (normal : formula.isNormal = true) :
    formula.factorPass.isNormal = true := by
  induction formula with
  | claim c => rfl
  | negated body ih => cases body <;> simp_all [Formula.isNormal, Formula.factorPass]
  | andAlso left right ihl ihr =>
    simp only [Formula.isNormal, Bool.and_eq_true] at normal
    exact join_normal false _ _ (ihl normal.1) (ihr normal.2)
  | orElse left right ihl ihr =>
    simp only [Formula.isNormal, Bool.and_eq_true] at normal
    exact join_normal true _ _ (ihl normal.1) (ihr normal.2)
  | any domain body ih => exact ih normal
  | every domain body ih => exact ih normal

theorem factor_passes_preserve_normal {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (steps : Nat) (normal : formula.isNormal = true) :
    (formula.factorPasses steps).isNormal = true := by
  induction steps with
  | zero => exact normal
  | succ steps ih => exact factor_pass_preserves_normal _ ih

theorem factor_fixed_preserves_normal {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (normal : formula.isNormal = true) :
    formula.factorFixed.isNormal = true := by
  simp only [Formula.factorFixed, factor_until_equiv]
  exact factor_passes_preserve_normal formula _ normal

/-- First expose the lawful dual connectives; then reach the deterministic
    guarded factoring fixed point. No reinterpretation of any claim. -/
def Formula.optimizeNormal {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) : Formula E V R F D n :=
  (formula.normalize false).factorFixed

theorem optimize_normal_eval {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool) :
    formula.optimizeNormal.eval bound free domains model = formula.eval bound free domains model := by
  simp [Formula.optimizeNormal, factor_fixed_eval, normalize_eval]

theorem optimize_normal_cost_le {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) :
    formula.optimizeNormal.lookupCount bound free domains ≤ formula.lookupCount bound free domains := by
  unfold Formula.optimizeNormal
  have h := factor_fixed_cost_le (formula.normalize false) bound free domains
  rw [normalize_lookup_count] at h
  exact h

theorem optimize_normal_fixed {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) :
    formula.optimizeNormal.isNormal = true ∧
      formula.optimizeNormal.factorPass = formula.optimizeNormal := by
  exact ⟨factor_fixed_preserves_normal _ (normalize_is_normal formula false), factor_fixed_stable _⟩

theorem optimize_normal_idempotent {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) :
    formula.optimizeNormal.optimizeNormal = formula.optimizeNormal := by
  have normal := (optimize_normal_fixed formula).1
  change (formula.normalize false).factorFixed.isNormal = true at normal
  change ((formula.normalize false).factorFixed.normalize false).factorFixed =
    (formula.normalize false).factorFixed
  rw [normalize_normal_identity _ normal, factor_fixed_idempotent]


private abbrev Fm := Formula Bool Nat Nat Nat Nat
private def atom {n : Nat} (key : Nat) (intrinsic : Bool)
    (a b : Argument Bool (Sum (Fin n) Nat)) : Fm n :=
  .claim ⟨⟨⟨key, 2⟩, [a, b], 7, rfl⟩, intrinsic⟩

private def wrap {n : Nat} (existential : Bool) (domain : Domain Bool (Sum (Fin n) Nat) Nat)
    (body : Fm (n + 1)) : Fm n :=
  if existential then .any domain body else .every domain body
private def combine {n : Nat} (existential : Bool) (left right : Fm n) : Fm n :=
  if existential then .orElse left right else .andAlso left right
private def negateIf {n : Nat} (negative : Bool) (formula : Fm n) : Fm n :=
  if negative then .negated formula else formula

private inductive Fixture where
  | same | reversed | otherKey
  deriving DecidableEq, BEq

private structure Pattern where
  connective : Bool
  leftQ : Bool
  rightQ : Bool
  outerNeg : Bool
  leftNeg : Bool
  rightNeg : Bool

private def exposed : Pattern := ⟨true, false, false, false, true, true⟩
private def patterns : List Pattern :=
  [exposed,
   ⟨false, true, true, false, true, true⟩,
   ⟨true, true, true, false, false, false⟩,
   ⟨false, false, false, false, false, false⟩,
   ⟨true, false, false, true, false, false⟩,
   ⟨false, false, false, true, false, false⟩,
   ⟨true, false, true, false, true, false⟩,
   ⟨false, true, true, false, true, false⟩]

private def outerMembers : List Bool := [false, false, true]

private def fixtureFormula (fixture : Fixture) (pattern : Pattern) (outerQ : Bool) : Fm 0 :=
  let leftDomain : Domain Bool (Sum (Fin 1) Nat) Nat :=
    .request 0 [.variable (.inl 0), .variable (.inr 0)]
  let rightDomain : Domain Bool (Sum (Fin 1) Nat) Nat :=
    match fixture with
    | .same => leftDomain
    | .reversed => .request 0 [.variable (.inr 0), .variable (.inl 0)]
    | .otherKey => .request 1 [.variable (.inl 0), .variable (.inr 0)]
  wrap outerQ (.fixed outerMembers) (negateIf pattern.outerNeg
    (combine pattern.connective
      (negateIf pattern.leftNeg (wrap pattern.leftQ leftDomain
        (atom 0 false (.variable (.inl 1)) (.variable (.inl 0)))))
      (negateIf pattern.rightNeg (wrap pattern.rightQ rightDomain
        (atom 1 true (.variable (.inl 1)) (.variable (.inl 0)))))))

private def resolver (a b : Option (List Bool)) : Domains Bool Nat := fun key args =>
  match key, args with
  | 0, [x, _] => if x then b else a
  | 1, [_, _] => b
  | _, _ => none

private def closed (formula : Fm 0) (freeValue : Option Bool)
    (domains : Domains Bool Nat) (model : Atom Bool Nat Nat → Option Bool) :=
  formula.eval Fin.elim0 (fun _ => freeValue) domains model
private def cost (formula : Fm 0) (freeValue : Option Bool) (domains : Domains Bool Nat) :=
  formula.lookupCount Fin.elim0 (fun _ => freeValue) domains

private def exposedFormula := fixtureFormula .same exposed false
private def fullResolver := resolver (some [false, true]) (some [false, true])
private def missingResolver := resolver none none

/-- Standalone factoring cannot see through the two explicit negations.
    Normalization exposes the legal existential-disjunction pair. -/
theorem normalization_exposes_pair :
    cost exposedFormula.factorFixed (some true) fullResolver = 6 ∧
      cost exposedFormula.optimizeNormal (some true) fullResolver = 3 := by decide

example : exposedFormula.factorFixed.quantifierCount = 3 := by decide
example : (exposedFormula.normalize false).quantifierCount = 3 := by decide
example : exposedFormula.optimizeNormal.quantifierCount = 2 := by decide
example : exposedFormula.optimizeNormal.isNormal = true := by decide
example : cost exposedFormula.optimizeNormal (some true) missingResolver = 3 := by decide
example : cost exposedFormula.optimizeNormal none fullResolver = 0 := by decide
example : closed exposedFormula.optimizeNormal (some true) missingResolver (fun _ => none) = none := by decide
example : closed exposedFormula.optimizeNormal (some true) (resolver (some []) (some []))
    (fun _ => none) = some false := by decide
example : (fixtureFormula .reversed exposed false).optimizeNormal.quantifierCount = 3 := by decide
example : (fixtureFormula .otherKey exposed false).optimizeNormal.quantifierCount = 3 := by decide
example : cost (fixtureFormula .reversed exposed false).optimizeNormal (some true) fullResolver = 6 := by decide
example : cost (fixtureFormula .otherKey exposed false).optimizeNormal (some true) fullResolver = 6 := by decide

-- Independent finite truth oracle: use tag interpretation and rank
-- rather than either actual transformation or the formula evaluator.
private def options : List (Option Bool) := [none, some false, some true]
private def domainOptions : List (Option (List Bool)) :=
  [none, some [], some [false], some [false, true]]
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
private def refNeg (negative : Bool) (value : Option Bool) : Option Bool :=
  if negative then fromRank (2 - rank value) else value

private def refValue (table : Bool → Bool → Option Bool) (fixture : Fixture)
    (pattern : Pattern) (outerQ : Bool) (freeValue : Option Bool) (a b : Option (List Bool)) : Option Bool :=
  refQuant outerQ (some outerMembers) (fun x =>
    let leftDomain := freeValue.bind (fun _ => if x then b else a)
    let rightDomain := freeValue.bind (fun z =>
      match fixture with
      | .same => if x then b else a
      | .reversed => if z then b else a
      | .otherKey => b)
    let left := refNeg pattern.leftNeg (refQuant pattern.leftQ leftDomain (table false))
    -- Right Claim has its own intrinsic negative polarity; it must not
    -- disappear when explicit negation is normalized or factored.
    let right := refNeg pattern.rightNeg
      (refQuant pattern.rightQ rightDomain (fun y => refNeg true (table true y)))
    refNeg pattern.outerNeg (refCombine pattern.connective left right))

private def refOriginalMerge (fixture : Fixture) (p : Pattern) : Bool :=
  fixture == .same && !p.leftNeg && !p.rightNeg &&
    p.connective == p.leftQ && p.connective == p.rightQ
private def refNormalMerge (fixture : Fixture) (p : Pattern) : Bool :=
  let c := p.connective != p.outerNeg
  let l := p.leftQ != (p.outerNeg != p.leftNeg)
  let r := p.rightQ != (p.outerNeg != p.rightNeg)
  fixture == .same && c == l && c == r

private def expectedCost (freeValue : Option Bool) (merged : Bool) : Nat :=
  if freeValue.isSome then (if merged then 3 else 6) else 0
private def expectedNodes (merged : Bool) : Nat := if merged then 2 else 3

private def pipelineCase (table : Bool → Bool → Option Bool) (fixture : Fixture)
    (pattern : Pattern) (outerQ : Bool) (freeValue : Option Bool) (a b : Option (List Bool)) : Bool :=
  let original := fixtureFormula fixture pattern outerQ
  let normalized := original.normalize false
  let inverted := original.normalize true
  let standalone := original.factorFixed
  let optimized := original.optimizeNormal
  let domains := resolver a b
  let model := tableModel table
  let expected := refValue table fixture pattern outerQ freeValue a b
  let preMerge := refOriginalMerge fixture pattern
  let postMerge := refNormalMerge fixture pattern
  (closed original freeValue domains model == expected) &&
    (closed normalized freeValue domains model == expected) &&
    (closed inverted freeValue domains model == refNeg true expected) &&
    (closed standalone freeValue domains model == expected) &&
    (closed optimized freeValue domains model == expected) &&
    (cost original freeValue domains == expectedCost freeValue false) &&
    (cost normalized freeValue domains == expectedCost freeValue false) &&
    (cost inverted freeValue domains == expectedCost freeValue false) &&
    (cost standalone freeValue domains == expectedCost freeValue preMerge) &&
    (cost optimized freeValue domains == expectedCost freeValue postMerge) &&
    (optimized.quantifierCount == expectedNodes postMerge) &&
    optimized.isNormal && (optimized.factorPass.quantifierCount == optimized.quantifierCount)

private def booleans := [false, true]
private def fixtures := [Fixture.same, .reversed, .otherKey]
private def pipelineMatrix : List Bool := allTables.flatMap (fun table =>
  domainOptions.flatMap (fun a => domainOptions.flatMap (fun b =>
    fixtures.flatMap (fun fixture => patterns.flatMap (fun pattern =>
      booleans.flatMap (fun outerQ => options.map (fun freeValue =>
        pipelineCase table fixture pattern outerQ freeValue a b)))))))

example : pipelineMatrix.length = 186624 := by native_decide
example : pipelineMatrix.all id = true := by native_decide


private def countCase (fixture : Fixture) (pattern : Pattern) (outerQ : Bool)
    (freeValue : Option Bool) (a b : Option (List Bool)) : Nat × Nat × Nat × Nat :=
  let original := fixtureFormula fixture pattern outerQ
  let domains := resolver a b
  (cost original freeValue domains, cost (original.normalize false) freeValue domains,
    cost original.factorFixed freeValue domains, cost original.optimizeNormal freeValue domains)

private def countMatrix : List (Nat × Nat × Nat × Nat) :=
  domainOptions.flatMap (fun a => domainOptions.flatMap (fun b =>
    fixtures.flatMap (fun fixture => patterns.flatMap (fun pattern =>
      booleans.flatMap (fun outerQ => options.map (fun freeValue =>
        countCase fixture pattern outerQ freeValue a b))))))

example : countMatrix.length = 2304 := by native_decide
example : (countMatrix.map Prod.fst).sum = 9216 := by native_decide
example : (countMatrix.map (fun v => v.2.1)).sum = 9216 := by native_decide
example : (countMatrix.map (fun v => v.2.2.1)).sum = 8640 := by native_decide
example : (countMatrix.map (fun v => v.2.2.2)).sum = 8064 := by native_decide

end Laiu.OriginQuantification.Dependent
