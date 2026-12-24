import Laiu.OriginNormalOptimization

/-! ORIGIN-18: independent of the model, retain an ordered structural
trace of the complete original open claims, their binder depth and the
parity of explicit formula-level negation on each path. The claim itself
retains its intrinsic polarity. This is not a trace of binder events or
runtime evaluations, and does not identify independent witnesses. -/
namespace Laiu.OriginQuantification.Dependent

open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

/-- An occurrence stores the original type-indexed open claim itself, not
    its evaluation, a lossy key or a flattened list of entities. -/
abbrev ClaimOccurrence (E : Type u) (V : Type v) (R : Type w) (F : Type z) :=
  Σ n : Nat, OpenClaim E (Sum (Fin n) V) R F × Bool

/-- Ordered occurrences preserve duplicates. The Boolean is only the
    explicit negation accumulated along the formula path; it does not
    overwrite the independent intrinsic Claim.negative field. -/
def Formula.claimTrace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (inverted : Bool := false) :
    List (ClaimOccurrence E V R F) :=
  match formula with
  | .claim c => [⟨n, c, inverted⟩]
  | .negated body => body.claimTrace (!inverted)
  | .andAlso left right | .orElse left right =>
    left.claimTrace inverted ++ right.claimTrace inverted
  | .any _ body | .every _ body => body.claimTrace inverted

/-- Relate both explicit polarities under any enclosing polarity.
    This includes independent intrinsic Claim.negative unchanged. -/
theorem normalize_claim_trace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (inverted enclosing : Bool) :
    (formula.normalize inverted).claimTrace enclosing = formula.claimTrace (inverted != enclosing) := by
  induction formula generalizing inverted enclosing <;>
    cases inverted <;> cases enclosing <;> simp_all [Formula.normalize, Formula.claimTrace]

private theorem join_claim_trace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (existential : Bool) (left right : Formula E V R F D n) (inverted : Bool) :
    (factorJoin existential left right).claimTrace inverted =
      left.claimTrace inverted ++ right.claimTrace inverted := by
  cases existential <;> cases left <;> cases right <;>
    simp [factorJoin, factorPair, separatePair, Formula.claimTrace]
  all_goals split <;> simp [Formula.claimTrace]

theorem factor_pass_claim_trace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (inverted : Bool) :
    formula.factorPass.claimTrace inverted = formula.claimTrace inverted := by
  induction formula generalizing inverted <;> cases inverted <;>
    simp_all [Formula.factorPass, Formula.claimTrace, join_claim_trace]

theorem factor_passes_claim_trace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (steps : Nat) (inverted : Bool) :
    (formula.factorPasses steps).claimTrace inverted = formula.claimTrace inverted := by
  induction steps with
  | zero => rfl
  | succ steps ih => simpa [Formula.factorPasses, factor_pass_claim_trace] using ih

theorem factor_until_claim_trace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (fuel : Nat) (inverted : Bool) :
    (formula.factorUntil fuel).claimTrace inverted = formula.claimTrace inverted := by
  rw [factor_until_equiv, factor_passes_claim_trace]

theorem factor_fixed_claim_trace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (inverted : Bool) :
    formula.factorFixed.claimTrace inverted = formula.claimTrace inverted := by
  exact factor_until_claim_trace formula formula.quantifierCount inverted

/-- Exact ordered identity of all original atom occurrences, including
    arguments, arity, scope, intrinsic polarity and explicit parity.
    The number or identity of binder events is deliberately not asserted. -/
theorem optimize_normal_claim_trace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (inverted : Bool) :
    formula.optimizeNormal.claimTrace inverted = formula.claimTrace inverted := by
  simp [Formula.optimizeNormal, factor_fixed_claim_trace, normalize_claim_trace]


private abbrev Fm := Formula Bool Nat Nat Nat Nat
private def atom {n : Nat} (key scope : Nat) (intrinsic : Bool)
    (args : List (Argument Bool (Sum (Fin n) Nat))) : Fm n :=
  .claim ⟨⟨⟨key, args.length⟩, args, scope, rfl⟩, intrinsic⟩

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

private structure Fields where
  leftIntrinsic : Bool
  rightIntrinsic : Bool
  swap : Bool
  otherFree : Bool
  sameRelation : Bool
  sameScope : Bool
  shortArity : Bool

private def outerMembers : List Bool := [false, false, true]
private def top : Fm 0 := atom 5 19 false [.variable (.inr 9)]
private def mid : Fm 1 := atom 3 13 true [.variable (.inl 0), .entity false]

private def leftAtom (fields : Fields) : Fm 2 := atom 1 7 fields.leftIntrinsic
  [.variable (.inl 1), .variable (.inr 0), .entity true, .variable (.inl 0)]
private def rightAtom (fields : Fields) : Fm 2 :=
  let v : Argument Bool (Sum (Fin 2) Nat) := .variable (.inr (if fields.otherFree then 1 else 0))
  let args : List (Argument Bool (Sum (Fin 2) Nat)) :=
    if fields.swap then [.variable (.inl 1), v, .entity false, .variable (.inl 0)]
    else [.variable (.inl 0), .entity true, v, .variable (.inl 1)]
  atom (if fields.sameRelation then 1 else 2) (if fields.sameScope then 7 else 11)
    fields.rightIntrinsic (if fields.shortArity then args.take 3 else args)

private def fixtureFormula (fixture : Fixture) (pattern : Pattern) (outerQ : Bool)
    (fields : Fields) : Fm 0 :=
  let leftDomain : Domain Bool (Sum (Fin 1) Nat) Nat :=
    .request 0 [.variable (.inl 0), .variable (.inr 0)]
  let rightDomain : Domain Bool (Sum (Fin 1) Nat) Nat :=
    match fixture with
    | .same => leftDomain
    | .reversed => .request 0 [.variable (.inr 0), .variable (.inl 0)]
    | .otherKey => .request 1 [.variable (.inl 0), .variable (.inr 0)]
  .andAlso top (.orElse
    (wrap outerQ (.fixed outerMembers) (.andAlso (.negated mid) (negateIf pattern.outerNeg
      (combine pattern.connective
        (negateIf pattern.leftNeg (wrap pattern.leftQ leftDomain (leftAtom fields)))
        (negateIf pattern.rightNeg (wrap pattern.rightQ rightDomain (rightAtom fields)))))))
    (.negated top))

-- An independent flat oracle for testing only: project all original typed
-- fields, explicitly retaining entity/free/bound distinctions.
private inductive ArgView where
  | entity (value : Bool)
  | free (key : Nat)
  | bound (index : Nat)
  deriving DecidableEq, BEq
private structure TraceView where
  depth : Nat
  key : Nat
  arity : Nat
  scope : Nat
  args : List ArgView
  intrinsic : Bool
  explicitNeg : Bool
  deriving DecidableEq, BEq

private def viewArg {n : Nat} : Argument Bool (Sum (Fin n) Nat) → ArgView
  | .entity e => .entity e
  | .variable (.inl i) => .bound i.val
  | .variable (.inr v) => .free v
private def view (occurrence : ClaimOccurrence Bool Nat Nat Nat) : TraceView :=
  let ⟨n, c, inversion⟩ := occurrence
  ⟨n, c.atom.relation.key, c.atom.relation.arity, c.atom.scope,
    c.atom.arguments.map viewArg, c.negative, inversion⟩

private def views (formula : Fm 0) (inverted : Bool) : List TraceView :=
  (formula.claimTrace inverted).map view

private def refTrace (fields : Fields) (pattern : Pattern) (inverted : Bool) : List TraceView :=
  let rightFree : ArgView := .free (if fields.otherFree then 1 else 0)
  let rightArgs : List ArgView :=
    if fields.swap then
      if fields.shortArity then [.bound 1, rightFree, .entity false]
      else [.bound 1, rightFree, .entity false, .bound 0]
    else
      if fields.shortArity then [.bound 0, .entity true, rightFree]
      else [.bound 0, .entity true, rightFree, .bound 1]
  let topView : TraceView := ⟨0, 5, 1, 19, [.free 9], false, inverted⟩
  let middle : TraceView := ⟨1, 3, 2, 13, [.bound 0, .entity false], true, !inverted⟩
  let left : TraceView := ⟨2, 1, 4, 7, [.bound 1, .free 0, .entity true, .bound 0],
    fields.leftIntrinsic, (inverted != pattern.outerNeg) != pattern.leftNeg⟩
  let right : TraceView := ⟨2, (if fields.sameRelation then 1 else 2), (if fields.shortArity then 3 else 4),
    (if fields.sameScope then 7 else 11), rightArgs, fields.rightIntrinsic,
    (inverted != pattern.outerNeg) != pattern.rightNeg⟩
  [topView, middle, left, right, { topView with explicitNeg := !inverted }]

private def sampleFields : Fields := ⟨false, true, true, true, false, false, true⟩
private def sampleFormula := fixtureFormula .same exposed false sampleFields

example : views sampleFormula false = refTrace sampleFields exposed false := by decide
example : views sampleFormula.optimizeNormal false = refTrace sampleFields exposed false := by decide
example : views sampleFormula.optimizeNormal true = refTrace sampleFields exposed true := by decide
example : sampleFormula.quantifierCount = 3 := by decide
example : sampleFormula.optimizeNormal.quantifierCount = 2 := by decide
example : (views sampleFormula.optimizeNormal false).length = 5 := by decide
example : (views sampleFormula.optimizeNormal false).map TraceView.depth = [0, 1, 2, 2, 0] := by decide
example : (views sampleFormula.optimizeNormal false).map TraceView.arity = [1, 2, 4, 3, 1] := by decide
example : (views sampleFormula.optimizeNormal false).map TraceView.intrinsic =
    [false, true, false, true, false] := by decide
example : (views sampleFormula.optimizeNormal false).map TraceView.explicitNeg =
    [false, true, true, true, true] := by decide

private def positive : Fm 0 := atom 0 7 false [.entity true]
private def intrinsicNegative : Fm 0 := atom 0 7 true [.entity true]
private def explicitNegative : Fm 0 := .negated positive
private def absent : Domains Bool Nat := fun _ _ => none
private def value (formula : Fm 0) (model : Atom Bool Nat Nat → Option Bool) :=
  formula.eval Fin.elim0 (fun _ => none) absent model

/-- Two equivalent negative assertions are not the same recorded occurrence:
    intrinsic and explicit polarity are kept separately. -/
theorem intrinsic_and_explicit_traces_distinct :
    (∀ model, value intrinsicNegative model = value explicitNegative model) ∧
      intrinsicNegative.claimTrace false ≠ explicitNegative.claimTrace false := by
  constructor
  · intro model
    simp [value, intrinsicNegative, explicitNegative, positive, atom, Formula.eval,
      OpenClaim.ground, resolveArgs, Argument.resolve, Claim.truth, negTruth]
  · intro equal
    have h := congrArg (List.map view) equal
    have distinct : views intrinsicNegative false ≠ views explicitNegative false := by decide
    exact distinct h

private def emptyBinder : Fm 0 := .any (.fixed [])
  (atom 0 7 false [.variable (.inl 0)])
private def knownBinder : Fm 0 := .any (.fixed [true])
  (atom 0 7 false [.variable (.inl 0)])

/-- The trace is intentionally not a complete meaning or binder-event
    representation: identical leaf occurrences can be quantified differently. -/
theorem equal_trace_does_not_determine_truth :
    emptyBinder.claimTrace false = knownBinder.claimTrace false ∧
      value emptyBinder (fun _ => some true) ≠ value knownBinder (fun _ => some true) := by
  exact ⟨rfl, by decide⟩

private def argumentOrderA : Fm 0 := atom 0 7 false [.entity true, .variable (.inr 0)]
private def argumentOrderB : Fm 0 := atom 0 7 false [.variable (.inr 0), .entity true]

/-- Grounding to the same values cannot justify replacing argument order. -/
theorem coincident_arguments_distinct_traces :
    (argumentOrderA.eval Fin.elim0 (fun _ => some true) absent (fun _ => some true) =
      argumentOrderB.eval Fin.elim0 (fun _ => some true) absent (fun _ => some true)) ∧
      argumentOrderA.claimTrace false ≠ argumentOrderB.claimTrace false := by
  constructor
  · rfl
  · intro equal
    have h := congrArg (List.map view) equal
    have distinct : views argumentOrderA false ≠ views argumentOrderB false := by decide
    exact distinct h

private def traceCase (fixture : Fixture) (pattern : Pattern) (outerQ : Bool)
    (fields : Fields) : Bool :=
  let original := fixtureFormula fixture pattern outerQ fields
  let positiveExpected := refTrace fields pattern false
  let negativeExpected := refTrace fields pattern true
  (views original false == positiveExpected) &&
    (views original true == negativeExpected) &&
    (views (original.normalize false) false == positiveExpected) &&
    (views (original.normalize false) true == negativeExpected) &&
    (views (original.normalize true) false == negativeExpected) &&
    (views (original.normalize true) true == positiveExpected) &&
    (views original.factorPass false == positiveExpected) &&
    (views (original.factorPasses 2) true == negativeExpected) &&
    (views (original.factorUntil 1) false == positiveExpected) &&
    (views original.factorFixed false == positiveExpected) &&
    (views original.factorFixed true == negativeExpected) &&
    (views original.optimizeNormal false == positiveExpected) &&
    (views original.optimizeNormal true == negativeExpected)

private def booleans := [false, true]
private def fixtures := [Fixture.same, .reversed, .otherKey]
private def allFields : List Fields := booleans.flatMap (fun left =>
  booleans.flatMap (fun right => booleans.flatMap (fun swap =>
    booleans.flatMap (fun free => booleans.flatMap (fun relation =>
      booleans.flatMap (fun scope => booleans.map (fun arity =>
        ⟨left, right, swap, free, relation, scope, arity⟩)))))))
private def traceMatrix : List Bool := fixtures.flatMap (fun fixture =>
  patterns.flatMap (fun pattern => booleans.flatMap (fun outer =>
    allFields.map (fun fields => traceCase fixture pattern outer fields))))

example : traceMatrix.length = 6144 := by native_decide
example : traceMatrix.all id = true := by native_decide

-- Independent dynamic cost test over the same structural fixtures. The
-- static trace cannot substitute for either actual lookup or evaluation.
private def resolver (a b : Option (List Bool)) : Domains Bool Nat := fun key args =>
  match key, args with
  | 0, [x, _] => if x then b else a
  | 1, [_, _] => b
  | _, _ => none
private def options : List (Option Bool) := [none, some false, some true]
private def domainOptions : List (Option (List Bool)) :=
  [none, some [], some [false], some [false, true]]
private def expectedCost (freeValue : Option Bool) (merged : Bool) : Nat :=
  if freeValue.isSome then (if merged then 3 else 6) else 0
private def refOriginalMerge (fixture : Fixture) (p : Pattern) : Bool :=
  fixture == .same && !p.leftNeg && !p.rightNeg &&
    p.connective == p.leftQ && p.connective == p.rightQ
private def refNormalMerge (fixture : Fixture) (p : Pattern) : Bool :=
  let c := p.connective != p.outerNeg
  let l := p.leftQ != (p.outerNeg != p.leftNeg)
  let r := p.rightQ != (p.outerNeg != p.rightNeg)
  fixture == .same && c == l && c == r
private def cost (formula : Fm 0) (freeValue : Option Bool) (domains : Domains Bool Nat) :=
  formula.lookupCount Fin.elim0 (fun _ => freeValue) domains
private def costCase (fixture : Fixture) (pattern : Pattern) (outerQ : Bool)
    (freeValue : Option Bool) (a b : Option (List Bool)) : Bool :=
  let original := fixtureFormula fixture pattern outerQ sampleFields
  let domains := resolver a b
  (cost original freeValue domains == expectedCost freeValue false) &&
    (cost (original.normalize false) freeValue domains == expectedCost freeValue false) &&
    (cost (original.normalize true) freeValue domains == expectedCost freeValue false) &&
    (cost original.factorFixed freeValue domains == expectedCost freeValue (refOriginalMerge fixture pattern)) &&
    (cost original.optimizeNormal freeValue domains == expectedCost freeValue (refNormalMerge fixture pattern))

private def costMatrix : List Bool :=
  domainOptions.flatMap (fun a => domainOptions.flatMap (fun b =>
    fixtures.flatMap (fun fixture => patterns.flatMap (fun pattern =>
      booleans.flatMap (fun outerQ => options.map (fun freeValue =>
        costCase fixture pattern outerQ freeValue a b))))))

example : costMatrix.length = 2304 := by native_decide
example : costMatrix.all id = true := by native_decide


private def countCase (fixture : Fixture) (pattern : Pattern) (outerQ : Bool)
    (freeValue : Option Bool) (a b : Option (List Bool)) : Nat × Nat :=
  let original := fixtureFormula fixture pattern outerQ sampleFields
  let domains := resolver a b
  (cost original freeValue domains, cost original.optimizeNormal freeValue domains)

private def countMatrix : List (Nat × Nat) :=
  domainOptions.flatMap (fun a => domainOptions.flatMap (fun b =>
    fixtures.flatMap (fun fixture => patterns.flatMap (fun pattern =>
      booleans.flatMap (fun outerQ => options.map (fun freeValue =>
        countCase fixture pattern outerQ freeValue a b))))))

example : countMatrix.length = 2304 := by native_decide
example : (countMatrix.map Prod.fst).sum = 9216 := by native_decide
example : (countMatrix.map Prod.snd).sum = 8064 := by native_decide

end Laiu.OriginQuantification.Dependent
