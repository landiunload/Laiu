import Laiu.OriginFactoring

/-! ORIGIN-15: compose the proven guarded pairing operation throughout an
arbitrary formula. One bottom-up pass visits existing nodes once; a newly
created connective can expose another opportunity for a later pass. -/
namespace Laiu.OriginQuantification.Dependent

open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

/-- Guarded root connective used by the full pass and structural measure. -/
def factorJoin {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (existential : Bool) (left right : Formula E V R F D n) : Formula E V R F D n :=
  match existential, left, right with
  | false, .every first l, .every second r => factorPair false first second l r
  | true, .any first l, .any second r => factorPair true first second l r
  | false, l, r => .andAlso l r
  | true, l, r => .orElse l r

private theorem join_eval {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (existential : Bool) (left right : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool) :
    (factorJoin existential left right).eval bound free domains model =
      if existential then disjTruth (left.eval bound free domains model) (right.eval bound free domains model)
      else conjTruth (left.eval bound free domains model) (right.eval bound free domains model) := by
  cases existential <;> cases left <;> cases right <;>
    simp [factorJoin, factor_eval_preserved, separatePair, Formula.eval]

private theorem join_cost_le {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (existential : Bool) (left right : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) :
    (factorJoin existential left right).lookupCount bound free domains ≤
      left.lookupCount bound free domains + right.lookupCount bound free domains := by
  cases existential <;> cases left <;> cases right <;> simp only [factorJoin]
  all_goals try exact Nat.le_refl _
  all_goals rename_i first l second r
  · change (factorPair false first second l r).lookupCount bound free domains ≤
      (separatePair false first second l r).lookupCount bound free domains
    rw [factor_lookup_cost false first second l r bound free domains]
    omega
  · change (factorPair true first second l r).lookupCount bound free domains ≤
      (separatePair true first second l r).lookupCount bound free domains
    rw [factor_lookup_cost true first second l r bound free domains]
    omega

/-- Recursion has the same binder depth at every call and does not change
    any atom or domain arguments. It only uses the two proven pair laws.
    The newly exposed body of a merged binder is not revisited here. -/
def Formula.factorPass {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) : Formula E V R F D n :=
  match formula with
  | .claim c => .claim c
  | .negated body => .negated body.factorPass
  | .andAlso left right => factorJoin false left.factorPass right.factorPass
  | .orElse left right => factorJoin true left.factorPass right.factorPass
  | .any domain body => .any domain body.factorPass
  | .every domain body => .every domain body.factorPass

theorem factor_pass_eval {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool) :
    formula.factorPass.eval bound free domains model = formula.eval bound free domains model := by
  induction formula with
  | claim c => rfl
  | negated body ih => simp [Formula.factorPass, Formula.eval, ih]
  | andAlso left right ihl ihr => simp [Formula.factorPass, Formula.eval, join_eval, ihl, ihr]
  | orElse left right ihl ihr => simp [Formula.factorPass, Formula.eval, join_eval, ihl, ihr]
  | any domain body ih =>
    simp only [Formula.factorPass, Formula.eval]
    cases domain.resolve (environment bound free) domains with
    | none => rfl
    | some members =>
      simp only [Option.bind_some]
      congr 1
      apply List.map_congr_left
      intro e _
      exact ih (Fin.cases e bound)
  | every domain body ih =>
    simp only [Formula.factorPass, Formula.eval]
    cases domain.resolve (environment bound free) domains with
    | none => rfl
    | some members =>
      simp only [Option.bind_some]
      congr 1
      apply List.map_congr_left
      intro e _
      exact ih (Fin.cases e bound)

private theorem sum_map_le {E : Type u} (members : List E) (left right : E → Nat)
    (pointwise : ∀ e, left e ≤ right e) :
    (members.map left).sum ≤ (members.map right).sum := by
  induction members with
  | nil => exact Nat.le_refl _
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (pointwise e) ih

theorem factor_pass_cost_le {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) :
    formula.factorPass.lookupCount bound free domains ≤ formula.lookupCount bound free domains := by
  induction formula with
  | claim c => exact Nat.le_refl _
  | negated body ih => exact ih bound
  | andAlso left right ihl ihr =>
    simp only [Formula.factorPass, Formula.lookupCount]
    exact Nat.le_trans (join_cost_le false left.factorPass right.factorPass bound free domains)
      (Nat.add_le_add (ihl bound) (ihr bound))
  | orElse left right ihl ihr =>
    simp only [Formula.factorPass, Formula.lookupCount]
    exact Nat.le_trans (join_cost_le true left.factorPass right.factorPass bound free domains)
      (Nat.add_le_add (ihl bound) (ihr bound))
  | any domain body ih =>
    simp only [Formula.factorPass, Formula.lookupCount]
    cases domain.resolve (environment bound free) domains with
    | none => exact Nat.le_refl _
    | some members =>
      exact Nat.add_le_add_left (sum_map_le members _ _ (fun e => ih (Fin.cases e bound))) _
  | every domain body ih =>
    simp only [Formula.factorPass, Formula.lookupCount]
    cases domain.resolve (environment bound free) domains with
    | none => exact Nat.le_refl _
    | some members =>
      exact Nat.add_le_add_left (sum_map_le members _ _ (fun e => ih (Fin.cases e bound))) _

/-- Bounded repetition is total. It is not a claim that one pass is already
    idempotent or that a fixed number of passes finds all opportunities. -/
def Formula.factorPasses {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) : Nat → Formula E V R F D n
  | 0 => formula
  | steps + 1 => (formula.factorPasses steps).factorPass

theorem factor_passes_eval {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (steps : Nat) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool) :
    (formula.factorPasses steps).eval bound free domains model = formula.eval bound free domains model := by
  induction steps with
  | zero => rfl
  | succ steps ih => simpa [Formula.factorPasses, factor_pass_eval] using ih

theorem factor_passes_cost_le {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (steps : Nat) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) :
    (formula.factorPasses steps).lookupCount bound free domains ≤ formula.lookupCount bound free domains := by
  induction steps with
  | zero => exact Nat.le_refl _
  | succ steps ih =>
    exact Nat.le_trans (factor_pass_cost_le (formula.factorPasses steps) bound free domains) ih


private abbrev Fm := Formula Bool Nat Nat Nat Nat
private def atom {n : Nat} (key : Nat) (a b : Argument Bool (Sum (Fin n) Nat)) : Fm n :=
  .claim ⟨⟨⟨key, 2⟩, [a, b], 7, rfl⟩, false⟩

private def wrap {n : Nat} (existential : Bool) (domain : Domain Bool (Sum (Fin n) Nat) Nat)
    (body : Fm (n + 1)) : Fm n :=
  if existential then .any domain body else .every domain body
private def combine {n : Nat} (existential : Bool) (left right : Fm n) : Fm n :=
  if existential then .orElse left right else .andAlso left right

private inductive Fixture where
  | same | innerDistinct | outerDistinct
  deriving DecidableEq

private def fixtureFormula (fixture : Fixture) (outerQ innerQ : Bool) : Fm 0 :=
  let outer : Domain Bool (Sum (Fin 0) Nat) Nat := .request 0 [.variable (.inr 0)]
  let outerRight : Domain Bool (Sum (Fin 0) Nat) Nat :=
    if fixture = .outerDistinct then .request 0 [.entity true] else outer
  let inner : Domain Bool (Sum (Fin 1) Nat) Nat := .request 1 [.variable (.inl 0)]
  let innerRight : Domain Bool (Sum (Fin 1) Nat) Nat :=
    if fixture = .innerDistinct then .request 2 [.variable (.inl 0)] else inner
  combine outerQ
    (wrap outerQ outer (wrap innerQ inner (atom 0 (.variable (.inl 1)) (.variable (.inl 0)))))
    (wrap outerQ outerRight (wrap innerQ innerRight (atom 1 (.variable (.inl 1)) (.variable (.inl 0)))))

private def resolver (outer a b : Option (List Bool)) : Domains Bool Nat := fun key args =>
  match key, args with
  | 0, [_] => outer
  | 1, [false] => a
  | 1, [true] => b
  | 2, [_] => b
  | _, _ => none

private def closed (formula : Fm 0) (freeValue : Option Bool)
    (domains : Domains Bool Nat) (model : Atom Bool Nat Nat → Option Bool) :=
  formula.eval Fin.elim0 (fun _ => freeValue) domains model
private def cost (formula : Fm 0) (freeValue : Option Bool) (domains : Domains Bool Nat) :=
  formula.lookupCount Fin.elim0 (fun _ => freeValue) domains

private def repeated := fixtureFormula .same true true
private def duplicated := some [false, false, true]
private def fullResolver := resolver duplicated (some [false]) (some [true])

example : cost repeated (some true) fullResolver = 8 := by decide
example : cost repeated.factorPass (some true) fullResolver = 7 := by decide
example : cost (repeated.factorPasses 2) (some true) fullResolver = 4 := by decide
example : cost (repeated.factorPasses 3) (some true) fullResolver = 4 := by decide

/-- A newly created conjunction or disjunction can expose another pair.
    This counterexample excludes any claim of one-pass idempotence. -/
theorem one_pass_not_idempotent :
    repeated.factorPass.factorPass ≠ repeated.factorPass := by
  intro h
  have hc := congrArg (fun f => cost f (some true) fullResolver) h
  have first : cost repeated.factorPass (some true) fullResolver = 7 := by decide
  have second : cost repeated.factorPass.factorPass (some true) fullResolver = 4 := by decide
  omega

example : cost (fixtureFormula .same false true).factorPass (some true) fullResolver = 7 := by decide
example : cost ((fixtureFormula .same false true).factorPasses 2) (some true) fullResolver = 7 := by decide
example : cost ((fixtureFormula .innerDistinct true true).factorPasses 2) (some true) fullResolver = 7 := by decide
example : cost ((fixtureFormula .outerDistinct true true).factorPasses 2) (some true) fullResolver = 8 := by decide
example : cost (repeated.factorPasses 2) none fullResolver = 0 := by decide
example : cost (repeated.factorPasses 2) (some true) (resolver none none none) = 1 := by decide
example : cost (repeated.factorPasses 2) (some true) (resolver (some []) none none) = 1 := by decide
example : closed (repeated.factorPasses 2) (some true) (resolver none none none) (fun _ => none) = none := by decide
example : closed (repeated.factorPasses 2) (some true) (resolver (some []) none none) (fun _ => none) = some false := by decide

-- A pair already nested under an existing negation and binder is reached
-- on the first pass, without moving the negation across any binder.
private def existingPair : Fm 0 := .negated (.every (.fixed [false, true])
  (.andAlso (.every (.request 1 [.variable (.inl 0)])
      (atom 0 (.variable (.inl 1)) (.variable (.inl 0))))
    (.every (.request 1 [.variable (.inl 0)])
      (atom 1 (.variable (.inl 1)) (.variable (.inl 0))))))

example : cost existingPair none fullResolver = 4 := by decide
example : cost existingPair.factorPass none fullResolver = 2 := by decide
example : closed existingPair.factorPass none fullResolver (fun _ => some true) = some false := by decide

-- Independent finite oracle: direct finite quantification, rank truth, and
-- closed-form lookup counts, not a second invocation of the optimizer.
private def options : List (Option Bool) := [none, some false, some true]
private def domainOptions : List (Option (List Bool)) :=
  [none, some [], some [false], some [false, false, true]]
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

private def refValue (table : Bool → Bool → Option Bool) (fixture : Fixture)
    (outerQ innerQ : Bool) (freeValue : Option Bool) (outer a b : Option (List Bool)) : Option Bool :=
  let leftMembers := freeValue.bind (fun _ => outer)
  let rightMembers := if fixture = .outerDistinct then outer else leftMembers
  let left := refQuant outerQ leftMembers (fun x =>
    refQuant innerQ (if x then b else a) (table false))
  let right := refQuant outerQ rightMembers (fun x =>
    refQuant innerQ (if fixture = .innerDistinct || x then b else a) (table true))
  refCombine outerQ left right

private def refCosts (fixture : Fixture) (outerQ innerQ : Bool)
    (freeValue : Option Bool) (outer : Option (List Bool)) : Nat × Nat × Nat :=
  let leftKnown := freeValue.isSome
  let rightKnown := fixture = .outerDistinct || leftKnown
  let members := (outer.getD []).length
  let branchCost := 1 + members
  let original := (if leftKnown then branchCost else 0) +
    (if rightKnown then branchCost else 0)
  let outerSaving := if fixture != .outerDistinct && leftKnown then 1 else 0
  let innerSaving := if fixture = .same && leftKnown && outerQ == innerQ then members else 0
  (original, original - outerSaving, original - outerSaving - innerSaving)

private def passCase (table : Bool → Bool → Option Bool) (fixture : Fixture)
    (outerQ innerQ : Bool) (freeValue : Option Bool) (outer a b : Option (List Bool)) : Bool :=
  let original := fixtureFormula fixture outerQ innerQ
  let first := original.factorPass
  let second := original.factorPasses 2
  let domains := resolver outer a b
  let model := tableModel table
  let expected := refValue table fixture outerQ innerQ freeValue outer a b
  let (initialCost, firstCost, secondCost) := refCosts fixture outerQ innerQ freeValue outer
  (closed original freeValue domains model == expected) &&
    (closed first freeValue domains model == expected) &&
    (closed second freeValue domains model == expected) &&
    (cost original freeValue domains == initialCost) &&
    (cost first freeValue domains == firstCost) &&
    (cost second freeValue domains == secondCost)

private def booleans := [false, true]
private def fixtures := [Fixture.same, .innerDistinct, .outerDistinct]
private def passMatrix : List Bool := allTables.flatMap (fun table =>
  domainOptions.flatMap (fun outer => domainOptions.flatMap (fun a =>
    domainOptions.flatMap (fun b => fixtures.flatMap (fun fixture =>
      booleans.flatMap (fun outerQ => booleans.flatMap (fun innerQ =>
        options.map (fun freeValue => passCase table fixture outerQ innerQ freeValue outer a b))))))))

example : passMatrix.length = 186624 := by native_decide
example : passMatrix.all id = true := by native_decide


private def costCase (fixture : Fixture) (outerQ innerQ : Bool)
    (freeValue : Option Bool) (outer a b : Option (List Bool)) : Nat × Nat × Nat :=
  let original := fixtureFormula fixture outerQ innerQ
  let domains := resolver outer a b
  (cost original freeValue domains, cost original.factorPass freeValue domains,
    cost (original.factorPasses 2) freeValue domains)
private def costMatrix : List (Nat × Nat × Nat) := domainOptions.flatMap (fun outer =>
  domainOptions.flatMap (fun a => domainOptions.flatMap (fun b =>
    fixtures.flatMap (fun fixture => booleans.flatMap (fun outerQ =>
      booleans.flatMap (fun innerQ => options.map (fun freeValue =>
        costCase fixture outerQ innerQ freeValue outer a b)))))))

example : costMatrix.length = 2304 := by native_decide
example : (costMatrix.map Prod.fst).sum = 6656 := by native_decide
example : (costMatrix.map (fun v => v.2.1)).sum = 5632 := by native_decide
example : (costMatrix.map (fun v => v.2.2)).sum = 5376 := by native_decide

end Laiu.OriginQuantification.Dependent
