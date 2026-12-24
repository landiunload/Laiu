import Laiu.OriginQuantification

/-! ORIGIN-14: share a single explicit domain lookup for the two valid
distribution laws. Structural equality, not merely a coincidentally equal
resolved value, is the guard. Cost is a count of eager abstract resolver
calls in this pure model, not measured hardware time or human effort. -/
namespace Laiu.OriginQuantification.Dependent

open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

deriving instance DecidableEq for Domain

/-- Only resolved requests call the external interpreter. Missing responses
    still cost one call; fixed lists and unresolved parameters cost zero. -/
def Domain.lookupCharge {E : Type u} {V : Type v} {D : Type d}
    (domain : Domain E V D) (assignment : V → Option E) : Nat :=
  match domain with
  | .fixed _ => 0
  | .request _ parameters =>
    match resolveArgs assignment parameters with
    | none => 0
    | some _ => 1

/-- Eager cost follows the actual dependent interpretation: no body on an
    absent or empty domain and one visit per listed member otherwise. It
    does not assume caching, short circuiting, or a side-effectful oracle. -/
def Formula.lookupCount {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) : Nat :=
  match formula with
  | .claim _ => 0
  | .negated body => body.lookupCount bound free domains
  | .andAlso left right | .orElse left right =>
    left.lookupCount bound free domains + right.lookupCount bound free domains
  | .any domain body | .every domain body =>
    let assignment := environment bound free
    domain.lookupCharge assignment +
      match domain.resolve assignment domains with
      | none => 0
      | some members =>
        (members.map (fun e => body.lookupCount (Fin.cases e bound) free domains)).sum

/-- Pair of independently quantified bodies with the valid surrounding
    connective: every/AND if false, any/OR if true. -/
def separatePair {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (existential : Bool) (first second : Domain E (Sum (Fin n) V) D)
    (left right : Formula E V R F D (n + 1)) : Formula E V R F D n :=
  if existential then .orElse (.any first left) (.any second right)
  else .andAlso (.every first left) (.every second right)

/-- Equality compares the complete fixed list or the key and ordered
    arguments, including entity/free/bound identity. Distinct requests are
    left unchanged, even when they happen to resolve to the same list. -/
def factorPair {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {n : Nat} (existential : Bool) (first second : Domain E (Sum (Fin n) V) D)
    (left right : Formula E V R F D (n + 1)) : Formula E V R F D n :=
  if first = second then
    if existential then .any first (.orElse left right)
    else .every first (.andAlso left right)
  else separatePair existential first second left right

theorem factor_distinct_unchanged {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (existential : Bool) (first second : Domain E (Sum (Fin n) V) D)
    (left right : Formula E V R F D (n + 1)) (distinct : first ≠ second) :
    factorPair existential first second left right = separatePair existential first second left right := by
  simp [factorPair, distinct]

theorem factor_eval_preserved {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (existential : Bool) (first second : Domain E (Sum (Fin n) V) D)
    (left right : Formula E V R F D (n + 1)) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool) :
    (factorPair existential first second left right).eval bound free domains model =
      (separatePair existential first second left right).eval bound free domains model := by
  by_cases same : first = second
  · subst second
    cases existential
    · simpa [factorPair, separatePair] using every_distributes_conj first left right bound free domains model
    · simpa [factorPair, separatePair] using any_distributes_disj first left right bound free domains model
  · rw [factor_distinct_unchanged existential first second left right same]

private theorem sum_pair_cost {E : Type u} (members : List E) (left right : E → Nat) :
    (members.map (fun e => left e + right e)).sum =
      (members.map left).sum + (members.map right).sum := by
  induction members with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- Exact savings: one external call only when the two domains are equal
    and their request parameters resolve. This includes absent answers and
    known empty lists; nested lookups in both bodies are otherwise retained. -/
theorem factor_lookup_cost {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (existential : Bool) (first second : Domain E (Sum (Fin n) V) D)
    (left right : Formula E V R F D (n + 1)) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) :
    (separatePair existential first second left right).lookupCount bound free domains =
      (factorPair existential first second left right).lookupCount bound free domains +
        (if first = second then first.lookupCharge (environment bound free) else 0) := by
  by_cases same : first = second
  · subst second
    cases existential <;>
      simp only [separatePair, factorPair, Bool.false_eq_true, ite_false, ite_true,
        Formula.lookupCount] <;>
      cases first.resolve (environment bound free) domains <;>
      simp only [Nat.add_zero, sum_pair_cost] <;> omega
  · simp [factor_distinct_unchanged existential first second left right same, same]

private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev Dom := Domain Bool (Sum (Fin 1) Nat) Nat
private def atom {n : Nat} (key : Nat) (a b : Argument Bool (Sum (Fin n) Nat)) : Fm n :=
  .claim ⟨⟨⟨key, 2⟩, [a, b], 7, rfl⟩, false⟩

private def leftBody : Fm 2 := atom 0 (.variable (.inl 1)) (.variable (.inl 0))
private def rightBody : Fm 2 := atom 1 (.variable (.inl 1)) (.variable (.inl 0))
private def actual (form : Fm 1) (outer : Bool) (free : Nat → Option Bool)
    (domains : Domains Bool Nat) (model : Atom Bool Nat Nat → Option Bool) :=
  form.eval (fun _ => outer) free domains model

private def cost (form : Fm 1) (outer : Bool) (free : Nat → Option Bool)
    (domains : Domains Bool Nat) := form.lookupCount (fun _ => outer) free domains

private def boundReq : Dom := .request 0 [.variable (.inl 0)]
private def freeReq : Dom := .request 0 [.variable (.inr 0)]
private def entityReq : Dom := .request 0 [.entity true]
private def orderedReq : Dom := .request 0 [.variable (.inl 0), .entity true]
private def reverseReq : Dom := .request 0 [.entity true, .variable (.inl 0)]
private def missingFree : Nat → Option Bool := fun _ => none
private def knownFree : Nat → Option Bool := fun _ => some true
private def absent : Domains Bool Nat := fun _ _ => none
private def empty : Domains Bool Nat := fun _ _ => some []
private def unknownModel : Atom Bool Nat Nat → Option Bool := fun _ => none

-- Separate counts include both requests even when each one has an absent
-- result; factoring preserves unknown rather than inventing empty truth.
example : actual (factorPair false boundReq boundReq leftBody rightBody)
    true knownFree absent unknownModel = none := by decide
example : actual (factorPair false boundReq boundReq leftBody rightBody)
    true knownFree empty unknownModel = some true := by decide
example : actual (factorPair true boundReq boundReq leftBody rightBody)
    true knownFree empty unknownModel = some false := by decide
example : cost (separatePair false boundReq boundReq leftBody rightBody) true knownFree absent = 2 := by decide
example : cost (factorPair false boundReq boundReq leftBody rightBody) true knownFree absent = 1 := by decide
example : cost (factorPair true freeReq freeReq leftBody rightBody) true missingFree empty = 0 := by decide
example : cost (factorPair true boundReq freeReq leftBody rightBody) true knownFree empty = 2 := by decide
example : cost (factorPair true orderedReq reverseReq leftBody rightBody) false knownFree empty = 2 := by decide
example : cost (factorPair true boundReq entityReq leftBody rightBody) true knownFree empty = 2 := by decide


-- Nested body queries are still counted per enumerated member. The outer
-- request is saved once, not once per body evaluation, and multiplicity is
-- retained even when a member occurs twice.
private def nestedBody (key : Nat) : Fm 2 :=
  .any (.request 9 [.variable (.inl 0)])
    (atom key (.variable (.inl 1)) (.variable (.inl 0)))
private def duplicateMembers : Domains Bool Nat := fun key args =>
  if key == 0 then some [false, false, true]
  else if key == 9 then some args else none

example : cost (separatePair true boundReq boundReq (nestedBody 0) (nestedBody 1))
    false knownFree duplicateMembers = 8 := by decide
example : cost (factorPair true boundReq boundReq (nestedBody 0) (nestedBody 1))
    false knownFree duplicateMembers = 7 := by decide
example : cost (factorPair false (.fixed [false, true]) (.fixed [false, true])
    (nestedBody 0) (nestedBody 1)) false knownFree duplicateMembers = 4 := by decide

-- Independent finite oracle: a tag specifies each fixture without relying
-- on Domain.resolve, lookupCharge, or the formula evaluator.
private inductive Fixture where
  | outer | free | literal | ordered | reversed | otherKey | fixed | reversedFixed
  deriving DecidableEq

private def fixtureDomain : Fixture → Dom
  | .outer => boundReq
  | .free => freeReq
  | .literal => entityReq
  | .ordered => orderedReq
  | .reversed => reverseReq
  | .otherKey => .request 1 [.variable (.inl 0)]
  | .fixed => .fixed [false, true]
  | .reversedFixed => .fixed [true, false]

private def fixturePairs : List (Fixture × Fixture × Bool) :=
  [(.outer, .outer, true), (.free, .free, true), (.literal, .literal, true),
   (.ordered, .ordered, true), (.otherKey, .otherKey, true), (.fixed, .fixed, true),
   (.outer, .free, false), (.outer, .literal, false), (.outer, .otherKey, false),
   (.ordered, .reversed, false), (.fixed, .reversedFixed, false), (.fixed, .outer, false)]

private def refDomain (fixture : Fixture) (outer : Bool) (free : Option Bool)
    (a b : Option (List Bool)) : Option (List Bool) × Nat :=
  match fixture with
  | .outer => (if outer then b else a, 1)
  | .free => match free with
    | none => (none, 0)
    | some x => (if x then b else a, 1)
  | .literal => (b, 1)
  | .ordered => (if outer then b else a, 1)
  | .reversed => (b, 1)
  | .otherKey => (b, 1)
  | .fixed => (some [false, true], 0)
  | .reversedFixed => (some [true, false], 0)

private def fixtureResolver (a b : Option (List Bool)) : Domains Bool Nat :=
  fun key args => if key == 0 && (args == [false] || args == [false, true]) then a else b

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

private def factoringCase (table : Bool → Bool → Option Bool)
    (a b : Option (List Bool)) (pair : Fixture × Fixture × Bool)
    (existential outer : Bool) (freeValue : Option Bool) : Bool :=
  let (l, r, same) := pair
  let first := fixtureDomain l
  let second := fixtureDomain r
  let free : Nat → Option Bool := fun _ => freeValue
  let domains := fixtureResolver a b
  let original := separatePair existential first second leftBody rightBody
  let factored := factorPair existential first second leftBody rightBody
  let (leftMembers, leftCost) := refDomain l outer freeValue a b
  let (rightMembers, rightCost) := refDomain r outer freeValue a b
  let expected := refCombine existential
    (refQuant existential leftMembers (table false))
    (refQuant existential rightMembers (table true))
  let expectedCost := if same then leftCost else leftCost + rightCost
  (decide (first = second) == same) &&
    (actual original outer free domains (tableModel table) == expected) &&
    (actual factored outer free domains (tableModel table) == expected) &&
    (cost original outer free domains == leftCost + rightCost) &&
    (cost factored outer free domains == expectedCost)

private def booleans := [false, true]
private def factoringMatrix : List Bool := allTables.flatMap (fun table =>
  domainOptions.flatMap (fun a => domainOptions.flatMap (fun b =>
    fixturePairs.flatMap (fun pair => booleans.flatMap (fun existential =>
      booleans.flatMap (fun outer => options.map (fun freeValue =>
        factoringCase table a b pair existential outer freeValue)))))))

example : factoringMatrix.length = 186624 := by native_decide
example : factoringMatrix.all id = true := by native_decide


-- Cost does not depend on the relation truth table. Count the measured
-- abstract calls on the 2,304 distinct cost fixtures separately from the
-- full evaluation matrix, without interpreting counts as wall time.
private def costCase (a b : Option (List Bool)) (pair : Fixture × Fixture × Bool)
    (existential outer : Bool) (freeValue : Option Bool) : Nat × Nat :=
  let (l, r, _) := pair
  let first := fixtureDomain l
  let second := fixtureDomain r
  let free : Nat → Option Bool := fun _ => freeValue
  let domains := fixtureResolver a b
  (cost (separatePair existential first second leftBody rightBody) outer free domains,
    cost (factorPair existential first second leftBody rightBody) outer free domains)

private def costMatrix : List (Nat × Nat) := domainOptions.flatMap (fun a =>
  domainOptions.flatMap (fun b => fixturePairs.flatMap (fun pair =>
    booleans.flatMap (fun existential => booleans.flatMap (fun outer =>
      options.map (fun freeValue => costCase a b pair existential outer freeValue))))))

example : costMatrix.length = 2304 := by native_decide
example : (costMatrix.map Prod.fst).sum = 3456 := by native_decide
example : (costMatrix.map Prod.snd).sum = 2560 := by native_decide

end Laiu.OriginQuantification.Dependent
