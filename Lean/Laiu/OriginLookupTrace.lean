import Laiu.OriginClaimTrace

/-! ORIGIN-19: ordered resolved requests in the pure eager interpreter.
This is not a trace of a stateful service, network calls or short circuiting. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

abbrev RequestToken (E : Type u) (D : Type d) := D × List E

def Domain.requestTrace {E : Type u} {V : Type v} {D : Type d}
    (domain : Domain E V D) (assignment : V → Option E) : List (RequestToken E D) :=
  match domain with
  | .fixed _ => []
  | .request key parameters =>
    match resolveArgs assignment parameters with
    | none => []
    | some values => [(key, values)]

def Formula.lookupTrace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) : List (RequestToken E D) :=
  match formula with
  | .claim _ => []
  | .negated body => body.lookupTrace bound free domains
  | .andAlso left right | .orElse left right =>
    left.lookupTrace bound free domains ++ right.lookupTrace bound free domains
  | .any domain body | .every domain body =>
    let assignment := environment bound free
    domain.requestTrace assignment ++
      match domain.resolve assignment domains with
      | none => []
      | some members =>
        (members.map (fun e => body.lookupTrace (Fin.cases e bound) free domains)).flatten

private theorem request_length {E : Type u} {V : Type v} {D : Type d}
    (domain : Domain E V D) (assignment : V → Option E) :
    (domain.requestTrace assignment).length = domain.lookupCharge assignment := by
  cases domain with
  | fixed _ => rfl
  | request key params => simp only [Domain.requestTrace, Domain.lookupCharge]; cases resolveArgs assignment params <;> rfl

private theorem flatten_length {A : Type u} {B : Type v}
    (members : List A) (f : A → List B) :
    (members.map f).flatten.length = (members.map (fun x => (f x).length)).sum := by
  induction members with
  | nil => rfl
  | cons x xs ih => simp [List.flatten_cons, ih]

theorem lookup_trace_length {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) :
    (formula.lookupTrace bound free domains).length = formula.lookupCount bound free domains := by
  induction formula with
  | claim c => rfl
  | negated body ih => exact ih bound
  | andAlso left right ihl ihr => simp [Formula.lookupTrace, Formula.lookupCount, ihl, ihr]
  | orElse left right ihl ihr => simp [Formula.lookupTrace, Formula.lookupCount, ihl, ihr]
  | any domain body ih =>
    simp only [Formula.lookupTrace, Formula.lookupCount, List.length_append, request_length]
    cases domain.resolve (environment bound free) domains with
    | none => rfl
    | some members =>
      rw [flatten_length]
      congr 2
      apply List.map_congr_left
      intro e _
      exact ih (Fin.cases e bound)
  | every domain body ih =>
    simp only [Formula.lookupTrace, Formula.lookupCount, List.length_append, request_length]
    cases domain.resolve (environment bound free) domains with
    | none => rfl
    | some members =>
      rw [flatten_length]
      congr 2
      apply List.map_congr_left
      intro e _
      exact ih (Fin.cases e bound)

theorem normalize_lookup_trace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (inverted : Bool)
    (bound : Fin n → E) (free : V → Option E) (domains : Domains E D) :
    (formula.normalize inverted).lookupTrace bound free domains = formula.lookupTrace bound free domains := by
  induction formula generalizing inverted with
  | claim c => cases inverted <;> rfl
  | negated body ih => cases inverted <;> simp [Formula.normalize, Formula.lookupTrace, ih]
  | andAlso left right ihl ihr =>
    cases inverted <;> simp [Formula.normalize, Formula.lookupTrace, ihl, ihr]
  | orElse left right ihl ihr =>
    cases inverted <;> simp [Formula.normalize, Formula.lookupTrace, ihl, ihr]
  | any domain body ih =>
    cases inverted <;>
      simp only [Formula.normalize, Bool.false_eq_true, ite_false, ite_true, Formula.lookupTrace] <;>
      cases domain.resolve (environment bound free) domains <;> simp [ih]
  | every domain body ih =>
    cases inverted <;>
      simp only [Formula.normalize, Bool.false_eq_true, ite_false, ite_true, Formula.lookupTrace] <;>
      cases domain.resolve (environment bound free) domains <;> simp [ih]

/-- Equality of resolved tokens is independent of the structural guard.
    We count multiplicities rather than claiming preservation of query order. -/
def occurrences {A : Type u} [DecidableEq A] (token : A) : List A → Nat
  | [] => 0
  | x :: xs => (if x = token then 1 else 0) + occurrences token xs

private theorem count_append {A : Type u} [DecidableEq A] (token : A) (xs ys : List A) :
    occurrences token (xs ++ ys) = occurrences token xs + occurrences token ys := by
  induction xs with
  | nil => simp [occurrences]
  | cons x xs ih => simp only [List.cons_append, occurrences, ih]; omega

private theorem count_flatten {A : Type u} {B : Type v} [DecidableEq B]
    (token : B) (members : List A) (f : A → List B) :
    occurrences token (members.map f).flatten = (members.map (fun x => occurrences token (f x))).sum := by
  induction members with
  | nil => rfl
  | cons x xs ih => simp [List.flatten_cons, count_append, ih]

private theorem sum_pair {A : Type u} (members : List A) (l r : A → Nat) :
    (members.map (fun x => l x + r x)).sum = (members.map l).sum + (members.map r).sum := by
  induction members with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_le {A : Type u} (members : List A) (l r : A → Nat)
    (h : ∀ x, l x ≤ r x) : (members.map l).sum ≤ (members.map r).sum := by
  induction members with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

theorem factor_pair_request_count {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (existential : Bool) (first second : Domain E (Sum (Fin n) V) D)
    (left right : Formula E V R F D (n + 1)) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (token : RequestToken E D) :
    occurrences token ((separatePair existential first second left right).lookupTrace bound free domains) =
      occurrences token ((factorPair existential first second left right).lookupTrace bound free domains) +
        (if first = second then occurrences token (first.requestTrace (environment bound free)) else 0) := by
  by_cases same : first = second
  · subst second
    cases existential <;>
      simp only [separatePair, factorPair, Bool.false_eq_true, ite_false, ite_true,
        Formula.lookupTrace] <;>
      cases first.resolve (environment bound free) domains <;>
      simp only [count_append, count_flatten, occurrences, sum_pair, Nat.add_zero] <;> omega
  · simp [factor_distinct_unchanged existential first second left right same, same]

private theorem join_count_le {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (existential : Bool) (left right : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (token : RequestToken E D) :
    occurrences token ((factorJoin existential left right).lookupTrace bound free domains) ≤
      occurrences token (left.lookupTrace bound free domains) + occurrences token (right.lookupTrace bound free domains) := by
  cases existential <;> cases left <;> cases right <;> simp only [factorJoin]
  all_goals try exact Nat.le_of_eq (count_append token _ _)
  all_goals rename_i first l second r
  · have h := factor_pair_request_count false first second l r bound free domains token
    have le : occurrences token ((factorPair false first second l r).lookupTrace bound free domains) ≤
        occurrences token ((separatePair false first second l r).lookupTrace bound free domains) := by omega
    simpa only [separatePair, Bool.false_eq_true, ite_false, Formula.lookupTrace, count_append] using le
  · have h := factor_pair_request_count true first second l r bound free domains token
    have le : occurrences token ((factorPair true first second l r).lookupTrace bound free domains) ≤
        occurrences token ((separatePair true first second l r).lookupTrace bound free domains) := by omega
    simpa only [separatePair, ite_true, Formula.lookupTrace, count_append] using le

theorem factor_pass_request_count_le {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (token : RequestToken E D) :
    occurrences token (formula.factorPass.lookupTrace bound free domains) ≤
      occurrences token (formula.lookupTrace bound free domains) := by
  induction formula with
  | claim c => exact Nat.le_refl _
  | negated body ih => exact ih bound
  | andAlso left right ihl ihr =>
    simp only [Formula.factorPass, Formula.lookupTrace, count_append]
    exact Nat.le_trans (join_count_le false left.factorPass right.factorPass bound free domains token)
      (Nat.add_le_add (ihl bound) (ihr bound))
  | orElse left right ihl ihr =>
    simp only [Formula.factorPass, Formula.lookupTrace, count_append]
    exact Nat.le_trans (join_count_le true left.factorPass right.factorPass bound free domains token)
      (Nat.add_le_add (ihl bound) (ihr bound))
  | any domain body ih =>
    simp only [Formula.factorPass, Formula.lookupTrace, count_append]
    cases domain.resolve (environment bound free) domains with
    | none => exact Nat.le_refl _
    | some members =>
      simp only [count_flatten]
      exact Nat.add_le_add_left (sum_le members _ _ (fun e => ih (Fin.cases e bound))) _
  | every domain body ih =>
    simp only [Formula.factorPass, Formula.lookupTrace, count_append]
    cases domain.resolve (environment bound free) domains with
    | none => exact Nat.le_refl _
    | some members =>
      simp only [count_flatten]
      exact Nat.add_le_add_left (sum_le members _ _ (fun e => ih (Fin.cases e bound))) _

theorem factor_passes_request_count_le {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (steps : Nat) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (token : RequestToken E D) :
    occurrences token ((formula.factorPasses steps).lookupTrace bound free domains) ≤
      occurrences token (formula.lookupTrace bound free domains) := by
  induction steps with
  | zero => exact Nat.le_refl _
  | succ steps ih => exact Nat.le_trans (factor_pass_request_count_le _ bound free domains token) ih

theorem factor_fixed_request_count_le {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (token : RequestToken E D) :
    occurrences token (formula.factorFixed.lookupTrace bound free domains) ≤
      occurrences token (formula.lookupTrace bound free domains) := by
  simp only [Formula.factorFixed, factor_until_equiv]
  exact factor_passes_request_count_le formula _ bound free domains token

theorem optimize_normal_request_count_le {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (token : RequestToken E D) :
    occurrences token (formula.optimizeNormal.lookupTrace bound free domains) ≤
      occurrences token (formula.lookupTrace bound free domains) := by
  unfold Formula.optimizeNormal
  have h := factor_fixed_request_count_le (formula.normalize false) bound free domains token
  rw [normalize_lookup_trace] at h
  exact h


private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev Dom := Domain Bool (Sum (Fin 1) Nat) Nat
private abbrev Token := RequestToken Bool Nat
private def atom {n : Nat} : Fm n := .claim ⟨⟨⟨0, 0⟩, [], 0, rfl⟩, false⟩
private def nest (key : Nat) (reverse : Bool) : Fm 2 :=
  .any (.request key (if reverse then [.variable (.inl 1), .variable (.inl 0)]
    else [.variable (.inl 0), .variable (.inl 1)])) atom

private inductive Tag where
  | outer | free | literal | ordered | reversed | other | fixed
  deriving DecidableEq

private def fixtureDomain : Tag → Dom
  | .outer => .request 0 [.variable (.inl 0)]
  | .free => .request 0 [.variable (.inr 0)]
  | .literal => .request 0 [.entity true]
  | .ordered => .request 0 [.variable (.inl 0), .entity true]
  | .reversed => .request 0 [.entity true, .variable (.inl 0)]
  | .other => .request 1 [.variable (.inl 0)]
  | .fixed => .fixed [false, false, true]

private def referenceRequest (tag : Tag) (outer : Bool) (free : Option Bool) : Option Token :=
  match tag with
  | .outer => some (0, [outer])
  | .free => free.map (fun v => (0, [v]))
  | .literal => some (0, [true])
  | .ordered => some (0, [outer, true])
  | .reversed => some (0, [true, outer])
  | .other => some (1, [outer])
  | .fixed => none

private def resolver (a b : Option (List Bool)) : Domains Bool Nat := fun key args =>
  if key = 0 then if args.head? = some false then a else b
  else if key = 1 then b else none

private def refResponse (tag : Tag) (outer : Bool) (free : Option Bool)
    (a b : Option (List Bool)) : List Bool :=
  if tag = .fixed then [false, false, true] else
    match referenceRequest tag outer free with
    | none => []
    | some (key, values) => (if key = 0 && values.head? = some false then a else b).getD []

private def rootTokens (tag : Tag) (outer : Bool) (free : Option Bool) : List Token :=
  match referenceRequest tag outer free with
  | none => [] | some token => [token]

-- Direct fixture oracle. No calls to Domain.resolve, resolveArgs, requestTrace,
-- lookupTrace or the formula transformer. Nested keys 2/3 always answer absent,
-- but the requests themselves are resolved.
private def expected (first second : Tag) (outer : Bool) (free : Option Bool)
    (a b : Option (List Bool)) (merged : Bool) : List Token :=
  let left := refResponse first outer free a b
  let right := refResponse second outer free a b
  let l := fun x => (2, [x, outer])
  let r := fun x => (3, [outer, x])
  if merged then rootTokens first outer free ++ left.flatMap (fun x => [l x, r x])
  else rootTokens first outer free ++ left.map l ++ rootTokens second outer free ++ right.map r

private def makeFormula (first second : Tag) (existential negative : Bool) : Fm 0 :=
  let pair := separatePair existential (fixtureDomain first) (fixtureDomain second) (nest 2 false) (nest 3 true)
  let body := if negative then .negated pair else pair
  .every (.fixed [false, false, true]) body

private def trace (formula : Fm 0) (free : Option Bool) (a b : Option (List Bool)) : List Token :=
  formula.lookupTrace Fin.elim0 (fun _ => free) (resolver a b)

private def cost (formula : Fm 0) (free : Option Bool) (a b : Option (List Bool)) : Nat :=
  formula.lookupCount Fin.elim0 (fun _ => free) (resolver a b)

private def reference (first second : Tag) (free : Option Bool) (a b : Option (List Bool))
    (merged : Bool) : List Token :=
  [false, false, true].flatMap (fun outer => expected first second outer free a b merged)

private def fixturePairs : List (Tag × Tag × Bool) :=
  [(.outer, .outer, true), (.free, .free, true), (.ordered, .ordered, true),
   (.fixed, .fixed, true), (.outer, .free, false), (.outer, .literal, false),
   (.ordered, .reversed, false), (.outer, .other, false), (.free, .literal, false),
   (.fixed, .outer, false)]

private def answers : List (Option (List Bool)) :=
  [none, some [], some [false], some [true, false], some [false, false, true]]
private def freeValues : List (Option Bool) := [none, some false, some true]
private def booleans := [false, true]

private def refCount (token : Token) (xs : List Token) : Nat :=
  (xs.filter (fun x => x == token)).length

private def test (pair : Tag × Tag × Bool) (free : Option Bool) (a b : Option (List Bool))
    (existential negative : Bool) : Bool :=
  let f := makeFormula pair.1 pair.2.1 existential negative
  let original := reference pair.1 pair.2.1 free a b false
  let optimized := reference pair.1 pair.2.1 free a b pair.2.2
  let before := trace f free a b
  let after := trace f.optimizeNormal free a b
  before == original &&
  trace (f.normalize false) free a b == original &&
  trace (f.normalize true) free a b == original &&
  trace f.factorFixed free a b == optimized &&
  after == optimized &&
  cost f free a b == original.length &&
  cost f.optimizeNormal free a b == optimized.length &&
  (before ++ after).all (fun token =>
    occurrences token before == refCount token original &&
    occurrences token after == refCount token optimized &&
    decide (refCount token optimized ≤ refCount token original))

private def matrix : List Bool :=
  fixturePairs.flatMap (fun pair => freeValues.flatMap (fun free => answers.flatMap (fun a =>
    answers.flatMap (fun b => booleans.flatMap (fun ex => booleans.map (test pair free a b ex))))))

example : matrix.length = 3000 := by native_decide
example : matrix.all id = true := by native_decide

private def samples : List (Nat × Nat) :=
  fixturePairs.flatMap (fun pair => freeValues.flatMap (fun free => answers.flatMap (fun a =>
    answers.map (fun b =>
      let f := makeFormula pair.1 pair.2.1 false false
      (cost f free a b, cost f.optimizeNormal free a b)))))

example : samples.length = 750 := by native_decide
example : (samples.map Prod.fst).sum = 9780 := by native_decide
example : (samples.map Prod.snd).sum = 9180 := by native_decide

private def reorder : Fm 0 :=
  makeFormula .outer .outer false false

/-- With two distinct nested requests the factored traversal interleaves
    their calls by member instead of visiting the two branches separately. -/
theorem factoring_can_reorder_requests :
    trace reorder (some true) (some [false, true]) (some [false, true]) ≠
      trace reorder.optimizeNormal (some true) (some [false, true]) (some [false, true]) := by decide

example : trace (makeFormula .free .free false false) none (some []) none = [] := by decide
example : trace (makeFormula .free .free false false) (some true) none none =
    List.replicate 6 (0, [true]) := by decide
example : trace (makeFormula .free .free false false) (some true) (some []) (some []) =
    List.replicate 6 (0, [true]) := by decide
example : trace (makeFormula .free .free false false).optimizeNormal (some true) none none =
    List.replicate 3 (0, [true]) := by decide

end Laiu.OriginQuantification.Dependent
