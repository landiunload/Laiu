import Laiu.OriginBinding

/-! ORIGIN-05: explicit finite quantifier scope for a relational claim.
A listed domain is supplied as complete for this particular binder. Unknown
relation/assignment information is not a negative fact. Bound indices and
free keys occupy separate types, so free substitution cannot capture a binder.
No quantification over an implicitly complete universe or human syntax. -/
namespace Laiu.OriginQuantification

open OriginSemantics OriginBinding
universe u v w z k

/-- Finite existential and universal truth, with decisive known witnesses
    and counterexamples surviving missing values elsewhere. -/
def someTruth (values : List (Option Bool)) : Option Bool :=
  if some true ∈ values then some true
  else if none ∈ values then none else some false

def allTruth (values : List (Option Bool)) : Option Bool :=
  if some false ∈ values then some false
  else if none ∈ values then none else some true

theorem some_true_iff (values : List (Option Bool)) :
    someTruth values = some true ↔ some true ∈ values := by
  by_cases h : some true ∈ values <;>
    by_cases h' : none ∈ values <;> simp [someTruth, h, h']

theorem some_unknown_iff (values : List (Option Bool)) :
    someTruth values = none ↔ some true ∉ values ∧ none ∈ values := by
  by_cases h : some true ∈ values <;>
    by_cases h' : none ∈ values <;> simp [someTruth, h, h']

theorem all_false_iff (values : List (Option Bool)) :
    allTruth values = some false ↔ some false ∈ values := by
  by_cases h : some false ∈ values <;>
    by_cases h' : none ∈ values <;> simp [allTruth, h, h']

theorem all_unknown_iff (values : List (Option Bool)) :
    allTruth values = none ↔ some false ∉ values ∧ none ∈ values := by
  by_cases h : some false ∈ values <;>
    by_cases h' : none ∈ values <;> simp [allTruth, h, h']

/-- The order and multiplicity of the enumerated domain do not themselves
    change these two quantifiers. -/
theorem quantifier_truth_membership (first second : List (Option Bool))
    (same : ∀ value, value ∈ first ↔ value ∈ second) :
    someTruth first = someTruth second ∧ allTruth first = allTruth second := by
  simp [someTruth, allTruth, same]

/-- At depth n, bound references are Fin n; index 0 denotes the innermost
    binder. A free identity V cannot accidentally become a bound reference. -/
inductive Formula (E : Type u) (V : Type v) (R : Type w) (F : Type z) : Nat → Type (max u v w z) where
  | claim {n : Nat} (body : OpenClaim E (Sum (Fin n) V) R F) : Formula E V R F n
  | any {n : Nat} (domain : List E) (body : Formula E V R F (n + 1)) : Formula E V R F n
  | every {n : Nat} (domain : List E) (body : Formula E V R F (n + 1)) : Formula E V R F n

/-- A new bound entity shadows only the new positional reference.
    Free keys always remain in the disjoint right summand. -/
def environment {E : Type u} {V : Type v} {n : Nat}
    (bound : Fin n → E) (free : V → Option E) : Sum (Fin n) V → Option E :=
  Sum.elim (fun i => some (bound i)) free

def Formula.eval {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {n : Nat} (formula : Formula E V R F n) (bound : Fin n → E)
    (free : V → Option E) (model : Atom E R F → Option Bool) : Option Bool :=
  match formula with
  | .claim c => (c.ground (environment bound free)).bind (fun g => g.truth model)
  | .any domain body => someTruth (domain.map (fun e => body.eval (Fin.cases e bound) free model))
  | .every domain body => allTruth (domain.map (fun e => body.eval (Fin.cases e bound) free model))

/-- Lift a free-key substitution under any number of binders. Substituted
    variables are still free, even if a key resembles a bound index. -/
def liftFree {E : Type u} {V : Type v} {U : Type k} {n : Nat}
    (replacement : V → Argument E U) : Sum (Fin n) V → Argument E (Sum (Fin n) U)
  | .inl i => .variable (.inl i)
  | .inr v => match replacement v with
    | .entity e => .entity e
    | .variable key => .variable (.inr key)

def Formula.substituteFree {E : Type u} {V : Type v} {U : Type k}
    {R : Type w} {F : Type z} {n : Nat} (formula : Formula E V R F n)
    (replacement : V → Argument E U) : Formula E U R F n :=
  match formula with
  | .claim c => .claim (c.substitute (liftFree replacement))
  | .any domain body => .any domain (body.substituteFree replacement)
  | .every domain body => .every domain (body.substituteFree replacement)

theorem lift_free_resolution {E : Type u} {V : Type v} {U : Type k} {n : Nat}
    (replacement : V → Argument E U) (bound : Fin n → E) (free : U → Option E)
    (key : Sum (Fin n) V) :
    (liftFree replacement key).resolve (environment bound free) =
      environment bound (fun v => (replacement v).resolve free) key := by
  cases key with
  | inl i => rfl
  | inr v => cases h : replacement v <;> simp [liftFree, environment, Argument.resolve, h]

/-- Free substitution agrees with the induced free assignment, for every
    binder depth, all finite domains and every partial model. No alpha-capture
    precondition is needed because bound keys cannot occur in a replacement. -/
theorem eval_free_substitution {E : Type u} {V : Type v} {U : Type k}
    {R : Type w} {F : Type z} {n : Nat} (formula : Formula E V R F n)
    (replacement : V → Argument E U) (bound : Fin n → E)
    (free : U → Option E) (model : Atom E R F → Option Bool) :
    (formula.substituteFree replacement).eval bound free model =
      formula.eval bound (fun v => (replacement v).resolve free) model := by
  induction formula with
  | claim c =>
    simp only [Formula.substituteFree, Formula.eval]
    rw [ground_truth_substitution]
    rw [show (fun key => (liftFree replacement key).resolve (environment bound free)) =
        environment bound (fun key => (replacement key).resolve free) from
      funext (lift_free_resolution replacement bound free)]
  | any domain body ih =>
    simp only [Formula.substituteFree, Formula.eval]
    congr 1
    apply List.map_congr_left
    intro e _
    exact ih (Fin.cases e bound)
  | every domain body ih =>
    simp only [Formula.substituteFree, Formula.eval]
    congr 1
    apply List.map_congr_left
    intro e _
    exact ih (Fin.cases e bound)

theorem empty_existential {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {n : Nat} (body : Formula E V R F (n + 1)) (bound : Fin n → E)
    (free : V → Option E) (model : Atom E R F → Option Bool) :
    (Formula.any [] body).eval bound free model = some false := rfl

theorem empty_universal {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {n : Nat} (body : Formula E V R F (n + 1)) (bound : Fin n → E)
    (free : V → Option E) (model : Atom E R F → Option Bool) :
    (Formula.every [] body).eval bound free model = some true := rfl

private abbrev Fm := Formula Bool Nat Nat Nat
private def binary {n : Nat} (a b : Argument Bool (Sum (Fin n) Nat))
    (negative : Bool := false) : Fm n :=
  .claim ⟨⟨⟨0, 2⟩, [a, b], 7, rfl⟩, negative⟩

private def both : List Bool := [false, true]
private def eqModel (a : Atom Bool Nat Nat) : Option Bool :=
  if a.scope != 7 || a.relation.key != 0 then none
  else match a.arguments with
  | [x, y] => some (x == y)
  | _ => none

private def inner : Fm 2 := binary (.variable (.inl 1)) (.variable (.inl 0))
private def closed (formula : Fm 0) := formula.eval Fin.elim0 (fun _ => none) eqModel

/-- Two nested quantifiers of the same domain do not commute. The two
    references denote distinct binder positions, not one reused local name. -/
theorem quantifier_order_countermodel :
    closed (.every both (.any both inner)) = some true ∧
    closed (.any both (.every both inner)) = some false := by decide

private def openBody : Fm 1 := binary (.variable (.inl 0)) (.variable (.inr 0))

example : closed (.any both openBody) = none := by decide
example : (Formula.any both openBody).eval Fin.elim0 (fun _ => some true) eqModel =
    some true := by decide
example : closed ((Formula.any both openBody).substituteFree
    (fun _ => .variable 0)) = none := by decide
example : closed ((Formula.any both openBody).substituteFree
    (fun _ => .entity true)) = some true := by decide
example : someTruth [none, some true] = some true := by decide
example : allTruth [none, some false] = some false := by decide
example : someTruth [some false, none] = none := by decide
example : allTruth [some true, none] = none := by decide

-- Independent finite reference: a known decisive outcome wins, otherwise
-- all known neutral results are required to decide; missing values stay unknown.
private def refSome (values : List (Option Bool)) : Option Bool :=
  if values.any (· == some true) then some true
  else if values.all (· == some false) then some false else none
private def refAll (values : List (Option Bool)) : Option Bool :=
  if values.any (· == some false) then some false
  else if values.all (· == some true) then some true else none

private def options : List (Option Bool) := [none, some false, some true]
private def domains : List (List Bool) := [[], [false], [true], both, [true, false], [true, true]]
private def allTables : List (Bool → Bool → Option Bool) :=
  options.flatMap (fun a => options.flatMap (fun b =>
    options.flatMap (fun c => options.map (fun d => fun x y =>
      match x, y with
      | false, false => a | false, true => b
      | true, false => c | true, true => d))))
private def tableModel (table : Bool → Bool → Option Bool) (a : Atom Bool Nat Nat) : Option Bool :=
  if a.scope != 7 || a.relation.key != 0 then none
  else match a.arguments with
  | [x, y] => table x y
  | _ => none
private def wrap {n : Nat} (existential : Bool) (domain : List Bool) (body : Fm (n + 1)) : Fm n :=
  if existential then .any domain body else .every domain body
private def reference (existential : Bool) := if existential then refSome else refAll

private def testCase (table : Bool → Bool → Option Bool) (first second : List Bool)
    (outer innerQuant polarity : Bool) : Bool :=
  let atom : Fm 2 := binary (.variable (.inl 1)) (.variable (.inl 0)) polarity
  let formula := wrap outer first (wrap innerQuant second atom)
  let expected := reference outer (first.map (fun x =>
    reference innerQuant (second.map (fun y =>
      (table x y).map (fun known => if polarity then !known else known)))))
  formula.eval Fin.elim0 (fun _ => none) (tableModel table) == expected

private def booleans := [false, true]
private def matrix : List Bool :=
  allTables.flatMap (fun table => domains.flatMap (fun first => domains.flatMap (fun second =>
    booleans.flatMap (fun outer => booleans.flatMap (fun innerQuant =>
      booleans.map (fun polarity => testCase table first second outer innerQuant polarity))))))

example : matrix.length = 23328 := by native_decide
example : matrix.all id = true := by native_decide

end Laiu.OriginQuantification
