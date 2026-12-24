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

/-! ORIGIN-10: explicit dependent finite domains. A domain request is a key
and a list of resolved arguments, not a secretly quantified set. The caller
must supply a complete list for that request; absence is distinct from [].
No change to the human Quantifiers grammar or EXPR term interpretation. -/
namespace Laiu.OriginQuantification.Dependent

open OriginSemantics OriginBinding
open OriginQuantification (environment liftFree lift_free_resolution someTruth allTruth)
universe u v w z k d

inductive Domain (E : Type u) (V : Type v) (D : Type d) where
  | fixed (members : List E)
  | request (key : D) (parameters : List (Argument E V))

abbrev Domains (E : Type u) (D : Type d) := D → List E → Option (List E)

def Domain.resolve {E : Type u} {V : Type v} {D : Type d}
    (domain : Domain E V D) (assignment : V → Option E)
    (domains : Domains E D) : Option (List E) :=
  match domain with
  | .fixed members => some members
  | .request key parameters => (resolveArgs assignment parameters).bind (domains key)

def Domain.substitute {E : Type u} {V : Type v} {U : Type k} {D : Type d}
    (domain : Domain E V D) (replacement : V → Argument E U) : Domain E U D :=
  match domain with
  | .fixed members => .fixed members
  | .request key parameters => .request key (parameters.map (Argument.substitute replacement))

theorem domain_substitution {E : Type u} {V : Type v} {U : Type k} {D : Type d}
    (domain : Domain E V D) (replacement : V → Argument E U)
    (assignment : U → Option E) (domains : Domains E D) :
    (domain.substitute replacement).resolve assignment domains =
      domain.resolve (fun v => (replacement v).resolve assignment) domains := by
  cases domain with
  | fixed members => rfl
  | request key parameters => simp [Domain.substitute, Domain.resolve, resolve_substitution]

/-! ORIGIN-11: composition of partial finite claims. A connective combines
    the truth of separate branches; it does not identify their witnesses.
    Sharing a binder must be explicit in the structure. -/

def negTruth (value : Option Bool) : Option Bool := value.map (! ·)

def conjTruth : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def disjTruth : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

theorem conjunction_true_iff (left right : Option Bool) :
    conjTruth left right = some true ↔ left = some true ∧ right = some true := by
  rcases left with _ | left
  all_goals rcases right with _ | right
  all_goals try cases left
  all_goals try cases right
  all_goals decide

theorem de_morgan_conj (left right : Option Bool) :
    negTruth (conjTruth left right) = disjTruth (negTruth left) (negTruth right) := by
  rcases left with _ | left
  all_goals rcases right with _ | right
  all_goals try cases left
  all_goals try cases right
  all_goals decide

theorem de_morgan_disj (left right : Option Bool) :
    negTruth (disjTruth left right) = conjTruth (negTruth left) (negTruth right) := by
  rcases left with _ | left
  all_goals rcases right with _ | right
  all_goals try cases left
  all_goals try cases right
  all_goals decide

theorem double_negation (value : Option Bool) : negTruth (negTruth value) = value := by
  rcases value with _ | value
  all_goals try cases value
  all_goals decide

/-- At depth n only previously bound entities are available in a domain.
    The newly introduced index 0 is available in the body, not its own domain. -/
inductive Formula (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) :
    Nat → Type (max u v w z d) where
  | claim {n : Nat} (body : OpenClaim E (Sum (Fin n) V) R F) : Formula E V R F D n
  | negated {n : Nat} (body : Formula E V R F D n) : Formula E V R F D n
  | andAlso {n : Nat} (left right : Formula E V R F D n) : Formula E V R F D n
  | orElse {n : Nat} (left right : Formula E V R F D n) : Formula E V R F D n
  | any {n : Nat} (domain : Domain E (Sum (Fin n) V) D)
      (body : Formula E V R F D (n + 1)) : Formula E V R F D n
  | every {n : Nat} (domain : Domain E (Sum (Fin n) V) D)
      (body : Formula E V R F D (n + 1)) : Formula E V R F D n

def Formula.eval {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool) : Option Bool :=
  match formula with
  | .claim c => (c.ground (environment bound free)).bind (fun g => g.truth model)
  | .negated body => negTruth (body.eval bound free domains model)
  | .andAlso left right => conjTruth (left.eval bound free domains model) (right.eval bound free domains model)
  | .orElse left right => disjTruth (left.eval bound free domains model) (right.eval bound free domains model)
  | .any domain body => (domain.resolve (environment bound free) domains).bind (fun members =>
      someTruth (members.map (fun e => body.eval (Fin.cases e bound) free domains model)))
  | .every domain body => (domain.resolve (environment bound free) domains).bind (fun members =>
      allTruth (members.map (fun e => body.eval (Fin.cases e bound) free domains model)))

def Formula.substituteFree {E : Type u} {V : Type v} {U : Type k}
    {R : Type w} {F : Type z} {D : Type d} {n : Nat} (formula : Formula E V R F D n)
    (replacement : V → Argument E U) : Formula E U R F D n :=
  match formula with
  | .claim c => .claim (c.substitute (liftFree replacement))
  | .negated body => .negated (body.substituteFree replacement)
  | .andAlso left right => .andAlso (left.substituteFree replacement) (right.substituteFree replacement)
  | .orElse left right => .orElse (left.substituteFree replacement) (right.substituteFree replacement)
  | .any domain body => .any (domain.substitute (liftFree replacement)) (body.substituteFree replacement)
  | .every domain body => .every (domain.substitute (liftFree replacement)) (body.substituteFree replacement)

/-- Capture-free substitution preserves both where a domain is requested and
    how each body is evaluated under the induced assignment. -/
theorem eval_free_substitution {E : Type u} {V : Type v} {U : Type k}
    {R : Type w} {F : Type z} {D : Type d} {n : Nat} (formula : Formula E V R F D n)
    (replacement : V → Argument E U) (bound : Fin n → E)
    (free : U → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool) :
    (formula.substituteFree replacement).eval bound free domains model =
      formula.eval bound (fun v => (replacement v).resolve free) domains model := by
  induction formula with
  | claim c =>
    simp only [Formula.substituteFree, Formula.eval]
    rw [ground_truth_substitution]
    rw [funext (lift_free_resolution replacement bound free)]
  | negated body ih =>
    simp only [Formula.substituteFree, Formula.eval, ih bound]
  | andAlso left right ihl ihr =>
    simp only [Formula.substituteFree, Formula.eval, ihl bound, ihr bound]
  | orElse left right ihl ihr =>
    simp only [Formula.substituteFree, Formula.eval, ihl bound, ihr bound]
  | any domain body ih =>
    simp only [Formula.substituteFree, Formula.eval, domain_substitution]
    rw [funext (lift_free_resolution replacement bound free)]
    cases h : domain.resolve (environment bound (fun v => (replacement v).resolve free)) domains with
    | none => rfl
    | some members =>
      simp only [Option.bind_some]
      congr 1
      apply List.map_congr_left
      intro e _
      exact ih (Fin.cases e bound)
  | every domain body ih =>
    simp only [Formula.substituteFree, Formula.eval, domain_substitution]
    rw [funext (lift_free_resolution replacement bound free)]
    cases h : domain.resolve (environment bound (fun v => (replacement v).resolve free)) domains with
    | none => rfl
    | some members =>
      simp only [Option.bind_some]
      congr 1
      apply List.map_congr_left
      intro e _
      exact ih (Fin.cases e bound)

/-- Explicit embedding of the old fixed-list fragment, with no reinterpretation
    of its valuations by the new resolver. -/
def embed {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : OriginQuantification.Formula E V R F n) : Formula E V R F D n :=
  match formula with
  | .claim c => .claim c
  | .any members body => .any (.fixed members) (embed body)
  | .every members body => .every (.fixed members) (embed body)

theorem embed_preserves {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : OriginQuantification.Formula E V R F n) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool) :
    (embed formula).eval bound free domains model = formula.eval bound free model := by
  induction formula with
  | claim c => rfl
  | any members body ih =>
    simp only [embed, Formula.eval, Domain.resolve, Option.bind_some, OriginQuantification.Formula.eval]
    congr 1
    apply List.map_congr_left
    intro e _
    exact ih (Fin.cases e bound)
  | every members body ih =>
    simp only [embed, Formula.eval, Domain.resolve, Option.bind_some, OriginQuantification.Formula.eval]
    congr 1
    apply List.map_congr_left
    intro e _
    exact ih (Fin.cases e bound)

theorem missing_domain_unknown {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (domain : Domain E (Sum (Fin n) V) D) (body : Formula E V R F D (n + 1))
    (bound : Fin n → E) (free : V → Option E) (domains : Domains E D)
    (model : Atom E R F → Option Bool)
    (missing : domain.resolve (environment bound free) domains = none) :
    (Formula.any domain body).eval bound free domains model = none ∧
    (Formula.every domain body).eval bound free domains model = none := by
  simp [Formula.eval, missing]

theorem empty_domain_decisive {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (domain : Domain E (Sum (Fin n) V) D) (body : Formula E V R F D (n + 1))
    (bound : Fin n → E) (free : V → Option E) (domains : Domains E D)
    (model : Atom E R F → Option Bool)
    (empty : domain.resolve (environment bound free) domains = some []) :
    (Formula.any domain body).eval bound free domains model = some false ∧
    (Formula.every domain body).eval bound free domains model = some true := by
  simp [Formula.eval, empty, someTruth, allTruth]

/-- A known common witness yields known independent existential branches.
    Even for a partial model, the converse is not generally valid. -/
theorem shared_existential_true {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (domain : Domain E (Sum (Fin n) V) D)
    (left right : Formula E V R F D (n + 1)) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (shared : (Formula.any domain (.andAlso left right)).eval bound free domains model = some true) :
    (Formula.andAlso (.any domain left) (.any domain right)).eval bound free domains model = some true := by
  simp only [Formula.eval] at shared ⊢
  cases h : domain.resolve (environment bound free) domains with
  | none => simp [h] at shared
  | some members =>
    simp only [h, Option.bind_some] at shared ⊢
    obtain ⟨e, he, yes⟩ := List.mem_map.mp ((OriginQuantification.some_true_iff _).1 shared)
    have both := (conjunction_true_iff _ _).1 yes
    apply (conjunction_true_iff _ _).2
    exact ⟨(OriginQuantification.some_true_iff _).2 (List.mem_map.mpr ⟨e, he, both.1⟩),
      (OriginQuantification.some_true_iff _).2 (List.mem_map.mpr ⟨e, he, both.2⟩)⟩

private abbrev Fm := Formula Bool Nat Nat Nat Nat
private def atom {n : Nat} (a b : Argument Bool (Sum (Fin n) Nat))
    (negative : Bool := false) : Fm n :=
  .claim ⟨⟨⟨0, 2⟩, [a, b], 7, rfl⟩, negative⟩

private def wrap {n : Nat} (existential : Bool) (domain : Domain Bool (Sum (Fin n) Nat) Nat)
    (body : Fm (n + 1)) : Fm n :=
  if existential then .any domain body else .every domain body

private def both : List Bool := [false, true]
private def closed (formula : Fm 0) (domains : Domains Bool Nat)
    (model : Atom Bool Nat Nat → Option Bool) :=
  formula.eval Fin.elim0 (fun _ => none) domains model

private def eqModel (a : Atom Bool Nat Nat) : Option Bool :=
  if a.scope != 7 || a.relation.key != 0 then none
  else match a.arguments with
  | [x, y] => some (x == y)
  | _ => none

private def nested (outer inner : Bool) (negative : Bool := false) : Fm 0 :=
  wrap outer (.fixed both) (wrap inner (.request 0 [.variable (.inl 0)])
    (atom (.variable (.inl 1)) (.variable (.inl 0)) negative))

private def matchingDomains : Domains Bool Nat
  | 0, [x] => some [x]
  | _, _ => none

example : closed (nested false true) matchingDomains eqModel = some true := by decide
example : closed (nested true false) matchingDomains eqModel = some true := by decide
example : closed (nested true true) (fun _ _ => none) eqModel = none := by decide
example : closed (nested true true) (fun _ _ => some []) eqModel = some false := by decide
example : closed (nested false false) (fun _ _ => some []) eqModel = some true := by decide
example : closed (nested true true) (fun _ args =>
  if args == [true] then some [true] else none) eqModel = some true := by decide
example : closed (nested false true) (fun _ args =>
  if args == [true] then some [] else none) eqModel = some false := by decide

private def freeDomain : Fm 0 := .any (.request 0 [.variable (.inr 0)])
  (atom (.variable (.inl 0)) (.variable (.inr 0)))

example : closed freeDomain matchingDomains eqModel = none := by decide
example : closed (freeDomain.substituteFree (fun _ => .entity true))
    matchingDomains eqModel = some true := by decide
example : closed (freeDomain.substituteFree (fun _ => .variable 0))
    matchingDomains eqModel = none := by decide

-- The resolver retains both argument order and key identity under a
-- mixed bound/free request; it is not called with unresolved parameters.
private def mixedDomain : Fm 0 := .every (.fixed both)
  (.any (.request 7 [.variable (.inl 0), .variable (.inr 0)])
    (atom (.variable (.inl 1)) (.variable (.inl 0))))

private def mixedDomains : Domains Bool Nat
  | 7, [x, true] => some [x]
  | 7, [_, false] => some []
  | _, _ => none

example : closed mixedDomain mixedDomains eqModel = none := by decide
example : closed (mixedDomain.substituteFree (fun _ => .entity true))
    mixedDomains eqModel = some true := by decide
example : closed (mixedDomain.substituteFree (fun _ => .entity false))
    mixedDomains eqModel = some false := by decide
example : (Domain.request 8 [.entity true] : Domain Bool Nat Nat).resolve
    (fun _ => none) matchingDomains = none := by decide
example : (Domain.request 0 [.variable 0] : Domain Bool Nat Nat).resolve
    (fun _ => none) (fun _ _ => some []) = none := by decide

-- Independent finite reference: explicitly supply the two different inner
-- domain answers, and compute each quantifier from known decisive values.
private def refQuant (existential : Bool) (values : List (Option Bool)) : Option Bool :=
  if values.any (· == some existential) then some existential
  else if values.all (· == some (!existential)) then some (!existential) else none

private def options : List (Option Bool) := [none, some false, some true]
private def domainOptions : List (Option (List Bool)) :=
  [none, some [], some [false], some [true], some both, some [true, false]]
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
private def testCase (table : Bool → Bool → Option Bool) (left right : Option (List Bool))
    (outer inner polarity : Bool) : Bool :=
  let domains : Domains Bool Nat := fun key args =>
    if key != 0 then none else match args with
    | [false] => left | [true] => right | _ => none
  let expected := refQuant outer (both.map (fun x =>
    match (if x then right else left) with
    | none => none
    | some members => refQuant inner (members.map (fun y =>
        (table x y).map (fun known => if polarity then !known else known)))))
  closed (nested outer inner polarity) domains (tableModel table) == expected

private def booleans := [false, true]
private def matrix : List Bool := allTables.flatMap (fun table =>
  domainOptions.flatMap (fun left => domainOptions.flatMap (fun right =>
    booleans.flatMap (fun outer => booleans.flatMap (fun inner =>
      booleans.map (fun polarity => testCase table left right outer inner polarity))))))

example : matrix.length = 23328 := by native_decide
example : matrix.all id = true := by native_decide

-- Distinct relation and situation keys keep the two branches separate.
private def unary {n : Nat} (relation scope : Nat)
    (argument : Argument Bool (Sum (Fin n) Nat)) : Fm n :=
  .claim ⟨⟨⟨relation, 1⟩, [argument], scope, rfl⟩, false⟩

private def leftAtom : Fm 1 := unary 1 11 (.variable (.inl 0))
private def rightAtom : Fm 1 := unary 2 22 (.variable (.inl 0))
private def splitWitnessModel (a : Atom Bool Nat Nat) : Option Bool :=
  match a.relation.key, a.scope, a.arguments with
  | 1, 11, [x] => some (!x)
  | 2, 22, [x] => some x
  | _, _, _ => none

private def sharedWitness : Fm 0 := .any (.fixed both) (.andAlso leftAtom rightAtom)
private def independentWitness : Fm 0 :=
  .andAlso (.any (.fixed both) leftAtom) (.any (.fixed both) rightAtom)

theorem independent_witness_countermodel :
    closed independentWitness (fun _ _ => none) splitWitnessModel = some true ∧
    closed sharedWitness (fun _ _ => none) splitWitnessModel = some false := by decide

private def missingBranch : Fm 0 := .any (.request 0 []) leftAtom
private def falseBranch : Fm 0 := .any (.fixed []) leftAtom
private def trueBranch : Fm 0 := .every (.fixed []) rightAtom

example : closed (.andAlso missingBranch falseBranch) (fun _ _ => none) splitWitnessModel =
    some false := by decide
example : closed (.andAlso missingBranch trueBranch) (fun _ _ => none) splitWitnessModel =
    none := by decide
example : closed (.orElse missingBranch trueBranch) (fun _ _ => none) splitWitnessModel =
    some true := by decide
example : closed (.orElse missingBranch falseBranch) (fun _ _ => none) splitWitnessModel =
    none := by decide
example : closed (.negated missingBranch) (fun _ _ => none) splitWitnessModel = none := by decide
example : closed (.negated falseBranch) (fun _ _ => none) splitWitnessModel = some true := by decide

private def compoundFree : Fm 0 := .andAlso freeDomain (.negated (.every
  (.request 0 [.variable (.inr 0)]) (atom (.variable (.inl 0)) (.variable (.inr 0)) true)))

example : closed compoundFree matchingDomains eqModel = none := by decide
example : closed (compoundFree.substituteFree (fun _ => .entity true))
    matchingDomains eqModel = some true := by decide

-- Independent finite interpreter using the order false < unknown < true,
-- min for AND, max for OR, reversal for NOT. It never uses the tested
-- connectives. An absent domain remains none even under an outer negation.
private def rankTruth : Option Bool → Nat
  | some false => 0
  | none => 1
  | some true => 2
private def fromRank (n : Nat) : Option Bool :=
  if n == 0 then some false else if n == 2 then some true else none
private def refNeg (negative : Bool) (x : Option Bool) : Option Bool :=
  fromRank (if negative then 2 - rankTruth x else rankTruth x)
private def refCombine (conjunction : Bool) (x y : Option Bool) : Option Bool :=
  fromRank (if conjunction then min (rankTruth x) (rankTruth y) else max (rankTruth x) (rankTruth y))

private def unaryTables : List (Bool → Option Bool) :=
  options.flatMap (fun x => options.map (fun y => fun value => if value then y else x))
private def compositionModel (left right : Bool → Option Bool) (a : Atom Bool Nat Nat) : Option Bool :=
  match a.relation.key, a.scope, a.arguments with
  | 1, 11, [x] => left x
  | 2, 22, [x] => right x
  | _, _, _ => none

private def branchRef (existential negative : Bool) (domain : Option (List Bool))
    (table : Bool → Option Bool) : Option Bool :=
  match domain with
  | none => none
  | some members => refQuant existential (members.map (fun e => refNeg negative (table e)))

private def negateIf {n : Nat} (negative : Bool) (f : Fm n) : Fm n :=
  if negative then .negated f else f
private def combine {n : Nat} (conjunction : Bool) (left right : Fm n) : Fm n :=
  if conjunction then .andAlso left right else .orElse left right

private def independentCase (left right : Bool → Option Bool) (ld rd : Option (List Bool))
    (lq rq ln rn conjunction outerNeg : Bool) : Bool :=
  let domains : Domains Bool Nat := fun key args =>
    if args != [] then none else if key == 1 then ld else if key == 2 then rd else none
  let f := negateIf outerNeg (combine conjunction
    (wrap lq (.request 1 []) (negateIf ln leftAtom))
    (wrap rq (.request 2 []) (negateIf rn rightAtom)))
  let expected := refNeg outerNeg (refCombine conjunction
    (branchRef lq ln ld left) (branchRef rq rn rd right))
  closed f domains (compositionModel left right) == expected

private def sharedCase (left right : Bool → Option Bool) (domain : Option (List Bool))
    (q ln rn conjunction outerNeg : Bool) : Bool :=
  let domains : Domains Bool Nat := fun key args =>
    if key == 1 && args == [] then domain else none
  let f := negateIf outerNeg (wrap q (.request 1 [])
    (combine conjunction (negateIf ln leftAtom) (negateIf rn rightAtom)))
  let expected := refNeg outerNeg (match domain with
    | none => none
    | some members => refQuant q (members.map (fun e =>
      refCombine conjunction (refNeg ln (left e)) (refNeg rn (right e)))))
  closed f domains (compositionModel left right) == expected

private def independentMatrix : List Bool := unaryTables.flatMap (fun left =>
  unaryTables.flatMap (fun right => domainOptions.flatMap (fun ld =>
    domainOptions.flatMap (fun rd => booleans.flatMap (fun lq =>
      booleans.flatMap (fun rq => booleans.flatMap (fun ln => booleans.flatMap (fun rn =>
        booleans.flatMap (fun conjunction => booleans.map (fun outerNeg =>
          independentCase left right ld rd lq rq ln rn conjunction outerNeg))))))))))

private def sharedMatrix : List Bool := unaryTables.flatMap (fun left =>
  unaryTables.flatMap (fun right => domainOptions.flatMap (fun domain =>
    booleans.flatMap (fun q => booleans.flatMap (fun ln => booleans.flatMap (fun rn =>
      booleans.flatMap (fun conjunction => booleans.map (fun outerNeg =>
        sharedCase left right domain q ln rn conjunction outerNeg))))))))

example : independentMatrix.length = 186624 := by native_decide
example : independentMatrix.all id = true := by native_decide
example : sharedMatrix.length = 15552 := by native_decide
example : sharedMatrix.all id = true := by native_decide

/-! ORIGIN-12: push explicit negation inward through the finite operators.
A domain request is preserved at exactly its original binder depth. Changing
quantifier order or merging witnesses is not a normalization rule. -/

private theorem mem_negTruth_map (value : Option Bool) (values : List (Option Bool)) :
    value ∈ values.map negTruth ↔ negTruth value ∈ values := by
  constructor
  · intro h
    obtain ⟨x, hx, same⟩ := List.mem_map.mp h
    have e := congrArg negTruth same
    rw [double_negation] at e
    exact e ▸ hx
  · intro h
    exact List.mem_map.mpr ⟨negTruth value, h, double_negation value⟩

theorem neg_some_truth (values : List (Option Bool)) :
    negTruth (someTruth values) = allTruth (values.map negTruth) := by
  by_cases yes : some true ∈ values <;> by_cases missing : none ∈ values <;>
    simp [someTruth, allTruth, mem_negTruth_map, negTruth, yes, missing]

theorem neg_all_truth (values : List (Option Bool)) :
    negTruth (allTruth values) = someTruth (values.map negTruth) := by
  by_cases no : some false ∈ values <;> by_cases missing : none ∈ values <;>
    simp [someTruth, allTruth, mem_negTruth_map, negTruth, no, missing]

theorem neg_any_dual {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (domain : Domain E (Sum (Fin n) V) D) (body : Formula E V R F D (n + 1))
    (bound : Fin n → E) (free : V → Option E) (domains : Domains E D)
    (model : Atom E R F → Option Bool) :
    (Formula.negated (.any domain body)).eval bound free domains model =
      (Formula.every domain (.negated body)).eval bound free domains model := by
  simp only [Formula.eval]
  cases domain.resolve (environment bound free) domains with
  | none => rfl
  | some members =>
    simp only [Option.bind_some, neg_some_truth, List.map_map, Function.comp_def]

theorem neg_every_dual {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (domain : Domain E (Sum (Fin n) V) D) (body : Formula E V R F D (n + 1))
    (bound : Fin n → E) (free : V → Option E) (domains : Domains E D)
    (model : Atom E R F → Option Bool) :
    (Formula.negated (.every domain body)).eval bound free domains model =
      (Formula.any domain (.negated body)).eval bound free domains model := by
  simp only [Formula.eval]
  cases domain.resolve (environment bound free) domains with
  | none => rfl
  | some members =>
    simp only [Option.bind_some, neg_all_truth, List.map_map, Function.comp_def]

/-- Retain every original Claim, including its own polarity and scope.
    Only explicit formula-level negation is pushed to a leaf. -/
def Formula.normalize {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (inverted : Bool := false) : Formula E V R F D n :=
  match formula with
  | .claim c => if inverted then .negated (.claim c) else .claim c
  | .negated body => body.normalize (!inverted)
  | .andAlso left right =>
    if inverted then .orElse (left.normalize true) (right.normalize true)
    else .andAlso (left.normalize false) (right.normalize false)
  | .orElse left right =>
    if inverted then .andAlso (left.normalize true) (right.normalize true)
    else .orElse (left.normalize false) (right.normalize false)
  | .any domain body =>
    if inverted then .every domain (body.normalize true) else .any domain (body.normalize false)
  | .every domain body =>
    if inverted then .any domain (body.normalize true) else .every domain (body.normalize false)

def Formula.isNormal {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) : Bool :=
  match formula with
  | .claim _ => true
  | .negated (.claim _) => true
  | .negated _ => false
  | .andAlso left right | .orElse left right => left.isNormal && right.isNormal
  | .any _ body | .every _ body => body.isNormal

theorem normalize_is_normal {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (inverted : Bool) :
    (formula.normalize inverted).isNormal = true := by
  induction formula generalizing inverted <;> cases inverted <;> simp_all [Formula.normalize, Formula.isNormal]

/-- The order, original parameters and binder depth of every explicit domain
    request are observable structurally, even when its interpretation is missing. -/
def Formula.domainTrace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) : List (Σ n : Nat, Domain E (Sum (Fin n) V) D) :=
  match formula with
  | .claim _ => []
  | .negated body => body.domainTrace
  | .andAlso left right | .orElse left right => left.domainTrace ++ right.domainTrace
  | .any domain body | .every domain body => ⟨n, domain⟩ :: body.domainTrace

theorem normalize_domain_trace {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (inverted : Bool) :
    (formula.normalize inverted).domainTrace = formula.domainTrace := by
  induction formula generalizing inverted <;> cases inverted <;> simp_all [Formula.normalize, Formula.domainTrace]

/-- Normalization preserves evaluation under all explicit domain resolvers,
    partial assignments and partial models, also under arbitrary binder depth. -/
theorem normalize_eval {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (inverted : Bool)
    (bound : Fin n → E) (free : V → Option E) (domains : Domains E D)
    (model : Atom E R F → Option Bool) :
    (formula.normalize inverted).eval bound free domains model =
      if inverted then negTruth (formula.eval bound free domains model)
      else formula.eval bound free domains model := by
  induction formula generalizing inverted with
  | claim c => cases inverted <;> rfl
  | negated body ih =>
    cases inverted <;> simp [Formula.normalize, Formula.eval, ih, double_negation]
  | andAlso left right ihl ihr =>
    cases inverted <;> simp [Formula.normalize, Formula.eval, ihl, ihr, de_morgan_conj]
  | orElse left right ihl ihr =>
    cases inverted <;> simp [Formula.normalize, Formula.eval, ihl, ihr, de_morgan_disj]
  | any domain body ih =>
    cases inverted with
    | false =>
      simp only [Formula.normalize, Bool.false_eq_true, ite_false, Formula.eval]
      cases domain.resolve (environment bound free) domains with
      | none => rfl
      | some members =>
        simp only [Option.bind_some]
        congr 1
        apply List.map_congr_left
        intro e _
        simpa using ih false (Fin.cases e bound)
    | true =>
      simp only [Formula.normalize, ite_true, Formula.eval]
      cases domain.resolve (environment bound free) domains with
      | none => rfl
      | some members =>
        simp only [Option.bind_some, neg_some_truth, List.map_map, Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro e _
        simpa using ih true (Fin.cases e bound)
  | every domain body ih =>
    cases inverted with
    | false =>
      simp only [Formula.normalize, Bool.false_eq_true, ite_false, Formula.eval]
      cases domain.resolve (environment bound free) domains with
      | none => rfl
      | some members =>
        simp only [Option.bind_some]
        congr 1
        apply List.map_congr_left
        intro e _
        simpa using ih false (Fin.cases e bound)
    | true =>
      simp only [Formula.normalize, ite_true, Formula.eval]
      cases domain.resolve (environment bound free) domains with
      | none => rfl
      | some members =>
        simp only [Option.bind_some, neg_all_truth, List.map_map, Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro e _
        simpa using ih true (Fin.cases e bound)

private def dualityFormula (outer inner conjunction outerNeg innerNeg : Bool) : Fm 0 :=
  negateIf outerNeg (wrap outer (.fixed both)
    (negateIf innerNeg (wrap inner (.request 0 [.variable (.inl 0)])
      (combine conjunction (atom (.variable (.inl 1)) (.variable (.inl 0)))
        (.negated (atom (.variable (.inl 0)) (.variable (.inl 1))))))))

private def dualityCase (table : Bool → Bool → Option Bool) (left right : Option (List Bool))
    (outer inner conjunction outerNeg innerNeg : Bool) : Bool :=
  let domains : Domains Bool Nat := fun key args =>
    if key != 0 then none else match args with
    | [false] => left | [true] => right | _ => none
  let f := dualityFormula outer inner conjunction outerNeg innerNeg
  let expected := refNeg outerNeg (refQuant outer (both.map (fun x =>
    refNeg innerNeg (match (if x then right else left) with
    | none => none
    | some members => refQuant inner (members.map (fun y =>
      refCombine conjunction (table x y) (refNeg true (table y x))))))))
  (f.normalize false).isNormal && (f.normalize true).isNormal &&
    (closed f domains (tableModel table) == expected) &&
    (closed (f.normalize false) domains (tableModel table) == expected) &&
    (closed (f.normalize true) domains (tableModel table) == refNeg true expected)

private def dualityMatrix : List Bool := allTables.flatMap (fun table =>
  domainOptions.flatMap (fun left => domainOptions.flatMap (fun right =>
    booleans.flatMap (fun outer => booleans.flatMap (fun inner =>
      booleans.flatMap (fun conjunction => booleans.flatMap (fun outerNeg =>
        booleans.map (fun innerNeg => dualityCase table left right outer inner conjunction outerNeg innerNeg))))))))

example : dualityMatrix.length = 93312 := by native_decide
example : dualityMatrix.all id = true := by native_decide

-- The explicit missing-domain response is not a vacuous quantifier.
example : closed ((Formula.negated missingBranch).normalize false)
    (fun _ _ => none) splitWitnessModel = none := by decide
example : closed ((Formula.negated missingBranch).normalize false)
    (fun _ _ => some []) splitWitnessModel = some true := by decide
example : closed ((Formula.negated (.every (.request 0 []) leftAtom)).normalize false)
    (fun _ _ => some []) splitWitnessModel = some false := by decide

-- A quantifier cannot keep its kind when pushing the negation across it.
theorem unchanged_quantifier_countermodel :
    closed (.negated (.any (.fixed both) leftAtom)) (fun _ _ => none) splitWitnessModel = some false ∧
    closed (.any (.fixed both) (.negated leftAtom)) (fun _ _ => none) splitWitnessModel = some true := by decide

-- Freezing the earlier bound parameter changes the domain request, even
-- though both versions are interpreted by the same complete resolver.
private def frozenDependency : Fm 0 := .every (.fixed both)
  (.any (.request 0 [.entity false])
    (atom (.variable (.inl 1)) (.variable (.inl 0))))

theorem frozen_dependency_countermodel :
    closed (nested false true) matchingDomains eqModel = some true ∧
    closed frozenDependency matchingDomains eqModel = some false := by decide

example : (Formula.negated (.any (.request 7 [.entity true]) leftAtom) : Fm 0).normalize false =
    .every (.request 7 [.entity true]) (.negated leftAtom) := rfl
example : closed ((Formula.negated compoundFree).normalize false)
    matchingDomains eqModel = none := by decide
example : closed (((Formula.negated compoundFree).normalize false).substituteFree (fun _ => .entity true))
    matchingDomains eqModel = some false := by decide

/-! ORIGIN-13: distribution over the *same* finite domain. The two
branches may retain independent relations/scopes, but the resolved domain
must be the same. No equality is asserted for different requests. -/

private theorem all_truth_cons (value : Option Bool) (values : List (Option Bool)) :
    allTruth (value :: values) = conjTruth value (allTruth values) := by
  rcases value with _ | value
  all_goals try cases value
  all_goals by_cases h : some false ∈ values
  all_goals by_cases m : none ∈ values
  all_goals simp [allTruth, conjTruth, h, m]

private theorem some_truth_cons (value : Option Bool) (values : List (Option Bool)) :
    someTruth (value :: values) = disjTruth value (someTruth values) := by
  rcases value with _ | value
  all_goals try cases value
  all_goals by_cases h : some true ∈ values
  all_goals by_cases m : none ∈ values
  all_goals simp [someTruth, disjTruth, h, m]

private theorem conj_interchange (a b c d : Option Bool) :
    conjTruth (conjTruth a b) (conjTruth c d) = conjTruth (conjTruth a c) (conjTruth b d) := by
  rcases a with _ | a
  all_goals rcases b with _ | b
  all_goals rcases c with _ | c
  all_goals rcases d with _ | d
  all_goals try cases a
  all_goals try cases b
  all_goals try cases c
  all_goals try cases d
  all_goals decide

private theorem disj_interchange (a b c d : Option Bool) :
    disjTruth (disjTruth a b) (disjTruth c d) = disjTruth (disjTruth a c) (disjTruth b d) := by
  rcases a with _ | a
  all_goals rcases b with _ | b
  all_goals rcases c with _ | c
  all_goals rcases d with _ | d
  all_goals try cases a
  all_goals try cases b
  all_goals try cases c
  all_goals try cases d
  all_goals decide

theorem all_truth_distributes_conj {E : Type u} (members : List E) (left right : E → Option Bool) :
    allTruth (members.map (fun e => conjTruth (left e) (right e))) =
      conjTruth (allTruth (members.map left)) (allTruth (members.map right)) := by
  induction members with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, all_truth_cons, ih]
    exact conj_interchange (left e) (right e) (allTruth (rest.map left)) (allTruth (rest.map right))

theorem some_truth_distributes_disj {E : Type u} (members : List E) (left right : E → Option Bool) :
    someTruth (members.map (fun e => disjTruth (left e) (right e))) =
      disjTruth (someTruth (members.map left)) (someTruth (members.map right)) := by
  induction members with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, some_truth_cons, ih]
    exact disj_interchange (left e) (right e) (someTruth (rest.map left)) (someTruth (rest.map right))

/-- Distribution is valid at arbitrary depth with partial assignments and
    dependent lookup, for the same explicit domain, also when it is absent. -/
theorem every_distributes_conj {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (domain : Domain E (Sum (Fin n) V) D)
    (left right : Formula E V R F D (n + 1)) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool) :
    (Formula.every domain (.andAlso left right)).eval bound free domains model =
      (Formula.andAlso (.every domain left) (.every domain right)).eval bound free domains model := by
  simp only [Formula.eval]
  cases domain.resolve (environment bound free) domains with
  | none => rfl
  | some members => simp only [Option.bind_some, all_truth_distributes_conj]

theorem any_distributes_disj {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (domain : Domain E (Sum (Fin n) V) D)
    (left right : Formula E V R F D (n + 1)) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool) :
    (Formula.any domain (.orElse left right)).eval bound free domains model =
      (Formula.orElse (.any domain left) (.any domain right)).eval bound free domains model := by
  simp only [Formula.eval]
  cases domain.resolve (environment bound free) domains with
  | none => rfl
  | some members => simp only [Option.bind_some, some_truth_distributes_disj]

private theorem disjunction_true_iff (left right : Option Bool) :
    disjTruth left right = some true ↔ left = some true ∨ right = some true := by
  rcases left with _ | left
  all_goals rcases right with _ | right
  all_goals try cases left
  all_goals try cases right
  all_goals decide

private theorem all_truth_true_iff (values : List (Option Bool)) :
    allTruth values = some true ↔ ∀ value ∈ values, value = some true := by
  induction values with
  | nil => simp [allTruth]
  | cons value rest ih =>
    rw [all_truth_cons, conjunction_true_iff, ih]
    constructor
    · rintro ⟨head, tail⟩ x hx
      rcases List.mem_cons.mp hx with e | e
      · exact e.symm ▸ head
      · exact tail x e
    · intro h
      exact ⟨h value (List.mem_cons_self ..), fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- The weaker direction for the opposite connective remains valid for
    known truth. It is not a two-way distribution law. -/
theorem separate_universal_true {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (domain : Domain E (Sum (Fin n) V) D)
    (left right : Formula E V R F D (n + 1)) (bound : Fin n → E)
    (free : V → Option E) (domains : Domains E D) (model : Atom E R F → Option Bool)
    (separate : (Formula.orElse (.every domain left) (.every domain right)).eval
      bound free domains model = some true) :
    (Formula.every domain (.orElse left right)).eval bound free domains model = some true := by
  simp only [Formula.eval] at separate ⊢
  cases h : domain.resolve (environment bound free) domains with
  | none => simp [h, disjTruth] at separate
  | some members =>
    simp only [h, Option.bind_some] at separate ⊢
    apply (all_truth_true_iff _).2
    intro value hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    apply (disjunction_true_iff _ _).2
    rcases (disjunction_true_iff _ _).1 separate with hl | hr
    · exact Or.inl ((all_truth_true_iff _).1 hl _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    · exact Or.inr ((all_truth_true_iff _).1 hr _ (List.mem_map.mpr ⟨e, he, rfl⟩))

-- The opposite pair is not an equivalence: ORIGIN-11 already establishes
-- the independent-witness countermodel for existential conjunction.
private def sharedUniversalOr : Fm 0 :=
  .every (.fixed both) (.orElse leftAtom rightAtom)
private def separateUniversalOr : Fm 0 :=
  .orElse (.every (.fixed both) leftAtom) (.every (.fixed both) rightAtom)

theorem universal_disj_countermodel :
    closed sharedUniversalOr (fun _ _ => none) splitWitnessModel = some true ∧
    closed separateUniversalOr (fun _ _ => none) splitWitnessModel = some false := by decide

-- Equal domain keys alone are insufficient; parameter-dependent lookup can
-- resolve them to different complete enumerations.
private def separateParameters : Fm 0 :=
  .andAlso (.every (.request 0 [.entity false]) leftAtom)
    (.every (.request 0 [.entity true]) rightAtom)
private def mergedParameter : Fm 0 :=
  .every (.request 0 [.entity false]) (.andAlso leftAtom rightAtom)

theorem different_parameters_countermodel :
    closed separateParameters matchingDomains splitWitnessModel = some true ∧
    closed mergedParameter matchingDomains splitWitnessModel = some false := by decide

private def mixedAvailability : Domains Bool Nat := fun key _ =>
  if key == 1 then none else if key == 2 then some [] else none
private def separateAvailability : Fm 0 :=
  .andAlso (.every (.request 1 []) leftAtom) (.every (.request 2 []) rightAtom)
private def mergedAvailability : Fm 0 :=
  .every (.request 2 []) (.andAlso leftAtom rightAtom)

theorem missing_is_not_empty_countermodel :
    closed separateAvailability mixedAvailability splitWitnessModel = none ∧
    closed mergedAvailability mixedAvailability splitWitnessModel = some true := by decide

private def distributedUniversal : Fm 0 :=
  .andAlso (.every (.request 0 []) leftAtom) (.every (.request 0 []) rightAtom)
private def factoredUniversal : Fm 0 :=
  .every (.request 0 []) (.andAlso leftAtom rightAtom)
private def distributedExistential : Fm 0 :=
  .orElse (.any (.request 0 []) leftAtom) (.any (.request 0 []) rightAtom)
private def factoredExistential : Fm 0 :=
  .any (.request 0 []) (.orElse leftAtom rightAtom)

example : closed distributedUniversal (fun _ _ => none) splitWitnessModel =
    closed factoredUniversal (fun _ _ => none) splitWitnessModel := by decide
example : closed factoredUniversal (fun _ _ => some []) splitWitnessModel = some true := by decide
example : closed distributedExistential (fun _ _ => none) splitWitnessModel =
    closed factoredExistential (fun _ _ => none) splitWitnessModel := by decide
example : closed factoredExistential (fun _ _ => some []) splitWitnessModel = some false := by decide

-- The two bodies use distinct positional arguments, so a resolver dependent
-- on the outer member cannot be treated as a precomputed fixed list.
private def distributionCase (table : Bool → Bool → Option Bool)
    (left right : Option (List Bool)) (outer existential ln rn : Bool) : Bool :=
  let domains : Domains Bool Nat := fun key args =>
    if key != 0 then none else match args with
    | [false] => left | [true] => right | _ => none
  let domain : Domain Bool (Sum (Fin 1) Nat) Nat := .request 0 [.variable (.inl 0)]
  let l : Fm 2 := atom (.variable (.inl 1)) (.variable (.inl 0)) ln
  let r : Fm 2 := atom (.variable (.inl 0)) (.variable (.inl 1)) rn
  let factored := wrap outer (.fixed both) (wrap existential domain (combine (!existential) l r))
  let distributed := wrap outer (.fixed both)
    (combine (!existential) (wrap existential domain l) (wrap existential domain r))
  let expected := refQuant outer (both.map (fun x =>
    match (if x then right else left) with
    | none => none
    | some members => refQuant existential (members.map (fun y =>
      refCombine (!existential) (refNeg ln (table x y)) (refNeg rn (table y x))))))
  (closed factored domains (tableModel table) == expected) &&
    (closed distributed domains (tableModel table) == expected)

private def distributionMatrix : List Bool := allTables.flatMap (fun table =>
  domainOptions.flatMap (fun left => domainOptions.flatMap (fun right =>
    booleans.flatMap (fun outer => booleans.flatMap (fun existential =>
      booleans.flatMap (fun ln => booleans.map (fun rn =>
        distributionCase table left right outer existential ln rn)))))))

example : distributionMatrix.length = 46656 := by native_decide
example : distributionMatrix.all id = true := by native_decide

end Laiu.OriginQuantification.Dependent
