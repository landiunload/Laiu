import Laiu.OriginLookupTrace

/-! ORIGIN-20: an explicit agreement certificate for one immutable response
snapshot. Equality is on complete request tokens and complete optional
ordered answers. Unobserved responses may differ. No network or stateful
interpretation is assumed. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

def AgreesOn {E : Type u} {D : Type d} (trace : List (RequestToken E D))
    (first second : Domains E D) : Prop :=
  ∀ token ∈ trace, first token.1 token.2 = second token.1 token.2

private theorem agrees_left {E : Type u} {D : Type d} {xs ys : List (RequestToken E D)}
    {first second : Domains E D} (h : AgreesOn (xs ++ ys) first second) :
    AgreesOn xs first second :=
  fun token mem => h token (List.mem_append.mpr (Or.inl mem))

private theorem agrees_right {E : Type u} {D : Type d} {xs ys : List (RequestToken E D)}
    {first second : Domains E D} (h : AgreesOn (xs ++ ys) first second) :
    AgreesOn ys first second :=
  fun token mem => h token (List.mem_append.mpr (Or.inr mem))

theorem domain_resolve_agreement {E : Type u} {V : Type v} {D : Type d}
    (domain : Domain E V D) (assignment : V → Option E) (first second : Domains E D)
    (h : AgreesOn (domain.requestTrace assignment) first second) :
    domain.resolve assignment first = domain.resolve assignment second := by
  cases domain with
  | fixed _ => rfl
  | request key params =>
    cases same : resolveArgs assignment params with
    | none => simp [Domain.resolve, same]
    | some values =>
      simp only [Domain.resolve, same, Option.bind_some]
      exact h (key, values) (by simp [Domain.requestTrace, same])

private theorem agrees_flatten_member {E : Type u} {D : Type d} {A : Type v}
    (members : List A) (f : A → List (RequestToken E D))
    (first second : Domains E D) (h : AgreesOn (members.map f).flatten first second)
    (x : A) (mem : x ∈ members) : AgreesOn (f x) first second := by
  intro token occurs
  apply h
  exact List.mem_flatten.mpr ⟨f x, List.mem_map.mpr ⟨x, mem, rfl⟩, occurs⟩

/-- Agreement only on the visited trace of the FIRST interpreter suffices.
    The second interpreter cannot discover extra requests because equal
    optional ordered domain answers give the same recursion environments. -/
theorem lookup_eval_snapshot_agreement {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (first second : Domains E D) (model : Atom E R F → Option Bool)
    (h : AgreesOn (formula.lookupTrace bound free first) first second) :
    formula.lookupTrace bound free first = formula.lookupTrace bound free second ∧
    formula.eval bound free first model = formula.eval bound free second model := by
  induction formula with
  | claim c => exact ⟨rfl, rfl⟩
  | negated body ih =>
    have same := ih bound h
    exact ⟨same.1, congrArg negTruth same.2⟩
  | andAlso left right ihl ihr =>
    have hl := ihl bound (agrees_left h)
    have hr := ihr bound (agrees_right h)
    simp only [Formula.lookupTrace, Formula.eval, hl.1, hr.1, hl.2, hr.2, and_self]
  | orElse left right ihl ihr =>
    have hl := ihl bound (agrees_left h)
    have hr := ihr bound (agrees_right h)
    simp only [Formula.lookupTrace, Formula.eval, hl.1, hr.1, hl.2, hr.2, and_self]
  | any domain body ih =>
    simp only [Formula.lookupTrace] at h
    simp only [Formula.lookupTrace, Formula.eval]
    have same := domain_resolve_agreement domain (environment bound free) first second (agrees_left h)
    rw [← same]
    cases resolved : domain.resolve (environment bound free) first with
    | none => exact ⟨rfl, rfl⟩
    | some members =>
      rw [resolved] at h
      have child (e : E) (mem : e ∈ members) :=
        ih (Fin.cases e bound) (agrees_flatten_member members _ first second (agrees_right h) e mem)
      constructor
      · congr 1
        apply congrArg List.flatten
        apply List.map_congr_left
        intro e mem
        exact (child e mem).1
      · simp only [Option.bind_some]
        congr 1
        apply List.map_congr_left
        intro e mem
        exact (child e mem).2
  | every domain body ih =>
    simp only [Formula.lookupTrace] at h
    simp only [Formula.lookupTrace, Formula.eval]
    have same := domain_resolve_agreement domain (environment bound free) first second (agrees_left h)
    rw [← same]
    cases resolved : domain.resolve (environment bound free) first with
    | none => exact ⟨rfl, rfl⟩
    | some members =>
      rw [resolved] at h
      have child (e : E) (mem : e ∈ members) :=
        ih (Fin.cases e bound) (agrees_flatten_member members _ first second (agrees_right h) e mem)
      constructor
      · congr 1
        apply congrArg List.flatten
        apply List.map_congr_left
        intro e mem
        exact (child e mem).1
      · simp only [Option.bind_some]
        congr 1
        apply List.map_congr_left
        intro e mem
        exact (child e mem).2

private theorem positive_occurrences_iff {A : Type u} [DecidableEq A] (token : A) (xs : List A) :
    0 < occurrences token xs ↔ token ∈ xs := by
  induction xs with
  | nil => simp [occurrences]
  | cons x xs ih =>
    by_cases same : x = token
    · subst x
      simp [occurrences]
      omega
    · have diff : token ≠ x := Ne.symm same
      simp [occurrences, same, diff, ih]

/-- Every request token in the optimized run was visited in the original.
    The stronger multiplicity result is already proved in ORIGIN-19. -/
theorem optimized_agrees_on {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (first second : Domains E D)
    (h : AgreesOn (formula.lookupTrace bound free first) first second) :
    AgreesOn (formula.optimizeNormal.lookupTrace bound free first) first second := by
  intro token mem
  apply h
  apply (positive_occurrences_iff token _).mp
  exact Nat.lt_of_lt_of_le ((positive_occurrences_iff token _).mpr mem)
    (optimize_normal_request_count_le formula bound free first token)

theorem optimized_snapshot_agreement {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (first second : Domains E D) (model : Atom E R F → Option Bool)
    (h : AgreesOn (formula.lookupTrace bound free first) first second) :
    formula.optimizeNormal.lookupTrace bound free first = formula.optimizeNormal.lookupTrace bound free second ∧
    formula.eval bound free first model = formula.optimizeNormal.eval bound free second model := by
  have same := lookup_eval_snapshot_agreement formula.optimizeNormal bound free first second model
    (optimized_agrees_on formula bound free first second h)
  exact ⟨same.1, (optimize_normal_eval formula bound free first model).symm.trans same.2⟩

/-- Restrict an already available immutable interpreter to a finite trace.
    This is a specification of a partial snapshot, not a memoization
    implementation: the source function is still invoked for admitted keys. -/
def restrictDomains {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (trace : List (RequestToken E D)) (source : Domains E D) : Domains E D :=
  fun key args => if (key, args) ∈ trace then source key args else none

theorem restrict_agrees {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (trace : List (RequestToken E D)) (source : Domains E D) :
    AgreesOn trace source (restrictDomains trace source) := by
  intro token mem
  rcases token with ⟨key, args⟩
  simp [restrictDomains, mem]

theorem restricted_snapshot_preserves {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E)
    (free : V → Option E) (source : Domains E D) (model : Atom E R F → Option Bool) :
    let snapshot := restrictDomains (formula.lookupTrace bound free source) source
    (formula.lookupTrace bound free snapshot = formula.lookupTrace bound free source ∧
      formula.eval bound free snapshot model = formula.eval bound free source model) ∧
    (formula.optimizeNormal.lookupTrace bound free snapshot = formula.optimizeNormal.lookupTrace bound free source ∧
      formula.optimizeNormal.eval bound free snapshot model = formula.eval bound free source model) := by
  dsimp only
  have h := restrict_agrees (formula.lookupTrace bound free source) source
  have ordinary := lookup_eval_snapshot_agreement formula bound free source _ model h
  have optimized := optimized_snapshot_agreement formula bound free source _ model h
  exact ⟨⟨ordinary.1.symm, ordinary.2.symm⟩, ⟨optimized.1.symm, optimized.2.symm⟩⟩


private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev Dom := Domain Bool (Sum (Fin 1) Nat) Nat
private abbrev Token := RequestToken Bool Nat
private def atom {n : Nat} (key : Nat) (args : List (Argument Bool (Sum (Fin n) Nat))) : Fm n :=
  .claim ⟨⟨⟨key, args.length⟩, args, 0, rfl⟩, false⟩

private inductive Tag where
  | outer | free | literal | ordered | reversed | fixed
  deriving DecidableEq

private def fixtureDomain : Tag → Dom
  | .outer => .request 0 [.variable (.inl 0)]
  | .free => .request 0 [.variable (.inr 0)]
  | .literal => .request 0 [.entity true]
  | .ordered => .request 0 [.variable (.inl 0), .entity true]
  | .reversed => .request 0 [.entity true, .variable (.inl 0)]
  | .fixed => .fixed [false, true, true]

private def inner (right : Bool) : Fm 2 :=
  .any (.request (if right then 3 else 2) (if right then [.variable (.inl 1), .variable (.inl 0)]
    else [.variable (.inl 0), .variable (.inl 1)]))
    (atom (if right then 1 else 0) [.variable (.inl 1), .variable (.inl 0)])

private def fixture (first second : Tag) (ex negative : Bool) : Fm 0 :=
  let pair := separatePair ex (fixtureDomain first) (fixtureDomain second) (inner false) (inner true)
  .every (.fixed [false, false, true]) (if negative then .negated pair else pair)

private def resolver (a b c : Option (List Bool)) : Domains Bool Nat := fun key args =>
  if key = 0 then if args.head? = some false then a else b
  else if key = 2 then c
  else if key = 3 then if args.head? = some false then a else c
  else none

private def leafTruth (mode : Nat) (right middle leaf : Bool) : Option Bool :=
  if mode = 0 then none
  else if mode = 1 then some (middle == leaf)
  else some (right == leaf)

private def model (mode : Nat) (a : Atom Bool Nat Nat) : Option Bool :=
  match a.arguments with
  | [middle, leaf] => leafTruth mode (a.relation.key == 1) middle leaf
  | _ => none

-- Independent finite oracle: declarative fixture tags and option-valued
-- truth tables, no calls to the Lean formula, binding or request machinery.
private def refRoot (tag : Tag) (outer : Bool) (free : Option Bool) : Option Token :=
  match tag with
  | .outer => some (0, [outer])
  | .free => free.map (fun v => (0, [v]))
  | .literal => some (0, [true])
  | .ordered => some (0, [outer, true])
  | .reversed => some (0, [true, outer])
  | .fixed => none

private def refMembers (tag : Tag) (outer : Bool) (free : Option Bool)
    (a b : Option (List Bool)) : Option (List Bool) :=
  if tag = .fixed then some [false, true, true] else
    match refRoot tag outer free with
    | none => none
    | some (_, first :: _) => if first then b else a
    | some (_, []) => b

private def refQuant (existential : Bool) (values : List (Option Bool)) : Option Bool :=
  if values.any (· == some existential) then some existential
  else if values.any (· == none) then none else some (!existential)

private def refInnerToken (right outer middle : Bool) : Token :=
  if right then (3, [outer, middle]) else (2, [middle, outer])

private def refInner (mode : Nat) (right outer middle : Bool) (a c : Option (List Bool)) : Option Bool :=
  let members := if right && !outer then a else c
  members.map (fun xs => refQuant true (xs.map (leafTruth mode right middle))) |>.getD none

private def rootTokens (tag : Tag) (outer : Bool) (free : Option Bool) : List Token :=
  match refRoot tag outer free with
  | none => [] | some token => [token]

private def refTrace (first second : Tag) (free : Option Bool)
    (a b : Option (List Bool)) (merged : Bool) : List Token :=
  [false, false, true].flatMap (fun outer =>
    let l := (refMembers first outer free a b).getD []
    let r := (refMembers second outer free a b).getD []
    if merged then rootTokens first outer free ++ l.flatMap (fun middle =>
      [refInnerToken false outer middle, refInnerToken true outer middle])
    else rootTokens first outer free ++ l.map (refInnerToken false outer) ++
      rootTokens second outer free ++ r.map (refInnerToken true outer))

private def refEval (first second : Tag) (free : Option Bool)
    (a b c : Option (List Bool)) (ex negative : Bool) (mode : Nat) : Option Bool :=
  refQuant false ([false, false, true].map (fun outer =>
    let lv := (refMembers first outer free a b).bind (fun xs =>
      refQuant ex (xs.map (fun middle => refInner mode false outer middle a c)))
    let rv := (refMembers second outer free a b).bind (fun xs =>
      refQuant ex (xs.map (fun middle => refInner mode true outer middle a c)))
    let value := refQuant ex [lv, rv]
    if negative then value.map (! ·) else value))

private def trace (formula : Fm 0) (free : Option Bool) (d : Domains Bool Nat) : List Token :=
  formula.lookupTrace Fin.elim0 (fun _ => free) d
private def eval (formula : Fm 0) (free : Option Bool) (d : Domains Bool Nat) (mode : Nat) : Option Bool :=
  formula.eval Fin.elim0 (fun _ => free) d (model mode)
private def cost (formula : Fm 0) (free : Option Bool) (d : Domains Bool Nat) : Nat :=
  formula.lookupCount Fin.elim0 (fun _ => free) d

private def pairs : List (Tag × Tag × Bool) :=
  [(.outer, .outer, true), (.free, .free, true), (.fixed, .fixed, true),
   (.outer, .free, false), (.ordered, .reversed, false), (.literal, .free, false)]
private def answers : List (Option (List Bool)) := [none, some [], some [false], some [true, false, true]]
private def freeValues : List (Option Bool) := [none, some false, some true]
private def bools := [false, true]

private def test (pair : Tag × Tag × Bool) (free : Option Bool) (a b c : Option (List Bool))
    (ex negative : Bool) (mode : Nat) : Bool :=
  let f := fixture pair.1 pair.2.1 ex negative
  let src := resolver a b c
  let expected := refTrace pair.1 pair.2.1 free a b false
  let expectedOpt := refTrace pair.1 pair.2.1 free a b pair.2.2
  let expectedValue := refEval pair.1 pair.2.1 free a b c ex negative mode
  let sparse := restrictDomains (trace f free src) src
  -- Unlike the restriction above, this uses the INDEPENDENT trace and
  -- changes all other answers to a nonempty list.
  let alternate : Domains Bool Nat := fun key args =>
    if expected.contains (key, args) then src key args else some [true, false]
  trace f free src == expected &&
  trace f free sparse == expected &&
  trace f free alternate == expected &&
  trace f.optimizeNormal free src == expectedOpt &&
  trace f.optimizeNormal free sparse == expectedOpt &&
  trace f.optimizeNormal free alternate == expectedOpt &&
  eval f free src mode == expectedValue &&
  eval f free sparse mode == expectedValue &&
  eval f free alternate mode == expectedValue &&
  eval f.optimizeNormal free src mode == expectedValue &&
  eval f.optimizeNormal free sparse mode == expectedValue &&
  eval f.optimizeNormal free alternate mode == expectedValue &&
  cost f free src == expected.length &&
  cost f.optimizeNormal free src == expectedOpt.length

private def matrix : List Bool :=
  pairs.flatMap (fun pair => freeValues.flatMap (fun free => answers.flatMap (fun a =>
    answers.flatMap (fun b => answers.flatMap (fun c => bools.flatMap (fun ex =>
      bools.flatMap (fun neg => [0,1,2].map (test pair free a b c ex neg))))))))

example : matrix.length = 13824 := by native_decide
example : matrix.all id = true := by native_decide

-- The cost trace is independent of inner response and leaf truth; count
-- a separate sample without duplicating those coordinates.
private def costSample : List (Nat × Nat) :=
  pairs.flatMap (fun pair => freeValues.flatMap (fun free => answers.flatMap (fun a =>
    answers.map (fun b =>
      let f := fixture pair.1 pair.2.1 false false
      let src := resolver a b none
      (cost f free src, cost f.optimizeNormal free src)))))

example : costSample.length = 288 := by native_decide
example : (costSample.map Prod.fst).sum = 3360 := by native_decide
example : (costSample.map Prod.snd).sum = 3120 := by native_decide

private def simple : Fm 0 :=
  .any (.request 0 [.entity false]) (atom 0 [.variable (.inl 0), .variable (.inl 0)])
private def missing : Domains Bool Nat := fun _ _ => none
private def empty : Domains Bool Nat := fun _ _ => some []

/-- Equal trace (or equal key set) does not certify equal answers. Unknown
    and known empty have the same request token but different evaluation. -/
theorem equal_request_trace_insufficient :
    trace simple none missing = trace simple none empty ∧
    eval simple none missing 1 ≠ eval simple none empty 1 := by decide

private def orderFormula : Fm 0 :=
  .any (.request 0 []) (.any (.request 1 [.variable (.inl 0)]) (atom 0 []))
private def orderResolver (reversed : Bool) : Domains Bool Nat := fun key _ =>
  if key = 0 then some (if reversed then [true, false] else [false, true]) else none

/-- An equal set of each root answer's members is not sufficient for exact
    ordered trace transport. The nested requests are reversed. -/
theorem answer_order_matters_for_trace :
    trace orderFormula none (orderResolver false) ≠ trace orderFormula none (orderResolver true) := by decide

private def nested : Fm 0 :=
  .any (.request 0 []) (.any (.request 1 [.variable (.inl 0)])
    (atom 0 [.variable (.inl 0), .variable (.inl 0)]))
private def deepResolver (known : Bool) : Domains Bool Nat := fun key _ =>
  if key = 0 then some [true] else if known then some [true] else none

/-- Agreement only at the root cannot replace agreement on all visited
    dependent requests, even if the root response is identical. -/
theorem root_agreement_insufficient :
    deepResolver false 0 [] = deepResolver true 0 [] ∧
    eval nested none (deepResolver false) 1 ≠ eval nested none (deepResolver true) 1 := by decide

example : trace simple none (restrictDomains [(0,[false])] missing) = [(0,[false])] := by decide
example : eval simple none (restrictDomains [(0,[false])] empty) 1 = some false := by decide

end Laiu.OriginQuantification.Dependent
