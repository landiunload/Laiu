import Laiu.OriginSnapshotAgreement

/-! ORIGIN-21: materialized response records. Distinguish a missing record
from a recorded unknown answer and a recorded empty enumeration. Replay
uses only the table and the unchanged atom model, never the source resolver.
Trust in recorded answers is an explicit external premise. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment)
universe u v w z d

abbrev ResponseTable (E : Type u) (D : Type d) :=
  List (RequestToken E D × Option (List E))

def ResponseTable.lookup {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (token : RequestToken E D) : Option (Option (List E)) :=
  match table with
  | [] => none
  | (key, answer) :: rest => if key = token then some answer else ResponseTable.lookup rest token

/-- Only used with the checked replay guard below; an unchecked projection
    would silently conflate a missing record and an observed unknown. -/
def ResponseTable.asDomains {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) : Domains E D :=
  fun key args => (ResponseTable.lookup table (key, args)).getD none

/-- Repeated observations of one token must contain equal complete answers,
    not merely equal knownness or equal member sets. -/
def ResponseTable.consistent {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) : Bool :=
  table.all (fun entry => decide (ResponseTable.lookup table entry.1 = some entry.2))

def ResponseTable.completeOn {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (tokens : List (RequestToken E D)) : Bool :=
  tokens.all (fun token => (ResponseTable.lookup table token).isSome)

/-- Materialize records for an explicitly supplied trace of a pure resolver.
    Retains duplicates; construction can call the source again. -/
def captureResponses {E : Type u} {D : Type d}
    (tokens : List (RequestToken E D)) (source : Domains E D) : ResponseTable E D :=
  tokens.map (fun token => (token, source token.1 token.2))

/-- The outer Option is validation, the inner Option is formula truth.
    Tracing the temporary projection still emits every actually attempted
    token, including a token with no record; validation then refuses it. -/
def checkedReplay {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (table : ResponseTable E D) (model : Atom E R F → Option Bool) : Option (Option Bool) :=
  if ResponseTable.consistent table &&
      ResponseTable.completeOn table (formula.lookupTrace bound free (ResponseTable.asDomains table))
  then some (formula.eval bound free (ResponseTable.asDomains table) model)
  else none

theorem captured_lookup {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (tokens : List (RequestToken E D)) (source : Domains E D) (token : RequestToken E D) :
    ResponseTable.lookup (captureResponses tokens source) token =
      if token ∈ tokens then some (source token.1 token.2) else none := by
  induction tokens with
  | nil => simp [captureResponses, ResponseTable.lookup]
  | cons x xs ih =>
    by_cases same : x = token
    · subst x
      simp [captureResponses, ResponseTable.lookup]
    · have diff : token ≠ x := Ne.symm same
      simp only [captureResponses, List.map_cons, ResponseTable.lookup, same, ite_false,
        List.mem_cons, diff, false_or]
      exact ih

theorem capture_consistent {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (tokens : List (RequestToken E D)) (source : Domains E D) :
    ResponseTable.consistent (captureResponses tokens source) = true := by
  apply List.all_eq_true.mpr
  intro entry mem
  obtain ⟨token, ht, eq⟩ := List.mem_map.mp mem
  subst entry
  simp [captured_lookup, ht]

theorem capture_complete_on {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (tokens visited : List (RequestToken E D)) (source : Domains E D)
    (h : ∀ token ∈ visited, token ∈ tokens) :
    ResponseTable.completeOn (captureResponses tokens source) visited = true := by
  apply List.all_eq_true.mpr
  intro token mem
  simp [captured_lookup, h token mem]

theorem capture_agrees {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (tokens : List (RequestToken E D)) (source : Domains E D) :
    AgreesOn tokens source (ResponseTable.asDomains (captureResponses tokens source)) := by
  intro token mem
  rcases token with ⟨key, args⟩
  simp [ResponseTable.asDomains, captured_lookup, mem]

theorem checked_replay_acceptance {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (table : ResponseTable E D) (model : Atom E R F → Option Bool) (value : Option Bool) :
    checkedReplay formula bound free table model = some value ↔
      ResponseTable.consistent table = true ∧
      ResponseTable.completeOn table (formula.lookupTrace bound free (ResponseTable.asDomains table)) = true ∧
      formula.eval bound free (ResponseTable.asDomains table) model = value := by
  cases hc : ResponseTable.consistent table <;>
    cases hp : ResponseTable.completeOn table (formula.lookupTrace bound free (ResponseTable.asDomains table)) <;>
    simp [checkedReplay, hc, hp]

theorem captured_replay_preserved {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (source : Domains E D) (model : Atom E R F → Option Bool) :
    checkedReplay formula bound free (captureResponses (formula.lookupTrace bound free source) source) model =
      some (formula.eval bound free source model) := by
  let tokens := formula.lookupTrace bound free source
  have same := lookup_eval_snapshot_agreement formula bound free source
    (ResponseTable.asDomains (captureResponses tokens source)) model (capture_agrees tokens source)
  apply (checked_replay_acceptance _ _ _ _ _ _).mpr
  exact ⟨capture_consistent tokens source, by rw [← same.1]; exact capture_complete_on tokens tokens source (fun _ h => h), same.2.symm⟩

private theorem positive_iff_mem {A : Type u} [DecidableEq A] (token : A) (xs : List A) :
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

theorem optimized_trace_subset {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E) (source : Domains E D) :
    ∀ token ∈ formula.optimizeNormal.lookupTrace bound free source,
      token ∈ formula.lookupTrace bound free source := by
  intro token mem
  exact (positive_iff_mem token _).mp (Nat.lt_of_lt_of_le ((positive_iff_mem token _).mpr mem)
    (optimize_normal_request_count_le formula bound free source token))

theorem captured_optimized_replay_preserved {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (source : Domains E D) (model : Atom E R F → Option Bool) :
    checkedReplay formula.optimizeNormal bound free (captureResponses (formula.lookupTrace bound free source) source) model =
      some (formula.eval bound free source model) := by
  let tokens := formula.lookupTrace bound free source
  have same := optimized_snapshot_agreement formula bound free source
    (ResponseTable.asDomains (captureResponses tokens source)) model (capture_agrees tokens source)
  apply (checked_replay_acceptance _ _ _ _ _ _).mpr
  exact ⟨capture_consistent tokens source, by
    rw [← same.1]
    exact capture_complete_on tokens _ source (optimized_trace_subset formula bound free source), same.2.symm⟩

/-- A table cannot certify its own provenance. Given trusted answers for
    every present record, acceptance proves equal trace and equal truth. -/
theorem accepted_replay_transport {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (table : ResponseTable E D) (source : Domains E D) (model : Atom E R F → Option Bool)
    (value : Option Bool)
    (trusted : ∀ token answer, ResponseTable.lookup table token = some answer →
      source token.1 token.2 = answer)
    (accepted : checkedReplay formula bound free table model = some value) :
    formula.lookupTrace bound free (ResponseTable.asDomains table) = formula.lookupTrace bound free source ∧
      value = formula.eval bound free source model := by
  have conditions := (checked_replay_acceptance formula bound free table model value).mp accepted
  have agreement : AgreesOn (formula.lookupTrace bound free (ResponseTable.asDomains table))
      (ResponseTable.asDomains table) source := by
    intro token mem
    have present := List.all_eq_true.mp conditions.2.1 token mem
    rcases token with ⟨key, args⟩
    cases found : ResponseTable.lookup table (key, args) with
    | none => simp [found] at present
    | some answer =>
      simpa [ResponseTable.asDomains, found] using (trusted (key, args) answer found).symm
  have same := lookup_eval_snapshot_agreement formula bound free _ source model agreement
  exact ⟨same.1, conditions.2.2.symm.trans same.2⟩

/-- If all available answers are trusted, losing even one visited record
    cannot be hidden behind the temporary projection's unknown response. -/
theorem missing_visited_record_rejected {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq D] {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (free : V → Option E)
    (table : ResponseTable E D) (source : Domains E D) (model : Atom E R F → Option Bool)
    (token : RequestToken E D)
    (trusted : ∀ t answer, ResponseTable.lookup table t = some answer → source t.1 t.2 = answer)
    (visited : token ∈ formula.lookupTrace bound free source)
    (missing : ResponseTable.lookup table token = none) :
    checkedReplay formula bound free table model = none := by
  cases accepted : checkedReplay formula bound free table model with
  | none => rfl
  | some value =>
    have same := accepted_replay_transport formula bound free table source model value trusted accepted
    have conditions := (checked_replay_acceptance formula bound free table model value).mp accepted
    have mem : token ∈ formula.lookupTrace bound free (ResponseTable.asDomains table) := by
      rwa [same.1]
    have present := List.all_eq_true.mp conditions.2.1 token mem
    simp [missing] at present


/-- Unit cost of one table lookup in comparisons of complete keys, not
    character/byte comparisons nor total replay overhead. -/
def ResponseTable.lookupComparisons {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (token : RequestToken E D) : Nat :=
  match table with
  | [] => 0
  | (key, _) :: rest => if key = token then 1 else 1 + ResponseTable.lookupComparisons rest token

theorem lookup_comparisons_le {E : Type u} {D : Type d} [DecidableEq E] [DecidableEq D]
    (table : ResponseTable E D) (token : RequestToken E D) :
    ResponseTable.lookupComparisons table token ≤ table.length := by
  induction table with
  | nil => exact Nat.le_refl _
  | cons entry rest ih =>
    rcases entry with ⟨key, answer⟩
    by_cases same : key = token <;> simp only [ResponseTable.lookupComparisons, same, ite_true, ite_false, List.length_cons] <;> omega

private abbrev Fm := Formula Bool Nat Nat Nat Nat
private abbrev Dom := Domain Bool (Sum (Fin 1) Nat) Nat
private abbrev Token := RequestToken Bool Nat
private abbrev Table := ResponseTable Bool Nat
private def atom {n : Nat} (key : Nat) (args : List (Argument Bool (Sum (Fin n) Nat))) : Fm n :=
  .claim ⟨⟨⟨key, args.length⟩, args, 0, rfl⟩, false⟩

private inductive Tag where
  | outer | free | ordered | reversed | fixed
  deriving DecidableEq

private def fixtureDomain : Tag → Dom
  | .outer => .request 0 [.variable (.inl 0)]
  | .free => .request 0 [.variable (.inr 0)]
  | .ordered => .request 0 [.variable (.inl 0), .entity true]
  | .reversed => .request 0 [.entity true, .variable (.inl 0)]
  | .fixed => .fixed [false, true, true]

private def inner (right : Bool) : Fm 2 :=
  .any (.request (if right then 3 else 2) (if right then [.variable (.inl 1), .variable (.inl 0)]
    else [.variable (.inl 0), .variable (.inl 1)]))
    (atom (if right then 1 else 0) [.variable (.inl 1), .variable (.inl 0)])

private def fixture (first second : Tag) (ex negative : Bool) : Fm 0 :=
  let pair := separatePair ex (fixtureDomain first) (fixtureDomain second) (inner false) (inner true)
  .every (.fixed [false, true]) (if negative then .negated pair else pair)

private def resolver (a b c : Option (List Bool)) : Domains Bool Nat := fun key args =>
  if key = 0 then if args.head? = some false then a else b
  else if key = 2 then c
  else if key = 3 then if args.head? = some false then a else c
  else none

private def leafTruth (mode : Bool) (middle leaf : Bool) : Option Bool :=
  if mode then some (middle == leaf) else none

private def model (mode : Bool) (a : Atom Bool Nat Nat) : Option Bool :=
  match a.arguments with
  | [middle, leaf] => leafTruth mode middle leaf
  | _ => none

-- Independent finite fixture oracle, without Domain.resolve, lookupTrace,
-- captureResponses, checkedReplay or the formal truth evaluator.
private def refRoot (tag : Tag) (outer : Bool) (free : Option Bool) : Option Token :=
  match tag with
  | .outer => some (0, [outer])
  | .free => free.map (fun v => (0, [v]))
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

private def refInnerEntry (right outer middle : Bool) (a c : Option (List Bool)) : Token × Option (List Bool) :=
  if right then ((3, [outer, middle]), if outer then c else a)
  else ((2, [middle, outer]), c)

private def refInnerTruth (mode right outer middle : Bool) (a c : Option (List Bool)) : Option Bool :=
  (refInnerEntry right outer middle a c).2.bind (fun xs => refQuant true (xs.map (leafTruth mode middle)))

private def refRootEntries (tag : Tag) (outer : Bool) (free : Option Bool) (a b : Option (List Bool)) : Table :=
  match refRoot tag outer free with
  | none => [] | some token => [(token, refMembers tag outer free a b)]

private def refRecords (first second : Tag) (free : Option Bool)
    (a b c : Option (List Bool)) (merged : Bool) : Table :=
  [false, true].flatMap (fun outer =>
    let l := (refMembers first outer free a b).getD []
    let r := (refMembers second outer free a b).getD []
    if merged then refRootEntries first outer free a b ++ l.flatMap (fun middle =>
      [refInnerEntry false outer middle a c, refInnerEntry true outer middle a c])
    else refRootEntries first outer free a b ++ l.map (fun middle => refInnerEntry false outer middle a c) ++
      refRootEntries second outer free a b ++ r.map (fun middle => refInnerEntry true outer middle a c))

private def refEval (first second : Tag) (free : Option Bool)
    (a b c : Option (List Bool)) (ex negative mode : Bool) : Option Bool :=
  refQuant false ([false, true].map (fun outer =>
    let lv := (refMembers first outer free a b).bind (fun xs =>
      refQuant ex (xs.map (fun middle => refInnerTruth mode false outer middle a c)))
    let rv := (refMembers second outer free a b).bind (fun xs =>
      refQuant ex (xs.map (fun middle => refInnerTruth mode true outer middle a c)))
    let value := refQuant ex [lv, rv]
    if negative then value.map (! ·) else value))

private def trace (formula : Fm 0) (free : Option Bool) (d : Domains Bool Nat) : List Token :=
  formula.lookupTrace Fin.elim0 (fun _ => free) d
private def run (formula : Fm 0) (free : Option Bool) (table : Table) (mode : Bool) : Option (Option Bool) :=
  checkedReplay formula Fin.elim0 (fun _ => free) table (model mode)

private def pairs : List (Tag × Tag × Bool) :=
  [(.outer, .outer, true), (.free, .free, true), (.fixed, .fixed, true), (.ordered, .reversed, false)]
private def answers : List (Option (List Bool)) := [none, some [], some [false], some [true, false, true]]
private def freeValues : List (Option Bool) := [none, some false, some true]
private def bools := [false, true]

private def without (table : Table) (token : Token) : Table :=
  table.filter (fun entry => entry.1 != token)

private def damageChecks (formula : Fm 0) (free : Option Bool) (table : Table) (mode : Bool) : Bool :=
  match table.head?, table.getLast? with
  | some (first, answer), some (last, _) =>
    let conflicting := (first, if answer.isNone then some [] else none) :: table
    run formula free (without table first) mode == none &&
    run formula free (without table last) mode == none &&
    !ResponseTable.consistent conflicting &&
    run formula free conflicting mode == none
  | _, _ => true

private def test (pair : Tag × Tag × Bool) (free : Option Bool) (a b c : Option (List Bool))
    (ex negative mode : Bool) : Bool :=
  let f := fixture pair.1 pair.2.1 ex negative
  let src := resolver a b c
  let expected := refRecords pair.1 pair.2.1 free a b c false
  let expectedOpt := refRecords pair.1 pair.2.1 free a b c pair.2.2
  let value := refEval pair.1 pair.2.1 free a b c ex negative mode
  let real := captureResponses (trace f free src) src
  real == expected &&
  trace f free (ResponseTable.asDomains real) == expected.map Prod.fst &&
  trace f.optimizeNormal free (ResponseTable.asDomains real) == expectedOpt.map Prod.fst &&
  ResponseTable.consistent real &&
  ResponseTable.completeOn real (expectedOpt.map Prod.fst) &&
  run f free real mode == some value &&
  run f.optimizeNormal free real mode == some value &&
  damageChecks f free expected mode

private def matrix : List Bool :=
  pairs.flatMap (fun pair => freeValues.flatMap (fun free => answers.flatMap (fun a =>
    answers.flatMap (fun b => answers.flatMap (fun c => bools.flatMap (fun ex =>
      bools.flatMap (fun neg => bools.map (test pair free a b c ex neg))))))))

example : matrix.length = 6144 := by native_decide
example : matrix.all id = true := by native_decide

-- Independent index-of oracle for number of entry-key comparisons in a
-- single successful table traversal (not consistency+coverage+eval costs).
private def refComparisons (table : Table) (token : Token) : Nat :=
  match (table.map Prod.fst).idxOf? token with
  | none => table.length
  | some i => i + 1

private def costCase (pair : Tag × Tag × Bool) (free : Option Bool) (a b : Option (List Bool)) :
    Nat × Nat × Nat × Nat × Bool :=
  let f := fixture pair.1 pair.2.1 false false
  let src := resolver a b none
  let table := captureResponses (trace f free src) src
  let orig := trace f free src
  let opt := trace f.optimizeNormal free src
  let before := (orig.map (ResponseTable.lookupComparisons table)).sum
  let after := (opt.map (ResponseTable.lookupComparisons table)).sum
  let expected := refRecords pair.1 pair.2.1 free a b none false
  (orig.length, opt.length, before, after,
    before == (orig.map (refComparisons expected)).sum &&
    after == (opt.map (refComparisons expected)).sum)

private def costSample : List (Nat × Nat × Nat × Nat × Bool) :=
  pairs.flatMap (fun pair => freeValues.flatMap (fun free => answers.flatMap (fun a =>
    answers.map (costCase pair free a))))

example : costSample.length = 192 := by native_decide
example : costSample.all (fun r => r.2.2.2.2) = true := by native_decide
example : (costSample.map Prod.fst).sum = 1600 := by native_decide
example : (costSample.map (fun r => r.2.1)).sum = 1440 := by native_decide
example : (costSample.map (fun r => r.2.2.1)).sum = 8264 := by native_decide
example : (costSample.map (fun r => r.2.2.2.1)).sum = 7912 := by native_decide

private def simple : Fm 0 :=
  .any (.request 0 []) (atom 0 [.variable (.inl 0), .variable (.inl 0)])

/-- Missing record, present unknown answer and present empty domain are
    pairwise distinguishable even with the same pure formula. -/
theorem missing_unknown_empty_distinct :
    run simple none [] true = none ∧
    run simple none [((0, []), none)] true = some none ∧
    run simple none [((0, []), some [])] true = some (some false) := by decide

/-- Duplicate equal observations are permitted, conflicting ordered lists
    are refused even if they enumerate the same set. -/
theorem conflicting_record_rejected :
    run simple none [((0, []), some [false, true]), ((0, []), some [true, false])] true = none ∧
    run simple none [((0, []), some [true]), ((0, []), some [true])] true = some (some true) := by decide

/-- Consistency+coverage do NOT prove that an externally supplied record is
    authentic: two valid complete tables can disagree in answer and truth. -/
theorem valid_table_not_provenance :
    run simple none [((0, []), some [])] true = some (some false) ∧
    run simple none [((0, []), some [true])] true = some (some true) := by decide

end Laiu.OriginQuantification.Dependent
