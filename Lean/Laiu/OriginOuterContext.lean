import Laiu.OriginSemanticTrace

namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
open OriginQuantification (environment someTruth allTruth)
universe u v w z d k

private def shiftKey {U : Type k} {m : Nat} :
    Sum (Fin m) U → Sum (Fin (m+1)) U
  | .inl i => .inl i.succ
  | .inr v => .inr v

def liftContext {V : Type v} {U : Type k} {n m : Nat}
    (rename : Sum (Fin n) V → Sum (Fin m) U) :
    Sum (Fin (n+1)) V → Sum (Fin (m+1)) U
  | .inl i => Fin.cases (.inl 0) (fun j => shiftKey (rename (.inl j))) i
  | .inr v => shiftKey (rename (.inr v))

def Formula.reindexContext {E : Type u} {V : Type v} {U : Type k}
    {R : Type w} {F : Type z} {D : Type d} {n m : Nat}
    (formula : Formula E V R F D n) (rename : Sum (Fin n) V → Sum (Fin m) U) :
    Formula E U R F D m :=
  match formula with
  | .claim c => .claim (c.substitute (fun key => .variable (rename key)))
  | .negated body => .negated (body.reindexContext rename)
  | .andAlso l r => .andAlso (l.reindexContext rename) (r.reindexContext rename)
  | .orElse l r => .orElse (l.reindexContext rename) (r.reindexContext rename)
  | .any domain body => .any (domain.substitute (fun key => .variable (rename key)))
      (body.reindexContext (liftContext rename))
  | .every domain body => .every (domain.substitute (fun key => .variable (rename key)))
      (body.reindexContext (liftContext rename))

private theorem shift_context_read {E : Type u} {U : Type k} {m : Nat}
    (key : Sum (Fin m) U) (value : E) (bound : Fin m → E) (free : U → Option E) :
    environment (Fin.cases value bound) free (shiftKey key) = environment bound free key := by
  cases key <;> simp [shiftKey,environment]

theorem lift_context_agrees {E : Type u} {V : Type v} {U : Type k} {n m : Nat}
    (rename : Sum (Fin n) V → Sum (Fin m) U)
    (oldBound : Fin n → E) (newBound : Fin m → E)
    (oldFree : V → Option E) (newFree : U → Option E)
    (agrees : ∀ key, environment newBound newFree (rename key) = environment oldBound oldFree key)
    (value : E) (key : Sum (Fin (n+1)) V) :
    environment (Fin.cases value newBound) newFree (liftContext rename key) =
      environment (Fin.cases value oldBound) oldFree key := by
  cases key with
  | inl i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [liftContext,environment]
    · simp only [liftContext,Fin.cases_succ,shift_context_read]
      exact agrees (.inl j)
  | inr v =>
    simp only [liftContext,shift_context_read]
    exact agrees (.inr v)

theorem reindex_context_eval {E : Type u} {V : Type v} {U : Type k}
    {R : Type w} {F : Type z} {D : Type d} {n m : Nat}
    (formula : Formula E V R F D n) (rename : Sum (Fin n) V → Sum (Fin m) U)
    (oldBound : Fin n → E) (newBound : Fin m → E)
    (oldFree : V → Option E) (newFree : U → Option E)
    (domains : Domains E D) (model : Atom E R F → Option Bool)
    (agrees : ∀ key, environment newBound newFree (rename key) = environment oldBound oldFree key) :
    (formula.reindexContext rename).eval newBound newFree domains model =
      formula.eval oldBound oldFree domains model := by
  induction formula generalizing m with
  | claim c =>
    simp only [Formula.reindexContext,Formula.eval,ground_truth_substitution,Argument.resolve]
    rw [funext agrees]
  | negated body ih =>
    simp only [Formula.reindexContext,Formula.eval,ih rename oldBound newBound agrees]
  | andAlso left right ihl ihr =>
    simp only [Formula.reindexContext,Formula.eval,ihl rename oldBound newBound agrees,
      ihr rename oldBound newBound agrees]
  | orElse left right ihl ihr =>
    simp only [Formula.reindexContext,Formula.eval,ihl rename oldBound newBound agrees,
      ihr rename oldBound newBound agrees]
  | any domain body ih | every domain body ih =>
    simp only [Formula.reindexContext,Formula.eval,domain_substitution,Argument.resolve]
    rw [funext agrees]
    cases h : domain.resolve (environment oldBound oldFree) domains with
    | none => rfl
    | some members =>
      simp only [Option.bind_some]
      congr 1
      apply List.map_congr_left
      intro value _
      exact ih (liftContext rename) (Fin.cases value oldBound) (Fin.cases value newBound)
        (lift_context_agrees rename oldBound newBound oldFree newFree agrees value)

def Formula.exposeOuter {E : Type u} {V : Type v}
    {R : Type w} {F : Type z} {D : Type d} {n : Nat}
    (formula : Formula E V R F D n) : Formula E (Sum (Fin n) V) R F D 0 :=
  formula.reindexContext Sum.inr

def exposeOuterState {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d} {n : Nat}
    (bound : Fin n → E) (state : KnowledgeState E V R F D) :
    KnowledgeState E (Sum (Fin n) V) R F D :=
  ⟨environment bound state.free,state.domains,state.model⟩

theorem expose_outer_eval {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d} {n : Nat}
    (formula : Formula E V R F D n) (bound : Fin n → E) (state : KnowledgeState E V R F D) :
    formula.exposeOuter.eval Fin.elim0 (exposeOuterState bound state).free state.domains state.model =
      formula.eval bound state.free state.domains state.model :=
  reindex_context_eval formula Sum.inr bound Fin.elim0 state.free (environment bound state.free)
    state.domains state.model (fun _ => rfl)

theorem outer_trace_agreement {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d} {n : Nat}
    (formula : Formula E V R F D n) (oldBound newBound : Fin n → E)
    (old new : KnowledgeState E V R F D)
    (agree : SemanticAgreement (formula.exposeOuter.semanticTrace Fin.elim0 (exposeOuterState oldBound old))
      (exposeOuterState oldBound old) (exposeOuterState newBound new)) :
    formula.exposeOuter.semanticTrace Fin.elim0 (exposeOuterState oldBound old) =
      formula.exposeOuter.semanticTrace Fin.elim0 (exposeOuterState newBound new) ∧
    formula.eval oldBound old.free old.domains old.model =
      formula.eval newBound new.free new.domains new.model := by
  have same := semantic_trace_agreement formula.exposeOuter Fin.elim0
    (exposeOuterState oldBound old) (exposeOuterState newBound new) agree
  exact ⟨same.1,(expose_outer_eval formula oldBound old).symm.trans
    (same.2.trans (expose_outer_eval formula newBound new))⟩


/-! Ordered finite contexts. A strong-until query requires a witness *inside*
the explicitly supplied horizon; nothing is asserted about later or omitted
contexts. A missing horizon is not the known empty horizon. -/

/-- The finite ordered strong-until recurrence. The right predicate must
hold at some position, and the left predicate must hold at all strictly
earlier positions. Partial truth uses the existing Kleene connectives. -/
def orderedUntilReference (values : List (Option Bool × Option Bool)) : Option Bool :=
  values.foldr (fun p tail => disjTruth p.2 (conjTruth p.1 tail)) (some false)

/-- Enumerate the partial truth of each possible witness position in
order. A witness at index zero does not require the left predicate there. -/
def orderedUntilWitnesses : List (Option Bool × Option Bool) → List (Option Bool)
  | [] => []
  | (left,right)::rest => right :: (orderedUntilWitnesses rest).map (conjTruth left)

private theorem until_fold_conj (left : Option Bool) (values : List (Option Bool)) :
    (values.map (conjTruth left)).foldr disjTruth (some false) =
      conjTruth left (values.foldr disjTruth (some false)) := by
  induction values with
  | nil => rcases left with _ | l <;> (try cases l) <;> rfl
  | cons v rest ih =>
    simp only [List.map_cons,List.foldr_cons,ih]
    generalize rest.foldr disjTruth (some false) = suffix
    rcases left with _ | l
    all_goals rcases v with _ | v
    all_goals rcases suffix with _ | s
    all_goals try cases l
    all_goals try cases v
    all_goals try cases s
    all_goals rfl

theorem ordered_until_witnesses_exact (values : List (Option Bool × Option Bool)) :
    orderedUntilReference values =
      (orderedUntilWitnesses values).foldr disjTruth (some false) := by
  induction values with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨left,right⟩
    simp only [orderedUntilReference,List.foldr_cons,orderedUntilWitnesses,until_fold_conj]
    rw [← ih]
    rfl

private theorem until_acc_step (prefixTruth found left right tail : Option Bool) :
    (let nextFound := disjTruth found (conjTruth prefixTruth right)
     let nextPrefix := conjTruth prefixTruth left
     if nextFound == some true then some true
     else if nextPrefix == some false then nextFound
     else disjTruth nextFound (conjTruth nextPrefix tail)) =
      disjTruth found (conjTruth prefixTruth (disjTruth right (conjTruth left tail))) := by
  rcases prefixTruth with _ | p
  all_goals rcases found with _ | f
  all_goals rcases left with _ | l
  all_goals rcases right with _ | r
  all_goals rcases tail with _ | t
  all_goals try cases p
  all_goals try cases f
  all_goals try cases l
  all_goals try cases r
  all_goals try cases t
  all_goals rfl

private def orderedUntilFrom {C : Type _} (left right : C → Option Bool)
    (prefixTruth found : Option Bool) : List C → Option Bool
  | [] => found
  | value::rest =>
    let nextFound := disjTruth found (conjTruth prefixTruth (right value))
    if nextFound == some true then some true else
      let nextPrefix := conjTruth prefixTruth (left value)
      if nextPrefix == some false then nextFound
      else orderedUntilFrom left right nextPrefix nextFound rest

/-- Single forward traversal without materializing either predicate list.
Stop when there is a known witness or no later witness can be possible.
The supplied sequence is an explicit finite horizon, not an assertion
that time ends here. -/
def orderedUntilBy {C : Type _} (left right : C → Option Bool) (contexts : List C) :
    Option Bool :=
  orderedUntilFrom left right (some true) (some false) contexts

private theorem ordered_until_from_exact {C : Type _} (left right : C → Option Bool)
    (prefixTruth found : Option Bool) (contexts : List C) :
    orderedUntilFrom left right prefixTruth found contexts =
      disjTruth found (conjTruth prefixTruth
        (orderedUntilReference (contexts.map fun c => (left c,right c)))) := by
  induction contexts generalizing prefixTruth found with
  | nil =>
    rcases prefixTruth with _ | p
    all_goals rcases found with _ | f
    all_goals try cases p
    all_goals try cases f
    all_goals rfl
  | cons c rest ih =>
    simp only [orderedUntilFrom,List.map_cons,orderedUntilReference,List.foldr_cons,ih]
    exact until_acc_step prefixTruth found (left c) (right c) _

theorem ordered_until_by_exact {C : Type _} (left right : C → Option Bool) (contexts : List C) :
    orderedUntilBy left right contexts =
      orderedUntilReference (contexts.map fun c => (left c,right c)) := by
  rw [orderedUntilBy,ordered_until_from_exact]
  generalize orderedUntilReference (contexts.map fun c => (left c,right c)) = t
  rcases t with _ | t <;> (try cases t) <;> rfl

private theorem until_some_truth_fold (values : List (Option Bool)) :
    someTruth values = values.foldr disjTruth (some false) := by
  induction values with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.foldr_cons, ← ih]
    rcases v with _ | v
    · by_cases h : some true ∈ rest <;>
        by_cases u : none ∈ rest <;> simp [someTruth,disjTruth,h,u]
    · cases v <;> by_cases h : some true ∈ rest <;>
        by_cases u : none ∈ rest <;> simp [someTruth,disjTruth,h,u]

theorem ordered_until_by_witness_values {C : Type _}
    (left right : C → Option Bool) (contexts : List C) :
    orderedUntilBy left right contexts =
      someTruth (orderedUntilWitnesses (contexts.map fun c => (left c,right c))) := by
  rw [ordered_until_by_exact,ordered_until_witnesses_exact,← until_some_truth_fold]

theorem ordered_until_by_true_iff {C : Type _}
    (left right : C → Option Bool) (contexts : List C) :
    orderedUntilBy left right contexts = some true ↔
      some true ∈ orderedUntilWitnesses (contexts.map fun c => (left c,right c)) := by
  rw [ordered_until_by_witness_values,OriginQuantification.some_true_iff]

theorem ordered_until_by_unknown_iff {C : Type _}
    (left right : C → Option Bool) (contexts : List C) :
    orderedUntilBy left right contexts = none ↔
      some true ∉ orderedUntilWitnesses (contexts.map fun c => (left c,right c)) ∧
        none ∈ orderedUntilWitnesses (contexts.map fun c => (left c,right c)) := by
  rw [ordered_until_by_witness_values,OriginQuantification.some_unknown_iff]

/-- Evaluate two origin formulas over explicitly ordered outer bindings and
knowledge states. Evaluation of each formula uses the state at that
position; no fact is silently carried to a different position. The
outer none is a missing sequence, while some [] is known empty. -/
def Formula.evalOrderedUntil {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n)
    (contexts : Option (List ((Fin n → E) × KnowledgeState E V R F D))) : Option Bool :=
  match contexts with
  | none => none
  | some snapshots =>
    orderedUntilBy
      (fun c => left.eval c.1 c.2.free c.2.domains c.2.model)
      (fun c => right.eval c.1 c.2.free c.2.domains c.2.model)
      snapshots

theorem eval_ordered_until_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n)
    (contexts : List ((Fin n → E) × KnowledgeState E V R F D)) :
    left.evalOrderedUntil right (some contexts) =
      orderedUntilReference (contexts.map fun c =>
        (left.eval c.1 c.2.free c.2.domains c.2.model,
          right.eval c.1 c.2.free c.2.domains c.2.model)) :=
  ordered_until_by_exact _ _ _

theorem eval_ordered_until_missing_not_empty {E : Type u} {V : Type v} {R : Type w}
    {F : Type z} {D : Type d} {n : Nat}
    (left right : Formula E V R F D n) :
    left.evalOrderedUntil right none = none ∧
      left.evalOrderedUntil right (some []) = some false := ⟨rfl,rfl⟩


private abbrev UntilPair := Option Bool × Option Bool

private def untilValues : List (Option Bool) := [none,some false,some true]
private def untilPairs : List UntilPair :=
  untilValues.flatMap fun l => untilValues.map fun r => (l,r)

private def untilLists : Nat → List (List UntilPair)
  | 0 => [[]]
  | n+1 => untilPairs.flatMap fun pair => (untilLists n).map fun rest => pair::rest

-- Genuine indexed witness reference using the existing quantifier
-- operations, separate from both the recurrence and the forward scan.
private def untilIndexedWitness (values : List UntilPair) (i : Nat) : Option Bool :=
  conjTruth (allTruth ((values.take i).map Prod.fst)) ((values[i]?.map Prod.snd).getD none)

private def untilCheck (values : List UntilPair) : Bool :=
  let expected := (List.range values.length).map (untilIndexedWitness values)
  orderedUntilWitnesses values == expected &&
  orderedUntilReference values == someTruth expected &&
  orderedUntilBy Prod.fst Prod.snd values == someTruth expected

#guard (List.range 6).all fun n => (untilLists n).all untilCheck

-- Same-position right witness does not require the left predicate.
#guard orderedUntilBy Prod.fst Prod.snd [(some false,some true)] == some true
-- A finite horizon with no witness is false even with a true left prefix.
#guard orderedUntilBy Prod.fst Prod.snd [(some true,some false)] == some false
-- Missing earlier left means a later right alone is insufficient.
#guard orderedUntilBy Prod.fst Prod.snd [(none,some false),(some false,some true)] == none
-- Order matters: the right predicate cannot repair an earlier known failure.
#guard orderedUntilBy Prod.fst Prod.snd [(some false,some false),(some true,some true)] == some false

private abbrev UntilFormula := Formula Bool Nat Nat Nat Nat 1
private abbrev UntilContext := (Fin 1 → Bool) × KnowledgeState Bool Nat Nat Nat Nat
private def untilAtom (relationKey : Nat) : UntilFormula :=
  .claim ⟨⟨⟨relationKey,1⟩,[.variable (.inl 0)],7,rfl⟩,false⟩

private def untilContext (value : Bool) (l r : Option Bool) : UntilContext :=
  (fun _ => value,⟨fun _ => none,fun _ _ => none,fun atom =>
    if atom.scope == 7 && atom.arguments == [value] then
      if atom.relation.key == 0 then l else if atom.relation.key == 1 then r else none
    else none⟩)

-- Both binding and model change between positions; no frozen binding or
-- implicit propagation of previous known facts is permitted.
#guard (untilAtom 0).evalOrderedUntil (untilAtom 1)
    (some [untilContext false (some true) (some false),
      untilContext true none (some true)]) == some true
#guard (untilAtom 0).evalOrderedUntil (untilAtom 1)
    (some [untilContext false none (some false),
      untilContext true (some true) (some true)]) == none
#guard (untilAtom 0).evalOrderedUntil (untilAtom 1) none == none
#guard (untilAtom 0).evalOrderedUntil (untilAtom 1) (some []) == some false


/-! Composable temporal summaries. A decidable finite result by itself is
not sufficient for extension: an unwitnessed but still-open prefix is
different from one which already contains a known left failure. -/

/-- Two partial truth values sufficient to compose ordered finite
strong-until horizons. prefixTruth is the conjunction over *all* left
values in the chunk, and witnessTruth is its strong-until result.
An arbitrary value of this type is not proof of provenance. -/
structure OrderedUntilSummary where
  prefixTruth : Option Bool
  witnessTruth : Option Bool
  deriving DecidableEq, Repr

def OrderedUntilSummary.empty : OrderedUntilSummary := ⟨some true,some false⟩

/-- Concatenation is ordered, not commutative. A witness in the right
chunk is feasible only through the complete left-prefix conjunction. -/
def OrderedUntilSummary.append (before after : OrderedUntilSummary) : OrderedUntilSummary :=
  ⟨conjTruth before.prefixTruth after.prefixTruth,
    disjTruth before.witnessTruth (conjTruth before.prefixTruth after.witnessTruth)⟩

private theorem summary_conj_assoc (a b c : Option Bool) :
    conjTruth (conjTruth a b) c = conjTruth a (conjTruth b c) := by
  rcases a with _ | a
  all_goals rcases b with _ | b
  all_goals rcases c with _ | c
  all_goals try cases a
  all_goals try cases b
  all_goals try cases c
  all_goals rfl

private theorem summary_disj_assoc (a b c : Option Bool) :
    disjTruth (disjTruth a b) c = disjTruth a (disjTruth b c) := by
  rcases a with _ | a
  all_goals rcases b with _ | b
  all_goals rcases c with _ | c
  all_goals try cases a
  all_goals try cases b
  all_goals try cases c
  all_goals rfl

private theorem summary_conj_distrib (a b c : Option Bool) :
    conjTruth a (disjTruth b c) = disjTruth (conjTruth a b) (conjTruth a c) := by
  rcases a with _ | a
  all_goals rcases b with _ | b
  all_goals rcases c with _ | c
  all_goals try cases a
  all_goals try cases b
  all_goals try cases c
  all_goals rfl

theorem ordered_until_summary_append_assoc (a b c : OrderedUntilSummary) :
    (a.append b).append c = a.append (b.append c) := by
  cases a; cases b; cases c
  simp only [OrderedUntilSummary.append]
  congr 1
  · exact summary_conj_assoc _ _ _
  · rw [summary_conj_assoc,summary_conj_distrib,summary_disj_assoc]

theorem ordered_until_summary_append_empty (a : OrderedUntilSummary) :
    a.append OrderedUntilSummary.empty = a ∧ OrderedUntilSummary.empty.append a = a := by
  rcases a with ⟨p,w⟩
  rcases p with _ | p
  all_goals rcases w with _ | w
  all_goals try cases p
  all_goals try cases w
  all_goals exact ⟨rfl,rfl⟩

/-- A known failed left prefix blocks all later witnesses, so appending
any finite suffix cannot change either component of this summary. -/
theorem ordered_until_summary_failed_prefix (a b : OrderedUntilSummary)
    (failed : a.prefixTruth = some false) : a.append b = a := by
  rcases a with ⟨p,w⟩
  simp only at failed
  subst p
  rcases w with _ | w
  · rfl
  · cases w <;> rfl

def orderedUntilSummaryReference (values : List (Option Bool × Option Bool)) :
    OrderedUntilSummary :=
  ⟨allTruth (values.map Prod.fst),orderedUntilReference values⟩

private theorem summary_all_truth_cons (v : Option Bool) (rest : List (Option Bool)) :
    allTruth (v::rest) = conjTruth v (allTruth rest) := by
  rcases v with _ | v
  · by_cases h : some false ∈ rest <;>
      by_cases u : none ∈ rest <;> simp [allTruth,conjTruth,h,u]
  · cases v <;> by_cases h : some false ∈ rest <;>
      by_cases u : none ∈ rest <;> simp [allTruth,conjTruth,h,u]

private theorem summary_reference_cons (p : Option Bool × Option Bool)
    (rest : List (Option Bool × Option Bool)) :
    orderedUntilSummaryReference (p::rest) =
      (⟨p.1,p.2⟩ : OrderedUntilSummary).append (orderedUntilSummaryReference rest) := by
  simp [orderedUntilSummaryReference,OrderedUntilSummary.append,summary_all_truth_cons,
    orderedUntilReference]

theorem ordered_until_summary_reference_append (before after : List (Option Bool × Option Bool)) :
    orderedUntilSummaryReference (before ++ after) =
      (orderedUntilSummaryReference before).append (orderedUntilSummaryReference after) := by
  induction before with
  | nil => exact ((ordered_until_summary_append_empty _).2).symm
  | cons p rest ih =>
    simp only [List.cons_append,summary_reference_cons,ih]
    rw [ordered_until_summary_append_assoc]

/-- Extend a supplied previous summary through newly admitted contexts.
If a true witness already exists, only left evaluations are needed.
If the prefix has a known failure, even the remaining contexts may be
skipped. A known true witness alone must NOT skip future left values:
they determine the summary's behavior under later concatenation. -/
def OrderedUntilSummary.extendBy {C : Type _} (prior : OrderedUntilSummary)
    (left right : C → Option Bool) : List C → OrderedUntilSummary
  | [] => prior
  | c::rest =>
    if prior.prefixTruth == some false then prior else
      let next := if prior.witnessTruth == some true then
        ⟨conjTruth prior.prefixTruth (left c),some true⟩
      else prior.append ⟨left c,right c⟩
      next.extendBy left right rest

theorem ordered_until_summary_extend_exact {C : Type _} (prior : OrderedUntilSummary)
    (left right : C → Option Bool) (contexts : List C) :
    prior.extendBy left right contexts =
      prior.append (orderedUntilSummaryReference (contexts.map fun c => (left c,right c))) := by
  induction contexts generalizing prior with
  | nil => exact ((ordered_until_summary_append_empty prior).1).symm
  | cons c rest ih =>
    simp only [OrderedUntilSummary.extendBy,List.map_cons,summary_reference_cons,beq_iff_eq]
    by_cases failed : prior.prefixTruth = some false
    · simp [failed,ordered_until_summary_failed_prefix prior _ failed]
    · simp only [failed,ite_false]
      by_cases known : prior.witnessTruth = some true
      · simp only [known,ite_true,ih]
        rw [← ordered_until_summary_append_assoc]
        simp [OrderedUntilSummary.append,known,disjTruth]
      · simp only [known,ite_false,ih,ordered_until_summary_append_assoc]

/-- Summarize an entire known finite horizon. Retain the full left-prefix
truth even when the ordinary strong-until result is already determined. -/
def orderedUntilSummaryBy {C : Type _} (left right : C → Option Bool) (contexts : List C) :
    OrderedUntilSummary :=
  OrderedUntilSummary.empty.extendBy left right contexts

theorem ordered_until_summary_by_exact {C : Type _}
    (left right : C → Option Bool) (contexts : List C) :
    orderedUntilSummaryBy left right contexts =
      orderedUntilSummaryReference (contexts.map fun c => (left c,right c)) := by
  rw [orderedUntilSummaryBy,ordered_until_summary_extend_exact,
    (ordered_until_summary_append_empty _).2]

theorem ordered_until_summary_prefix_exact {C : Type _}
    (left right : C → Option Bool) (contexts : List C) :
    (orderedUntilSummaryBy left right contexts).prefixTruth = allTruth (contexts.map left) := by
  rw [ordered_until_summary_by_exact]
  simp [orderedUntilSummaryReference,List.map_map,Function.comp_def]

theorem ordered_until_summary_witness_exact {C : Type _}
    (left right : C → Option Bool) (contexts : List C) :
    (orderedUntilSummaryBy left right contexts).witnessTruth = orderedUntilBy left right contexts := by
  rw [ordered_until_summary_by_exact,ordered_until_by_exact]
  rfl

theorem ordered_until_summary_append_exact {C : Type _}
    (left right : C → Option Bool) (before after : List C) :
    orderedUntilSummaryBy left right (before ++ after) =
      (orderedUntilSummaryBy left right before).append (orderedUntilSummaryBy left right after) := by
  simp only [ordered_until_summary_by_exact,List.map_append,ordered_until_summary_reference_append]

/-- A correctly summarized earlier chunk can be extended with only the
new suffix. This proof assumes the same actual earlier contexts and
predicates. It is not a cache validity claim for revisions of old facts. -/
theorem ordered_until_summary_cached_extend {C : Type _}
    (left right : C → Option Bool) (before after : List C) :
    (orderedUntilSummaryBy left right before).extendBy left right after =
      orderedUntilSummaryBy left right (before ++ after) := by
  rw [ordered_until_summary_extend_exact,ordered_until_summary_append_exact,
    ordered_until_summary_by_exact left right after]

/-- Actual origin formula adapter. A missing horizon stays absent even
though the known empty summary has two explicit values. -/
def Formula.summarizeOrderedUntil {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n)
    (contexts : Option (List ((Fin n → E) × KnowledgeState E V R F D))) :
    Option OrderedUntilSummary :=
  contexts.map fun snapshots =>
    orderedUntilSummaryBy
      (fun c => left.eval c.1 c.2.free c.2.domains c.2.model)
      (fun c => right.eval c.1 c.2.free c.2.domains c.2.model)
      snapshots

theorem summarize_ordered_until_witness {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n)
    (contexts : Option (List ((Fin n → E) × KnowledgeState E V R F D))) :
    (left.summarizeOrderedUntil right contexts).bind (·.witnessTruth) =
      left.evalOrderedUntil right contexts := by
  cases contexts with
  | none => rfl
  | some snapshots =>
    exact ordered_until_summary_witness_exact _ _ _

theorem summarize_ordered_until_missing_not_empty {E : Type u} {V : Type v} {R : Type w}
    {F : Type z} {D : Type d} {n : Nat}
    (left right : Formula E V R F D n) :
    left.summarizeOrderedUntil right none = none ∧
      left.summarizeOrderedUntil right (some []) = some OrderedUntilSummary.empty := ⟨rfl,rfl⟩


private def summaryReferenceIndexed (values : List UntilPair) : OrderedUntilSummary :=
  ⟨allTruth (values.map Prod.fst),
    someTruth ((List.range values.length).map (untilIndexedWitness values))⟩

private def summarySplitCheck (values : List UntilPair) : Bool :=
  let expected := summaryReferenceIndexed values
  decide (orderedUntilSummaryBy Prod.fst Prod.snd values = expected) &&
  (List.range (values.length+1)).all fun i =>
    let before := values.take i
    let after := values.drop i
    let first := orderedUntilSummaryBy Prod.fst Prod.snd before
    let second := orderedUntilSummaryBy Prod.fst Prod.snd after
    decide (first = summaryReferenceIndexed before) &&
    decide (second = summaryReferenceIndexed after) &&
    decide (first.append second = expected) &&
    decide (first.extendBy Prod.fst Prod.snd after = expected)

#guard (List.range 5).all fun n => (untilLists n).all summarySplitCheck

-- Same finite result does not imply the same extension behavior.
#guard
  let openPrefix := orderedUntilSummaryBy Prod.fst Prod.snd [(some true,some false)]
  let blocked := orderedUntilSummaryBy Prod.fst Prod.snd [(some false,some false)]
  let suffix := [(some false,some true)]
  openPrefix.witnessTruth == blocked.witnessTruth &&
  (openPrefix.extendBy Prod.fst Prod.snd suffix).witnessTruth == some true &&
  (blocked.extendBy Prod.fst Prod.snd suffix).witnessTruth == some false

#guard
  let unknownPrefix := orderedUntilSummaryBy Prod.fst Prod.snd [(none,some false)]
  (unknownPrefix.extendBy Prod.fst Prod.snd [(some false,some true)]).witnessTruth == none

-- A previously found witness does not make the full prefix conjunction true.
#guard
  let witness := orderedUntilSummaryBy Prod.fst Prod.snd [(some true,some true)]
  let next := witness.extendBy Prod.fst Prod.snd [(some false,none)]
  decide (next = ⟨some false,some true⟩)

-- Order cannot be swapped; the first false-left position blocks the later witness.
#guard
  let a := orderedUntilSummaryBy Prod.fst Prod.snd [(some false,some false)]
  let b := orderedUntilSummaryBy Prod.fst Prod.snd [(some false,some true)]
  (a.append b).witnessTruth == some false && (b.append a).witnessTruth == some true

#guard decide ((untilAtom 0).summarizeOrderedUntil (untilAtom 1)
    (some [untilContext false (some true) (some false),
      untilContext true none (some true)]) = some ⟨none,some true⟩)

#guard decide ((untilAtom 0).summarizeOrderedUntil (untilAtom 1) none = none) &&
  decide ((untilAtom 0).summarizeOrderedUntil (untilAtom 1) (some []) =
    some OrderedUntilSummary.empty)


/-! Locate a finite temporal witness without confusing the first known
witness with the first witness which has not been disproved. The latter
is only a partial-truth boundary, not a possible-world existence claim. -/
structure OrderedUntilWitnessIndices where
  firstNonFalse : Option Nat
  firstKnown : Option Nat
  deriving DecidableEq, Repr

def OrderedUntilWitnessIndices.truth (indices : OrderedUntilWitnessIndices) : Option Bool :=
  if indices.firstKnown.isSome then some true
  else if indices.firstNonFalse.isSome then none else some false

private def witnessIndices (values : List (Option Bool)) : OrderedUntilWitnessIndices :=
  ⟨values.findIdx? (· != some false),values.findIdx? (· == some true)⟩

private def witnessCandidatesFrom (hold : Option Bool) :
    List (Option Bool × Option Bool) → List (Option Bool)
  | [] => []
  | (left,right)::rest =>
    conjTruth hold right :: witnessCandidatesFrom (conjTruth hold left) rest

private theorem witness_candidates_from_exact (hold : Option Bool)
    (values : List (Option Bool × Option Bool)) :
    witnessCandidatesFrom hold values = (orderedUntilWitnesses values).map (conjTruth hold) := by
  induction values generalizing hold with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨left,right⟩
    simp only [witnessCandidatesFrom,orderedUntilWitnesses,List.map_cons,ih,List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    exact summary_conj_assoc hold left x

private theorem witness_candidates_initial (values : List (Option Bool × Option Bool)) :
    witnessCandidatesFrom (some true) values = orderedUntilWitnesses values := by
  rw [witness_candidates_from_exact]
  have neutral : ∀ x : Option Bool, conjTruth (some true) x = x := by
    intro x
    rcases x with _ | b <;> (try cases b) <;> rfl
  generalize orderedUntilWitnesses values = ws
  induction ws with
  | nil => rfl
  | cons x rest ih => simp [neutral,ih]

/-- Linear materialized witness candidates, then two ordinary first-index
searches. This reference includes every supplied position. -/
def orderedUntilIndicesReference (values : List (Option Bool × Option Bool)) :
    OrderedUntilWitnessIndices :=
  witnessIndices (witnessCandidatesFrom (some true) values)

private def scanWitnessIndices (index : Nat) (first : Option Nat) :
    List (Option Bool) → OrderedUntilWitnessIndices
  | [] => ⟨first,none⟩
  | some true::_ => ⟨first.or (some index),some index⟩
  | some false::rest => scanWitnessIndices (index+1) first rest
  | none::rest => scanWitnessIndices (index+1) (first.or (some index)) rest

private theorem scan_witness_indices_exact (index : Nat) (first : Option Nat)
    (values : List (Option Bool)) :
    scanWitnessIndices index first values =
      ⟨first.or ((values.findIdx? (· != some false)).map (index+·)),
        (values.findIdx? (· == some true)).map (index+·)⟩ := by
  induction values generalizing index first with
  | nil => cases first <;> rfl
  | cons v rest ih =>
    rcases v with _ | b
    · simp [scanWitnessIndices,List.findIdx?_cons,ih,Option.or,Function.comp_def,
        Nat.add_left_comm,Nat.add_comm]
      cases first <;> simp
    · cases b
      · simp [scanWitnessIndices,List.findIdx?_cons,ih,Function.comp_def,
          Nat.add_left_comm,Nat.add_comm]
      · simp [scanWitnessIndices,List.findIdx?_cons,Nat.add_zero]

private theorem scan_false_candidates (index : Nat) (first : Option Nat)
    (values : List (Option Bool × Option Bool)) :
    scanWitnessIndices index first (witnessCandidatesFrom (some false) values) =
      ⟨first,none⟩ := by
  induction values generalizing index with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨l,r⟩
    simp [witnessCandidatesFrom,conjTruth,scanWitnessIndices,ih]

private def orderedUntilIndicesFrom {C : Type _} (left right : C → Option Bool)
    (hold : Option Bool) (index : Nat) (first : Option Nat) :
    List C → OrderedUntilWitnessIndices
  | [] => ⟨first,none⟩
  | c::rest =>
    if hold == some false then ⟨first,none⟩ else
      match conjTruth hold (right c) with
      | some true => ⟨first.or (some index),some index⟩
      | some false => orderedUntilIndicesFrom left right (conjTruth hold (left c)) (index+1) first rest
      | none => orderedUntilIndicesFrom left right (conjTruth hold (left c)) (index+1)
          (first.or (some index)) rest

/-- Single forward traversal. firstNonFalse can precede firstKnown if an
earlier candidate has unknown truth. Stop on the first known witness or
when a known failed left prefix blocks all later candidates. Indices are
zero-based positions of the supplied finite context sequence. -/
def orderedUntilIndicesBy {C : Type _} (left right : C → Option Bool) (contexts : List C) :
    OrderedUntilWitnessIndices :=
  orderedUntilIndicesFrom left right (some true) 0 none contexts

private theorem until_indices_from_exact {C : Type _} (left right : C → Option Bool)
    (hold : Option Bool) (index : Nat) (first : Option Nat) (contexts : List C) :
    orderedUntilIndicesFrom left right hold index first contexts =
      scanWitnessIndices index first
        (witnessCandidatesFrom hold (contexts.map fun c => (left c,right c))) := by
  induction contexts generalizing hold index first with
  | nil => rfl
  | cons c rest ih =>
    by_cases stopped : hold = some false
    · subst hold
      simp only [orderedUntilIndicesFrom,beq_self_eq_true,ite_true]
      exact (scan_false_candidates index first _).symm
    · simp only [orderedUntilIndicesFrom,beq_iff_eq,stopped,ite_false,List.map_cons,
        witnessCandidatesFrom]
      cases h : conjTruth hold (right c) with
      | none => simp [scanWitnessIndices,ih]
      | some v => cases v <;> simp [scanWitnessIndices,ih]

theorem ordered_until_indices_by_exact {C : Type _} (left right : C → Option Bool) (contexts : List C) :
    orderedUntilIndicesBy left right contexts =
      orderedUntilIndicesReference (contexts.map fun c => (left c,right c)) := by
  rw [orderedUntilIndicesBy,until_indices_from_exact,scan_witness_indices_exact]
  simp [orderedUntilIndicesReference,witnessIndices,Option.or]

theorem ordered_until_indices_first_matches {C : Type _}
    (left right : C → Option Bool) (contexts : List C) :
    orderedUntilIndicesBy left right contexts =
      ⟨(orderedUntilWitnesses (contexts.map fun c => (left c,right c))).findIdx? (· != some false),
        (orderedUntilWitnesses (contexts.map fun c => (left c,right c))).findIdx? (· == some true)⟩ := by
  rw [ordered_until_indices_by_exact,orderedUntilIndicesReference,witness_candidates_initial]
  rfl

theorem ordered_until_known_index_sound {C : Type _} (left right : C → Option Bool)
    (contexts : List C) (i : Nat)
    (found : (orderedUntilIndicesBy left right contexts).firstKnown = some i) :
    let values := orderedUntilWitnesses (contexts.map fun c => (left c,right c))
    ∃ hi : i < values.length, values[i] = some true ∧
      ∀ j (hj : j < i), values[j]'(Nat.lt_trans hj hi) ≠ some true := by
  rw [ordered_until_indices_first_matches] at found
  simpa using List.findIdx?_eq_some_iff_getElem.mp found

theorem ordered_until_nonfalse_index_sound {C : Type _} (left right : C → Option Bool)
    (contexts : List C) (i : Nat)
    (found : (orderedUntilIndicesBy left right contexts).firstNonFalse = some i) :
    let values := orderedUntilWitnesses (contexts.map fun c => (left c,right c))
    ∃ hi : i < values.length, values[i] ≠ some false ∧
      ∀ j (hj : j < i), values[j]'(Nat.lt_trans hj hi) = some false := by
  rw [ordered_until_indices_first_matches] at found
  have h := List.findIdx?_eq_some_iff_getElem.mp (by simpa using found)
  simpa using h

theorem ordered_until_known_has_candidate {C : Type _} (left right : C → Option Bool)
    (contexts : List C) (i : Nat)
    (found : (orderedUntilIndicesBy left right contexts).firstKnown = some i) :
    ∃ j, j ≤ i ∧ (orderedUntilIndicesBy left right contexts).firstNonFalse = some j := by
  rw [ordered_until_indices_first_matches] at found ⊢
  apply List.findIdx?_eq_some_le_of_findIdx?_eq_some _ found
  intro x mem h
  have eq : x = some true := by simpa using h
  simp [eq]

private theorem witness_indices_truth (values : List (Option Bool)) :
    (witnessIndices values).truth = someTruth values := by
  have known : values.any (· == some true) = true ↔ some true ∈ values := by
    simp
  have candidate : values.any (· != some false) = true ↔
      none ∈ values ∨ some true ∈ values := by
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨x,mem,ne⟩
      cases x with
      | none => exact Or.inl mem
      | some b =>
        cases b
        · simp at ne
        · exact Or.inr mem
    · rintro (mem | mem)
      · exact ⟨none,mem,rfl⟩
      · exact ⟨some true,mem,rfl⟩
  simp only [witnessIndices,OrderedUntilWitnessIndices.truth,List.findIdx?_isSome]
  by_cases k : values.any (· == some true) = true
  · simp [k,someTruth,known.mp k]
  · have noKnown : some true ∉ values := fun h => k (known.mpr h)
    by_cases c : values.any (· != some false) = true
    · have unknown : none ∈ values := (candidate.mp c).resolve_right noKnown
      simp [k,c,someTruth,noKnown,unknown]
    · have noUnknown : none ∉ values := fun h => c (candidate.mpr (Or.inl h))
      simp [k,c,someTruth,noKnown,noUnknown]

theorem ordered_until_indices_truth_exact {C : Type _} (left right : C → Option Bool)
    (contexts : List C) :
    (orderedUntilIndicesBy left right contexts).truth = orderedUntilBy left right contexts := by
  rw [ordered_until_indices_by_exact,orderedUntilIndicesReference,witness_candidates_initial,
    witness_indices_truth,ordered_until_by_witness_values]

/-- Witness-position result for actual ordered formula contexts. Outer
none is missing horizon; some indices with absent positions means no
candidate inside a known finite horizon. -/
def Formula.locateOrderedUntil {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n)
    (contexts : Option (List ((Fin n → E) × KnowledgeState E V R F D))) :
    Option OrderedUntilWitnessIndices :=
  contexts.map fun snapshots =>
    orderedUntilIndicesBy
      (fun c => left.eval c.1 c.2.free c.2.domains c.2.model)
      (fun c => right.eval c.1 c.2.free c.2.domains c.2.model)
      snapshots

theorem locate_ordered_until_truth {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n)
    (contexts : Option (List ((Fin n → E) × KnowledgeState E V R F D))) :
    (left.locateOrderedUntil right contexts).bind (·.truth) =
      left.evalOrderedUntil right contexts := by
  cases contexts with
  | none => rfl
  | some snapshots => exact ordered_until_indices_truth_exact _ _ _

theorem locate_ordered_until_missing_not_empty {E : Type u} {V : Type v} {R : Type w}
    {F : Type z} {D : Type d} {n : Nat}
    (left right : Formula E V R F D n) :
    left.locateOrderedUntil right none = none ∧
      left.locateOrderedUntil right (some []) = some ⟨none,none⟩ := ⟨rfl,rfl⟩


private def indicesCheck (values : List UntilPair) : Bool :=
  let slots := List.range values.length
  let expected : OrderedUntilWitnessIndices :=
    ⟨slots.find? (fun i => untilIndexedWitness values i != some false),
      slots.find? (fun i => untilIndexedWitness values i == some true)⟩
  let actual := orderedUntilIndicesBy Prod.fst Prod.snd values
  decide (actual = expected) &&
  decide (orderedUntilIndicesReference values = expected) &&
  actual.truth == someTruth (slots.map (untilIndexedWitness values))

#guard (List.range 6).all fun n => (untilLists n).all indicesCheck

-- First known witness does not imply the earliest actual occurrence.
#guard decide (orderedUntilIndicesBy Prod.fst Prod.snd
  [(some true,none),(some false,some true)] = ⟨some 0,some 1⟩)
#guard decide (orderedUntilIndicesBy Prod.fst Prod.snd
  [(none,some false),(some false,some true)] = ⟨some 1,none⟩)
#guard decide (orderedUntilIndicesBy Prod.fst Prod.snd
  [(some false,some false),(some true,some true)] = ⟨none,none⟩)
#guard decide (orderedUntilIndicesBy Prod.fst Prod.snd
  [(some false,none),(some true,some true)] = ⟨some 0,none⟩)
#guard decide ((untilAtom 0).locateOrderedUntil (untilAtom 1)
  (some [untilContext false (some true) none,untilContext true none (some true)]) =
    some ⟨some 0,some 1⟩)
#guard decide ((untilAtom 0).locateOrderedUntil (untilAtom 1) none = none) &&
  decide ((untilAtom 0).locateOrderedUntil (untilAtom 1) (some []) = some ⟨none,none⟩)


/-! Explicit terminal continuation. A finite observed prefix need not be
a closed horizon. The caller supplies the partial truth of the suffix
query at its boundary, not a claim that the suffix is actually empty.
False recovers strong finite until; true permits the all-left path;
unknown leaves that path unresolved. -/

def orderedUntilBoundaryReference (boundary : Option Bool)
    (values : List (Option Bool × Option Bool)) : Option Bool :=
  values.foldr (fun p tail => disjTruth p.2 (conjTruth p.1 tail)) boundary

/-- Apply a summary to an explicit continuation without rescanning the
same certified prefix. An arbitrary summary is not a cache validity proof. -/
def OrderedUntilSummary.atBoundary (summary : OrderedUntilSummary)
    (boundary : Option Bool) : Option Bool :=
  disjTruth summary.witnessTruth (conjTruth summary.prefixTruth boundary)

theorem ordered_until_summary_boundary_append (a b : OrderedUntilSummary)
    (boundary : Option Bool) :
    (a.append b).atBoundary boundary = a.atBoundary (b.atBoundary boundary) := by
  cases a; cases b
  simp only [OrderedUntilSummary.append,OrderedUntilSummary.atBoundary]
  rw [summary_conj_assoc,summary_conj_distrib,summary_disj_assoc]

theorem ordered_until_summary_boundary_reference (values : List UntilPair)
    (boundary : Option Bool) :
    (orderedUntilSummaryReference values).atBoundary boundary =
      orderedUntilBoundaryReference boundary values := by
  induction values with
  | nil =>
    rcases boundary with _ | b <;> (try cases b) <;> rfl
  | cons p rest ih =>
    rw [summary_reference_cons,ordered_until_summary_boundary_append,ih]
    simp only [OrderedUntilSummary.atBoundary,orderedUntilBoundaryReference,List.foldr_cons]

private def orderedUntilBoundaryFrom {C : Type _} (left right : C → Option Bool)
    (boundary hold found : Option Bool) : List C → Option Bool
  | [] => disjTruth found (conjTruth hold boundary)
  | c::rest =>
    let nextFound := disjTruth found (conjTruth hold (right c))
    if nextFound == some true then some true else
      let nextHold := conjTruth hold (left c)
      if nextHold == some false then nextFound
      else orderedUntilBoundaryFrom left right boundary nextHold nextFound rest

/-- Single ordered scan: boundary is examined only if a witness has not
already succeeded and the left prefix has not already failed. -/
def orderedUntilBoundaryBy {C : Type _} (left right : C → Option Bool)
    (boundary : Option Bool) (contexts : List C) : Option Bool :=
  orderedUntilBoundaryFrom left right boundary (some true) (some false) contexts

private theorem ordered_until_boundary_from_exact {C : Type _}
    (left right : C → Option Bool) (boundary hold found : Option Bool) (contexts : List C) :
    orderedUntilBoundaryFrom left right boundary hold found contexts =
      disjTruth found (conjTruth hold
        (orderedUntilBoundaryReference boundary (contexts.map fun c => (left c,right c)))) := by
  induction contexts generalizing hold found with
  | nil => rfl
  | cons c rest ih =>
    simp only [orderedUntilBoundaryFrom,List.map_cons,orderedUntilBoundaryReference,List.foldr_cons,ih]
    exact until_acc_step hold found (left c) (right c) _

theorem ordered_until_boundary_exact {C : Type _} (left right : C → Option Bool)
    (boundary : Option Bool) (contexts : List C) :
    orderedUntilBoundaryBy left right boundary contexts =
      orderedUntilBoundaryReference boundary (contexts.map fun c => (left c,right c)) := by
  rw [orderedUntilBoundaryBy,ordered_until_boundary_from_exact]
  generalize orderedUntilBoundaryReference boundary (contexts.map fun c => (left c,right c)) = t
  rcases t with _ | t <;> (try cases t) <;> rfl

theorem ordered_until_boundary_cached {C : Type _} (left right : C → Option Bool)
    (boundary : Option Bool) (contexts : List C) :
    (orderedUntilSummaryBy left right contexts).atBoundary boundary =
      orderedUntilBoundaryBy left right boundary contexts := by
  rw [ordered_until_summary_by_exact,ordered_until_summary_boundary_reference,
    ordered_until_boundary_exact]

theorem ordered_until_boundary_split {C : Type _} (left right : C → Option Bool)
    (boundary : Option Bool) (before after : List C) :
    orderedUntilBoundaryBy left right boundary (before ++ after) =
      orderedUntilBoundaryBy left right
        (orderedUntilBoundaryBy left right boundary after) before := by
  simp only [ordered_until_boundary_exact,List.map_append,orderedUntilBoundaryReference,List.foldr_append]

theorem ordered_until_boundary_closed {C : Type _} (left right : C → Option Bool)
    (contexts : List C) :
    orderedUntilBoundaryBy left right (some false) contexts =
      orderedUntilBy left right contexts := by
  rw [ordered_until_boundary_exact,ordered_until_by_exact]
  rfl

/-- In this algebra, an unknown terminal answer can be evaluated by
retaining a known result shared by both Boolean terminal substitutions.
The earlier partial values are held fixed; this is NOT a completion
theorem over arbitrary correlated unknown observations. -/
theorem ordered_until_boundary_unknown_agreement (summary : OrderedUntilSummary) :
    summary.atBoundary none =
      (if summary.atBoundary (some false) == summary.atBoundary (some true)
        then summary.atBoundary (some false) else none) := by
  rcases summary with ⟨p,w⟩
  rcases p with _ | p
  all_goals rcases w with _ | w
  all_goals try cases p
  all_goals try cases w
  all_goals rfl

/-- Actual formula adapter. A missing sequence cannot be inferred merely
from the supplied terminal answer. Each observed binding/state is used
at its own position; the terminal answer is explicitly separate. -/
def Formula.evalOrderedUntilBoundary {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat}
    (left right : Formula E V R F D n) (boundary : Option Bool)
    (contexts : Option (List ((Fin n → E) × KnowledgeState E V R F D))) : Option Bool :=
  contexts.bind fun snapshots =>
    orderedUntilBoundaryBy
      (fun c => left.eval c.1 c.2.free c.2.domains c.2.model)
      (fun c => right.eval c.1 c.2.free c.2.domains c.2.model)
      boundary snapshots

theorem eval_ordered_until_boundary_cached {E : Type u} {V : Type v} {R : Type w}
    {F : Type z} {D : Type d} {n : Nat}
    (left right : Formula E V R F D n) (boundary : Option Bool)
    (contexts : Option (List ((Fin n → E) × KnowledgeState E V R F D))) :
    (left.summarizeOrderedUntil right contexts).bind (·.atBoundary boundary) =
      left.evalOrderedUntilBoundary right boundary contexts := by
  cases contexts with
  | none => rfl
  | some snapshots => exact ordered_until_boundary_cached _ _ _ _

theorem eval_ordered_until_boundary_closed {E : Type u} {V : Type v} {R : Type w}
    {F : Type z} {D : Type d} {n : Nat}
    (left right : Formula E V R F D n)
    (contexts : Option (List ((Fin n → E) × KnowledgeState E V R F D))) :
    left.evalOrderedUntilBoundary right (some false) contexts =
      left.evalOrderedUntil right contexts := by
  cases contexts with
  | none => rfl
  | some snapshots => exact ordered_until_boundary_closed _ _ _

theorem eval_ordered_until_boundary_empty {E : Type u} {V : Type v} {R : Type w}
    {F : Type z} {D : Type d} {n : Nat}
    (left right : Formula E V R F D n) (boundary : Option Bool) :
    left.evalOrderedUntilBoundary right boundary none = none ∧
      left.evalOrderedUntilBoundary right boundary (some []) = boundary := by
  rcases boundary with _ | b <;> (try cases b) <;> exact ⟨rfl,rfl⟩

-- Independent indexed witness oracle: the terminal value is one extra
-- candidate behind the conjunction of every observed left value.
private def boundaryIndexed (values : List UntilPair) (boundary : Option Bool) : Option Bool :=
  someTruth (((List.range values.length).map (untilIndexedWitness values)) ++
    [conjTruth (allTruth (values.map Prod.fst)) boundary])

private def boundaryCheck (values : List UntilPair) : Bool :=
  untilValues.all fun terminal =>
    let expected := boundaryIndexed values terminal
    orderedUntilBoundaryReference terminal values == expected &&
      orderedUntilBoundaryBy Prod.fst Prod.snd terminal values == expected &&
      (orderedUntilSummaryBy Prod.fst Prod.snd values).atBoundary terminal == expected &&
      (List.range (values.length+1)).all fun i =>
        orderedUntilBoundaryBy Prod.fst Prod.snd
          (orderedUntilBoundaryBy Prod.fst Prod.snd terminal (values.drop i)) (values.take i)
          == expected

#guard (List.range 5).all fun n => (untilLists n).all boundaryCheck

-- Same observed facts, three distinct terminal policies.
#guard untilValues.map (fun b =>
  orderedUntilBoundaryBy Prod.fst Prod.snd b [(some true,some false)]) ==
    [none,some false,some true]
-- Known failure excludes a later witness but cannot negate a prior unknown.
#guard untilValues.all (fun b =>
  orderedUntilBoundaryBy Prod.fst Prod.snd b [(some false,none),(some true,some true)] == none)
#guard untilValues.all (fun b =>
  orderedUntilBoundaryBy Prod.fst Prod.snd b [(some false,some false)] == some false)
#guard orderedUntilBoundaryBy Prod.fst Prod.snd (some true) [(none,some false)] == none
#guard orderedUntilBoundaryBy Prod.fst Prod.snd none [(none,some true)] == some true

#guard (untilAtom 0).evalOrderedUntilBoundary (untilAtom 1) (some true) none == none
#guard (untilAtom 0).evalOrderedUntilBoundary (untilAtom 1) (some true) (some []) == some true
#guard (untilAtom 0).evalOrderedUntilBoundary (untilAtom 1) none
  (some [untilContext false (some true) (some false),
    untilContext true (some true) (some false)]) == none
#guard (untilAtom 0).evalOrderedUntilBoundary (untilAtom 1) (some true)
  (some [untilContext false (some true) (some false),
    untilContext true (some true) (some false)]) == some true

end Laiu.OriginQuantification.Dependent
