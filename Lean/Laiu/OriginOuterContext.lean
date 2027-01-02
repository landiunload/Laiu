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

end Laiu.OriginQuantification.Dependent
