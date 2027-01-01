import Laiu.OriginRefinement
import Laiu.OriginFiniteKnowledge

/-! ORIGIN-37: explicit families of compatible interpretations.
Agreement concerns only the supplied family, not all imaginable worlds.
An empty family cannot establish truth; unknown results prevent consensus. -/
namespace Laiu.OriginQuantification.Dependent
open OriginSemantics OriginBinding
universe u v w z d

inductive Consensus where
  | empty
  | unresolved
  | agreed (value : Bool)
  deriving DecidableEq, Repr

def consensus : List (Option Bool) → Consensus
  | [] => .empty
  | none :: _ => .unresolved
  | some value :: rest =>
    if rest.all (· == some value) then .agreed value else .unresolved

theorem consensus_empty_iff (results : List (Option Bool)) :
    consensus results = .empty ↔ results = [] := by
  cases results with
  | nil => simp [consensus]
  | cons head tail =>
    cases head <;> simp [consensus] <;> split <;> simp

theorem consensus_agreed_iff (results : List (Option Bool)) (b : Bool) :
    consensus results = .agreed b ↔
      results ≠ [] ∧ ∀ x ∈ results, x = some b := by
  cases results with
  | nil => simp [consensus]
  | cons head tail =>
    cases head with
    | none => simp [consensus]
    | some a =>
      simp only [consensus, List.mem_cons]
      by_cases works : tail.all (· == some a) = true
      · have all : ∀ x ∈ tail, x = some a := by
          simpa only [List.all_eq_true, beq_iff_eq] using works
        simp only [works, ↓reduceIte]
        constructor
        · intro h
          cases h
          refine ⟨by simp, ?_⟩
          intro x hx
          rcases hx with rfl | hx
          · rfl
          · exact all x hx
        · intro h
          have ab : some a = some b := h.2 _ (Or.inl rfl)
          cases ab
          rfl
      · simp only [works]
        constructor
        · intro h
          contradiction
        · intro h
          have ab : some a = some b := h.2 _ (Or.inl rfl)
          cases ab
          have all : ∀ x ∈ tail, x = some b := fun x hx => h.2 x (Or.inr hx)
          exact False.elim (works (by simpa only [List.all_eq_true, beq_iff_eq] using all))

/-- Every supplied interpretation has a proof of consistent refinement.
Nothing here requires that the family enumerate every compatible model. -/
structure Alternative {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    (free₀ : V → Option E) (domains₀ : Domains E D)
    (model₀ : Atom E R F → Option Bool) where
  free : V → Option E
  domains : Domains E D
  model : Atom E R F → Option Bool
  refines : SemanticRefines free₀ free domains₀ domains model₀ model

def Formula.evalAlternatives {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    {free₀ : V → Option E} {domains₀ : Domains E D} {model₀ : Atom E R F → Option Bool}
    (family : List (Alternative free₀ domains₀ model₀)) : Consensus :=
  consensus (family.map fun a => formula.eval bound a.free a.domains a.model)

theorem eval_alternatives_agreed_iff {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    {free₀ : V → Option E} {domains₀ : Domains E D} {model₀ : Atom E R F → Option Bool}
    (family : List (Alternative free₀ domains₀ model₀)) (b : Bool) :
    formula.evalAlternatives bound family = .agreed b ↔ family ≠ [] ∧
      ∀ a ∈ family, formula.eval bound a.free a.domains a.model = some b := by
  unfold Formula.evalAlternatives
  rw [consensus_agreed_iff]
  simp only [List.mem_map]
  constructor
  · intro ⟨nonempty, h⟩
    exact ⟨fun hnil => nonempty (by simp [hnil]), fun a mem => h _ ⟨a,mem,rfl⟩⟩
  · intro ⟨nonempty,h⟩
    refine ⟨?_,?_⟩
    · intro hnil
      cases family <;> simp_all
    · intro x hx
      obtain ⟨a,mem,rfl⟩ := hx
      exact h a mem

theorem eval_alternatives_preserves_known {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    {free₀ : V → Option E} {domains₀ : Domains E D} {model₀ : Atom E R F → Option Bool}
    (family : List (Alternative free₀ domains₀ model₀)) (nonempty : family ≠ [])
    (b : Bool) (known : formula.eval bound free₀ domains₀ model₀ = some b) :
    formula.evalAlternatives bound family = .agreed b := by
  apply (eval_alternatives_agreed_iff formula bound family b).2
  exact ⟨nonempty,fun a _ => eval_refines formula bound a.refines b known⟩

/-- A known decision in the certified shared predecessor is already
a decision for every supplied alternative. An unknown predecessor is
only a reason to run the original evaluator, never to report unresolved
without looking at the family. Empty remains a separate outcome. -/
def Formula.evalAlternativesShared {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    {free₀ : V → Option E} {domains₀ : Domains E D} {model₀ : Atom E R F → Option Bool}
    (family : List (Alternative free₀ domains₀ model₀)) : Consensus :=
  match family with
  | [] => .empty
  | _::_ =>
    match formula.eval bound free₀ domains₀ model₀ with
    | some b => .agreed b
    | none => formula.evalAlternatives bound family

theorem eval_alternatives_shared_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z}
    {D : Type d} {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    {free₀ : V → Option E} {domains₀ : Domains E D} {model₀ : Atom E R F → Option Bool}
    (family : List (Alternative free₀ domains₀ model₀)) :
    formula.evalAlternativesShared bound family = formula.evalAlternatives bound family := by
  cases family with
  | nil => rfl
  | cons head tail =>
    cases known : formula.eval bound free₀ domains₀ model₀ with
    | none => simp [Formula.evalAlternativesShared,known]
    | some b =>
      have agreed := eval_alternatives_preserves_known formula bound (head::tail)
        (by simp) b known
      simp [Formula.evalAlternativesShared,known,agreed]

/-- A reusable, proof-indexed family of interpretation views. Every
member refines common; the finite constructor below selects the actual
greatest common finite view, but the shortcut is sound for any certified
shared predecessor. The ordered members are not deduplicated. -/
structure PreparedFiniteAlternatives (E : Type u) (V : Type v) (R : Type w) (F : Type z) (D : Type d) where
  common : KnowledgeState E V R F D
  members : List (Alternative common.free common.domains common.model)

/-- Calculate and retain the common view and all source projections
once, for multiple formulas on the same immutable family. -/
def FiniteKnowledge.prepareAlternatives {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    (first : FiniteKnowledge E V R F D) (rest : List (FiniteKnowledge E V R F D)) :
    PreparedFiniteAlternatives E V R F D :=
  let shared := (first.commonWithRest rest).state
  ⟨shared,(first::rest).attach.map fun source =>
    ⟨source.val.state.free,source.val.state.domains,source.val.state.model,
      finite_common_with_rest_lower first rest source.val source.property⟩⟩

theorem prepared_finite_alternatives_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (first : FiniteKnowledge E V R F D) (rest : List (FiniteKnowledge E V R F D)) :
    formula.evalAlternatives bound (first.prepareAlternatives rest).members =
      consensus ((first::rest).map fun source =>
        formula.eval bound source.state.free source.state.domains source.state.model) := by
  simp [Formula.evalAlternatives,FiniteKnowledge.prepareAlternatives,List.map_map,Function.comp_def]

theorem prepared_finite_alternatives_shared_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (first : FiniteKnowledge E V R F D) (rest : List (FiniteKnowledge E V R F D)) :
    formula.evalAlternativesShared bound (first.prepareAlternatives rest).members =
      consensus ((first::rest).map fun source =>
        formula.eval bound source.state.free source.state.domains source.state.model) := by
  rw [eval_alternatives_shared_exact,prepared_finite_alternatives_exact]

/-- One-shot finite consensus with the same shortcut. Empty families
have no common view, and one-element families need no preparation or
second evaluation. For many queries prefer prepareAlternatives. -/
def Formula.evalFiniteAlternativesWithCommon {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E) :
    List (FiniteKnowledge E V R F D) → Consensus
  | [] => .empty
  | [source] => consensus [formula.eval bound source.state.free source.state.domains source.state.model]
  | first::second::rest => formula.evalAlternativesShared bound
      (first.prepareAlternatives (second::rest)).members

theorem eval_finite_alternatives_with_common_exact {E : Type u} {V : Type v} {R : Type w} {F : Type z} {D : Type d}
    [DecidableEq E] [DecidableEq V] [DecidableEq R] [DecidableEq F] [DecidableEq D]
    {n : Nat} (formula : Formula E V R F D n) (bound : Fin n → E)
    (family : List (FiniteKnowledge E V R F D)) :
    formula.evalFiniteAlternativesWithCommon bound family =
      consensus (family.map fun source =>
        formula.eval bound source.state.free source.state.domains source.state.model) := by
  cases family with
  | nil => rfl
  | cons first rest =>
    cases rest with
    | nil => rfl
    | cons second tail =>
      exact prepared_finite_alternatives_shared_exact formula bound first (second::tail)

private abbrev CommonTestFacts := FiniteKnowledge Nat Unit Unit Unit Unit
private abbrev CommonTestFormula := Formula Nat Unit Unit Unit Unit 0
private def commonTestAtom (k : Nat) : Atom Nat Unit Unit := ⟨⟨(),1⟩,[k],(),rfl⟩
private def commonTestState (a b : Option Bool) : CommonTestFacts :=
  match FiniteKnowledge.fromRecords [] []
      ((a.map (fun v => (commonTestAtom 0,v))).toList ++
       (b.map (fun v => (commonTestAtom 1,v))).toList) with
  | .ok facts => facts
  | .error _ => .empty
private def commonTestClaim (k : Nat) : CommonTestFormula :=
  .claim ⟨⟨⟨(),1⟩,[.entity k],(),rfl⟩,false⟩
private def commonTestBody : Formula Nat Unit Unit Unit Unit 1 :=
  .claim ⟨⟨⟨(),1⟩,[.variable (.inl 0)],(),rfl⟩,false⟩
private def commonTestP := commonTestClaim 0
private def commonTestQ := commonTestClaim 1
private def commonTestDisj := Formula.orElse commonTestP commonTestQ
private def commonTestFormulas : List CommonTestFormula :=
  [commonTestP,commonTestQ,.negated commonTestP,.andAlso commonTestP commonTestQ,
   commonTestDisj,.any (.fixed [0,1]) commonTestBody,.every (.fixed [0,1]) commonTestBody,
   .negated commonTestDisj]
private def commonTestOptions : List (Option Bool) := [none,some false,some true]
private def commonTestStates : List CommonTestFacts :=
  commonTestOptions.flatMap fun a => commonTestOptions.map (commonTestState a)
#guard commonTestOptions.all fun a => commonTestOptions.all fun b =>
  let state := commonTestState a b
  state.state.model (commonTestAtom 0) == a && state.state.model (commonTestAtom 1) == b

private def commonTestResult (f : CommonTestFormula) (src : CommonTestFacts) : Option Bool :=
  f.eval Fin.elim0 src.state.free src.state.domains src.state.model
private def commonTestCase (a b c : CommonTestFacts) : Bool :=
  let rest := [b,c]
  let prepared := a.prepareAlternatives rest
  commonTestFormulas.all (fun f =>
    let expected := consensus ([a,b,c].map (commonTestResult f))
    f.evalAlternatives Fin.elim0 prepared.members == expected &&
    f.evalAlternativesShared Fin.elim0 prepared.members == expected &&
    f.evalFiniteAlternativesWithCommon Fin.elim0 [a,b,c] == expected)
#guard commonTestStates.all fun a => commonTestStates.all fun b =>
  commonTestStates.all (commonTestCase a b)

private def commonTestLeft := commonTestState (some true) none
private def commonTestRight := commonTestState none (some true)
private def commonTestShared := commonTestLeft.prepareAlternatives [commonTestRight]
-- Unknown on the shared predecessor does not imply unresolved consensus.
#guard commonTestDisj.eval Fin.elim0 commonTestShared.common.free
  commonTestShared.common.domains commonTestShared.common.model == none
#guard commonTestDisj.evalAlternativesShared Fin.elim0 commonTestShared.members == .agreed true
#guard commonTestP.evalFiniteAlternativesWithCommon Fin.elim0
  [commonTestLeft,commonTestState (some false) none] == .unresolved
#guard commonTestP.evalFiniteAlternativesWithCommon Fin.elim0
  [commonTestLeft,commonTestState (some true) (some false)] == .agreed true
#guard commonTestP.evalFiniteAlternativesWithCommon Fin.elim0 ([] : List CommonTestFacts) == .empty
#guard commonTestP.evalFiniteAlternativesWithCommon Fin.elim0 [commonTestRight] == .unresolved
#guard commonTestP.evalFiniteAlternativesWithCommon Fin.elim0 [commonTestLeft] == .agreed true
#guard commonTestP.evalAlternativesShared Fin.elim0
  ([] : List (Alternative commonTestLeft.state.free commonTestLeft.state.domains commonTestLeft.state.model)) == .empty

end Laiu.OriginQuantification.Dependent
