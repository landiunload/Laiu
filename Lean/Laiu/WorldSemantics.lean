import Laiu.Modality

namespace Laiu.WorldSemantics

open Modality
open Syntax

universe u

/-- World-indexed denotations for the current formula AST.

The operator fields receive a proposition across all worlds. This makes nested
operators intensional while leaving lexical and modal meanings as model inputs.
It does not choose the canonical truth conditions of Laiu words. -/
structure Interpretation where
  World : Type u
  noun : Person → Morphology.NounPhrase → World → Prop
  groupedAction : GroupedAction → World → Prop
  simplePredicate : Person → KnownVerb → List String → World → Prop
  aspect : Bool → Bool → (World → Prop) → World → Prop
  modal : Operator → Person → (World → Prop) → World → Prop
  phase : Phase → (World → Prop) → World → Prop
  time : Time → (World → Prop) → World → Prop
  result : (World → Prop) → World → Prop

/-- Interpret a simple action while preserving the world-sensitive scope of its operators. -/
def simpleActionDenotationAt (model : Interpretation) (action : SimpleAction)
    (world : model.World) : Prop :=
  let lexical : model.World → Prop := fun next =>
    model.simplePredicate action.subject action.verb action.arguments next
  let aspect := model.aspect action.again action.continuing lexical
  let phased := model.phase action.phase aspect
  let timed := model.time action.time phased
  let resulted := if action.result then model.result timed else timed
  if action.negative then ¬ resulted world else resulted world

mutual
  /-- Evaluate a typed nested action expression while retaining each operator's world scope. -/
  def expressionDenotationAt (model : Interpretation) :
      ActionExpression → model.World → Prop
    | .simple action, world => simpleActionDenotationAt model action world
    | .coordinate connector first second rest, world =>
        Modality.connectorMeaning connector
          (expressionDenotationAt model first world :: expressionDenotationAt model second world ::
            expressionListDenotationsAt model rest world)

  def expressionListDenotationsAt (model : Interpretation) :
      ActionExpressionList → model.World → List Prop
    | .nil, _ => []
    | .cons first rest, world =>
        expressionDenotationAt model first world :: expressionListDenotationsAt model rest world
end

/-- A recognized predicate, flat chain, or supported nested connector tree uses its
    compositional denotation; unsupported groups keep the model-provided interpretation. -/
def groupedActionDenotationAt (model : Interpretation) (action : GroupedAction)
    (world : model.World) : Prop :=
  match action.simpleAction? with
  | some simple => simpleActionDenotationAt model simple world
  | none =>
    match action.coordinatedActions? with
    | some (connector, actions) =>
        Modality.connectorMeaning connector
          (actions.map (fun simple => simpleActionDenotationAt model simple world))
    | none =>
        match action.nestedExpression? with
        | some expression => expressionDenotationAt model expression world
        | none => model.groupedAction action world

mutual
  /-- Evaluate a formula at one world without erasing the intensional scope of its operators. -/
  def formulaMeaningAt (model : Interpretation) : Formula → model.World → Prop
    | .noun subject phrase, world => model.noun subject phrase world
    | .predicate subject verb arguments, world =>
        model.simplePredicate subject verb arguments world
    | .grouped action, world => groupedActionDenotationAt model action world
    | .negate scope, world => ¬ formulaMeaningAt model scope world
    | .aspect again continuing scope, world =>
        model.aspect again continuing (fun next => formulaMeaningAt model scope next) world
    | .phase phase scope, world =>
        model.phase phase (fun next => formulaMeaningAt model scope next) world
    | .time time scope, world =>
        model.time time (fun next => formulaMeaningAt model scope next) world
    | .result scope, world => model.result (fun next => formulaMeaningAt model scope next) world
    | .modal operator subject scope, world =>
        model.modal operator subject (fun next => formulaMeaningAt model scope next) world
    | .coordinate connector first rest, world =>
        Modality.connectorMeaning connector
          (formulaMeaningAt model first world :: formulaListMeaningsAt model rest world)

  /-- Evaluate every conjunctive or alternative member in the same world. -/
  def formulaListMeaningsAt (model : Interpretation) : FormulaList → model.World → List Prop
    | .nil, _ => []
    | .cons first rest, world =>
        formulaMeaningAt model first world :: formulaListMeaningsAt model rest world
end

theorem groupedFormula_uses_simpleAction (model : Interpretation) (action : GroupedAction)
    (simple : SimpleAction) (lowered : action.simpleAction? = some simple)
    (world : model.World) :
    formulaMeaningAt model (.grouped action) world = simpleActionDenotationAt model simple world := by
  simp [formulaMeaningAt, groupedActionDenotationAt, lowered]

theorem groupedFormula_uses_coordinatedActions (model : Interpretation)
    (action : GroupedAction) (connector : Logic.Connector) (actions : List SimpleAction)
    (notSimple : action.simpleAction? = none)
    (coordinated : action.coordinatedActions? = some (connector, actions))
    (world : model.World) :
    formulaMeaningAt model (.grouped action) world =
      Modality.connectorMeaning connector
        (actions.map (fun simple => simpleActionDenotationAt model simple world)) := by
  simp [formulaMeaningAt, groupedActionDenotationAt, notSimple, coordinated]

/-- Embed the earlier proposition-valued interface as a one-world interpretation. -/
def constantWorld (model : Modality.Interpretation) : Interpretation where
  World := Unit
  noun := fun subject phrase _ => model.noun subject phrase
  groupedAction := fun action _ => model.groupedAction action
  simplePredicate := fun subject verb arguments _ =>
    model.simplePredicate subject verb arguments
  aspect := fun again continuing proposition _ => model.aspect again continuing (proposition ())
  modal := fun operator subject proposition _ => model.modal operator subject (proposition ())
  phase := fun phase proposition _ => model.phase phase (proposition ())
  time := fun time proposition _ => model.time time (proposition ())
  result := fun proposition _ => model.result (proposition ())

theorem simpleActionDenotationAt_constantWorld (model : Modality.Interpretation)
    (action : SimpleAction) :
    simpleActionDenotationAt (constantWorld model) action () = action.denotation model := by
  cases result : action.result <;> cases negative : action.negative <;>
    simp [simpleActionDenotationAt, SimpleAction.denotation, constantWorld, result, negative]

private theorem actionExpressionAtConstantWorld (model : Modality.Interpretation) :
    (∀ expression : ActionExpression,
      expressionDenotationAt (constantWorld model) expression () = expression.denotation model) ∧
    (∀ expressions : ActionExpressionList,
      expressionListDenotationsAt (constantWorld model) expressions () =
        expressions.denotations model) := by
  refine ⟨?_, ?_⟩
  · intro expression
    exact ActionExpression.rec
      (motive_1 := fun expression =>
        expressionDenotationAt (constantWorld model) expression () = expression.denotation model)
      (motive_2 := fun expressions =>
        expressionListDenotationsAt (constantWorld model) expressions () = expressions.denotations model)
      (fun action => simpleActionDenotationAt_constantWorld model action)
      (fun connector first second rest firstIH secondIH restIH => by
        change Modality.connectorMeaning connector
          (expressionDenotationAt (constantWorld model) first () ::
            expressionDenotationAt (constantWorld model) second () ::
              expressionListDenotationsAt (constantWorld model) rest ()) =
          Modality.connectorMeaning connector
            (first.denotation model :: second.denotation model :: rest.denotations model)
        rw [firstIH, secondIH, restIH])
      rfl
      (fun first rest firstIH restIH => by
        simp [expressionListDenotationsAt, ActionExpressionList.denotations,
          firstIH, restIH])
      expression
  · intro expressions
    exact ActionExpressionList.rec
      (motive_1 := fun expression =>
        expressionDenotationAt (constantWorld model) expression () = expression.denotation model)
      (motive_2 := fun expressions =>
        expressionListDenotationsAt (constantWorld model) expressions () = expressions.denotations model)
      (fun action => simpleActionDenotationAt_constantWorld model action)
      (fun connector first second rest firstIH secondIH restIH => by
        change Modality.connectorMeaning connector
          (expressionDenotationAt (constantWorld model) first () ::
            expressionDenotationAt (constantWorld model) second () ::
              expressionListDenotationsAt (constantWorld model) rest ()) =
          Modality.connectorMeaning connector
            (first.denotation model :: second.denotation model :: rest.denotations model)
        rw [firstIH, secondIH, restIH])
      rfl
      (fun first rest firstIH restIH => by
        simp [expressionListDenotationsAt, ActionExpressionList.denotations,
          firstIH, restIH])
      expressions

theorem ActionExpression.denotationAt_constantWorld (model : Modality.Interpretation)
    (expression : ActionExpression) :
    expressionDenotationAt (constantWorld model) expression () = expression.denotation model :=
  (actionExpressionAtConstantWorld model).1 expression

theorem ActionExpressionList.denotationsAt_constantWorld (model : Modality.Interpretation)
    (expressions : ActionExpressionList) :
    expressionListDenotationsAt (constantWorld model) expressions () = expressions.denotations model :=
  (actionExpressionAtConstantWorld model).2 expressions

theorem groupedActionDenotationAt_constantWorld (model : Modality.Interpretation)
    (action : GroupedAction) :
    groupedActionDenotationAt (constantWorld model) action () = action.denotation model := by
  cases lower : action.simpleAction? with
  | none =>
      cases coordinated : action.coordinatedActions? with
      | none =>
          cases nested : action.nestedExpression? with
          | none =>
              simp [groupedActionDenotationAt, GroupedAction.denotation, lower, coordinated,
                nested, constantWorld]
          | some expression =>
              simp [groupedActionDenotationAt, GroupedAction.denotation, lower, coordinated,
                nested, ActionExpression.denotationAt_constantWorld]
      | some pair =>
          rcases pair with ⟨connector, actions⟩
          simp [groupedActionDenotationAt, GroupedAction.denotation, lower, coordinated,
            simpleActionDenotationAt_constantWorld]
  | some simple =>
      cases result : simple.result <;> cases negative : simple.negative <;>
        simp [groupedActionDenotationAt, GroupedAction.denotation, lower,
          simpleActionDenotationAt, SimpleAction.denotation, constantWorld, result, negative]

mutual
  theorem formulaMeaningAt_constantWorld (model : Modality.Interpretation)
      (formula : Formula) :
      formulaMeaningAt (constantWorld model) formula () = formula.meaning model := by
    cases formula with
    | noun subject phrase => rfl
    | predicate subject verb arguments => rfl
    | grouped action =>
        exact groupedActionDenotationAt_constantWorld model action
    | negate scope =>
        change (¬ formulaMeaningAt (constantWorld model) scope ()) =
          (¬ Formula.meaning model scope)
        rw [formulaMeaningAt_constantWorld model scope]
    | aspect again continuing scope =>
        change model.aspect again continuing
          (formulaMeaningAt (constantWorld model) scope ()) =
            model.aspect again continuing (Formula.meaning model scope)
        rw [formulaMeaningAt_constantWorld model scope]
    | phase phase scope =>
        change model.phase phase (formulaMeaningAt (constantWorld model) scope ()) =
          model.phase phase (Formula.meaning model scope)
        rw [formulaMeaningAt_constantWorld model scope]
    | time time scope =>
        change model.time time (formulaMeaningAt (constantWorld model) scope ()) =
          model.time time (Formula.meaning model scope)
        rw [formulaMeaningAt_constantWorld model scope]
    | result scope =>
        change model.result (formulaMeaningAt (constantWorld model) scope ()) =
          model.result (Formula.meaning model scope)
        rw [formulaMeaningAt_constantWorld model scope]
    | modal operator subject scope =>
        change model.modal operator subject
          (formulaMeaningAt (constantWorld model) scope ()) =
            model.modal operator subject (Formula.meaning model scope)
        rw [formulaMeaningAt_constantWorld model scope]
    | coordinate connector first rest =>
        change Modality.connectorMeaning connector
          (formulaMeaningAt (constantWorld model) first () ::
            formulaListMeaningsAt (constantWorld model) rest ()) =
          Modality.connectorMeaning connector
            (Formula.meaning model first :: FormulaList.meanings model rest)
        rw [formulaMeaningAt_constantWorld model first,
          formulaListMeaningsAt_constantWorld model rest]

  theorem formulaListMeaningsAt_constantWorld (model : Modality.Interpretation)
      (formulas : FormulaList) :
      formulaListMeaningsAt (constantWorld model) formulas () = formulas.meanings model := by
    cases formulas with
    | nil => rfl
    | cons first rest =>
        change (formulaMeaningAt (constantWorld model) first () ::
          formulaListMeaningsAt (constantWorld model) rest ()) =
            (Formula.meaning model first :: FormulaList.meanings model rest)
        rw [formulaMeaningAt_constantWorld model first,
          formulaListMeaningsAt_constantWorld model rest]
end

private def scopeWitness : Interpretation where
  World := Bool
  noun := fun _ _ _ => False
  groupedAction := fun _ _ => False
  simplePredicate := fun _ _ _ world => world = true
  aspect := fun _ _ proposition world => proposition world
  modal := fun operator _ proposition _ =>
    match operator with
    | .obligation => ∀ world : Bool, proposition world
    | _ => ∃ world : Bool, proposition world
  phase := fun _ proposition world => proposition world
  time := fun _ proposition world => proposition world
  result := fun proposition world => proposition world

private def baseAction : Formula :=
  .predicate .listener ⟨"ки", by decide⟩ []

private def outerNegation (operator : Operator) : Formula :=
  .negate (.modal operator .listener baseAction)

private def innerNegation (operator : Operator) : Formula :=
  .modal operator .listener (.negate baseAction)

/-- This witness model shows that the two AST scopes can have different truth values.
It is a consistency witness, not a claim that the listed quantifiers are the final
lexical meanings of every Laiu modal word. -/
theorem negativeScopesCanDiffer (operator : Operator) :
    formulaMeaningAt scopeWitness (outerNegation operator) false ≠
      formulaMeaningAt scopeWitness (innerNegation operator) false := by
  cases operator <;> simp [outerNegation, innerNegation, baseAction,
    formulaMeaningAt, scopeWitness]

private def nestedConnectorClause : Clause :=
  (Modality.parse ["а", "лип", "тэ", "ву", "на", "тэ", "нум", "эу", "пи", "эт", "эт"]).get
    (by decide)

private def nestedScopedClause : Clause :=
  (Modality.parse
    ["а", "лип", "тэ", "ли", "ву", "ло", "на", "тэ", "нум", "лу", "эу", "пи", "эт", "эт"]).get
    (by decide)

private def nestedExclusiveClause : Clause :=
  (Modality.parse
    ["а", "лип", "тэ", "ву", "на", "тэ", "нум", "эла", "пи", "эла", "роки", "эт", "эт"]).get
    (by decide)

private def nestedSimpleFormula (verb : KnownVerb) (negative : Bool := false)
    (time : Time := .implicit) : Formula :=
  let lexical := Formula.predicate .listener verb []
  let aspect := Formula.aspect false false lexical
  let phased := Formula.phase .neutral aspect
  let timed := Formula.time time phased
  if negative then Formula.negate timed else timed

private def nestedConnectorExpectedFormula : Formula :=
  Formula.time .implicit
    (Formula.phase .neutral
      (Formula.modal .ability .listener
        (Formula.coordinate .all (nestedSimpleFormula ⟨"ву", by decide⟩)
          (FormulaList.cons
            (Formula.coordinate .any (nestedSimpleFormula ⟨"нум", by decide⟩)
              (FormulaList.cons (nestedSimpleFormula ⟨"пи", by decide⟩) .nil))
            .nil))))

private def nestedExclusiveExpectedFormula : Formula :=
  Formula.time .implicit
    (Formula.phase .neutral
      (Formula.modal .ability .listener
        (Formula.coordinate .all (nestedSimpleFormula ⟨"ву", by decide⟩)
          (FormulaList.cons
            (Formula.coordinate .one (nestedSimpleFormula ⟨"нум", by decide⟩)
              (FormulaList.cons (nestedSimpleFormula ⟨"пи", by decide⟩)
                (FormulaList.cons (nestedSimpleFormula ⟨"роки", by decide⟩) .nil)))
            .nil))))

private def nestedScopedExpectedFormula : Formula :=
  Formula.time .implicit
    (Formula.phase .neutral
      (Formula.modal .ability .listener
        (Formula.coordinate .all (nestedSimpleFormula ⟨"ву", by decide⟩ true .past)
          (FormulaList.cons
            (Formula.coordinate .any (nestedSimpleFormula ⟨"нум", by decide⟩ false .future)
              (FormulaList.cons (nestedSimpleFormula ⟨"пи", by decide⟩) .nil))
            .nil))))

private def nestedActionWitness : Interpretation where
  World := Bool
  noun := fun _ _ _ => False
  groupedAction := fun _ _ => False
  simplePredicate := fun _ verb _ _ =>
    match verb.word with
    | "ву" | "пи" => True
    | _ => False
  aspect := fun _ _ proposition world => proposition world
  modal := fun _ _ proposition world => proposition world
  phase := fun _ proposition world => proposition world
  time := fun _ proposition world => proposition world
  result := fun proposition world => proposition world

/-- Nested conjunction and disjunction compose at their own scope in the world model. -/
theorem nested_modal_connectors_compose_at_each_world :
    formulaMeaningAt nestedActionWitness nestedConnectorClause.formula true = True ∧
      formulaMeaningAt nestedActionWitness nestedConnectorClause.formula false = True := by
  have parsed : nestedConnectorClause.formula = nestedConnectorExpectedFormula := by decide
  rw [parsed]
  constructor <;> simp [formulaMeaningAt, formulaListMeaningsAt, nestedActionWitness,
    nestedConnectorExpectedFormula,
    nestedSimpleFormula, Modality.connectorMeaning, Modality.allPropositions,
    Modality.anyProposition]

/-- An `эла` group evaluates exactly one across all three members, not by repeated binary folds. -/
theorem nested_exclusive_connector_keeps_nary_scope :
    formulaMeaningAt nestedActionWitness nestedExclusiveClause.formula true = True := by
  have parsed : nestedExclusiveClause.formula = nestedExclusiveExpectedFormula := by decide
  rw [parsed]
  simp [formulaMeaningAt, formulaListMeaningsAt, nestedActionWitness, nestedExclusiveExpectedFormula,
    nestedSimpleFormula, Modality.connectorMeaning, Modality.allPropositions,
    Modality.exactlyOneProposition, Modality.noTrueProposition]

/-- Inner negation, past time and the nested disjunction retain their independent scopes. -/
theorem nested_modal_actions_keep_local_features :
    formulaMeaningAt nestedActionWitness nestedScopedClause.formula true = False := by
  have parsed : nestedScopedClause.formula = nestedScopedExpectedFormula := by decide
  rw [parsed]
  simp [formulaMeaningAt, formulaListMeaningsAt, nestedActionWitness, nestedScopedExpectedFormula,
    nestedSimpleFormula, Modality.connectorMeaning, Modality.allPropositions,
    Modality.anyProposition]

end Laiu.WorldSemantics
