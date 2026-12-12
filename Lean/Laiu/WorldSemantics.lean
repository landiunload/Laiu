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
  simplePredicate : Person → KnownVerb → List Argument → World → Prop
  aspect : Bool → Bool → (World → Prop) → World → Prop
  modal : Operator → Person → (World → Prop) → World → Prop
  phase : Phase → (World → Prop) → World → Prop
  time : Time → (World → Prop) → World → Prop
  result : (World → Prop) → World → Prop

/-- Interpret a simple action while preserving the world-sensitive scope of its operators. -/
def simpleActionDenotationAt (model : Interpretation) (action : SimpleAction)
    (world : model.World) : Prop :=
  let lexical : model.World → Prop := fun next =>
    model.simplePredicate action.subject action.verb (action.arguments.map Argument.semantic) next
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

@[simp] theorem expressionListDenotationsAt_simpleActions (model : Interpretation)
    (actions : List SimpleAction) (world : model.World) :
    expressionListDenotationsAt model (ActionExpressionList.ofSimpleActions actions) world =
      actions.map (fun action => simpleActionDenotationAt model action world) := by
  induction actions with
  | nil => rfl
  | cons first rest inductionHypothesis =>
      change simpleActionDenotationAt model first world ::
          expressionListDenotationsAt model (ActionExpressionList.ofSimpleActions rest) world =
        simpleActionDenotationAt model first world ::
          rest.map (fun action => simpleActionDenotationAt model action world)
      rw [inductionHypothesis]

/-- A recognized predicate, flat chain, or supported nested connector tree uses its
    compositional denotation; unsupported groups keep the model-provided interpretation. -/
def groupedActionDenotationAt (model : Interpretation) (action : GroupedAction)
    (world : model.World) : Prop :=
  match action.actionExpression? with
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

theorem nested_modal_clauses_compose_at_each_world (model : Interpretation)
    (outer inner : Operator) (controller complementSubject : Person)
    (scope : Formula) (world : model.World) :
    formulaMeaningAt model (.modal outer controller (.modal inner complementSubject scope)) world =
      model.modal outer controller
        (fun next => model.modal inner complementSubject
          (fun innerWorld => formulaMeaningAt model scope innerWorld) next) world := rfl

theorem groupedFormula_uses_simpleAction (model : Interpretation) (action : GroupedAction)
    (simple : SimpleAction) (lowered : action.simpleAction? = some simple)
    (world : model.World) :
    formulaMeaningAt model (.grouped action) world = simpleActionDenotationAt model simple world := by
  have expressionLowered : action.actionExpression? = some (.simple simple) := by
    simp [GroupedAction.actionExpression?, lowered]
  simp [formulaMeaningAt, groupedActionDenotationAt, expressionLowered,
    expressionDenotationAt]

theorem groupedFormula_uses_coordinatedActions (model : Interpretation)
    (action : GroupedAction) (connector : Logic.Connector) (actions : List SimpleAction)
    (notSimple : action.simpleAction? = none)
    (coordinated : action.coordinatedActions? = some (connector, actions))
    (world : model.World) :
    formulaMeaningAt model (.grouped action) world =
      Modality.connectorMeaning connector
        (actions.map (fun simple => simpleActionDenotationAt model simple world)) := by
  obtain ⟨first, second, rest, actionsEq, expressionLowered⟩ :=
    action.coordinatedExpression?_lowering connector actions coordinated
  have typedLowering : action.actionExpression? =
      some (.coordinate connector (.simple first) (.simple second)
        (ActionExpressionList.ofSimpleActions rest)) := by
    simp [GroupedAction.actionExpression?, notSimple, expressionLowered]
  subst actions
  simp [formulaMeaningAt, groupedActionDenotationAt, typedLowering,
    expressionDenotationAt, expressionListDenotationsAt_simpleActions]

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
  cases loweredExpression : action.actionExpression? with
  | some expressionValue =>
      simpa [groupedActionDenotationAt, GroupedAction.denotation, loweredExpression] using
        ActionExpression.denotationAt_constantWorld model expressionValue
  | none =>
      simp [groupedActionDenotationAt, GroupedAction.denotation, loweredExpression, constantWorld]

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

private def flatConnectorClause (connector : Logic.Connector) : Clause :=
  (Modality.parse ["а", "лип", "тэ", "ву", connector.word, "нум", "эт"]).get
    (by cases connector <;> decide)

private def flatScopedClause : Clause :=
  (Modality.parse ["а", "лип", "тэ", "ли", "ву", "ло", "на", "нум", "лу", "эт"]).get
    (by decide)

private def flatExclusiveClause : Clause :=
  (Modality.parse ["а", "лип", "тэ", "ву", "эла", "нум", "эла", "пи", "эт"]).get
    (by decide)

private def flatSimpleFormula (verb : KnownVerb) (negative : Bool := false)
    (time : Time := .implicit) : Formula :=
  let lexical := Formula.predicate .listener verb []
  let aspect := Formula.aspect false false lexical
  let phased := Formula.phase .neutral aspect
  let timed := Formula.time time phased
  if negative then Formula.negate timed else timed

private def flatConnectorExpectedFormula (connector : Logic.Connector) : Formula :=
  Formula.time .implicit
    (Formula.phase .neutral
      (Formula.modal .ability .listener
        (Formula.coordinate connector (flatSimpleFormula ⟨"ву", by decide⟩)
          (FormulaList.cons (flatSimpleFormula ⟨"нум", by decide⟩) .nil))))

private def flatScopedExpectedFormula : Formula :=
  Formula.time .implicit
    (Formula.phase .neutral
      (Formula.modal .ability .listener
        (Formula.coordinate .all (flatSimpleFormula ⟨"ву", by decide⟩ true .past)
          (FormulaList.cons (flatSimpleFormula ⟨"нум", by decide⟩ false .future) .nil))))

private def flatExclusiveExpectedFormula : Formula :=
  Formula.time .implicit
    (Formula.phase .neutral
      (Formula.modal .ability .listener
        (Formula.coordinate .one (flatSimpleFormula ⟨"ву", by decide⟩)
          (FormulaList.cons (flatSimpleFormula ⟨"нум", by decide⟩)
            (FormulaList.cons (flatSimpleFormula ⟨"пи", by decide⟩) .nil)))))

/-- Flat `на`, `эу`, and `эла` chains use their typed coordinate formula at each world. -/
theorem flat_modal_connectors_compose_at_each_world (connector : Logic.Connector)
    (world : Bool) :
    formulaMeaningAt nestedActionWitness (flatConnectorClause connector).formula world =
      Modality.connectorMeaning connector [True, False] := by
  have parsed : (flatConnectorClause connector).formula = flatConnectorExpectedFormula connector := by
    cases connector <;> decide
  rw [parsed]
  cases connector <;> cases world <;>
    simp [formulaMeaningAt, formulaListMeaningsAt, nestedActionWitness,
      flatConnectorExpectedFormula, flatSimpleFormula, Modality.connectorMeaning,
      Modality.allPropositions, Modality.anyProposition,
      Modality.exactlyOneProposition, Modality.noTrueProposition]

/-- A flat three-member `эла` counts all members together: two true leaves make it false. -/
theorem flat_exclusive_connector_keeps_nary_scope (world : Bool) :
    formulaMeaningAt nestedActionWitness flatExclusiveClause.formula world = False := by
  have parsed : flatExclusiveClause.formula = flatExclusiveExpectedFormula := by decide
  rw [parsed]
  cases world <;> simp [formulaMeaningAt, formulaListMeaningsAt, nestedActionWitness,
    flatExclusiveExpectedFormula, flatSimpleFormula, Modality.connectorMeaning,
    Modality.exactlyOneProposition, Modality.noTrueProposition]

/-- Flat chains retain leaf-local negation and time while evaluating in a world. -/
theorem flat_modal_actions_keep_local_features (world : Bool) :
    formulaMeaningAt nestedActionWitness flatScopedClause.formula world = False := by
  have parsed : flatScopedClause.formula = flatScopedExpectedFormula := by decide
  rw [parsed]
  cases world <;> simp [formulaMeaningAt, formulaListMeaningsAt, nestedActionWitness,
    flatScopedExpectedFormula, flatSimpleFormula, Modality.connectorMeaning,
    Modality.allPropositions]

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

/-- A family of interpretations for the neutral operators. The input world
    already carries the time supplied by the surrounding context. -/
def contextual (model : Interpretation) : Interpretation :=
  { model with
    aspect := fun again continuing p w =>
      if again || continuing then model.aspect again continuing p w else p w
    phase := fun phase p w => if phase == .neutral then p w else model.phase phase p w
    time := fun time p w => if time == .implicit then p w else model.time time p w }

theorem neutral_features_preserve_scope (model : Interpretation) (scope : Formula)
    (world : model.World) :
    formulaMeaningAt (contextual model)
      (.time .implicit (.phase .neutral (.aspect false false scope))) world =
    formulaMeaningAt (contextual model) scope world := by
  simp [formulaMeaningAt, contextual]

/-- Effort occurs at the evaluation world. Its intended outcome can be
    satisfied in another world, independently of actual success. -/
structure AttemptModel (World : Type u) where
  effort : Person → World → Prop
  intended : Person → World → World → Prop

def AttemptModel.holds {W : Type u} (m : AttemptModel W) (actor : Person)
    (goal : W → Prop) (world : W) : Prop :=
  m.effort actor world ∧ ∃ target, m.intended actor world target ∧ goal target

def withAttempts (model : Interpretation) (m : AttemptModel model.World) : Interpretation :=
  { model with modal := fun op actor goal world =>
      match op with
      | .attempt => m.holds actor goal world
      | other => model.modal other actor goal world }

theorem attempt_requires_effort (model : Interpretation) (m : AttemptModel model.World)
    (actor : Person) (goal : Formula) (world : model.World)
    (h : formulaMeaningAt (withAttempts model m) (.modal .attempt actor goal) world) :
    m.effort actor world := by
  simp only [formulaMeaningAt, withAttempts, AttemptModel.holds] at h
  exact h.1

private def effortWitness : AttemptModel Bool where
  effort := fun _ now => now = false
  intended := fun _ _ target => target = true

/-- The same positive goal is false at the actual world. -/
theorem attempt_without_success :
    let model := withAttempts scopeWitness effortWitness
    formulaMeaningAt model (.modal .attempt .listener baseAction) false ∧
      ¬ formulaMeaningAt model baseAction false := by
  simp [formulaMeaningAt, withAttempts, scopeWitness, effortWitness,
    AttemptModel.holds, baseAction]

end Laiu.WorldSemantics
