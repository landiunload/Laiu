import Laiu.Preference
import Laiu.Arguments

namespace Laiu.Modality

open Syntax

inductive Operator where
  | desire | ability | permission | obligation | attempt
  deriving DecidableEq, Repr

def Operator.word : Operator → String
  | .desire => "ми"
  | .ability => "лип"
  | .permission => "тал"
  | .obligation => "тил"
  | .attempt => "мэру"

def readOperator : String → Option Operator
  | "ми" => some .desire
  | "лип" => some .ability
  | "тал" => some .permission
  | "тил" => some .obligation
  | "мэру" => some .attempt
  | _ => none

@[simp] theorem read_operator_word (operator : Operator) : readOperator operator.word = some operator := by
  cases operator <;> rfl

structure KnownVerb where
  word : String
  member : word ∈ Morphology.verbs
  deriving DecidableEq, Repr

structure SimpleAction where
  subject : Person
  negative : Bool
  again : Bool
  phase : Phase
  verb : KnownVerb
  time : Time
  continuing : Bool
  result : Bool
  arguments : List Argument
  deriving DecidableEq, Repr

def SimpleAction.withPolarity (action : SimpleAction) (negative : Bool) : SimpleAction :=
  { action with negative }

private def readSimpleAction (subject : Person) (reading : Preference.SharedAction) :
    Option SimpleAction := do
  if reading.framed || reading.subjectWritten then none else
    let (negative, body) := takeNegation reading.action.rest
    let (again, body) := takeFlag Repetitions.againWord body
    let (phase, body) := takePhase body
    let verb :: body := body | none
    if known : verb ∈ Morphology.verbs then
      let (time, continuing, body) := Repetitions.splitContinuation verb body
      let (result, arguments) := if continuing then (false, body) else takeFlag "ка" body
      if (readOperator verb).isSome then none
      let arguments ← readArguments subject verb time arguments
      some ⟨subject, negative, again, phase, ⟨verb, known⟩, time, continuing,
        result, arguments⟩
    else none

def SimpleAction.render (action : SimpleAction) : List String :=
  (if action.negative then ["ли"] else []) ++
    (if action.again then [Repetitions.againWord] else []) ++ action.phase.words ++
    [action.verb.word] ++ action.time.words ++ (if action.continuing then [action.verb.word] else []) ++
    (if action.result then ["ка"] else []) ++ action.arguments.flatMap Argument.words

theorem SimpleAction.render_withPolarity (action : SimpleAction) :
    (action.withPolarity true).render = "ли" :: (action.withPolarity false).render := by
  rfl

theorem SimpleAction.polarity_changes_text (action : SimpleAction) :
    (action.withPolarity true).render ≠ (action.withPolarity false).render := by
  rw [render_withPolarity]
  intro eq
  have := congrArg List.length eq
  simp at this

structure GroupedAction where
  subject : Person
  subjectWritten : Bool
  frames : Frames.Segment
  deriving DecidableEq, Repr

def GroupedAction.render (action : GroupedAction) : List String :=
  ["тэ"] ++ (if action.subjectWritten then [action.subject.word] else []) ++
    Frames.render action.frames ++ ["эт"]

private def readGroupedAction (controller : Person) (reading : Preference.SharedAction) :
    Option GroupedAction :=
  if !reading.framed then none else
  let subject := if reading.subjectWritten then
      readPerson (Pronouns.normalizeWord reading.action.first)
    else some controller
  match subject with
  | none => none
  | some subject =>
    match Frames.parse reading.action.rest with
    | none => none
    | some frames => some ⟨subject, reading.subjectWritten, frames⟩

theorem simple_and_grouped_readings_are_disjoint (subject : Person)
    (reading : Preference.SharedAction) :
    (readSimpleAction subject reading).isSome → readGroupedAction subject reading = none := by
  by_cases framed : reading.framed
  · simp [readSimpleAction, framed]
  · simp [readGroupedAction, framed]

/-! A recursive semantic form for the modal fragment. It keeps operators and their
    scopes explicit; lexical and modal meanings remain interpretation parameters. -/

mutual
  inductive Formula where
    | noun (subject : Person) (phrase : Morphology.NounPhrase)
    | predicate (subject : Person) (verb : KnownVerb) (arguments : List Argument)
    | grouped (action : GroupedAction)
    | negate (scope : Formula)
    | aspect (again continuing : Bool) (scope : Formula)
    | phase (value : Phase) (scope : Formula)
    | time (value : Time) (scope : Formula)
    | result (scope : Formula)
    | modal (operator : Operator) (subject : Person) (scope : Formula)
    | coordinate (connector : Logic.Connector) (first : Formula) (rest : FormulaList)
    deriving DecidableEq, Repr

  inductive FormulaList where
    | nil
    | cons (first : Formula) (rest : FormulaList)
    deriving DecidableEq, Repr
end

mutual
  inductive ActionComplement where
    | simple (action : SimpleAction)
    | grouped (action : GroupedAction)
    | embedded (child : Clause)
    deriving DecidableEq, Repr

  inductive Complement : Operator → Type where
    | noun (phrase : Morphology.NounPhrase) : Complement .desire
    | action {operator : Operator} (reading : ActionComplement) : Complement operator
    deriving DecidableEq, Repr

  structure Clause where
    subject : Person
    operator : Operator
    negative : Bool
    phase : Phase
    time : Time
    result : Bool
    complement : Complement operator
    deriving DecidableEq, Repr
end

/-! A typed tree for recognized actions inside a modal frame. Keeping `first` and
    `second` separate makes every coordination node contain at least two members;
    the mutually defined list preserves n-ary scope, especially for `эла`. -/
mutual
  inductive ActionExpression where
    | simple (action : SimpleAction)
    | coordinate (connector : Logic.Connector) (first second : ActionExpression)
        (rest : ActionExpressionList)
    deriving DecidableEq, Repr

  inductive ActionExpressionList where
    | nil
    | cons (first : ActionExpression) (rest : ActionExpressionList)
    deriving DecidableEq, Repr
end

def ActionExpressionList.ofList : List ActionExpression → ActionExpressionList
  | [] => .nil
  | first :: rest => .cons first (ActionExpressionList.ofList rest)

def ActionExpressionList.ofSimpleActions (actions : List SimpleAction) : ActionExpressionList :=
  ActionExpressionList.ofList (actions.map ActionExpression.simple)

mutual
  def ActionComplement.render : ActionComplement → List String
    | .simple action => action.render
    | .grouped action => action.render
    | .embedded child => ["тэ"] ++ child.render ++ ["эт"]

  def Complement.words {operator : Operator} : Complement operator → List String
    | .noun phrase => phrase.words
    -- Identical verbs in a row mark continuation. A separate dependent
    -- action with the same verb must keep its frame even without a subject.
    | .action (.simple action) =>
        if action.verb.word == operator.word then ["тэ"] ++ action.render ++ ["эт"]
        else action.render
    | .action reading => reading.render

  def Clause.render : Clause → List String
    | ⟨subject, operator, negative, phase, time, result, complement⟩ =>
      [subject.word] ++ (if negative then ["ли"] else []) ++ phase.words ++
        [operator.word] ++ time.words ++ (if result then ["ка"] else []) ++ complement.words
end

/-! Private structural pass. A group here has no guarantee of a predicate yet. -/
private def readActionShape (subject : Person) (words : List String) :
    Option ActionComplement := do
  let reading ← Preference.readSharedAction subject words
  match readSimpleAction subject reading with
  | some action => some (.simple action)
  | none => (readGroupedAction subject reading).map .grouped

private def explicitTime : Logic.Tense → Time
  | .past => .past
  | .present => .present
  | .future => .future

/-- Apply the local adverb before the inherited default. Incompatible
    particles and adverbs have already failed in readArguments. -/
def SimpleAction.atTime (a : SimpleAction) (fallback : Time) : SimpleAction :=
  let fixed := a.arguments.findSome? fun arg =>
    match arg with
    | .temporal adverb => adverb.tense
    | _ => none
  let effective := a.time.written.or fixed
  { a with time := (effective.map explicitTime).getD fallback }

/-- A written subject starts an independent clock, even for the same person.
    Only the lowered tree receives this default. Keep the written frame intact. -/
private def GroupedAction.localTime (g : GroupedAction) (a : SimpleAction) : SimpleAction :=
  if g.subjectWritten then a.atTime .present else a

/-- Lower a framed complement when its contents have one ordinary predicate reading.
    Unsupported contents have no simple reading. -/
def GroupedAction.simpleAction? (action : GroupedAction) : Option SimpleAction :=
  match readActionShape action.subject (Frames.render action.frames) with
  | some (.simple simple) => some (action.localTime simple)
  | _ => none

/-- Read the first two members and remaining tail of a flat, same-connector chain.
    This shape makes the minimum length of a coordination explicit in the result. -/
private def GroupedAction.coordinatedActionParts? (action : GroupedAction) :
    Option (Logic.Connector × SimpleAction × SimpleAction × List SimpleAction) := do
  let chunks := Frames.chunks action.frames
  let connectors := chunks.filterMap fun chunk =>
    match chunk with
    | [word] => Logic.readConnector word
    | _ => none
  let connector :: rest := connectors | none
  if !rest.all (fun other => decide (other = connector)) then none
  let operands := chunks.splitOn [connector.word]
  if operands.any List.isEmpty then none
  let firstOperand :: secondOperand :: restOperands := operands | none
  let readSimple (operand : List (List String)) : Option SimpleAction := do
    match ← readActionShape action.subject operand.flatten with
    | .simple simple => pure (action.localTime simple)
    | .grouped _ => none
    | .embedded _ => none
  let first ← readSimple firstOperand
  let second ← readSimple secondOperand
  let rest ← restOperands.mapM readSimple
  return (connector, first, second, rest)

/-- Read a flat, same-connector chain inside a modal frame when every operand is
    itself a recognized simple action. Nested groups are handled separately. -/
def GroupedAction.coordinatedActions? (action : GroupedAction) :
    Option (Logic.Connector × List SimpleAction) := do
  let (connector, first, second, rest) ← action.coordinatedActionParts?
  return (connector, first :: second :: rest)

def GroupedAction.coordinatedExpression? (action : GroupedAction) :
    Option ActionExpression := do
  let (connector, first, second, rest) ← action.coordinatedActionParts?
  return .coordinate connector (.simple first) (.simple second)
    (ActionExpressionList.ofSimpleActions rest)

theorem GroupedAction.coordinatedExpression?_lowering (action : GroupedAction)
    (connector : Logic.Connector) (actions : List SimpleAction)
    (coordinated : action.coordinatedActions? = some (connector, actions)) :
    ∃ first second rest,
      actions = first :: second :: rest ∧
        action.coordinatedExpression? = some
          (.coordinate connector (.simple first) (.simple second)
            (ActionExpressionList.ofSimpleActions rest)) := by
  cases parts : action.coordinatedActionParts? with
  | none => simp [GroupedAction.coordinatedActions?, parts] at coordinated
  | some coordinatedParts =>
      rcases coordinatedParts with ⟨actualConnector, first, second, rest⟩
      simp [GroupedAction.coordinatedActions?, parts] at coordinated
      rcases coordinated with ⟨connectorEq, actionsEq⟩
      subst connector
      subst actions
      refine ⟨first, second, rest, rfl, ?_⟩
      simp [GroupedAction.coordinatedExpression?, parts]

/-! Read nested connector scopes only after the simple and flat-chain cases above
    have failed. A fuel bound makes recursive lowering total; each recursive call
    enters a frame strictly inside the current one. -/
def GroupedAction.nestedExpressionWithFuel : Nat → GroupedAction → Option ActionExpression
  | 0, _ => none
  | fuel + 1, action => do
      if action.simpleAction?.isSome || action.coordinatedExpression?.isSome then none else
      let chunks := Frames.chunks action.frames
      let connectors := chunks.filterMap fun chunk =>
        match chunk with
        | [word] => Logic.readConnector word
        | _ => none
      let connector :: otherConnectors := connectors | none
      if !otherConnectors.all (fun other => decide (other = connector)) then none
      let operands := chunks.splitOn [connector.word]
      if operands.length < 2 || operands.any List.isEmpty then none
      let expressions ← operands.mapM fun operand => do
        match ← readActionShape action.subject operand.flatten with
        | .simple simple => pure (.simple (action.localTime simple))
        | .grouped nested =>
            let nested := { nested with subjectWritten := nested.subjectWritten || action.subjectWritten }
            match nested.simpleAction? with
            | some simple => pure (.simple simple)
            | none =>
                match nested.coordinatedExpression? with
                | some expression => pure expression
                | none => nested.nestedExpressionWithFuel fuel
        | .embedded _ => none
      match expressions with
      | first :: second :: rest =>
          some (.coordinate connector first second (ActionExpressionList.ofList rest))
      | _ => none

def GroupedAction.nestedExpression? (action : GroupedAction) : Option ActionExpression :=
  match action.simpleAction?, action.coordinatedExpression? with
  | none, none => action.nestedExpressionWithFuel ((Frames.render action.frames).length + 1)
  | _, _ => none

def GroupedAction.actionExpression? (action : GroupedAction) : Option ActionExpression :=
  match action.simpleAction? with
  | some simple => some (.simple simple)
  | none =>
      match action.coordinatedExpression? with
      | some expression => some expression
      | none => action.nestedExpression?

/-- Balanced delimiters are only a structural observation. Require a complete
    interpretation of every operand before exposing the action to the grammar. -/
def readAction (subject : Person) (words : List String) : Option ActionComplement := do
  let reading ← readActionShape subject words
  match reading with
  | .grouped group => if group.actionExpression?.isSome then some reading else none
  | .simple _ => some reading
  | .embedded _ => none

theorem accepted_group_has_expression {subject : Person} {words : List String} {g : GroupedAction}
    (h : readAction subject words = some (.grouped g)) : ∃ tree, g.actionExpression? = some tree := by
  unfold readAction at h
  cases shape : readActionShape subject words with
  | none => simp [shape] at h
  | some reading =>
    cases reading with
    | simple | embedded => simp [shape] at h
    | grouped group =>
      cases lowered : group.actionExpression? with
      | none => simp [shape, lowered] at h
      | some tree =>
        simp [shape, lowered] at h
        subst g
        exact ⟨tree, lowered⟩

/-! A test expectation can only be built after separately witnessing parser success. -/
private def actionExpectation (subject : Person) (words : List String)
    (accepted : (readAction subject words).isSome = true) : ActionComplement :=
  (readAction subject words).get accepted

private def plainAction (subject : Person) (verb : KnownVerb) (negative : Bool := false) :
    ActionComplement :=
  .simple ⟨subject, negative, false, .neutral, verb, .implicit, false, false, []⟩

def SimpleAction.coreFormula (action : SimpleAction) : Formula :=
  let lexical := Formula.predicate action.subject action.verb (action.arguments.map Argument.semantic)
  let aspect := Formula.aspect action.again action.continuing lexical
  let phased := Formula.phase action.phase aspect
  let timed := Formula.time action.time phased
  if action.result then Formula.result timed else timed

def SimpleAction.formula (action : SimpleAction) : Formula :=
  if action.negative then Formula.negate action.coreFormula else action.coreFormula

mutual
  /-- Convert a supported nested action tree into the common formula AST. -/
  def ActionExpression.formula : ActionExpression → Formula
    | .simple action => action.formula
    | .coordinate connector first second rest =>
        Formula.coordinate connector first.formula (FormulaList.cons second.formula rest.formulas)

  def ActionExpressionList.formulas : ActionExpressionList → FormulaList
    | .nil => .nil
    | .cons first rest => .cons first.formula rest.formulas
end

def GroupedAction.formula (action : GroupedAction) : Formula :=
  match action.actionExpression? with
  | some expression => expression.formula
  | none => Formula.grouped action

mutual
  def ActionExpression.atTime (fallback : Time) : ActionExpression → ActionExpression
    | .simple action => .simple (action.atTime fallback)
    | .coordinate connector first second rest =>
      .coordinate connector (first.atTime fallback) (second.atTime fallback) (rest.atTime fallback)

  def ActionExpressionList.atTime (fallback : Time) : ActionExpressionList → ActionExpressionList
    | .nil => .nil
    | .cons first rest => .cons (first.atTime fallback) (rest.atTime fallback)
end

private def modalCore (subject : Person) (operator : Operator) (phase : Phase)
    (time : Time) (result : Bool) (body : Formula) : Formula :=
  let timed := Formula.time (explicitTime time.resolved) (.phase phase (.modal operator subject body))
  if result then Formula.result timed else timed

mutual
  def ActionComplement.formulaAt (fallback : Time) : ActionComplement → Formula
    | .simple action => (action.atTime fallback).formula
    | .grouped action =>
      match action.actionExpression? with
      | some expression => (expression.atTime fallback).formula
      | none => .grouped action
    | .embedded child => child.formula

  def Complement.formulaAt (subject : Person) (fallback : Time) {operator : Operator} :
      Complement operator → Formula
    | .noun phrase => Formula.noun subject phrase
    | .action reading => reading.formulaAt fallback

  def Clause.formula : Clause → Formula
    | ⟨subject, operator, negative, phase, time, result, complement⟩ =>
      let core := modalCore subject operator phase time result (complement.formulaAt subject (explicitTime time.resolved))
      if negative then Formula.negate core else core
end

def ActionComplement.formula (reading : ActionComplement) : Formula :=
  reading.formulaAt .implicit

theorem embedded_preserves_text_and_scope (child : Clause) :
    (ActionComplement.embedded child).render = ["тэ"] ++ child.render ++ ["эт"] ∧
    (ActionComplement.embedded child).formula = child.formula := ⟨rfl, rfl⟩

private def nounsFor : (operator : Operator) → List String → List (Complement operator)
  | .desire, words => (Morphology.nounPhraseCandidates words).map Complement.noun
  | _, _ => []

/-- Collect all branches before choosing, including every reading of a child.
    A frame shortens the input, so token count bounds the recursive descent. -/
def candidatesFuel : Nat → List String → List Clause
  | 0, _ => []
  | fuel + 1, words =>
    let header := Id.run do
      let subjectWord :: tail := words | return none
      let some subject := readPerson (Pronouns.normalizeWord subjectWord) | return none
      let (negative, tail) := takeNegation tail
      let (phase, tail) := takePhase tail
      let operatorWord :: tail := tail | return none
      let some operator := readOperator operatorWord | return none
      let (time, tail) := takeTime tail
      let (result, tail) := takeFlag "ка" tail
      return some (subject, operator, negative, phase, time, result, tail)
    match header with
    | none => []
    | some (subject, operator, negative, phase, time, result, tail) =>
      let children := match tail with
        | "тэ" :: rest =>
          if rest.getLast? == some "эт" then candidatesFuel fuel rest.dropLast else []
        | _ => []
      let actions := (readAction subject tail).toList ++ children.map ActionComplement.embedded
      let options := nounsFor operator tail ++ actions.map (fun a => Complement.action (operator := operator) a)
      options.map fun c => ⟨subject, operator, negative, phase, time, result, c⟩

def parseCandidates (words : List String) : List Clause :=
  candidatesFuel (words.length + 1) words

def parse (words : List String) : Option Clause :=
  match parseCandidates words with
  | [clause] => some clause
  | _ => none

private def parsedSimpleAction? (clause : Clause) : Option SimpleAction :=
  match clause.complement with
  | .action (.simple action) => some action
  | .action (.grouped action) => action.simpleAction?
  | _ => none

private def parsedArgumentWords? (clause : Clause) : Option (List String) :=
  (parsedSimpleAction? clause).map fun action => action.arguments.flatMap Argument.words

set_option maxRecDepth 8192 in
example : (parse ["и", "лип", "тэ", "и", "ри", "ув", "лик", "эн", "а", "эт"]).bind
    parsedArgumentWords? = some ["ув", "лик", "эн", "а"] := by decide

set_option maxRecDepth 8192 in
example : (parse ["и", "лип", "тэ", "и", "ри", "ов", "лик", "эн", "а", "эт"]).bind
    parsedArgumentWords? = some ["ов", "лик", "эн", "а"] := by decide

set_option maxRecDepth 8192 in
example : (parse ["и", "лип", "тэ", "и", "ри", "нал", "лик", "а", "эт"]).bind
    parsedArgumentWords? = some ["нал", "лик", "а"] := by decide

set_option maxRecDepth 8192 in
example : (parse ["и", "лип", "тэ", "и", "ри", "лиик", "ин", "ии", "эт"]).bind
    parsedArgumentWords? = some ["лиик", "ин", "ии"] := by decide

/-- Only release canonical tokens that recover the entire tree. This also covers
    hand-built trees with conflicting controller and implicit subject. -/
def Clause.canonical? (clause : Clause) : Option (List String) :=
  if parse clause.render = some clause then some clause.render else none

theorem Clause.canonical_recovers_tree_and_formula {clause : Clause} {words : List String}
    (written : clause.canonical? = some words) :
    parse words = some clause ∧ (parse words).map Clause.formula = some clause.formula := by
  simp [canonical?] at written
  obtain ⟨accepted, rfl⟩ := written
  exact ⟨accepted, by rw [accepted]; rfl⟩

/-- Denotations for simple and grouped actions. Simple-action negation and the order of aspect,
    phase, time, result, and modal scope are fixed here; the model supplies lexical and modal meanings. -/
structure Interpretation where
  noun : Person → Morphology.NounPhrase → Prop
  groupedAction : GroupedAction → Prop
  simplePredicate : Person → KnownVerb → List Argument → Prop
  /-- Semantic operators are supplied by a model; the two flags remain typed inputs. -/
  aspect : Bool → Bool → Prop → Prop
  modal : Operator → Person → Prop → Prop
  phase : Phase → Prop → Prop
  time : Time → Prop → Prop
  result : Prop → Prop

/-- Direct compositional meaning for a typed simple action. -/
def noTrueProposition : List Prop → Prop
  | [] => True
  | proposition :: rest => ¬ proposition ∧ noTrueProposition rest

def exactlyOneProposition : List Prop → Prop
  | [] => False
  | proposition :: rest =>
      (proposition ∧ noTrueProposition rest) ∨
      (¬ proposition ∧ exactlyOneProposition rest)

def allPropositions : List Prop → Prop
  | [] => True
  | proposition :: rest => proposition ∧ allPropositions rest

def anyProposition : List Prop → Prop
  | [] => False
  | proposition :: rest => proposition ∨ anyProposition rest

def connectorMeaning : Logic.Connector → List Prop → Prop
  | .all, values => allPropositions values
  | .any, values => anyProposition values
  | .one, values => exactlyOneProposition values

def SimpleAction.denotation (interpretation : Interpretation) (action : SimpleAction) : Prop :=
  let lexical := interpretation.simplePredicate action.subject action.verb (action.arguments.map Argument.semantic)
  let aspect := interpretation.aspect action.again action.continuing lexical
  let phased := interpretation.phase action.phase aspect
  let timed := interpretation.time action.time phased
  let resulted := if action.result then interpretation.result timed else timed
  if action.negative then ¬ resulted else resulted

mutual
  /-- Compose a recognized action tree at one point in a modal interpretation. -/
  def ActionExpression.denotation (interpretation : Interpretation) : ActionExpression → Prop
    | .simple action => action.denotation interpretation
    | .coordinate connector first second rest =>
        connectorMeaning connector
          (first.denotation interpretation :: second.denotation interpretation ::
            rest.denotations interpretation)

  def ActionExpressionList.denotations (interpretation : Interpretation) :
      ActionExpressionList → List Prop
    | .nil => []
    | .cons first rest => first.denotation interpretation :: rest.denotations interpretation
end

@[simp] theorem ActionExpressionList.denotations_ofSimpleActions
    (interpretation : Interpretation) (actions : List SimpleAction) :
    (ActionExpressionList.ofSimpleActions actions).denotations interpretation =
      actions.map (fun action => action.denotation interpretation) := by
  induction actions with
  | nil => rfl
  | cons first rest inductionHypothesis =>
      change first.denotation interpretation ::
          (ActionExpressionList.ofSimpleActions rest).denotations interpretation =
        first.denotation interpretation ::
          rest.map (fun action => action.denotation interpretation)
      rw [inductionHypothesis]

/-- Recognized simple actions, flat chains, and supported nested connector frames are
    interpreted compositionally. Other groups remain available as opaque model structure. -/
def GroupedAction.denotation (interpretation : Interpretation) (action : GroupedAction) : Prop :=
  match action.actionExpression? with
  | some expression => expression.denotation interpretation
  | none => interpretation.groupedAction action

theorem GroupedAction.denotation_uses_simple (interpretation : Interpretation)
    (action : GroupedAction) (simple : SimpleAction)
    (lowered : action.simpleAction? = some simple) :
    action.denotation interpretation = simple.denotation interpretation := by
  simp [GroupedAction.denotation, GroupedAction.actionExpression?, lowered,
    ActionExpression.denotation]

theorem GroupedAction.denotation_keeps_opaque_fallback (interpretation : Interpretation)
    (action : GroupedAction) (unsupported : action.actionExpression? = none) :
    action.denotation interpretation = interpretation.groupedAction action := by
  simp [GroupedAction.denotation, unsupported]

theorem GroupedAction.denotation_uses_coordinated_actions (interpretation : Interpretation)
    (action : GroupedAction) (connector : Logic.Connector) (actions : List SimpleAction)
    (unsupportedSimple : action.simpleAction? = none)
    (coordinated : action.coordinatedActions? = some (connector, actions)) :
    action.denotation interpretation =
      connectorMeaning connector (actions.map (fun simple => simple.denotation interpretation)) := by
  cases parts : action.coordinatedActionParts? with
  | none =>
      simp [GroupedAction.coordinatedActions?, parts] at coordinated
  | some coordinatedParts =>
      rcases coordinatedParts with ⟨actualConnector, first, second, rest⟩
      simp [GroupedAction.coordinatedActions?, parts] at coordinated
      have connectorEq : connector = actualConnector := by exact coordinated.1.symm
      have actionsEq : actions = first :: second :: rest := by exact coordinated.2.symm
      subst connector
      subst actions
      simp [GroupedAction.denotation, GroupedAction.actionExpression?,
        GroupedAction.coordinatedExpression?, parts, unsupportedSimple,
        ActionExpression.denotation,
        ActionExpressionList.denotations_ofSimpleActions]

def FormulaList.ofList : List Formula → FormulaList
  | [] => .nil
  | first :: rest => .cons first (FormulaList.ofList rest)

mutual
  def Formula.meaning (interpretation : Interpretation) : Formula → Prop
    | .noun subject phrase => interpretation.noun subject phrase
    | .predicate subject verb arguments =>
        interpretation.simplePredicate subject verb arguments
    | .grouped action => action.denotation interpretation
    | .negate scope => ¬ scope.meaning interpretation
    | .aspect again continuing scope =>
        interpretation.aspect again continuing (scope.meaning interpretation)
    | .phase phase scope => interpretation.phase phase (scope.meaning interpretation)
    | .time time scope => interpretation.time time (scope.meaning interpretation)
    | .result scope => interpretation.result (scope.meaning interpretation)
    | .modal operator subject scope =>
        interpretation.modal operator subject (scope.meaning interpretation)
    | .coordinate connector first rest =>
        connectorMeaning connector (first.meaning interpretation :: rest.meanings interpretation)

  def FormulaList.meanings (interpretation : Interpretation) : FormulaList → List Prop
    | .nil => []
    | .cons first rest => first.meaning interpretation :: rest.meanings interpretation
end

attribute [simp] Formula.meaning.eq_1 Formula.meaning.eq_2 Formula.meaning.eq_3
  Formula.meaning.eq_4 Formula.meaning.eq_5 Formula.meaning.eq_6 Formula.meaning.eq_7
  Formula.meaning.eq_8 Formula.meaning.eq_9 Formula.meaning.eq_10
  FormulaList.meanings.eq_1 FormulaList.meanings.eq_2

theorem FormulaList.meanings_ofList (interpretation : Interpretation) (formulas : List Formula) :
    (FormulaList.ofList formulas).meanings interpretation =
      formulas.map (fun formula => formula.meaning interpretation) := by
  induction formulas with
  | nil => rfl
  | cons first rest ih => simp [FormulaList.ofList, FormulaList.meanings, ih]

private def boolMeaning : Bool → Prop
  | true => True
  | false => False

theorem noTrueProposition_boolean (values : List Bool) :
    noTrueProposition (values.map boolMeaning) ↔ Logic.noneChosen values = true := by
  induction values with
  | nil => simp [noTrueProposition, Logic.noneChosen]
  | cons value rest ih =>
      cases value <;>
        simp [noTrueProposition, boolMeaning, Logic.noneChosen, ih]

theorem exactlyOneProposition_boolean (values : List Bool) :
    exactlyOneProposition (values.map boolMeaning) ↔ Logic.exactlyOne values = true := by
  induction values with
  | nil => simp [exactlyOneProposition, Logic.exactlyOne]
  | cons value rest ih =>
      cases value with
      | false => simpa [exactlyOneProposition, boolMeaning, Logic.exactlyOne] using ih
      | true =>
          simpa [exactlyOneProposition, boolMeaning, Logic.exactlyOne] using
            noTrueProposition_boolean rest

theorem allPropositions_boolean (values : List Bool) :
    allPropositions (values.map boolMeaning) ↔ values.all id = true := by
  induction values with
  | nil => simp [allPropositions]
  | cons value rest ih => cases value <;> simp [allPropositions, boolMeaning, ih]

theorem anyProposition_boolean (values : List Bool) :
    anyProposition (values.map boolMeaning) ↔ values.any id = true := by
  induction values with
  | nil => simp [anyProposition]
  | cons value rest ih => cases value <;> simp [anyProposition, boolMeaning, ih]

theorem connectorMeaning_boolean (connector : Logic.Connector) (values : List Bool) :
    connectorMeaning connector (values.map boolMeaning) ↔ connector.eval values = true := by
  cases connector with
  | all => exact allPropositions_boolean values
  | any => exact anyProposition_boolean values
  | one => exact exactlyOneProposition_boolean values

theorem Formula.coordinate_meaning_ofList (interpretation : Interpretation)
    (connector : Logic.Connector) (first : Formula) (rest : List Formula) :
    (Formula.coordinate connector first (FormulaList.ofList rest)).meaning interpretation =
      connectorMeaning connector
        (first.meaning interpretation :: rest.map (fun formula => formula.meaning interpretation)) := by
  simp [Formula.meaning, FormulaList.meanings_ofList]

def SimpleAction.meaning (interpretation : Interpretation) (action : SimpleAction) : Prop :=
  action.formula.meaning interpretation

theorem SimpleAction.denotation_eq_meaning (interpretation : Interpretation)
    (action : SimpleAction) :
    action.denotation interpretation = action.meaning interpretation := by
  cases action with
  | mk subject negative again phase verb time continuing result arguments =>
      cases result <;> cases negative <;>
        simp [SimpleAction.denotation, SimpleAction.meaning, SimpleAction.formula,
          SimpleAction.coreFormula, Formula.meaning]

private theorem actionExpressionSemantics (interpretation : Interpretation) :
    (∀ expression : ActionExpression,
      expression.denotation interpretation = expression.formula.meaning interpretation) ∧
    (∀ expressions : ActionExpressionList,
      expressions.denotations interpretation = expressions.formulas.meanings interpretation) := by
  refine ⟨?_, ?_⟩
  · intro expression
    exact ActionExpression.rec
      (motive_1 := fun expression =>
        expression.denotation interpretation = expression.formula.meaning interpretation)
      (motive_2 := fun expressions =>
        expressions.denotations interpretation = expressions.formulas.meanings interpretation)
      (fun action => SimpleAction.denotation_eq_meaning interpretation action)
      (fun connector first second rest firstIH secondIH restIH => by
        simp [ActionExpression.denotation, ActionExpression.formula, Formula.meaning,
          firstIH, secondIH, restIH])
      rfl
      (fun first rest firstIH restIH => by
        simp [ActionExpressionList.denotations, ActionExpressionList.formulas,
          firstIH, restIH])
      expression
  · intro expressions
    exact ActionExpressionList.rec
      (motive_1 := fun expression =>
        expression.denotation interpretation = expression.formula.meaning interpretation)
      (motive_2 := fun expressions =>
        expressions.denotations interpretation = expressions.formulas.meanings interpretation)
      (fun action => SimpleAction.denotation_eq_meaning interpretation action)
      (fun connector first second rest firstIH secondIH restIH => by
        simp [ActionExpression.denotation, ActionExpression.formula, Formula.meaning,
          firstIH, secondIH, restIH])
      rfl
      (fun first rest firstIH restIH => by
        simp [ActionExpressionList.denotations, ActionExpressionList.formulas,
          firstIH, restIH])
      expressions

theorem ActionExpression.denotation_eq_formula (interpretation : Interpretation)
    (expression : ActionExpression) :
    expression.denotation interpretation = expression.formula.meaning interpretation :=
  (actionExpressionSemantics interpretation).1 expression

theorem ActionExpressionList.denotations_eq_formulas (interpretation : Interpretation)
    (expressions : ActionExpressionList) :
    expressions.denotations interpretation = expressions.formulas.meanings interpretation :=
  (actionExpressionSemantics interpretation).2 expressions

theorem SimpleAction.formula_withPolarity (action : SimpleAction) :
    (action.withPolarity true).formula = Formula.negate (action.withPolarity false).formula := by
  cases action with
  | mk subject negative again phase verb time continuing result arguments =>
      cases result <;> rfl

def Clause.withPolarity (clause : Clause) (negative : Bool) : Clause :=
  { clause with negative }

@[simp] theorem GroupedAction.formula_meaning (interpretation : Interpretation)
    (action : GroupedAction) : action.formula.meaning interpretation = action.denotation interpretation := by
  cases expression : action.actionExpression? with
  | some expression =>
      simp [GroupedAction.formula, expression, GroupedAction.denotation,
        ActionExpression.denotation_eq_formula]
  | none =>
      simp [GroupedAction.formula, expression, GroupedAction.denotation, Formula.meaning]

theorem Clause.formula_withPolarity (clause : Clause) :
    (clause.withPolarity true).formula = Formula.negate (clause.withPolarity false).formula := by
  cases clause with
  | mk subject operator negative phase time result complement =>
      cases result <;> rfl

theorem Formula.grouped_simple_meaning (interpretation : Interpretation)
    (action : GroupedAction) (simple : SimpleAction)
    (lowered : action.simpleAction? = some simple) :
    (Formula.grouped action).meaning interpretation = simple.meaning interpretation := by
  change action.denotation interpretation = simple.meaning interpretation
  rw [GroupedAction.denotation_uses_simple interpretation action simple lowered]
  exact SimpleAction.denotation_eq_meaning interpretation simple

theorem SimpleAction.formula_meaning_expands (interpretation : Interpretation)
    (action : SimpleAction) :
    action.meaning interpretation =
      (let lexical := interpretation.simplePredicate action.subject action.verb (action.arguments.map Argument.semantic)
       let aspect := interpretation.aspect action.again action.continuing lexical
       let phased := interpretation.phase action.phase aspect
       let timed := interpretation.time action.time phased
       let resulted := if action.result then interpretation.result timed else timed
       if action.negative then ¬ resulted else resulted) := by
  cases action with
  | mk subject negative again phase verb time continuing result arguments =>
      cases result <;> cases negative <;>
        simp [SimpleAction.meaning, SimpleAction.formula, SimpleAction.coreFormula]

theorem SimpleAction.inner_negation_has_uniform_scope
    (interpretation : Interpretation) (action : SimpleAction) :
    (action.withPolarity true).meaning interpretation ↔
      ¬ (action.withPolarity false).meaning interpretation := by
  change Formula.meaning interpretation (action.withPolarity true).formula ↔
    ¬ Formula.meaning interpretation (action.withPolarity false).formula
  rw [SimpleAction.formula_withPolarity]
  rfl

private def parsedInnerNegativeAbility : SimpleAction :=
  ⟨.listener, true, false, .neutral, ⟨"ки", by decide⟩, .implicit, false, false, []⟩

private def parsedScopedAction : SimpleAction :=
  ⟨.listener, true, true, .starts, ⟨"ки", by decide⟩, .future, false, true, []⟩

private def parsedContinuingAction : SimpleAction :=
  ⟨.listener, false, false, .neutral, ⟨"ки", by decide⟩, .future, true, false, []⟩

private def nestedSharedAction : Preference.SharedAction :=
  ⟨⟨"а", ["ки", "на", "тэ", "о", "нум", "эт"]⟩, false, true⟩

private def nestedModalExample : Clause :=
  ⟨.listener, .ability, false, .neutral, .implicit, false,
    .action (actionExpectation .listener ["тэ", "ки", "на", "тэ", "о", "нум", "эт", "эт"]
      (by decide))⟩

private def readModalComplementFormula (words : List String) : Option Formula :=
  (parse words).map fun clause => clause.complement.formulaAt clause.subject (explicitTime clause.time.resolved)

private def simpleActionFormula (subject : Person) (verb : KnownVerb)
    (negative : Bool := false) (time : Time := .present)
    (again : Bool := false) (phase : Phase := .neutral)
    (continuing : Bool := false) (result : Bool := false) : Formula :=
  let lexical := Formula.predicate subject verb []
  let aspect := Formula.aspect again continuing lexical
  let phased := Formula.phase phase aspect
  let timed := Formula.time time phased
  let resulted := if result then Formula.result timed else timed
  if negative then Formula.negate resulted else resulted

private def modalActionClause (subject : Person) (operator : Operator)
    (negative : Bool := false) : Clause :=
  ⟨subject, operator, negative, .neutral, .implicit, false,
    .action (plainAction subject ⟨"ки", by decide⟩) ⟩

private def modalNegativeActionClause (subject : Person) (operator : Operator) : Clause :=
  ⟨subject, operator, false, .neutral, .implicit, false,
    .action (plainAction subject ⟨"ки", by decide⟩ true) ⟩

private def modalNounClause (subject : Person) : Clause :=
  ⟨subject, .desire, false, .neutral, .implicit, false,
    .noun ⟨[], ⟨"ил", .singular⟩⟩⟩

private def embeddedModalClause (subject : Person) (operator : Operator) (child : Clause) : Clause :=
  ⟨subject, operator, false, .neutral, .implicit, false,
    .action (.embedded child)⟩

private def nestedPermissionClause : Clause := modalActionClause .listener .permission

private def nestedAbilityClause : Clause :=
  embeddedModalClause .woman .ability nestedPermissionClause

private def nestedDesireClause : Clause :=
  embeddedModalClause .listener .desire nestedAbilityClause

private def nestedWantWaterClause : Clause :=
  embeddedModalClause .listener .desire (modalNounClause .woman)

private def nestedDesireWords : List String :=
  ["а", "ми", "тэ", "о", "лип", "тэ", "а", "тал", "ки", "эт", "эт"]

private def speakerWantsListenerCanGo : Clause :=
  embeddedModalClause .speaker .desire (modalActionClause .listener .ability)

private def modalPairWords (outer inner : Operator) : List String :=
  ["а", outer.word, "тэ", "о", inner.word, "ки", "эт"]

private def modalPairClause (outer inner : Operator) : Clause :=
  embeddedModalClause .listener outer (modalActionClause .woman inner)

private def timedModalPairClause : Clause :=
  { embeddedModalClause .listener .desire
      ({ modalActionClause .woman .ability with time := .future }) with time := .past }

private def timedModalPairWords : List String :=
  ["а", "ми", "ло", "тэ", "о", "лип", "лу", "ки", "эт"]

example : parse nestedDesireWords = some nestedDesireClause := by decide

example : (parse nestedDesireWords).map Clause.render = some nestedDesireWords := by decide

example : readModalComplementFormula nestedDesireWords = some nestedAbilityClause.formula := by decide

example : parse ["и", "ми", "тэ", "а", "лип", "ки", "эт"] =
    some speakerWantsListenerCanGo := by decide

example : parse ["и", "ми", "тэ", "а", "ли", "лип", "ки", "эт"] =
    some (embeddedModalClause .speaker .desire
      ((modalActionClause .listener .ability).withPolarity true)) := by decide

theorem every_modal_operator_pair_nests_with_a_typed_reading (outer inner : Operator) :
    parse (modalPairWords outer inner) = some (modalPairClause outer inner) := by
  cases outer <;> cases inner <;> decide

example : parse timedModalPairWords = some timedModalPairClause := by decide

example : parse ["а", "ли", "ми", "тэ", "о", "ли", "лип", "ки", "эт"] =
    some ((embeddedModalClause .listener .desire
      ((modalActionClause .woman .ability).withPolarity true)).withPolarity true) := by decide

example : parse ["а", "ми", "тэ", "о", "лип", "ли", "ки", "эт"] =
    some (embeddedModalClause .listener .desire
      (modalNegativeActionClause .woman .ability)) := by decide

example : parse ["а", "ми", "тэ", "о", "ми", "ил", "эт"] =
    some nestedWantWaterClause := by decide

private def flatConnectorWordsFor (connector : Logic.Connector) : List String :=
  ["а", "лип", "тэ", "ву", connector.word, "нум", "эт"]

private def flatConnectorFormulaFor (connector : Logic.Connector) : Formula :=
  Formula.coordinate connector (simpleActionFormula .listener ⟨"ву", by decide⟩)
    (FormulaList.cons (simpleActionFormula .listener ⟨"нум", by decide⟩) .nil)

private def flatScopedWords : List String :=
  ["а", "лип", "тэ", "ли", "ву", "ло", "на", "нум", "лу", "эт"]

private def flatScopedFormula : Formula :=
  Formula.coordinate .all (simpleActionFormula .listener ⟨"ву", by decide⟩ true .past)
    (FormulaList.cons (simpleActionFormula .listener ⟨"нум", by decide⟩ false .future) .nil)

private def flatExclusiveWords : List String :=
  ["а", "лип", "тэ", "ву", "эла", "нум", "эла", "пи", "эт"]

private def flatExclusiveFormula : Formula :=
  Formula.coordinate .one (simpleActionFormula .listener ⟨"ву", by decide⟩)
    (FormulaList.cons
      (simpleActionFormula .listener ⟨"нум", by decide⟩)
      (FormulaList.cons (simpleActionFormula .listener ⟨"пи", by decide⟩) .nil))

private def nestedConnectorWords : List String :=
  ["а", "лип", "тэ", "ву", "на", "тэ", "нум", "эу", "пи", "эт", "эт"]

private def nestedConnectorFormula : Formula :=
  Formula.coordinate .all (simpleActionFormula .listener ⟨"ву", by decide⟩)
    (FormulaList.cons
      (Formula.coordinate .any (simpleActionFormula .listener ⟨"нум", by decide⟩)
        (FormulaList.cons (simpleActionFormula .listener ⟨"пи", by decide⟩) .nil))
      .nil)

private def nestedConnectorWordsFor (outer inner : Logic.Connector) : List String :=
  ["а", "лип", "тэ", "ву", outer.word, "тэ", "нум", inner.word, "пи", "эт", "эт"]

private def nestedConnectorFormulaFor (outer inner : Logic.Connector) : Formula :=
  Formula.coordinate outer (simpleActionFormula .listener ⟨"ву", by decide⟩)
    (FormulaList.cons
      (Formula.coordinate inner (simpleActionFormula .listener ⟨"нум", by decide⟩)
        (FormulaList.cons (simpleActionFormula .listener ⟨"пи", by decide⟩) .nil))
      .nil)

private def nestedScopedWords : List String :=
  ["а", "лип", "тэ", "ли", "ву", "ло", "на", "тэ", "нум", "лу", "эу", "пи", "эт", "эт"]

private def nestedScopedFormula : Formula :=
  Formula.coordinate .all (simpleActionFormula .listener ⟨"ву", by decide⟩ true .past)
    (FormulaList.cons
      (Formula.coordinate .any (simpleActionFormula .listener ⟨"нум", by decide⟩ false .future)
        (FormulaList.cons (simpleActionFormula .listener ⟨"пи", by decide⟩) .nil))
      .nil)

private def nestedExclusiveWords : List String :=
  ["а", "лип", "тэ", "ву", "на", "тэ", "нум", "эла", "пи", "эла", "роки", "эт", "эт"]

private def nestedExclusiveFormula : Formula :=
  Formula.coordinate .all (simpleActionFormula .listener ⟨"ву", by decide⟩)
    (FormulaList.cons
      (Formula.coordinate .one (simpleActionFormula .listener ⟨"нум", by decide⟩)
        (FormulaList.cons
          (simpleActionFormula .listener ⟨"пи", by decide⟩)
          (FormulaList.cons (simpleActionFormula .listener ⟨"роки", by decide⟩) .nil)))
      .nil)

example : readSimpleAction .listener ⟨⟨"а", ["ли", "ки"]⟩, false, false⟩ =
    some parsedInnerNegativeAbility := by decide

example : readSimpleAction .listener
    ⟨⟨"а", ["ли", "ролу", "тиа", "ки", "лу", "ка"]⟩, false, false⟩ =
    some parsedScopedAction := by decide

example : readSimpleAction .listener ⟨⟨"а", ["ки", "лу", "ки"]⟩, false, false⟩ =
    some parsedContinuingAction := by decide

example : readSimpleAction .listener ⟨⟨"о", ["нум"]⟩, true, true⟩ = none := by decide

example : (readGroupedAction .listener nestedSharedAction).map GroupedAction.render =
    some ["тэ", "ки", "на", "тэ", "о", "нум", "эт", "эт"] := by decide

example : (readGroupedAction .listener ⟨⟨"о", ["нум"]⟩, true, true⟩).map
    GroupedAction.render = some ["тэ", "о", "нум", "эт"] := by decide

example : (readGroupedAction .listener ⟨⟨"о", ["нум"]⟩, true, true⟩).map
    GroupedAction.subject = some .woman := by decide

example : (readGroupedAction .listener ⟨⟨"о", ["нум"]⟩, true, true⟩).map
    (fun group => group.simpleAction?.map (·.subject)) = some (some .woman) := by decide

example : (readGroupedAction .listener ⟨⟨"о", ["нум"]⟩, true, true⟩).map
    (fun group => group.simpleAction?.map (·.verb.word)) = some (some "нум") := by decide

example : (readGroupedAction .listener nestedSharedAction).map
    (fun group => group.simpleAction?) = some none := by decide

private def readCoordinatedActions (words : List String) :
    Option (Logic.Connector × List SimpleAction) :=
  (parse words).bind fun clause =>
    match clause.complement with
    | .action (.grouped action) =>
        if action.simpleAction?.isSome then none else action.coordinatedActions?
    | _ => none

private def readCoordinatedVerbWords (words : List String) :
    Option (Logic.Connector × List String) :=
  (readCoordinatedActions words).map fun (connector, actions) =>
    (connector, actions.map (fun simple => simple.verb.word))

theorem every_connector_lowers_modal_action_chains (connector : Logic.Connector) :
    readCoordinatedVerbWords
      ["а", "ми", "тэ", "а", "ву", connector.word, "нум", "эт"] =
        some (connector, ["ву", "нум"]) := by
  cases connector <;> decide

example : readCoordinatedVerbWords
    ["а", "ми", "тэ", "а", "ву", "на", "нум", "эу", "пи", "эт"] = none := by decide

example : (readCoordinatedActions
    ["а", "ми", "тэ", "а", "ли", "ву", "ло", "на", "нум", "лу", "эт"]).map
      (fun (connector, actions) =>
        (connector, actions.map (fun action => (action.negative, action.time)))) =
    some (.all, [(true, .past), (false, .future)]) := by decide

example : parse ["а", "лип", "тэ", "ки", "на", "тэ", "о", "нум", "эт", "эт"] =
    some nestedModalExample := by decide

example : readModalComplementFormula nestedConnectorWords = some nestedConnectorFormula := by decide

theorem every_pair_of_modal_connectors_keeps_its_scope (outer inner : Logic.Connector) :
    readModalComplementFormula (nestedConnectorWordsFor outer inner) =
      some (nestedConnectorFormulaFor outer inner) := by
  cases outer <;> cases inner <;> decide

theorem every_flat_modal_connector_lowers_to_formula (connector : Logic.Connector) :
    readModalComplementFormula (flatConnectorWordsFor connector) =
      some (flatConnectorFormulaFor connector) := by
  cases connector <;> decide

example : readModalComplementFormula flatScopedWords = some flatScopedFormula := by decide

example : readModalComplementFormula flatExclusiveWords = some flatExclusiveFormula := by decide

example : readModalComplementFormula nestedScopedWords = some nestedScopedFormula := by decide

example : readModalComplementFormula nestedExclusiveWords = some nestedExclusiveFormula := by decide

def Complement.meaning (interpretation : Interpretation) (subject : Person) (fallback : Time)
    {operator : Operator} (complement : Complement operator) : Prop := by
  cases complement with
  | noun word => exact interpretation.noun subject word
  | action action =>
    cases action with
    | simple simple => exact SimpleAction.meaning interpretation (simple.atTime fallback)
    | grouped grouped =>
      exact match grouped.actionExpression? with
        | some expression => (expression.atTime fallback).denotation interpretation
        | none => interpretation.groupedAction grouped
    | embedded child => exact child.formula.meaning interpretation

def Clause.meaning (interpretation : Interpretation) (clause : Clause) : Prop :=
  clause.formula.meaning interpretation

theorem Clause.formula_meaning_expands (interpretation : Interpretation) (clause : Clause) :
    clause.meaning interpretation =
      (let complement := clause.complement.meaning interpretation clause.subject (explicitTime clause.time.resolved)
       let modal := interpretation.modal clause.operator clause.subject complement
       let phased := interpretation.phase clause.phase modal
       let timed := interpretation.time (explicitTime clause.time.resolved) phased
       let resulted := if clause.result then interpretation.result timed else timed
       if clause.negative then ¬ resulted else resulted) := by
  cases clause with
  | mk subject operator negative phase time result complement =>
      cases complement with
      | noun phrase =>
          cases result <;> cases negative <;>
            simp [Clause.meaning, Clause.formula, modalCore,
              Complement.meaning, Complement.formulaAt]
      | action reading =>
          cases reading with
          | simple action =>
              cases result <;> cases negative <;>
                simp [Clause.meaning, Clause.formula, modalCore,
                  Complement.meaning, Complement.formulaAt, ActionComplement.formulaAt,
                  SimpleAction.meaning]
          | grouped action =>
              cases lower : action.actionExpression? <;>
                cases result <;> cases negative <;>
                  simp [Clause.meaning, Clause.formula, modalCore, lower, GroupedAction.denotation,
                    Complement.meaning, Complement.formulaAt, ActionComplement.formulaAt,
                    ActionExpression.denotation_eq_formula]
          | embedded child =>
              cases result <;> cases negative <;>
                simp [Clause.meaning, Clause.formula, modalCore,
                  Complement.meaning, Complement.formulaAt, ActionComplement.formulaAt]

theorem outer_negation_has_uniform_scope (interpretation : Interpretation) (clause : Clause) :
    (clause.withPolarity true).meaning interpretation ↔
      ¬ (clause.withPolarity false).meaning interpretation := by
  change Formula.meaning interpretation (clause.withPolarity true).formula ↔
    ¬ Formula.meaning interpretation (clause.withPolarity false).formula
  rw [Clause.formula_withPolarity]
  rfl

private def polarityWitness : Interpretation where
  noun := fun _ _ => True
  groupedAction := fun _ => True
  simplePredicate := fun _ _ _ => True
  aspect := fun _ _ proposition => proposition
  modal := fun _ _ proposition => proposition
  phase := fun _ proposition => proposition
  time := fun _ proposition => proposition
  result := fun proposition => proposition

private def parsedPositiveAbility : SimpleAction :=
  ⟨.listener, false, false, .neutral, ⟨"ки", by decide⟩, .implicit, false, false, []⟩

private def parsedInnerNegativeClause : Clause :=
  ⟨.listener, .ability, false, .neutral, .implicit, false,
    .action (.simple parsedInnerNegativeAbility)⟩

private def parsedScopedClause : Clause :=
  ⟨.listener, .ability, false, .neutral, .implicit, false,
    .action (.simple parsedScopedAction)⟩

example : SimpleAction.meaning polarityWitness parsedPositiveAbility := by
  change True
  trivial

example : ¬ SimpleAction.meaning polarityWitness parsedInnerNegativeAbility := by
  simp [SimpleAction.meaning, SimpleAction.formula, SimpleAction.coreFormula,
    Formula.meaning, polarityWitness, parsedInnerNegativeAbility]

example : parse ["а", "лип", "ли", "ки"] = some parsedInnerNegativeClause := by decide

example : parse ["а", "лип", "ли", "ролу", "тиа", "ки", "лу", "ка"] =
    some parsedScopedClause := by decide

example : ¬ Clause.meaning polarityWitness parsedInnerNegativeClause := by
  simp [Clause.meaning, Clause.formula, modalCore, Complement.formulaAt,
    ActionComplement.formulaAt, SimpleAction.formula, SimpleAction.coreFormula, Formula.meaning,
    parsedInnerNegativeClause, parsedInnerNegativeAbility, SimpleAction.atTime, polarityWitness]

example : parse ["у", "ми", "ил"] =
    some ⟨.man, .desire, false, .neutral, .implicit, false,
      .noun ⟨[], ⟨"ил", .singular⟩⟩⟩ := by decide

example : parse ["а", "ми", "ви", "там"] =
    some ⟨.listener, .desire, false, .neutral, .implicit, false,
      .noun ⟨[⟨"ви", none, []⟩], ⟨"там", .singular⟩⟩⟩ := by decide

example : parse ["а", "ми", "тамам"] =
    some ⟨.listener, .desire, false, .neutral, .implicit, false,
      .noun ⟨[], ⟨"там", .plural⟩⟩⟩ := by decide

example : parse ["о", "лип", "нум"] = some ⟨.woman, .ability, false, .neutral, .implicit, false,
    .action (plainAction .woman ⟨"нум", by decide⟩)⟩ := by decide

example : parse ["а", "тал", "ки"] = some ⟨.listener, .permission, false, .neutral, .implicit, false,
    .action (plainAction .listener ⟨"ки", by decide⟩)⟩ := by decide

example : parse ["а", "тил", "ки"] = some ⟨.listener, .obligation, false, .neutral, .implicit, false,
    .action (plainAction .listener ⟨"ки", by decide⟩)⟩ := by decide

example : parse ["а", "мэру", "ки"] = some ⟨.listener, .attempt, false, .neutral, .implicit, false,
    .action (plainAction .listener ⟨"ки", by decide⟩)⟩ := by decide

example : parse ["а", "ми", "ил"] = some ⟨.listener, .desire, false, .neutral, .implicit, false,
    .noun ⟨[], ⟨"ил", .singular⟩⟩⟩ := by decide

example : parse ["а", "лип", "ил"] = none := by decide
example : parse ["а", "тал", "ил"] = none := by decide
example : parse ["а", "тил", "ил"] = none := by decide
example : parse ["а", "мэру", "ил"] = none := by decide

example : parse ["а", "ли", "тиа", "тил", "лу", "ка", "ки"] = some ⟨.listener,
    .obligation, true, .starts, .future, true, .action (plainAction .listener ⟨"ки", by decide⟩)⟩ := by decide

example : parse ["а", "ми", "тэ", "о", "нум", "эт"] =
    some ⟨.listener, .desire, false, .neutral, .implicit, false,
      .action (actionExpectation .listener ["тэ", "о", "нум", "эт"] (by decide))⟩ := by decide

example : parse ["а", "ми", "тэ", "а", "ву", "на", "нум", "эт"] =
    some ⟨.listener, .desire, false, .neutral, .implicit, false,
      .action (actionExpectation .listener ["тэ", "а", "ву", "на", "нум", "эт"] (by decide))⟩ := by decide

example : parse ["а", "ми", "тэ", "ву", "на", "нум", "эт"] =
    some ⟨.listener, .desire, false, .neutral, .implicit, false,
      .action (actionExpectation .listener ["тэ", "ву", "на", "нум", "эт"] (by decide))⟩ := by decide

example : parse ["а", "тэ", "ми", "эт", "тил", "лу", "ка", "ки"] = none := by decide

example : (parsedPositiveAbility.withPolarity true).render = ["ли", "ки"] := by decide
example : (parsedInnerNegativeAbility.withPolarity false).render = ["ки"] := by decide
example : parsedContinuingAction.render = ["ки", "лу", "ки"] := by decide
example : parsedScopedAction.render = ["ли", "ролу", "тиа", "ки", "лу", "ка"] := by decide

theorem modal_pair_roundtrip (outer inner : Operator) :
    (modalPairClause outer inner).canonical? = some (modalPairWords outer inner) := by
  cases outer <;> cases inner <;> decide

example : (embeddedModalClause .speaker .desire
    ((modalActionClause .listener .ability).withPolarity true)).canonical? =
    some ["и", "ми", "тэ", "а", "ли", "лип", "ки", "эт"] := by decide

example : (Clause.mk .listener .ability false .neutral .implicit false
    (.action (plainAction .woman ⟨"ки", by decide⟩))).canonical? = none := by decide

theorem object_marker_preserves_formula (a : SimpleAction) (value : Participant)
    (tail : List Argument) :
    ({ a with arguments := .object value true :: tail } : SimpleAction).formula =
    ({ a with arguments := .object value false :: tail } : SimpleAction).formula := rfl

def outerNegativeExample (operator : Operator) : Clause :=
  ⟨.listener, operator, true, .neutral, .implicit, false,
    .action (plainAction .listener ⟨"ки", by decide⟩)⟩

def innerNegativeExample (operator : Operator) : Clause :=
  ⟨.listener, operator, false, .neutral, .implicit, false,
    .action (plainAction .listener ⟨"ки", by decide⟩ true)⟩

def positiveActionExample (operator : Operator) : Clause :=
  ⟨.listener, operator, false, .neutral, .implicit, false,
    .action (plainAction .listener ⟨"ки", by decide⟩)⟩

/-- Each operator accepts both negative scopes, and their successful ASTs differ. -/
theorem all_operators_distinguish_negation_scope (operator : Operator) :
    parse ["а", "ли", operator.word, "ки"] = some (outerNegativeExample operator) ∧
      parse ["а", operator.word, "ли", "ки"] = some (innerNegativeExample operator) := by
  cases operator <;> decide

theorem repeated_outer_negation_cancels_for_all_operators (operator : Operator) :
    parse ["а", "ли", "ли", operator.word, "ки"] = some (positiveActionExample operator) := by
  cases operator <;> decide

example : parse ["а", "ми", "ла"] = none := by decide

private def timedDrink (time : Time) : Formula :=
  .time .past (.phase .neutral (.modal .desire .speaker
    (simpleActionFormula .speaker ⟨"нум", by decide⟩ false time)))

example : (parse ["и", "ми", "ло", "нум"]).map Clause.formula = some (timedDrink .past) := by decide
example : (parse ["и", "ми", "ло", "тэ", "и", "нум", "эт"]).map Clause.formula =
    some (timedDrink .present) := by decide
example : (parse ["и", "ми", "ло", "нум", "лэ"]).map Clause.formula =
    some (timedDrink .present) := by decide

theorem independent_time_differs_from_inherited : timedDrink .past ≠ timedDrink .present := by decide

example : (parse ["а", "ми", "ри", "ин", "тив"]).map Clause.render =
    some ["а", "ми", "ри", "ин", "тив"] := by decide +kernel
example : (parse ["а", "ми", "пи", "ас", "и", "эн", "там"]).map Clause.render =
    some ["а", "ми", "пи", "ас", "и", "эн", "там"] := by decide +kernel

end Laiu.Modality
