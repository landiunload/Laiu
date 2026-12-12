import Laiu.Preference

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
  arguments : List String
  /-- Canonical source form retained solely for lossless rendering. -/
  surface : Preference.SharedAction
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
      some ⟨subject, negative, again, phase, ⟨verb, known⟩, time, continuing,
        result, arguments, reading⟩
    else none

private def renderSharedAction (reading : Preference.SharedAction) : List String :=
  let body := if reading.subjectWritten then reading.action.words else reading.action.rest
  if reading.framed then ["тэ"] ++ body ++ ["эт"] else body

def SimpleAction.render (action : SimpleAction) : List String :=
  renderSharedAction action.surface

structure GroupedAction where
  subject : Person
  source : Preference.SharedAction
  frames : Frames.Segment
  deriving DecidableEq, Repr

def GroupedAction.render (action : GroupedAction) : List String :=
  let body := if action.source.subjectWritten then
    action.source.action.first :: Frames.render action.frames
  else Frames.render action.frames
  if action.source.framed then ["тэ"] ++ body ++ ["эт"] else body

theorem GroupedAction.render_matches_source (action : GroupedAction)
    (framesRead : Frames.parse action.source.action.rest = some action.frames) :
    action.render = renderSharedAction action.source := by
  simp [GroupedAction.render, renderSharedAction, Preference.Action.words,
    Frames.render_parse framesRead]

private def readGroupedAction (controller : Person) (reading : Preference.SharedAction) :
    Option GroupedAction :=
  if !reading.framed && !reading.subjectWritten then none else
  let subject := if reading.subjectWritten then
      readPerson (Pronouns.normalizeWord reading.action.first)
    else some controller
  match subject with
  | none => none
  | some subject =>
    match Frames.parse reading.action.rest with
    | none => none
    | some frames => some ⟨subject, reading, frames⟩

theorem simple_and_grouped_readings_are_disjoint (subject : Person)
    (reading : Preference.SharedAction) :
    (readSimpleAction subject reading).isSome → readGroupedAction subject reading = none := by
  by_cases framed : reading.framed
  · simp [readSimpleAction, framed]
  · by_cases subjectWritten : reading.subjectWritten
    · simp [readSimpleAction, framed, subjectWritten]
    · simp [readGroupedAction, framed, subjectWritten]

inductive ActionComplement where
  | simple (action : SimpleAction)
  | grouped (action : GroupedAction)
  deriving DecidableEq, Repr

def ActionComplement.render : ActionComplement → List String
  | .simple action => action.render
  | .grouped action => action.render

/-! Parse a modal complement into one disjoint typed action shape. -/
def readAction (subject : Person) (words : List String) :
    Option ActionComplement := do
  let reading ← Preference.readSharedAction subject words
  match readSimpleAction subject reading with
  | some action => some (.simple action)
  | none => (readGroupedAction subject reading).map .grouped

/-! A test expectation can only be built after separately witnessing parser success. -/
private def actionExpectation (subject : Person) (words : List String)
    (accepted : (readAction subject words).isSome = true) : ActionComplement :=
  (readAction subject words).get accepted

private def plainAction (subject : Person) (verb : KnownVerb) (negative : Bool := false) :
    ActionComplement :=
  .simple ⟨subject, negative, false, .neutral, verb, .implicit, false, false, [],
    ⟨⟨subject.word, (if negative then ["ли"] else []) ++ [verb.word]⟩, false, false⟩⟩

inductive Complement : Operator → Type where
  | noun (phrase : Morphology.NounPhrase) : Complement .desire
  | action {operator : Operator} (reading : ActionComplement) : Complement operator
  deriving DecidableEq, Repr

def Complement.words {operator : Operator} (complement : Complement operator) : List String :=
  match complement with
  | Complement.noun phrase => phrase.words
  | Complement.action reading => reading.render

structure Clause where
  subject : Person
  operator : Operator
  negative : Bool
  phase : Phase
  time : Time
  result : Bool
  complement : Complement operator
  deriving DecidableEq, Repr

def Clause.render (clause : Clause) : List String :=
  [clause.subject.word] ++ (if clause.negative then ["ли"] else []) ++ clause.phase.words ++
    [clause.operator.word] ++ clause.time.words ++ (if clause.result then ["ка"] else []) ++
    clause.complement.words

private def readComplement (operator : Operator) (subject : Person) (words : List String) :
    Option (Complement operator) :=
  let action := readAction subject words
  match operator with
  | .desire =>
    let noun := Morphology.readNounPhrase words
    match noun, action with
    | some phrase, none => some (.noun phrase)
    | none, some reading => some (.action reading)
    | _, _ => none
  | .ability => action.map Complement.action
  | .permission => action.map Complement.action
  | .obligation => action.map Complement.action
  | .attempt => action.map Complement.action

def parse (words : List String) : Option Clause := do
  let subjectWord :: tail := words | none
  let subject ← readPerson (Pronouns.normalizeWord subjectWord)
  let (negative, tail) := takeNegation tail
  let (phase, tail) := takePhase tail
  let operatorWord :: tail := tail | none
  let operator ← readOperator operatorWord
  let (time, tail) := takeTime tail
  let (result, tail) := takeFlag "ка" tail
  let complement ← readComplement operator subject tail
  return ⟨subject, operator, negative, phase, time, result, complement⟩

/-- Denotations for simple and grouped actions. Simple-action negation and the order of aspect,
    phase, time, result, and modal scope are fixed here; the model supplies lexical and modal meanings. -/
structure Interpretation where
  noun : Person → Morphology.NounPhrase → Prop
  groupedAction : GroupedAction → Prop
  simplePredicate : Person → KnownVerb → List String → Prop
  /-- Semantic operators are supplied by a model; the two flags remain typed inputs. -/
  aspect : Bool → Bool → Prop → Prop
  modal : Operator → Person → Prop → Prop
  phase : Phase → Prop → Prop
  time : Time → Prop → Prop
  result : Prop → Prop

def SimpleAction.meaning (interpretation : Interpretation) (action : SimpleAction) : Prop :=
  let lexical := interpretation.simplePredicate action.subject action.verb action.arguments
  let aspect := interpretation.aspect action.again action.continuing lexical
  let phased := interpretation.phase action.phase aspect
  let timed := interpretation.time action.time phased
  let resulted := if action.result then interpretation.result timed else timed
  if action.negative then ¬ resulted else resulted

theorem SimpleAction.inner_negation_has_uniform_scope
    (interpretation : Interpretation) (action : SimpleAction) :
    (action.withPolarity true).meaning interpretation ↔
      ¬ (action.withPolarity false).meaning interpretation := by
  cases action with
  | mk subject negative again phase verb time continuing result arguments surface =>
    cases negative <;> cases result <;>
      simp [SimpleAction.meaning, SimpleAction.withPolarity]

private def parsedInnerNegativeAbility : SimpleAction :=
  ⟨.listener, true, false, .neutral, ⟨"ки", by decide⟩, .implicit, false, false, [],
    ⟨⟨"а", ["ли", "ки"]⟩, false, false⟩⟩

private def parsedScopedAction : SimpleAction :=
  ⟨.listener, true, true, .starts, ⟨"ки", by decide⟩, .future, false, true, [],
    ⟨⟨"а", ["ли", "ролу", "тиа", "ки", "лу", "ка"]⟩, false, false⟩⟩

private def parsedContinuingAction : SimpleAction :=
  ⟨.listener, false, false, .neutral, ⟨"ки", by decide⟩, .future, true, false, [],
    ⟨⟨"а", ["ки", "лу", "ки"]⟩, false, false⟩⟩

private def nestedSharedAction : Preference.SharedAction :=
  ⟨⟨"а", ["ки", "на", "тэ", "о", "нум", "эт"]⟩, false, true⟩

private def nestedModalExample : Clause :=
  ⟨.listener, .ability, false, .neutral, .implicit, false,
    .action (actionExpectation .listener ["тэ", "ки", "на", "тэ", "о", "нум", "эт", "эт"]
      (by decide))⟩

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

example : parse ["а", "лип", "тэ", "ки", "на", "тэ", "о", "нум", "эт", "эт"] =
    some nestedModalExample := by decide

def Complement.meaning (interpretation : Interpretation) (subject : Person)
    {operator : Operator} (complement : Complement operator) : Prop := by
  cases complement with
  | noun word => exact interpretation.noun subject word
  | action action =>
    cases action with
    | simple simple => exact SimpleAction.meaning interpretation simple
    | grouped grouped => exact interpretation.groupedAction grouped

def Clause.meaning (interpretation : Interpretation) (clause : Clause) : Prop :=
  let complement := clause.complement.meaning interpretation clause.subject
  let modal := interpretation.modal clause.operator clause.subject complement
  let phased := interpretation.phase clause.phase modal
  let timed := interpretation.time clause.time phased
  let resulted := if clause.result then interpretation.result timed else timed
  if clause.negative then ¬ resulted else resulted

def Clause.withPolarity (clause : Clause) (negative : Bool) : Clause :=
  { clause with negative }

theorem outer_negation_has_uniform_scope (interpretation : Interpretation) (clause : Clause) :
    (clause.withPolarity true).meaning interpretation ↔
      ¬ (clause.withPolarity false).meaning interpretation := by
  cases clause with
  | mk subject operator negative phase time result complement =>
    cases negative <;> cases result <;>
      simp [Clause.meaning, Clause.withPolarity]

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
  ⟨.listener, false, false, .neutral, ⟨"ки", by decide⟩, .implicit, false, false, [],
    ⟨⟨"а", ["ки"]⟩, false, false⟩⟩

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
  simp [SimpleAction.meaning, polarityWitness, parsedInnerNegativeAbility]

example : parse ["а", "лип", "ли", "ки"] = some parsedInnerNegativeClause := by decide

example : parse ["а", "лип", "ли", "ролу", "тиа", "ки", "лу", "ка"] =
    some parsedScopedClause := by decide

example : ¬ Clause.meaning polarityWitness parsedInnerNegativeClause := by
  simp [Clause.meaning, Complement.meaning, SimpleAction.meaning,
    parsedInnerNegativeClause, parsedInnerNegativeAbility, polarityWitness]

example : parse ["у", "ми", "ил"] =
    some ⟨.man, .desire, false, .neutral, .implicit, false,
      .noun ⟨[], ⟨"ил", .singular⟩⟩⟩ := by decide

example : parse ["а", "ми", "ви", "там"] =
    some ⟨.listener, .desire, false, .neutral, .implicit, false,
      .noun ⟨["ви"], ⟨"там", .singular⟩⟩⟩ := by decide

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

end Laiu.Modality
