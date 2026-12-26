import Laiu.Modality
import Laiu.Repetitions

/-! EXPR · Эксперимент. Одно зависимое действие и не более одного продолжения.
    «киран» остаётся локальной пробой PUD. Вопрос и условие снаружи ядра. -/
namespace Laiu.RepeatScopeTrial

open Syntax (Person Time readPerson readClearPerson)
open Modality (Operator readOperator)

inductive Action where
  | walk | speak | work
  deriving DecidableEq, Repr

def Action.word : Action → String
  | .walk => "ки"
  | .speak => "мит"
  | .work => "киран"

def readAction : String → Option Action
  | "ки" => some .walk
  | "мит" => some .speak
  | "киран" => some .work
  | _ => none

inductive Scope where
  | plain | modal | action
  deriving DecidableEq, Repr

structure Frame where
  who : Person
  op : Operator
  time : Time
  act : Action
  scope : Scope
  deriving DecidableEq, Repr

def body (op : Operator) (time : Time) (act : Action) (scope : Scope) : List String :=
  time.words ++ match scope with
    | .plain => [act.word]
    | .modal => [op.word, act.word]
    | .action => [act.word, act.word]

def Frame.render (f : Frame) (clear := false) : List String :=
  (if clear then f.who.clearWord else f.who.word) :: f.op.word :: body f.op f.time f.act f.scope

def readBody (op : Operator) (words : List String) : Option (Time × Action × Scope) := do
  let (time, outer, rest) := Repetitions.splitContinuation op.word words
  match rest with
  | [verb] => return (time, ← readAction verb, if outer then .modal else .plain)
  | [verb, copy] =>
    guard (!outer && verb == copy)
    return (time, ← readAction verb, .action)
  | _ => none

def parse : List String → Option Frame
  | who :: verb :: rest => do
    let subject ← readPerson who <|> readClearPerson who
    let op ← readOperator verb
    let (time, act, scope) ← readBody op rest
    return ⟨subject, op, time, act, scope⟩
  | _ => none

private theorem read_subject (p : Person) (clear : Bool) :
    let w := if clear then p.clearWord else p.word
    (readPerson w <|> readClearPerson w) = some p := by
  cases clear <;> cases p <;> decide

private theorem read_body (op : Operator) (time : Time) (act : Action) (s : Scope) :
    readBody op (body op time act s) = some (time, act, s) := by
  cases s <;> cases time <;> cases op <;> cases act <;> decide

theorem parse_render (f : Frame) (clear : Bool) :
    parse (f.render clear) = some f := by
  rcases f with ⟨p, op, time, act, s⟩
  simp [Frame.render, parse, read_subject, Modality.read_operator_word, read_body]

theorem unambiguous (a b : Frame) (ac bc : Bool) (same : a.render ac = b.render bc) :
    a = b := by
  have eq := congrArg parse same
  simpa only [parse_render, Option.some.injEq] using eq

/-- Each model supplies possible histories and an interpretation of the mode.
The last argument chooses the preceding (false) or reference (true) interval.
The two evaluations of the mode need not select the same history. -/
structure Model where
  holds : Person → Action → Time → Nat → Bool → Prop
  mode : Person → Operator → Time → (Nat → Bool → Prop) → Bool → Prop

def ongoing (p : Bool → Prop) : Bool → Prop :=
  fun i => p false ∧ p i

def meaning (m : Model) (f : Frame) : Prop :=
  let event := m.holds f.who f.act f.time
  let modal := m.mode f.who f.op f.time
  match f.scope with
  | .plain => modal event true
  | .modal => ongoing (modal event) true
  | .action => modal (fun history => ongoing (event history)) true

def reports (m : Model) (words : List String) : Prop :=
  ∃ f, parse words = some f ∧ meaning m f

theorem reports_render (f : Frame) (clear : Bool) (m : Model) :
    reports m (f.render clear) ↔ meaning m f := by simp [reports, parse_render]

/-- At the future reference, compliance is tested on one permitted course of action.
The duty can be new even if the walk has started, and conversely. No assertion
about actual compliance follows. -/
private def exampleModel (priorDuty started didWalk : Bool) : Model where
  -- History 0 was prescribed earlier. History 1 must respect the past.
  -- History 2 records what happened, whether or not the order was obeyed.
  holds _ _ _ h i := if h = 0 then True else
    if i then h = 1 ∨ didWalk = true else started = true
  mode _ op _ p i :=
    op = .obligation ∧ (i = true ∨ priorDuty = true) ∧ p (if i then 1 else 0) i

def stillRequired := ["и", "тил", "лу", "тил", "ки"]
def requiredToContinue := ["и", "тил", "лу", "ки", "ки"]

theorem prior_duty (d a done : Bool) :
    reports (exampleModel d a done) stillRequired ↔ d = true := by
  have parsed : parse stillRequired =
      some ⟨.speaker, .obligation, .future, .walk, .modal⟩ := by decide
  simp [reports, parsed, meaning, ongoing, exampleModel]

theorem prior_action (d a done : Bool) :
    reports (exampleModel d a done) requiredToContinue ↔ a = true := by
  have parsed : parse requiredToContinue =
      some ⟨.speaker, .obligation, .future, .walk, .action⟩ := by decide
  simp [reports, parsed, meaning, ongoing, exampleModel]

def actualWalk (m : Model) := m.holds .speaker .walk .future 2 true

theorem execution_independent (d a done : Bool) :
    ∃ m : Model, (reports m stillRequired ↔ d = true) ∧
      (reports m requiredToContinue ↔ a = true) ∧ (actualWalk m ↔ done = true) := by
  refine ⟨exampleModel d a done, prior_duty d a done, prior_action d a done, ?_⟩
  simp [actualWalk, exampleModel]

def toLine (words : List String) : String :=
  match parse words with
  | none => "-"
  | some f =>
    let scope := match f.scope with
      | .plain => "plain"
      | .modal => "modal"
      | .action => "action"
    String.intercalate " " [f.who.word, f.op.word, f.time.words.headD "_", f.act.word, scope]

example : parse ["и","тил","тил","лу","киран"] = none := by decide
example : parse ["и","тил","лу","тил","киран"] =
    some ⟨.speaker,.obligation,.future,.work,.modal⟩ := by decide
example : parse ["и","тил","лу","тил","ки","ки"] = none := by decide
example : parse ["и","ми","ми"] = none := by decide

end Laiu.RepeatScopeTrial
