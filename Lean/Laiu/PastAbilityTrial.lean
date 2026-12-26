import Laiu.EmotionalContent
import Laiu.WorldSemantics

/-! PUD 751 · эксперимент на обычных глаголах с одним именным объектом.
    Один согласованный прошлый период. Зависимое действие может наследовать
    его или называть явно. Внешнее «ка» за пределами опыта. -/
namespace Laiu.PastAbilityTrial

open Modality Syntax
open WorldSemantics (formulaMeaningAt)

abbrev Words := List String

/-- Require agreement of the two readers on the entire modal clause. -/
def source (ws : Words) : Option Formula :=
  match Modality.parse ws, EmotionalContent.parse ws with
  | none, some (.simple a) => some a.formula
  | some c, some (.modal d) => if c = d then some c.formula else none
  | _, _ => none

structure Task where
  who : Person
  verb : KnownVerb
  item : Morphology.NounPhrase
  deriving DecidableEq, Repr

def Task.arguments (t : Task) : List Argument := [.object (.nominal t.item) false]

inductive Mode where
  | actual | able | unable
  deriving DecidableEq, Repr

structure Reading where
  task : Task
  mode : Mode
  negative : Bool
  completed : Bool
  deriving DecidableEq, Repr

def Reading.formula (r : Reading) : Formula :=
  let event := Formula.time .past (.phase .neutral (.aspect false false
    (.predicate r.task.who r.task.verb r.task.arguments)))
  let event := if r.completed then Formula.result event else event
  let body := if r.negative then Formula.negate event else event
  let possible := Formula.time .past (.phase .neutral (.modal .ability r.task.who body))
  match r.mode with
  | .actual => body
  | .able => possible
  | .unable => .negate possible

private def project (f : Formula) : Option Reading := do
  let (mode, body) := match f with
    | .time .past (.phase .neutral (.modal .ability _ body)) => (Mode.able,body)
    | .negate (.time .past (.phase .neutral (.modal .ability _ body))) => (.unable,body)
    | _ => (.actual,f)
  let (negative, body) := match body with
    | .negate scope => (true,scope)
    | _ => (false,body)
  let (completed, event) := match body with
    | .result scope => (true,scope)
    | _ => (false,body)
  let .time .past (.phase .neutral (.aspect false false
    (.predicate who verb [.object (.nominal item) false]))) := event | none
  return ⟨⟨who,verb,item⟩,mode,negative,completed⟩

def read (ws : Words) : Option Reading := do
  let f ← source ws
  let r ← project f
  if r.formula = f then some r else none

theorem parsed {ws r} (ok : read ws = some r) : source ws = some r.formula := by
  obtain ⟨f, src, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i same
    obtain rfl := Option.some.inj ok
    rw [same,src]
  · contradiction

/-- A completed event includes the activity. Its absence and an unfinished
    activity differ. Possible histories are supplied separately from actuality. -/
inductive Stage where
  | absent | unfinished | finished
  deriving DecidableEq, Repr

def model (task : Task) (accessible : List Stage) : WorldSemantics.Interpretation where
  World := Stage
  noun _ _ _ := False
  groupedAction _ _ := False
  simplePredicate p v args w :=
    p = task.who ∧ v = task.verb ∧ args = task.arguments ∧ w ≠ .absent
  aspect again continuing f w := again = false ∧ continuing = false ∧ f w
  phase phase f w := phase = .neutral ∧ f w
  time time f w := time = .past ∧ f w
  result f w := w = .finished ∧ f w
  modal op p f _ := op = .ability ∧ p = task.who ∧ ∃ w ∈ accessible, f w

def event (negative completed : Bool) (w : Stage) : Bool :=
  let happens := w != .absent
  let body := if completed then w == .finished && happens else happens
  if negative then !body else body

def evaluate (mode : Mode) (negative completed : Bool) (accessible : List Stage) (actual : Stage) : Bool :=
  let holds := event negative completed
  match mode with
  | .actual => holds actual
  | .able => accessible.any holds
  | .unable => !accessible.any holds

def Reading.evaluate (r : Reading) := PastAbilityTrial.evaluate r.mode r.negative r.completed

/-- Executable assessment agrees with the formula built by the stock readers.
    One and the same model evaluates all readings of a fixed task. -/
theorem meaning {ws r} (ok : read ws = some r) (accessible : List Stage) (actual : Stage) :
    (∃ f, source ws = some f ∧ formulaMeaningAt (model r.task accessible) f actual) ↔
      r.evaluate accessible actual = true := by
  rw [parsed ok]
  rcases r with ⟨task,mode,negative,completed⟩
  cases mode <;> cases negative <;> cases completed <;>
    simp [Reading.evaluate, evaluate, event, Reading.formula, formulaMeaningAt, model] <;> grind

def check (ws : Words) (accessible : List Stage) (actual : Stage) : Option Bool :=
  (read ws).map (·.evaluate accessible actual)

def couldBuild := ["и","лип","ло","ко","там"]
def couldFinish := ["и","лип","ло","ко","ка","там"]
def finished := ["и","ко","ло","ка","там"]

/-- Keep the same set of alternatives, including actuality, in all three
    witnesses. Only the fact of completion depends on which one occurred. -/
theorem ability_leaves_outcome_open (actual : Stage) :
    check couldFinish [.absent,.unfinished,.finished] actual = some true ∧
    (check finished [.absent,.unfinished,.finished] actual = some true ↔ actual = .finished) := by
  cases actual <;> decide

example : check couldBuild [.unfinished] .unfinished = some true ∧
    check couldFinish [.unfinished] .unfinished = some false ∧
    check ["и","ли","лип","ло","ко","ка","там"] [.unfinished,.finished] .finished =
      some false ∧
    check ["и","лип","ло","ли","ко","ка","там"] [.unfinished,.finished] .finished =
      some true := by decide

/-- The broader parser accepts outer ка. The trial does not interpret it. -/
example : (Modality.parse ["и","лип","ло","ка","ко","там"]).isSome ∧
    read ["и","лип","ло","ка","ко","там"] = none := by decide

end Laiu.PastAbilityTrial
