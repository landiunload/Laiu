import Laiu.PhaseJoin
import Laiu.PluralInside
import Laiu.GoalQuestions

namespace Laiu.ShortReading

/-! One complete, already delimited input. No context or omitted addressee.
    A family describes a replacement rule, not a new predicate or noun. -/

abbrev Words := List String

inductive Kind where
  | statement | question | request | group
  deriving DecidableEq, Repr

structure Reading where
  family : String
  kind : Kind
  full : Words
  deriving DecidableEq, Repr

/-- The full rendering must recover the same typed value. For a short input
    the existing shortener must also reproduce every token of that input. -/
private def verified {α : Type} [DecidableEq α] (words : Words) (value : α)
    (source : Words → Option α) (shorten : Words → Words) (reading : Reading) : Option Reading := do
  guard (source reading.full == some value)
  guard (words == reading.full || shorten reading.full == words)
  return reading

private def phase (words : Words) : Option Reading := do
  let value ← PhaseJoin.parse false words <|> PhaseJoin.parse true words
  let body := value.action.subject.clearWord :: value.action.render
  let kind := if value.question then Kind.question else .statement
  let full := if value.question then body ++ [Particles.Question.neutral.word] else body
  verified words value (PhaseJoin.parse false) (PhaseJoin.compact true) ⟨"phase", kind, full⟩

private def inside (words : Words) : Option Reading := do
  let value ← PluralInside.full words <|> PluralInside.read true words
  verified words value PluralInside.full (PluralInside.compact true) ⟨"inside", .group, value.words⟩

private def degree (words : Words) : Option Reading := do
  let value ← HighDegree.long words <|> HighDegree.short true words
  let kind := match value.head with
    | .state _ => Kind.statement
    | .group _ => Kind.group
  verified words value HighDegree.long (HighDegree.compact true) ⟨"degree", kind, value.full⟩

private def goal (words : Words) : Option Reading := do
  let event ← Destination.read words
  let some (.direction, _) := event.spatial | none
  verified words event Syntax.parse Destination.compact ⟨"goal", .statement, Syntax.render event⟩

private def goalQuestion (words : Words) : Option Reading := do
  let q ← GoalQuestions.ask none words
  let .event (.movement event) := q.predicate | none
  let some (.direction, _) := event.spatial | none
  verified words q (YesNoQuestions.parseAddressed none) (GoalQuestions.shorten none)
    ⟨"goal", .question, q.render⟩

private def goalRequest (words : Words) : Option Reading := do
  let value ← GoalQuestions.request none words
  let full := Directives.renderExplicit value.1 ++ [Syntax.Relation.direction.word, value.2]
  verified words value (GoalQuestions.request none) (GoalQuestions.shortenRequest none)
    ⟨"goal", .request, full⟩

/-- Keep overlapping rules visible even if their full spellings agree. -/
def candidates (words : Words) : List Reading :=
  [phase, inside, degree, goal, goalQuestion, goalRequest].filterMap (· words)

def read (words : Words) : Option Reading :=
  match candidates words with
  | [reading] => some reading
  | _ => none

def parse (words : Words) : Option (String × Words) :=
  (read words).map fun reading => (reading.family, reading.full)

theorem read_iff {words : Words} {reading : Reading} :
    read words = some reading ↔ candidates words = [reading] := by
  unfold read
  split <;> simp_all

/- A full movement with a phase and an overt goal can be shortened in two
    different places. The single-family interface must not pick either one. -/
#guard [["у", "нэо", "ки", "куа", "тив"], ["у", "нэо", "ки", "куа", "тив", "эм"]].all fun full =>
  let readings := candidates full
  readings.map (·.family) == ["phase", "goal"] && readings.all (·.full == full) &&
    (read full).isNone

end Laiu.ShortReading
