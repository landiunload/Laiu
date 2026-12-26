import Laiu.FlatSpeech
import Laiu.RepeatQuestions
import Laiu.YesNoQuestions

namespace Laiu.DesireContrast

open Syntax Modality

/-! A bounded reading of the pair in Модальность.md and Аспекты глагола.md.
    Only independent affirmative statements with a written subject are in scope.
    This module does not add candidates to the general modal or question grammar. -/

inductive Scope where
  | continuing | nested
  deriving DecidableEq, Repr

def Scope.word : Scope → String
  | .continuing => "continuing"
  | .nested => "nested"

structure Reading where
  subject : Person
  scope : Scope
  deriving DecidableEq, Repr

def desireVerb : KnownVerb := ⟨Operator.desire.word, by decide⟩

private def want (subject : Person) (continuing : Bool) : SimpleAction :=
  ⟨subject, false, false, .neutral, desireVerb, .implicit, continuing, false, []⟩

private def nestedClause (subject : Person) : Modality.Clause :=
  ⟨subject, .desire, false, .neutral, .implicit, false, .action (.simple (want subject false))⟩

def Reading.render (reading : Reading) : List String :=
  match reading.scope with
  | .continuing => reading.subject.word :: (want reading.subject true).render
  | .nested => (nestedClause reading.subject).render

private def decode (words : List String) : Option Reading := do
  let subjectWord :: verb :: rest := words | none
  let subject ← readPerson subjectWord
  let some .desire := readOperator verb | none
  let (.implicit, continuing, tail) := Repetitions.splitContinuation verb rest | none
  if continuing then
    guard tail.isEmpty
    return ⟨subject, .continuing⟩
  let shared ← Preference.readSharedAction subject tail
  guard (shared.framed && !shared.subjectWritten && shared.action.first == subject.word &&
    shared.action.rest == [verb])
  return ⟨subject, .nested⟩

/-- Frame normalization may simplify a longer expression. Require an exact
    reconstruction of every token after pronoun normalization. -/
def parse (words : List String) : Option Reading :=
  let normalized := Pronouns.normalize words
  (decode normalized).filter (fun reading => reading.render == normalized)

private theorem decode_render (reading : Reading) : decode reading.render = some reading := by
  rcases reading with ⟨subject, scope⟩
  cases scope <;> cases subject <;> decide

theorem parse_iff {words : List String} {reading : Reading} :
    parse words = some reading ↔ reading.render = Pronouns.normalize words := by
  simp only [parse, Option.filter_eq_some_iff, beq_iff_eq]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ decode_render reading, h⟩⟩

private theorem render_head (reading : Reading) :
    reading.render = reading.subject.word :: reading.render.tail := by
  rcases reading with ⟨subject, scope⟩
  cases scope <;> rfl

theorem parse_render (reading : Reading) : parse reading.render = some reading := by
  apply parse_iff.mpr
  rw [render_head reading]
  simp only [Pronouns.normalize, List.map_cons, Pronouns.normalize_standard, List.cons.injEq, true_and]
  rcases reading with ⟨subject, scope⟩
  cases scope <;> rfl

theorem parse_clear (reading : Reading) :
    parse (reading.subject.clearWord :: reading.render.tail) = some reading := by
  apply parse_iff.mpr
  refine (parse_iff.mp (parse_render reading)).trans ?_
  conv => lhs; rw [render_head reading]
  simp only [Pronouns.normalize, List.map_cons, Pronouns.normalize_clear, Pronouns.normalize_standard]

theorem render_injective : Function.Injective Reading.render := by
  intro first second equal
  have same := congrArg parse equal
  simpa only [parse_render, Option.some.injEq] using same

/-- Keep the frame even for an action with no overt subject of its own. -/
theorem nested_render (subject : Person) :
    (nestedClause subject).render = [subject.word, "ми", "тэ", "ми", "эт"] := by rfl

/-- Without the frame only continuation is left. -/
theorem dropping_frame_changes_scope (subject : Person) :
    parse ((nestedClause subject).render.filter fun w => w != "тэ" && w != "эт") =
      some ⟨subject, .continuing⟩ := by
  have h := parse_render ⟨subject, .continuing⟩
  rw [nested_render]
  cases subject <;> exact h

/-- Resolve the independent clock to the same present used by Clause.formula. -/
def Reading.formula (reading : Reading) : Formula :=
  match reading.scope with
  | .continuing => ((want reading.subject true).atTime .present).formula
  | .nested => (nestedClause reading.subject).formula

theorem continuing_meaning (m : Interpretation) (subject : Person) :
    (Reading.mk subject .continuing).formula.meaning m =
      m.time .present (m.phase .neutral
        (m.aspect false true (m.simplePredicate subject desireVerb []))) := by
  rfl

theorem nested_meaning (m : Interpretation) (subject : Person) :
    (Reading.mk subject .nested).formula.meaning m =
      m.time .present (m.phase .neutral (m.modal .desire subject
        (m.time .present (m.phase .neutral
          (m.aspect false false (m.simplePredicate subject desireVerb [])))))) := by
  rfl

/-- Countermodel for this pair only. A continuing desire was present earlier
    and is still present. The only possible goal here is wanting itself.
    No general law about the truth of a desired proposition is assumed. -/
private def scene (earlier now goal : Prop) : Interpretation where
  noun := fun _ _ => False
  groupedAction := fun _ => False
  simplePredicate := fun _ verb _ => verb.word = Operator.desire.word ∧ now
  aspect := fun _ continuing body => if continuing then earlier ∧ body else body
  modal := fun operator _ _ => operator = .desire ∧ goal
  phase := fun _ body => body
  time := fun _ body => body
  result := id

theorem continuing_without_nested (subject : Person) :
    (Reading.mk subject .continuing).formula.meaning (scene True True False) ∧
    ¬ (Reading.mk subject .nested).formula.meaning (scene True True False) := by
  simp [continuing_meaning, nested_meaning, scene, desireVerb]

theorem nested_without_continuing (subject : Person) :
    (Reading.mk subject .nested).formula.meaning (scene False False True) ∧
    ¬ (Reading.mk subject .continuing).formula.meaning (scene False False True) := by
  simp [continuing_meaning, nested_meaning, scene]

/- Finite regression only. Check candidate lists before any ambiguity filter.
   The question marker belongs to the existing repetition reader, never to parse. -/
private def noOtherReading (words : List String) : Bool :=
  (YesNoQuestions.parseCandidates words).isEmpty &&
  (EmotionalContent.candidatesFuel (words.length + 1) words).isEmpty &&
  (FlatSpeech.parse words).isNone && (Preference.parse none words).isNone &&
  (RepeatQuestions.readContinuingClause (words ++ ["эм"])).isNone

#guard Person.all.all fun subject => [Scope.continuing, .nested].all fun scope =>
  let words := (Reading.mk subject scope).render
  noOtherReading words && noOtherReading (subject.clearWord :: words.tail)

example : parse ["и", "ми", "ми"] = some ⟨.speaker, .continuing⟩ ∧
    parse ["и", "ми", "тэ", "ми", "эт"] = some ⟨.speaker, .nested⟩ := by decide

#guard ["ми ми", "и ми", "и ми ми ми", "и ми тэ ми", "и ми ми эт", "и ми тэ а ми эт",
  "и ми тэ ми ми эт", "и ми тэ ми ки эт", "и ми ки", "и ми тэ ки эт", "и ми ло ми",
  "и ли ми ми", "и лип лип", "и ми ми эм", "и ми тэ ми эт эм"].all fun phrase =>
    (parse (phrase.splitOn " ")).isNone

end Laiu.DesireContrast
