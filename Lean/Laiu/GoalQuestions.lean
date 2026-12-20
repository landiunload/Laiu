import Laiu.Destination
import Laiu.YesNoQuestions
import Laiu.Conversation
import Laiu.SpatialAnswers

namespace Laiu.GoalQuestions
open Syntax Directives
abbrev Words := List String

/-- Only one terminal landmark. The question particle remains outside the clause. -/
private def restoreGoal (body : Words) : Option Words := do
  let place ← body.getLast?
  guard (Conversation.landmark place)
  let left ← body.dropLast.getLast?
  guard (ShortJoin.clearJoin left place && (Phonology.unwantedResemblance body).isNone)
  return body.dropLast ++ ["куа", place]

/-- An old reading, including an ambiguous one, blocks the new analysis.
    The original parser owns the speaker and all six predicate families. -/
def ask (active : Option Addressee) (words : Words) : Option YesNoQuestions.Utterance := do
  let marker ← words.getLast?
  let body := words.dropLast
  if !(YesNoQuestions.parseCandidates body).isEmpty ||
      (active == some .one && !(YesNoQuestions.parseCandidates ("а" :: body)).isEmpty) then
    return ← YesNoQuestions.parseAddressed active words
  let restored ← restoreGoal body
  let q ← YesNoQuestions.parseAddressed active (restored ++ [marker])
  let .event (.movement event) := q.predicate | none
  let some (.direction, place) := event.spatial | none
  guard (ShortJoin.clearJoin place.word marker)
  return q

/-- Equality requires a successful parse of the source and of its replacement. -/
private def verified {α : Type} [DecidableEq α] (source target : Words → Option α)
    (words short : Words) : Words :=
  match source words with
  | none => words
  | some x => if target short = some x then short else words

private theorem recovered {α : Type} [DecidableEq α] {source target : Words → Option α}
    {words short : Words} (cut : verified source target words short ≠ words) :
    ∃ x, source words = some x ∧ target (verified source target words short) = some x := by
  unfold verified at *
  split <;> rename_i h
  · simp [h] at cut
  · split
    · exact ⟨_,h,by assumption⟩
    · simp_all

private def candidate (words : Words) : Words :=
  match words.reverse with
  | marker :: place :: "куа" :: rest =>
    if (readPlace place).isSome && (Particles.readQuestion marker).isSome then
      rest.reverse ++ [place,marker] else words
  | _ => words

/-- A contextual listener may already be absent. Keep the question particle. -/
def shorten (active : Option Addressee) (words : Words) : Words :=
  verified (YesNoQuestions.parseAddressed active) (ask active) words (candidate words)

theorem preserves_question {active : Option Addressee} {words : Words}
    (cut : shorten active words ≠ words) :
    ∃ q, YesNoQuestions.parseAddressed active words = some q ∧
      ask active (shorten active words) = some q := by
  exact recovered cut

theorem same_answer {active : Option Addressee} {words : Words}
    (cut : shorten active words ≠ words)
    (truth : YesNoQuestions.Predicate → Bool) (answer : Particles.Answer) :
    ∃ a b, YesNoQuestions.parseAddressed active words = some a ∧
      ask active (shorten active words) = some b ∧
      a.question.check answer (truth a.predicate) = b.question.check answer (truth b.predicate) := by
  obtain ⟨q, h, k⟩ := preserves_question cut
  exact ⟨q,q,h,k,rfl⟩

/-- The landmark belongs to the single movement governed by мо. -/
def request (active : Option Addressee) (words : Words) : Option (Phrase × String) := do
  let place ← words.getLast?
  guard (Conversation.landmark place)
  let stem := words.dropLast
  let explicit := stem.getLast? == some "куа"
  if !explicit then
    guard ((restoreGoal words).isSome && (Directives.parse active words).isNone)
  let motion ← Directives.parse active (if explicit then stem.dropLast else stem)
  guard motion.spatial.isNone
  return (motion, place)

def shortenRequest (active : Option Addressee) (words : Words) : Words :=
  let short := match words.reverse with
    | place :: "куа" :: rest => rest.reverse ++ [place]
    | _ => words
  verified (request active) (request active) words short

theorem preserves_request {active : Option Addressee} {words : Words}
    (cut : shortenRequest active words ≠ words) :
    ∃ goal, request active words = some goal ∧
      request active (shortenRequest active words) = some goal := recovered cut

example : shorten (some .one) ["ки","ло","ка","куа","тив","эм"] =
      ["ки","ло","ка","тив","эм"] ∧
    shorten none ["у","ли","ру","куа","там","лим"] = ["у","ли","ру","там","лим"] ∧
    shortenRequest none ["ила","мо","ки","куа","сок"] = ["ила","мо","ки","сок"] ∧
    ask none ["ки","ло","ка","тив","эм"] = none ∧
    ask (some .group) ["ки","ло","ка","тив","эм"] = none ∧
    ask (some .one) ["ки","ти","эм"] = none ∧
    ask (some .one) ["ки","ин","там","тив","эм"] = none ∧
    request none ["мо","ки","сок"] = none ∧
    request (some .one) ["мо","ки","и"] = none ∧
    request (some .one) ["мо","му","ил","там"] = none := by native_decide
/-- The gap is a location, with a single overt subject. The older
    listener ellipsis (эмбо ри) keeps its original reading. -/
inductive Subject where
  | person (p : Person)
  | noun (n : Morphology.NounForm)
  deriving DecidableEq, Repr

def subject (w : String) : Option Subject :=
  if Morphology.verbs.contains w then none else
    match readClearPerson w, Morphology.readNounForm w with
    | some p, none => some (.person p)
    | none, some n => if Morphology.nouns.contains w then some (.noun n) else none
    | _, _ => none

def locate (standalone : Bool) : Words → Option Subject
  | ["эмбо",w,"ри"] => subject w
  | ["эмбо",w] =>
    if standalone && ShortJoin.clearJoin "эмбо" w &&
        OpenQuestions.restore (some .one) ["эмбо",w] == ["эмбо",w] then subject w else none
  | _ => none

def compactLocation (standalone : Bool) (words : Words) : Words :=
  match words with
  | ["эмбо",w,"ри"] => verified (locate false) (locate standalone) words ["эмбо",w]
  | _ => words

theorem restore_location {w : String} {s : Subject}
    (ok : locate true ["эмбо",w] = some s) : locate false ["эмбо",w,"ри"] = some s := by
  simp only [locate] at *
  split at ok
  · exact ok
  · contradiction

/-- All possible answers in any assignment of places to subjects. -/
theorem location_answers {w : String} {s : Subject} {A : Type}
    (atPlace : Subject → A → Prop) (ok : locate true ["эмбо",w] = some s) (a : A) :
    (∃ t, locate false ["эмбо",w,"ри"] = some t ∧ atPlace t a) ↔ atPlace s a := by
  simp [restore_location ok]

def replyContext (active : Option Addressee) (words : Words) :=
  match words with
  | ["эмбо",w] =>
    if (locate true words).isSome then SpatialAnswers.readQuestion ["эмбо",w,"ри"] active
    else SpatialAnswers.readQuestion words active
  | _ => SpatialAnswers.readQuestion words active

example : compactLocation true ["эмбо","ар","ри"] = ["эмбо","ар"] ∧
    compactLocation true ["эмбо","у","ри"] = ["эмбо","у"] ∧
    compactLocation true ["эмбо","о","ри"] = ["эмбо","о","ри"] ∧
    locate false ["эмбо","у"] = none ∧ locate true ["эмбо","ри"] = none ∧
    locate true ["эмбо","ки"] = none ∧ locate true ["эмбо","у","ло"] = none ∧
    replyContext none ["эмбо","у"] = some ⟨["у","ри"],.location⟩ ∧
    replyContext (some .one) ["эмбо","ри"] = some ⟨["и","ри"],.location⟩ := by native_decide
end Laiu.GoalQuestions
