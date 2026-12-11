import Laiu.PolarityAnswers
import Laiu.Preference

namespace Laiu.ConditionalReplies

open Dialogue Particles PolarityAnswers

/-- Expand what the responder agrees to in a two-party dialogue. An unresolved
    personal group or the denial of an exclusive event needs an explicit target. -/
def anchor (agreement : Agreement) : Option Preference.Action := do
  let deny := agreement.answer == .deny
  let polarity := fun negative => if deny then !negative else negative
  let reply : Clause ← match agreement.action.clause with
    | .movement phrase => do
      let person ← replyPerson phrase.person
      pure (.movement { phrase with person, negative := polarity phrase.negative })
    | .transfer reading => do
      if deny && reading.scope.isSome then none else
        let event := reading.event
        let actor ← replyPerson event.actor
        let source ← event.source.mapM replyPerson
        let recipient ← event.recipient.mapM replyPerson
        let revised := { event with actor, source, recipient, negative := polarity event.negative }
        pure (.transfer { reading with event := revised })
    | .quantified _ => agreement.quantifiedReply.map fun (clause, _) => .quantified clause
  let core := match agreement.action.aspect with
    | .again => (RepeatQuestions.full reply).dropLast
    | .continuing => RepeatQuestions.continuingBody reply
    | .ordinary => match reply with
      | .quantified clause => clause.renderForSpeech
      | other => other.render
  let words := agreement.action.timing.elim core (fun adverb => adverb.place .final core)
  let first :: rest := words | none
  return ⟨first, rest⟩

structure Reply where
  agreement : Agreement
  address : Directives.Addressee
  wanted : Preference.Action
  deriving DecidableEq, Repr

def Reply.holds (reply : Reply) (wants : Directives.Addressee → Preference.Action → Prop)
    (proposed : QuestionedAction → Prop) : Prop :=
  wants reply.address reply.wanted →
    match reply.agreement.answer with
    | .confirm => proposed reply.agreement.action
    | .deny => ¬ proposed reply.agreement.action

theorem reply_leaves_decision_open (reply : Reply) (wants : Directives.Addressee → Preference.Action → Prop)
    (proposed : QuestionedAction → Prop) (declined : ¬ wants reply.address reply.wanted) :
    reply.holds wants proposed := fun desired => False.elim (declined desired)

def read (active : Option QuestionedAction) (words : List String) : Option Reply := do
  let stance :: rest := words | none
  let (thanks, condition) := Syntax.takeFlag Courtesy.thank.word rest
  let agreement ← readAgreement active (stance :: if thanks then [Courtesy.thank.word] else [])
  (Preference.parse (anchor agreement) condition).map (fun (address, wanted) => ⟨agreement, address, wanted⟩)

def full (reply : Reply) : List String :=
  reply.agreement.words ++ Preference.full reply.address reply.wanted

def compact (active : Option QuestionedAction) (reply : Reply) : Option (List String) :=
  if active == some reply.agreement.action then
    let words := reply.agreement.words ++ Preference.compact (anchor reply.agreement) reply.address reply.wanted
    if read active words == some reply then some words else none
  else none

private theorem read_with_condition (agreement : Agreement) (condition : List String)
    (starts : condition.head? = some "им") :
    read (some agreement.action) (agreement.words ++ condition) =
      (Preference.parse (anchor agreement) condition).map (fun (address, wanted) => ⟨agreement, address, wanted⟩) := by
  cases agreement with
  | mk action answer thanks =>
    cases condition with
    | nil => contradiction
    | cons word rest =>
      simp at starts
      subst word
      cases answer <;> cases thanks <;> rfl

theorem read_full (reply : Reply) (explicit : reply.wanted.isExplicit) :
    read (some reply.agreement.action) (full reply) = some reply := by
  rcases reply with ⟨agreement, address, wanted⟩
  unfold full
  rw [read_with_condition _ _ (by rfl), Preference.parse_full _ _ _ explicit]
  rfl

theorem compact_recovers_reply (active : Option QuestionedAction) (reply : Reply)
    {words : List String} (accepted : compact active reply = some words) :
    read active words = some reply := by
  unfold compact at accepted
  split at accepted
  · dsimp only at accepted
    split at accepted
    · rename_i recovered
      simp at recovered
      obtain rfl := Option.some.inj accepted
      exact recovered
    · contradiction
  · contradiction

theorem change_of_question_prevents_shortening (active : Option QuestionedAction) (reply : Reply)
    (changed : active ≠ some reply.agreement.action) : compact active reply = none := by
  simp [compact, changed]

theorem other_subject_keeps_frame (reply : Reply) (changed : anchor reply.agreement ≠ some reply.wanted)
    (other : reply.wanted.first ≠ reply.address.person.word) (explicit : reply.wanted.isExplicit) :
    compact (some reply.agreement.action) reply = some (full reply) := by
  have recovered := read_full reply explicit
  simp only [full] at recovered ⊢
  simp [compact, recovered, Preference.other_subject_keeps_frame _ _ _ changed other]

theorem shortening_condition_saves_words (reply : Reply) (wanted : anchor reply.agreement = some reply.wanted) :
    (compact (some reply.agreement.action) reply).map List.length =
      some ((full reply).length - reply.wanted.words.length - 2) := by
  have saved := Preference.words_saved reply.address reply.wanted
  have recovered : read (some reply.agreement.action) (reply.agreement.words ++ Preference.short reply.address) =
      some reply := by
    rw [read_with_condition _ _ (by rfl), Preference.parse_short, wanted]
    cases reply
    rfl
  simp [compact, full, Preference.compact, wanted, recovered]
  omega

theorem short_condition_has_distinct_boundaries (address : Directives.Addressee) :
    Phonology.sharedVowelBoundaries (Preference.short address) = [] ∧
      Phonology.sharedConsonantBoundaries (Preference.short address) = [] := by
  cases address <;> decide

private def onlyWater := readQuestionedAction [] ["а", "му", "лу", "ил", "бэло", "куа", "и", "эм"]
private def requestWater := readQuestionedAction [] ["а", "му", "лу", "ил", "куа", "и", "эм"]

example : read onlyWater ["ли", "им", "а", "ми"] = none := by decide
example : (read onlyWater ["ли", "им", "а", "ми", "тэ", "и", "му", "лу", "вус", "куа", "а", "эт"]).isSome := by decide

example : (read requestWater ["ла", "им", "а", "ми", "нум"]).map (·.wanted.words) =
    some ["а", "нум"] := by decide
example : (read requestWater ["ла", "им", "а", "ми"]).map (·.wanted.words) =
    some ["и", "му", "лу", "ил", "куа", "а"] := by decide

example :
    let walked : Clause := .movement ⟨.inclusive, false, .neutral, .go, .past, false, some (.location, .garden)⟩
    (read (readQuestionedAction [walked] ["лу", "ролу", "эм"]) ["ла", "им", "а", "ми"]).map
      (·.wanted.words) = some ["ила", "ролу", "ки", "лу", "ин", "тив"] := by decide

end Laiu.ConditionalReplies
