import Laiu.Particles
import Laiu.Directives
import Laiu.PredicateContext
import Laiu.Quantifiers
import Laiu.RepeatQuestions
import Laiu.TemporalAdverbs

namespace Laiu.PolarityAnswers

open Particles Syntax

/-- Perspective changes for a reply between two speakers. A group referred to
    solely through an unspecified "we" or "you" needs more context. -/
def replyPerson : Person → Option Person
  | .speaker => some .listener
  | .listener => some .speaker
  | .we | .exclusive | .youPlural | .polite => none
  | person => some person

/-- The questioned movement, expressed from the viewpoint of the person who answers. -/
def readContext (question : List String) : Option Phrase := do
  let utterance ← parseUtterance question
  let _ ← utterance.question
  let person ← replyPerson utterance.clause.person
  return { utterance.clause with person }

theorem read_context_ignores_expectation (clause : Phrase) (question : Question) :
    readContext (renderUtterance ⟨clause, some question⟩) =
      (replyPerson clause.person).map (fun person => { clause with person }) := by
  simp [readContext, parse_utterance_render]
  cases replyPerson clause.person <;> rfl

def short (answer : Answer) : List String := [answer.word]

theorem short_answers_sound_distinct :
    Phonology.withoutVowelLength Answer.confirm.word ≠
      Phonology.withoutVowelLength Answer.deny.word := by decide

theorem short_answer_uses_one_open_syllable (answer : Answer) :
    Phonology.syllableCount answer.word = 1 ∧ Phonology.closedSyllableCount answer.word = 0 := by
  cases answer <;> decide

def readAnswer : List String → Option Answer
  | ["ла"] => some .confirm
  | ["ли"] => some .deny
  | _ => none

example : readAnswer ["ла"] = some .confirm ∧ readAnswer ["ли"] = some .deny := by decide

inductive ActionAspect where
  | ordinary | again | continuing
  deriving DecidableEq, Repr

/-- The whole proposition, from the questioner's perspective. Keeping its
    scope makes rejection distinct from negating the action inside `бэло`. -/
structure QuestionedAction where
  clause : Dialogue.Clause
  aspect : ActionAspect
  timing : Option TemporalAdverbs.Adverb
  deriving DecidableEq, Repr

abbrev QuestionedAction.event (clause : Dialogue.Clause) (repeated : Bool)
    (timing : Option TemporalAdverbs.Adverb) : QuestionedAction :=
  ⟨clause, if repeated then .again else .ordinary, timing⟩

def QuestionedAction.repeated (action : QuestionedAction) : Bool := action.aspect == .again

abbrev QuestionedAction.quantified (clause : Quantifiers.Clause)
    (timing : Option TemporalAdverbs.Adverb) : QuestionedAction := ⟨.quantified clause, .ordinary, timing⟩

private def readWithAspect (body : List String)
    (readAgain readContinuing : List String → Option Dialogue.Clause) : Option (Dialogue.Clause × ActionAspect) :=
  let question := body ++ [Question.neutral.word]
  (Dialogue.Clause.parse body).map (·, .ordinary) <|>
    (readAgain question).map (·, .again) <|>
    (readContinuing question).map (·, .continuing)

def readQuestionedAction (preceding : List Dialogue.Clause) (words : List String) :
    Option QuestionedAction := do
  let _ ← words.getLast?.bind readQuestion
  let body := words.dropLast
  match TemporalAdverbs.splitAdverb body with
  | none => do
    let (clause, aspect) ← readWithAspect body (RepeatQuestions.parse preceding) (RepeatQuestions.parseContinuing preceding)
    return ⟨clause, aspect, none⟩
  | some (adverb, core) => do
    let (clause, aspect) ← readWithAspect core RepeatQuestions.readFullClause RepeatQuestions.readContinuingClause
    let time ← adverb.normalizeTime clause.time
    return ⟨clause.withTimeAndPolarity (Attempt.explicitTime time) clause.negative, aspect, some adverb⟩

private def addListenerToQuestionBody (body : List String) : List String :=
  match TemporalAdverbs.splitAdverb body with
  | none => "а" :: body
  | some (adverb, core) =>
    let position := if adverb.place .initial core == body then .initial else .final
    adverb.place position ("а" :: core)

/-- A standalone yes/no question to one person may leave its listener subject implicit.
    Existing explicit readings win; fronted or final time adverbs keep their position. -/
def readQuestionedActionAddressed (active : Option Directives.Addressee)
    (preceding : List Dialogue.Clause) (words : List String) : Option QuestionedAction :=
  match readQuestionedAction preceding words with
  | some action => some action
  | none =>
    match active, words.getLast? with
    | some .one, some marker =>
      if (readQuestion marker).isSome then
        readQuestionedAction preceding (addListenerToQuestionBody words.dropLast ++ [marker])
      else none
    | _, _ => none

example : (readQuestionedAction [] ["а", "ки", "эм"]).isSome = true := by decide
example : (readQuestionedActionAddressed (some .one) [] ["ки", "эм"]).isSome = true ∧
    readQuestionedActionAddressed (some .one) [] ["ки", "эм"] =
      readQuestionedAction [] ["а", "ки", "эм"] := by decide
example : readQuestionedAction [] ["а", "бис", "эм"] = none ∧
    readQuestionedActionAddressed (some .one) [] ["бис", "эм"] = none := by decide
example : (readQuestionedActionAddressed (some .one) [] ["ки", "эм"]).isSome = true := by decide
example : (readQuestionedActionAddressed (some .one) [] ["ли", "ки", "эм"]).isSome = true ∧
    readQuestionedActionAddressed (some .one) [] ["ли", "ки", "эм"] =
      readQuestionedAction [] ["а", "ли", "ки", "эм"] := by decide
example : (readQuestionedActionAddressed (some .one) [] ["лулу", "ки", "эм"]).isSome = true ∧
    readQuestionedActionAddressed (some .one) [] ["лулу", "ки", "эм"] =
      readQuestionedAction [] ["лулу", "а", "ки", "эм"] := by decide
example : (readQuestionedActionAddressed (some .one) [] ["ки", "лулу", "эм"]).isSome = true ∧
    readQuestionedActionAddressed (some .one) [] ["ки", "лулу", "эм"] =
      readQuestionedAction [] ["а", "ки", "лулу", "эм"] := by decide
example : readQuestionedActionAddressed (some .group) [] ["ки", "эм"] = none := by decide
example : readQuestionedActionAddressed (some .polite) [] ["ки", "эм"] = none := by decide
example : (readQuestionedActionAddressed (some .group) [] ["аа", "ки", "эм"]).isSome = true := by decide
example : (readQuestionedActionAddressed (some .one) [] ["у", "ки", "эм"]).isSome = true ∧
    readQuestionedActionAddressed (some .one) [] ["у", "ки", "эм"] =
      readQuestionedAction [] ["у", "ки", "эм"] := by decide

structure Agreement where
  action : QuestionedAction
  answer : Answer
  thanks : Bool
  deriving DecidableEq, Repr

def quantifiedAnswer (answer : Answer) (clause : Quantifiers.Clause) : Quantifiers.Clause :=
  match answer with
  | .confirm => clause
  | .deny => clause.complement

theorem quantified_answer_keeps_scope {α : Type _} (world : Quantifiers.Situation α)
    (clause : Quantifiers.Clause) (answer : Answer) :
    (quantifiedAnswer answer clause).holds world ↔
      match answer with
      | .confirm => clause.holds world
      | .deny => ¬ clause.holds world := by
  cases answer with
  | confirm => rfl
  | deny => exact Quantifiers.complement_denies_clause world clause

def replyName (word : String) : Option String :=
  match readPerson word with
  | some person => (replyPerson person).map Person.word
  | none => some word

/-- Expand an answer in the respondent's perspective, preserving the order of quantifier scope. -/
def Agreement.quantifiedReply (agreement : Agreement) :
    Option (Quantifiers.Clause × Option TemporalAdverbs.Adverb) := do
  let .quantified clause := agreement.action.clause | none
  let revised ← clause.renameArguments replyName
  return (quantifiedAnswer agreement.answer revised, agreement.action.timing)

theorem quantified_reply_keeps_meaning {α : Type _} {speaker respondent : Quantifiers.Situation α}
    {agreement : Agreement} {clause full : Quantifiers.Clause} {finalTiming : Option TemporalAdverbs.Adverb}
    (question : agreement.action.clause = .quantified clause)
    (reply : agreement.quantifiedReply = some (full, finalTiming))
    (domains : respondent.domain = speaker.domain) (action : respondent.action = speaker.action)
    (agents : ∀ old new, replyName old = some new → respondent.namedAgents new = speaker.namedAgents old)
    (patients : ∀ old new, replyName old = some new → respondent.namedPatient new = speaker.namedPatient old) :
    finalTiming = agreement.action.timing ∧
      (full.holds respondent ↔ match agreement.answer with
        | .confirm => clause.holds speaker
        | .deny => ¬ clause.holds speaker) := by
  cases read : clause.renameArguments replyName with
  | none => simp [Agreement.quantifiedReply, question, read] at reply
  | some renamed =>
    simp [Agreement.quantifiedReply, question, read] at reply
    obtain ⟨rfl, rfl⟩ := reply
    have same := Quantifiers.renamed_arguments_keep_meaning read domains action agents patients
    refine ⟨rfl, (quantified_answer_keeps_scope respondent renamed _).trans ?_⟩
    cases agreement.answer with
    | confirm => exact same
    | deny => exact not_congr same

def Agreement.words (agreement : Agreement) : List String :=
  short agreement.answer ++ (if agreement.thanks then [Courtesy.thank.word] else [])

def readAgreement (active : Option QuestionedAction) (words : List String) : Option Agreement := do
  let action ← active
  let answerWord :: ending := words | none
  let answer ← readAnswer [answerWord]
  if ending == [] || ending == [Courtesy.thank.word] then
    some ⟨action, answer, !ending.isEmpty⟩
  else none

theorem read_agreement_words (active : QuestionedAction) (answer : Answer) (thanks : Bool) :
    readAgreement (some active) (Agreement.words ⟨active, answer, thanks⟩) =
      some ⟨active, answer, thanks⟩ := by
  cases answer <;> cases thanks <;> rfl

theorem thanks_alone_does_not_answer (active : Option QuestionedAction) :
    readAgreement active [Courtesy.thank.word] = none := by
  cases active <;> rfl

def compactAgreement (active : Option QuestionedAction) (target : Agreement) : Option (List String) :=
  if active == some target.action then some target.words else none

theorem compact_agreement_preserves_action (active : Option QuestionedAction) (target : Agreement)
    {words : List String} (accepted : compactAgreement active target = some words) :
    readAgreement active words = some target := by
  cases target with
  | mk action answer thanks =>
    by_cases same : active = some action
    · subst active
      simp [compactAgreement] at accepted
      rw [← accepted]
      exact read_agreement_words action answer thanks
    · simp [compactAgreement, same] at accepted

theorem denying_only_differs_from_only_not {α : Type} {relevant receives : α → Prop}
    {chosen other : α} (distinct : other ≠ chosen) (relevantOther : relevant other)
    (chosenReceives : receives chosen) (otherReceives : receives other) :
    ¬ Restriction.Only relevant receives chosen ∧
      ¬ Restriction.Only relevant (fun person => ¬ receives person) chosen :=
  ⟨fun only => Restriction.alternative_excluded only relevantOther distinct otherReceives,
    fun onlyNot => Restriction.chosen_holds onlyNot chosenReceives⟩

private def shortWalk : QuestionedAction :=
  .event (.movement ⟨.inclusive, false, .neutral, .go, .future, false, none⟩) false (some (.brieflyAt .soon))

example : readQuestionedAction [] ["ила", "ки", "лу", "луви", "лулу", "эм"] = some shortWalk := by decide
example : readQuestionedAction [] ["лулу", "ила", "ки", "луви", "эм"] = some shortWalk := by decide
example : readAgreement (readQuestionedAction [] ["ила", "ки", "луви", "лулу", "эм"]) ["ла"] =
    some ⟨shortWalk, .confirm, false⟩ := by decide
example : readQuestionedAction [] ["ила", "ролу", "ки", "луви", "лулу", "эм"] =
  some (.event (.movement ⟨.inclusive, false, .neutral, .go, .future, false, none⟩) true
    (some (.brieflyAt .soon))) := by decide
example : readQuestionedAction [] ["ила", "ки", "ло", "луви", "лулу", "эм"] = none := by decide

def expand (context : Phrase) (answer : Answer) : Phrase :=
  match answer with
  | .confirm => context
  | .deny => { context with negative := !context.negative }

theorem expand_matches_truth (context : Phrase) (answer : Answer) (affirmativeTruth : Bool) :
    (if (expand context answer).negative then !affirmativeTruth else affirmativeTruth) =
      answer.correct (if context.negative then !affirmativeTruth else affirmativeTruth) := by
  rcases context with ⟨person, negative, phase, travel, time, result, spatial⟩
  cases answer <;> cases negative <;> cases affirmativeTruth <;> rfl

def recover (context : Option Phrase) (words : List String) : Option Phrase := do
  let clause ← context
  let answer ← readAnswer words
  pure (expand clause answer)

theorem recover_short (context : Phrase) (answer : Answer) :
    recover (some context) (short answer) = some (expand context answer) := by
  cases answer <;> rfl

theorem recover_requires_context (words : List String) : recover none words = none := rfl

theorem recoverable_answer_has_one_word (context : Option Phrase) {words : List String}
    {clause : Phrase} (accepted : recover context words = some clause) : words.length = 1 := by
  cases context with
  | none => simp [recover] at accepted
  | some context =>
    cases words with
    | nil => simp [recover, readAnswer] at accepted
    | cons word rest =>
      cases rest with
      | nil => rfl
      | cons next tail => simp [recover, readAnswer] at accepted

def compact (context : Option Phrase) (clause : Phrase) : List String :=
  match context with
  | none => render clause
  | some asked =>
    let answer := if asked.negative = clause.negative then Answer.confirm else .deny
    if expand asked answer = clause then short answer else render clause

theorem compact_recovers_clause (context : Option Phrase) (clause : Phrase)
    (shortened : compact context clause ≠ render clause) :
    recover context (compact context clause) = some clause := by
  cases context with
  | none => exact False.elim (shortened rfl)
  | some asked =>
    simp only [compact] at shortened ⊢
    generalize (if asked.negative = clause.negative then Answer.confirm else .deny) = answer at shortened ⊢
    by_cases reconstructed : expand asked answer = clause
    · simp [reconstructed, recover_short]
    · exact False.elim (shortened (by simp [reconstructed]))

theorem compact_expanded (context : Phrase) (answer : Answer) :
    compact (some context) (expand context answer) = short answer := by
  cases answer <;> cases h : context.negative <;> simp [compact, expand, h]

theorem compact_saves_words (context : Option Phrase) (clause : Phrase)
    (shortened : compact context clause ≠ render clause) :
    (compact context clause).length < (render clause).length := by
  rw [recoverable_answer_has_one_word context (compact_recovers_clause context clause shortened)]
  simp only [render, List.length_append, List.length_cons, List.length_nil]
  omega

/-- An overt subject makes the reply independent. A predicate by itself gets
    its subject, and its time if unmarked, from the question. -/
def readReply (context : Option Phrase) (words : List String) : Option Phrase :=
  Syntax.parse words <|> recover context words <|>
    (context.bind (fun asked => PredicateContext.parseBare asked words))

private theorem read_reply_full (context : Option Phrase) (clause : Phrase) :
    readReply context (render clause) = some clause := by
  simp [readReply, parse_render]

def compactReply (context : Option Phrase) (clause : Phrase) : List String :=
  if compact context clause ≠ render clause then compact context clause else
    match context with
    | none => render clause
    | some asked => PredicateContext.choose (readReply context) [] asked clause

theorem read_compactReply (context : Option Phrase) (clause : Phrase) :
    readReply context (compactReply context clause) = some clause := by
  by_cases shortened : compact context clause ≠ render clause
  · rw [compactReply.eq_def, ite_eq_left shortened]
    have recovered := compact_recovers_clause context clause shortened
    have length := recoverable_answer_has_one_word context recovered
    have notFull : Syntax.parse (compact context clause) = none := by
      cases h : Syntax.parse (compact context clause) with
      | none => rfl
      | some parsed =>
        have size := Syntax.render_parse_no_longer h
        rw [length] at size
        simp only [Syntax.render, List.length_append, List.length_cons, List.length_nil] at size
        omega
    simp [readReply, notFull, recovered]
  · rw [compactReply.eq_def, ite_eq_right shortened]
    cases context with
    | none => exact read_reply_full _ _
    | some asked => exact PredicateContext.read_choose _ _ _ _ (read_reply_full _ _)

theorem compactReply_no_longer (context : Option Phrase) (clause : Phrase) :
    (compactReply context clause).length ≤ (render clause).length := by
  by_cases shortened : compact context clause ≠ render clause
  · rw [compactReply.eq_def, ite_eq_left shortened]
    exact Nat.le_of_lt (compact_saves_words _ _ shortened)
  · rw [compactReply.eq_def, ite_eq_right shortened]
    cases context with
    | none => exact Nat.le_refl _
    | some asked => exact PredicateContext.choose_no_longer _ _ _ _

example : recover (readContext ["а", "ли", "ки", "лам"]) ["ли"] =
    some ⟨.speaker, false, .neutral, .go, .implicit, false, none⟩ := by decide

example : recover (readContext ["а", "ки", "лу"]) ["ла"] = none := by decide

example : compact (readContext ["а", "ки", "лу", "эм"])
    ⟨.speaker, false, .neutral, .go, .past, false, none⟩ = ["и", "ки", "ло"] := by decide

example : readReply (readContext ["а", "ки", "лу", "эм"]) ["ки", "ло"] =
    Syntax.parse ["и", "ки", "ло"] := by decide

example : readReply (readContext ["о", "ки", "лу", "лим"]) ["роки"] =
    Syntax.parse ["о", "роки", "лу"] := by decide

example : readReply (readContext ["а", "ки", "лу", "эм"]) ["ки"] =
    Syntax.parse ["и", "ки", "лу"] := by decide

example : readReply (readContext ["а", "ки", "лу", "эм"]) ["и", "ки"] =
    Syntax.parse ["и", "ки"] := by decide

example : readReply (readContext ["аа", "ки", "лу", "эм"]) ["ки", "ло"] = none := by decide

example : compactReply (readContext ["а", "ки", "лу", "эм"])
    ⟨.woman, false, .neutral, .returnTo, .future, false, none⟩ = ["о", "роки", "лу"] := by decide

example : compactReply (readContext ["а", "ки", "лу", "куа", "тив", "эм"])
    ⟨.speaker, false, .neutral, .go, .future, false, some (.location, .garden)⟩ =
    ["ки", "лу", "ин", "тив"] := by decide

end Laiu.PolarityAnswers
