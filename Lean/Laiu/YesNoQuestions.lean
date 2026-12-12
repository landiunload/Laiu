import Laiu.Dialogue
import Laiu.Modality
import Laiu.Particles
import Laiu.Pronouns

namespace Laiu.YesNoQuestions

open Syntax

abbrev NounPhrase := Morphology.NounPhrase

structure Possession where
  owner : Person
  negative : Bool
  phase : Phase
  time : Time
  result : Bool
  item : NounPhrase
  deriving DecidableEq, Repr

def Possession.render (reading : Possession) : List String :=
  [reading.owner.word] ++ (if reading.negative then ["ли"] else []) ++ reading.phase.words ++
    ["сум"] ++ reading.time.words ++ (if reading.result then ["ка"] else []) ++ reading.item.words

private def readNounPhrase := Morphology.readNounPhrase

private def readPossession : List String → Option Possession
  | subject :: tail => do
    let owner ← readPerson (Pronouns.normalizeWord subject)
    let (negative, tail) := takeNegation tail
    let (phase, tail) := takePhase tail
    let "сум" :: tail := tail | none
    let (time, tail) := takeTime tail
    let (result, tail) := takeFlag "ка" tail
    let item ← readNounPhrase tail
    some ⟨owner, negative, phase, time, result, item⟩
  | [] => none

inductive Predicate where
  | event (clause : Dialogue.Clause)
  | possession (reading : Possession)
  | modal (reading : Modality.Clause)
  deriving DecidableEq, Repr

def Predicate.render : Predicate → List String
  | .event clause => clause.render
  | .possession reading => reading.render
  | .modal reading => reading.render

def parseCandidates (words : List String) : List Predicate :=
  (Dialogue.Clause.parse words).toList.map .event ++
    (readPossession words).toList.map .possession ++
    (Modality.parse words).toList.map .modal

/-- A question has a reading only when exactly one complete clause parser accepts it. -/
private def readPredicate (words : List String) : Option Predicate :=
  match parseCandidates words with
  | [predicate] => some predicate
  | _ => none

structure Utterance where
  predicate : Predicate
  question : Particles.Question
  deriving DecidableEq, Repr

def Utterance.render (utterance : Utterance) : List String :=
  utterance.predicate.render ++ [utterance.question.word]

def parse (tokens : List String) : Option Utterance := do
  let marker ← tokens.getLast?
  let question ← Particles.readQuestion marker
  let predicate ← readPredicate tokens.dropLast
  return ⟨predicate, question⟩

/-- Every accepted yes/no question has exactly one complete clause reading across
    the event, possession, and modality parsers. -/
theorem parse_returns_one_candidate {tokens : List String} {utterance : Utterance}
    (accepted : parse tokens = some utterance) :
    parseCandidates tokens.dropLast = [utterance.predicate] := by
  cases last : tokens.getLast? with
  | none => simp [parse, last] at accepted
  | some marker =>
    cases questionRead : Particles.readQuestion marker with
    | none => simp [parse, last, questionRead] at accepted
    | some question =>
      cases candidates : parseCandidates tokens.dropLast with
      | nil => simp [parse, last, readPredicate, candidates] at accepted
      | cons candidate tail =>
        cases tail with
        | nil =>
          simp [parse, last, questionRead, readPredicate, candidates] at accepted
          cases accepted
          rfl
        | cons next rest =>
          simp [parse, last, readPredicate, candidates] at accepted

def parseAddressed (active : Option Directives.Addressee) (tokens : List String) : Option Utterance :=
  match parse tokens with
  | some utterance => some utterance
  | none =>
    if active == some .one && (tokens.getLast?.bind Particles.readQuestion).isSome then
      parse ("а" :: tokens)
    else none

private theorem addressed_short_parse (tokens : List String) {utterance : Utterance}
    (noReading : parse tokens = none)
    (question : (tokens.getLast?.bind Particles.readQuestion).isSome = true)
    (readable : parse ("а" :: tokens) = some utterance) :
    parseAddressed (some .one) tokens = some utterance := by
  simp [parseAddressed, noReading, question, readable]

private theorem addressed_keeps_success (active : Directives.Addressee) (tokens : List String)
    {utterance : Utterance} (readable : parse tokens = some utterance) :
    parseAddressed (some active) tokens = some utterance := by
  unfold parseAddressed
  rw [readable]

def renderAddressed (active : Option Directives.Addressee) (utterance : Utterance) : List String :=
  let full := utterance.render
  let shortened := utterance.predicate.render.tail ++ [utterance.question.word]
  if active == some .one && utterance.predicate.render.head? == some "а" &&
      (parse shortened).isNone then shortened else full

private def goQuestion (person : Person) : Utterance :=
  ⟨.event (.movement ⟨person, false, .neutral, .go, .implicit, false, none⟩), .neutral⟩

private def simpleAction (subject : Person) (verb : Modality.KnownVerb)
    (negative : Bool := false) : Modality.ActionComplement :=
  .simple ⟨subject, negative, false, .neutral, verb, .implicit, false, false, [],
    ⟨⟨subject.word, (if negative then ["ли"] else []) ++ [verb.word]⟩, false, false⟩⟩

private def actionFromWords (subject : Person) (words : List String)
    (accepted : (Modality.readAction subject words).isSome = true) : Modality.ActionComplement :=
  (Modality.readAction subject words).get accepted

private def listenerHasWater : Utterance :=
  ⟨.possession ⟨.listener, false, .neutral, .implicit, false, ⟨[], ⟨"ил", .singular⟩⟩⟩, .neutral⟩

private def listenerWantsDrink : Utterance :=
  ⟨.modal ⟨.listener, .desire, false, .neutral, .implicit, false,
    .action (simpleAction .listener ⟨"нум", by decide⟩)⟩, .neutral⟩

private def listenerWantsOtherPersonToEat : Utterance :=
  ⟨.modal ⟨.listener, .desire, false, .neutral, .implicit, false,
    .action (actionFromWords .listener ["тэ", "о", "нум", "эт"] (by decide))⟩, .neutral⟩

private def listenerWantsTwoActions : Utterance :=
  ⟨.modal ⟨.listener, .desire, false, .neutral, .implicit, false,
    .action (actionFromWords .listener ["тэ", "а", "ву", "на", "нум", "эт"] (by decide))⟩,
    .neutral⟩

example : parse ["а", "сум", "ил", "эм"] =
    some listenerHasWater := by decide

example : parseAddressed (some .one) ["сум", "ил", "эм"] = some listenerHasWater := by decide

example : parse ["а", "ми", "нум", "эм"] = some listenerWantsDrink := by decide

def plainModalQuestion (operator : Modality.Operator) : Utterance :=
  ⟨.modal ⟨.listener, operator, false, .neutral, .implicit, false,
    .action (simpleAction .listener ⟨"ки", by decide⟩)⟩, .neutral⟩

/-- Every modal operator uses the same successful question path and AST shape. -/
theorem all_modal_operators_parse_in_questions (operator : Modality.Operator) :
    parse ["а", operator.word, "ки", "эм"] = some (plainModalQuestion operator) := by
  cases operator <;> decide

example : (parseCandidates ["а", "ми", "тэ", "о", "лип", "ки", "эт"]).length = 1 ∧
    (parse ["а", "ми", "тэ", "о", "лип", "ки", "эт", "эм"]).isSome := by decide

def outerNegationQuestion (operator : Modality.Operator) : Utterance :=
  ⟨.modal ⟨.listener, operator, true, .neutral, .implicit, false,
    .action (simpleAction .listener ⟨"ки", by decide⟩)⟩, .neutral⟩

def innerNegationQuestion (operator : Modality.Operator) : Utterance :=
  ⟨.modal ⟨.listener, operator, false, .neutral, .implicit, false,
    .action (simpleAction .listener ⟨"ки", by decide⟩ true)⟩, .neutral⟩

/-- Moving `ли` across any modal operator changes only its scope in the AST. -/
theorem all_modal_operators_keep_negation_scope (operator : Modality.Operator) :
    parse ["а", "ли", operator.word, "ки", "эм"] = some (outerNegationQuestion operator) ∧
      parse ["а", operator.word, "ли", "ки", "эм"] = some (innerNegationQuestion operator) := by
  cases operator <;> decide

example : parseAddressed (some .one) ["ми", "нум", "эм"] = some listenerWantsDrink := by decide

example : parseAddressed (some .one) ["у", "ки", "эм"] = some (goQuestion .man) := by decide

example : parseAddressed (some .group) ["аа", "ки", "эм"] = some (goQuestion .youPlural) := by decide

example : parseAddressed (some .polite) ["ааа", "ки", "эм"] = some (goQuestion .polite) := by decide

example : parse ["амэ", "ки", "эм"] = some (goQuestion .youPlural) ∧
    parse ["аа", "ки", "эм"] = some (goQuestion .youPlural) := by decide

example : parse ["авэ", "ки", "эм"] = some (goQuestion .polite) ∧
    parse ["ааа", "ки", "эм"] = some (goQuestion .polite) := by decide

example : parse ["амэ", "сум", "ил", "эм"] = some ⟨.possession ⟨.youPlural, false,
    .neutral, .implicit, false, ⟨[], ⟨"ил", .singular⟩⟩⟩, .neutral⟩ ∧
    parse ["аа", "сум", "ил", "эм"] = some ⟨.possession ⟨.youPlural, false,
    .neutral, .implicit, false, ⟨[], ⟨"ил", .singular⟩⟩⟩, .neutral⟩ := by decide

example : parse ["амэ", "ми", "нум", "эм"] = some ⟨.modal ⟨.youPlural, .desire, false,
    .neutral, .implicit, false, .action (simpleAction .youPlural ⟨"нум", by decide⟩)⟩, .neutral⟩ ∧
    parse ["аа", "ми", "нум", "эм"] = some ⟨.modal ⟨.youPlural, .desire, false,
    .neutral, .implicit, false, .action (simpleAction .youPlural ⟨"нум", by decide⟩)⟩, .neutral⟩ := by decide

example : parse ["авэ", "ми", "нум", "эм"] = some ⟨.modal ⟨.polite, .desire, false,
    .neutral, .implicit, false, .action (simpleAction .polite ⟨"нум", by decide⟩)⟩, .neutral⟩ ∧
    parse ["ааа", "ми", "нум", "эм"] = some ⟨.modal ⟨.polite, .desire, false,
    .neutral, .implicit, false, .action (simpleAction .polite ⟨"нум", by decide⟩)⟩, .neutral⟩ := by decide

example : parse ["у", "ми", "нум", "эм"] = some ⟨.modal ⟨.man, .desire, false,
    .neutral, .implicit, false, .action (simpleAction .man ⟨"нум", by decide⟩)⟩, .neutral⟩ := by decide

example : parse ["о", "ми", "нум", "эм"] = some ⟨.modal ⟨.woman, .desire, false,
    .neutral, .implicit, false, .action (simpleAction .woman ⟨"нум", by decide⟩)⟩, .neutral⟩ := by decide

example : parse ["а", "ми", "ил", "эм"] = some ⟨.modal ⟨.listener, .desire, false,
    .neutral, .implicit, false, .noun ⟨[], ⟨"ил", .singular⟩⟩⟩, .neutral⟩ := by decide

example : parse ["а", "ми", "ви", "там", "эм"] = some ⟨.modal ⟨.listener, .desire,
    false, .neutral, .implicit, false, .noun ⟨["ви"], ⟨"там", .singular⟩⟩⟩, .neutral⟩ := by decide

example : parse ["а", "ми", "тамам", "эм"] = some ⟨.modal ⟨.listener, .desire,
    false, .neutral, .implicit, false, .noun ⟨[], ⟨"там", .plural⟩⟩⟩, .neutral⟩ := by decide

example : parse ["а", "ли", "ми", "нум", "эм"] = some ⟨.modal ⟨.listener, .desire, true,
    .neutral, .implicit, false, .action (simpleAction .listener ⟨"нум", by decide⟩)⟩, .neutral⟩ := by decide

example : parse ["а", "ми", "ли", "нум", "эм"] = some ⟨.modal ⟨.listener, .desire, false,
    .neutral, .implicit, false, .action (simpleAction .listener ⟨"нум", by decide⟩ true)⟩, .neutral⟩ := by decide

example : parse ["а", "ли", "ли", "ки", "эм"] =
    some ⟨.event (.movement ⟨.listener, false, .neutral, .go, .implicit, false, none⟩), .neutral⟩ := by decide

example : parse ["а", "ли", "ли", "сум", "ил", "эм"] = some listenerHasWater := by decide

example : parse ["а", "лип", "ли", "ки", "эм"] = some ⟨.modal ⟨.listener, .ability, false,
    .neutral, .implicit, false, .action (simpleAction .listener ⟨"ки", by decide⟩ true)⟩, .neutral⟩ := by decide

example : parse ["а", "ли", "лип", "ки", "эм"] = some ⟨.modal ⟨.listener, .ability, true,
    .neutral, .implicit, false, .action (simpleAction .listener ⟨"ки", by decide⟩)⟩, .neutral⟩ := by decide

example : (parse ["а", "ми", "тэ", "о", "нум", "эт", "эм"]).map Utterance.render =
    some ["а", "ми", "тэ", "о", "нум", "эт", "эм"] := by decide

example : parse ["а", "ми", "тэ", "о", "нум", "эт", "эм"] =
    some listenerWantsOtherPersonToEat := by decide

example : actionFromWords .listener ["тэ", "о", "нум", "эт"] (by decide) =
    .grouped ⟨.woman, ⟨⟨"о", ["нум"]⟩, true, true⟩,
      (Frames.parse ["нум"]).getD .empty⟩ := by decide

example : (parse ["а", "ми", "тэ", "а", "ву", "на", "нум", "эт", "эм"]).map
    Utterance.render = some ["а", "ми", "тэ", "а", "ву", "на", "нум", "эт", "эм"] := by decide

example : parse ["а", "ми", "тэ", "а", "ву", "на", "нум", "эт", "эм"] =
    some listenerWantsTwoActions := by decide

example : parse ["а", "сум", "тамам", "эм"] = some ⟨.possession ⟨.listener, false,
    .neutral, .implicit, false, ⟨[], ⟨"там", .plural⟩⟩⟩, .neutral⟩ := by decide

example : parse ["а", "сум", "ви", "там", "эм"] = some ⟨.possession ⟨.listener, false,
    .neutral, .implicit, false, ⟨["ви"], ⟨"там", .singular⟩⟩⟩, .neutral⟩ := by decide

example : parse ["а", "ми", "нум", "ла", "эм"] = none := by decide

example : parse ["а", "ми", "нум", "мали", "эм"] = none := by decide

example : parse ["а", "сум", "там", "ла", "эм"] = none := by decide

def parserAmbiguityProbes : List (List String) :=
  [["а", "ки"], ["а", "сум", "ил"], ["а", "ми", "нум"], ["у", "ми", "нум"],
   ["о", "ми", "нум"], ["а", "ми", "ил"], ["а", "ли", "ми", "нум"],
   ["а", "лип", "ли", "ки"], ["а", "ли", "лип", "ки"], ["а", "ли", "ли", "ки"],
   ["а", "тал", "ки"], ["а", "тил", "ки"], ["а", "мэру", "ки"],
   ["а", "ли", "тал", "ки"], ["а", "тал", "ли", "ки"],
   ["а", "ли", "тил", "ки"], ["а", "тил", "ли", "ки"],
   ["а", "ли", "мэру", "ки"], ["а", "мэру", "ли", "ки"],
   ["а", "ли", "ли", "ми", "ки"], ["а", "ли", "ли", "лип", "ки"],
   ["а", "ли", "ли", "тал", "ки"], ["а", "ли", "ли", "тил", "ки"],
   ["а", "ли", "ли", "мэру", "ки"],
   ["а", "ли", "ми", "ки"], ["а", "ми", "ли", "ки"],
   ["а", "ли", "ли", "сум", "ил"], ["а", "ми", "ви", "там"],
   ["а", "ми", "тамам"], ["а", "ми", "тэ", "о", "нум", "эт"],
   ["а", "ми", "тэ", "а", "ву", "на", "нум", "эт"], ["а", "сум", "тамам"],
   ["а", "сум", "ви", "там"]]

theorem parser_probes_have_one_reading :
    parserAmbiguityProbes.all (fun words => (parseCandidates words).length == 1) = true := by decide

example : (parse ["а", "ми", "тэ", "а", "ву", "на", "нум", "эт", "эм"]).map
    (fun utterance =>
      match utterance.predicate with
      | .modal clause =>
          match clause.complement with
          | .action (.grouped action) =>
              action.coordinatedActions?.map fun (connector, actions) =>
                (connector, actions.map (fun simple => simple.verb.word))
          | _ => none
      | _ => none) = some (some (.all, ["ву", "нум"])) := by decide

example : (parseCandidates ["а", "ми", "нум", "ла"]).length = 0 := by decide

example : parseAddressed (some .group) ["ки", "эм"] = none := by decide

example : parseAddressed (some .polite) ["ки", "эм"] = none := by decide

theorem addressed_question_saves_one (active : Directives.Addressee) (utterance : Utterance)
    (single : active = .one) (listener : utterance.predicate.render.head? = some "а")
    (unambiguous : parse
      (utterance.predicate.render.tail ++ [utterance.question.word]) = none) :
    (renderAddressed (some active) utterance).length + 1 = utterance.render.length := by
  cases written : utterance.predicate.render with
  | nil => simp [written] at listener
  | cons first rest =>
    have firstIsListener : first = "а" := by simpa [written] using listener
    have unambiguousRest : parse (rest ++ [utterance.question.word]) = none := by
      simpa [written] using unambiguous
    subst first
    simp [renderAddressed, single, Utterance.render, written, unambiguousRest] <;> omega

theorem addressed_render_roundtrip (active : Directives.Addressee) (utterance : Utterance)
    (readable : parse utterance.render = some utterance) :
    parseAddressed (some active) (renderAddressed (some active) utterance) = some utterance := by
  cases active with
  | group => simp [renderAddressed, parseAddressed, readable]
  | polite => simp [renderAddressed, parseAddressed, readable]
  | one =>
    cases written : utterance.predicate.render with
    | nil =>
      have noPredicate : readPredicate [] = none := by decide
      simp [Utterance.render, written, parse, noPredicate] at readable
    | cons first rest =>
      by_cases listener : first = "а"
      · subst first
        cases shortRead : parse (rest ++ [utterance.question.word]) with
        | none =>
          have shortened : renderAddressed (some .one) utterance =
              rest ++ [utterance.question.word] := by
            simp [renderAddressed, written, shortRead]
          have question : ((rest ++ [utterance.question.word]).getLast?.bind
              Particles.readQuestion).isSome = true := by
            simp [Particles.read_question_word]
          have fullForm : utterance.render = "а" :: (rest ++ [utterance.question.word]) := by
            simp [Utterance.render, written]
          have explicitRead : parse ("а" :: (rest ++ [utterance.question.word])) = some utterance := by
            rw [← fullForm]
            exact readable
          rw [shortened]
          exact addressed_short_parse _ shortRead question explicitRead
        | some parsed =>
          have kept : renderAddressed (some .one) utterance = utterance.render := by
            simp [renderAddressed, Utterance.render, written, shortRead]
          rw [kept]
          exact addressed_keeps_success .one _ readable
      · have kept : renderAddressed (some .one) utterance = utterance.render := by
          simp [renderAddressed, Utterance.render, written, listener]
        rw [kept]
        exact addressed_keeps_success .one _ readable

end Laiu.YesNoQuestions
