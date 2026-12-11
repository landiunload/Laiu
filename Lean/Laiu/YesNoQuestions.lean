import Laiu.Dialogue
import Laiu.Particles
import Laiu.Preference
import Laiu.Pronouns

namespace Laiu.YesNoQuestions

open Syntax

structure Possession where
  owner : Person
  negative : Bool
  phase : Phase
  time : Time
  result : Bool
  item : String
  deriving DecidableEq, Repr

def Possession.render (reading : Possession) : List String :=
  [reading.owner.word] ++ (if reading.negative then ["ли"] else []) ++ reading.phase.words ++
    ["сум"] ++ reading.time.words ++ (if reading.result then ["ка"] else []) ++ [reading.item]

private def readPossession : List String → Option Possession
  | subject :: tail => do
    let owner ← readPerson (Pronouns.normalizeWord subject)
    let (negative, tail) := takeNegation tail
    let (phase, tail) := takePhase tail
    let "сум" :: tail := tail | none
    let (time, tail) := takeTime tail
    let (result, tail) := takeFlag "ка" tail
    let [item] := tail | none
    if Morphology.nouns.contains item then some ⟨owner, negative, phase, time, result, item⟩ else none
  | [] => none

inductive Predicate where
  | event (clause : Dialogue.Clause)
  | possession (reading : Possession)
  | desire (address : Directives.Addressee) (action : List String)
  deriving DecidableEq, Repr

def Predicate.render : Predicate → List String
  | .event clause => clause.render
  | .possession reading => reading.render
  | .desire address action => [address.person.word, "ми"] ++ action

private def sameNormalizedForms (first second : List String) : Bool :=
  Pronouns.normalize first == Pronouns.normalize second

private def readDesire (words : List String) : Option Predicate := do
  let (address, action) ← Preference.parseAt Logic.Tense.present none ("им" :: words)
  if action.first != address.person.word then none else
    if sameNormalizedForms (Predicate.render (.desire address action.rest)) words then
      some (.desire address action.rest) else none

private def readPredicate (words : List String) : Option Predicate := do
  let predicate ← (Dialogue.Clause.parse words).map .event <|>
    (readPossession words).map .possession <|>
    readDesire words
  if sameNormalizedForms predicate.render words then some predicate else none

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
  let utterance := ⟨predicate, question⟩
  if sameNormalizedForms utterance.render tokens then some utterance else none

def parseAddressed (active : Option Directives.Addressee) (tokens : List String) : Option Utterance :=
  match parse tokens with
  | some utterance => some utterance
  | none =>
    if active == some .one && (tokens.getLast?.bind Particles.readQuestion).isSome then
      parse ("а" :: tokens)
    else none

def renderAddressed (active : Option Directives.Addressee) (utterance : Utterance) : List String :=
  let full := utterance.render
  if active == some .one && utterance.predicate.render.head? == some "а" then full.tail else full

example : parse ["а", "сум", "ил", "эм"] =
    some ⟨.possession ⟨.listener, false, .neutral, .implicit, false, "ил"⟩, .neutral⟩ := by decide

example : parseAddressed (some .one) ["сум", "ил", "эм"] =
    parse ["а", "сум", "ил", "эм"] := by decide

example : parse ["а", "ми", "нум", "эм"] =
    some ⟨.desire .one ["нум"], .neutral⟩ := by decide

example : parseAddressed (some .one) ["ми", "нум", "эм"] =
    parse ["а", "ми", "нум", "эм"] := by decide

example : parseAddressed (some .one) ["у", "ки", "эм"] =
    parse ["у", "ки", "эм"] := by decide

example : parseAddressed (some .group) ["аа", "ки", "эм"] =
    parse ["аа", "ки", "эм"] := by decide

example : parseAddressed (some .polite) ["ааа", "ки", "эм"] =
    parse ["ааа", "ки", "эм"] := by decide

example : parse ["амэ", "ки", "эм"] = parse ["аа", "ки", "эм"] := by decide

example : parse ["авэ", "ки", "эм"] = parse ["ааа", "ки", "эм"] := by decide

example : parse ["амэ", "сум", "ил", "эм"] = parse ["аа", "сум", "ил", "эм"] := by decide

example : parse ["амэ", "ми", "нум", "эм"] = parse ["аа", "ми", "нум", "эм"] := by decide

example : parse ["авэ", "ми", "нум", "эм"] = parse ["ааа", "ми", "нум", "эм"] := by decide

example : parseAddressed (some .group) ["ки", "эм"] = none := by decide

example : parseAddressed (some .polite) ["ки", "эм"] = none := by decide

theorem addressed_question_saves_one (active : Directives.Addressee) (utterance : Utterance)
    (single : active = .one) (listener : utterance.predicate.render.head? = some "а") :
    (renderAddressed (some active) utterance).length + 1 = utterance.render.length := by
  simp [renderAddressed, single, listener, Utterance.render]

end Laiu.YesNoQuestions
