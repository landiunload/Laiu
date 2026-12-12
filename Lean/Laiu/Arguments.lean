import Laiu.TemporalAdverbs
import Laiu.TransferWords
import Laiu.Binding
import Laiu.Pronouns

namespace Laiu.Modality
open Syntax

inductive Participant where
  | person (value : Person)
  | nominal (phrase : Morphology.NounPhrase)
  deriving DecidableEq, Repr

def Participant.words : Participant → List String
  | .person value => [value.word]
  | .nominal phrase => phrase.words

/-- Roles in the supported active fragment. A direction and a recipient can
    share a marker, but the governing verb fixes which role it introduces. -/
inductive Argument where
  | bound (link : Binding.Link) (marked : Bool)
  | object (value : Participant) (marked : Bool)
  | transfer (role : TransferAnswers.Role) (value : Participant)
  | spatial (relation : Relation) (value : Participant)
  | temporal (adverb : TemporalAdverbs.Adverb)
  | property (adjective : String)
  | location (adverb : String)
  deriving DecidableEq, Repr

def Argument.words : Argument → List String
  | .bound link marked => (if marked then [Voice.patientMarker] else []) ++ [link.word]
  | .object value marked => (if marked then [Voice.patientMarker] else []) ++ value.words
  | .transfer role value => role.marker :: value.words
  | .spatial relation value => relation.word :: value.words
  | .temporal adverb => adverb.place .final []
  | .property adjective => [adjective]
  | .location adverb => [adverb]

/-- The optional audible boundary belongs to spelling, never to the predicate. -/
def Argument.semantic : Argument → Argument
  | .object value _ => .object value false
  | .bound link _ => .bound link false
  | other => other

theorem marking_preserves_object (value : Participant) :
    (Argument.object value true).semantic = (Argument.object value false).semantic := rfl

def spatialArguments : Option (Relation × Place) → List Argument
  | none => []
  | some (relation, place) => [.spatial relation (.nominal ⟨[], ⟨place.word, .singular⟩⟩)]

theorem spatial_words_preserved (place : Option (Relation × Place)) :
    (spatialArguments place).flatMap Argument.words = spatialWords place := by
  cases place with
  | none => rfl
  | some pair =>
    rcases pair with ⟨relation, place⟩
    cases place <;> rfl

private def takeParticipant (words : List String) : Option (Participant × List String) := do
  let first :: tail := words | none
  if let some person := readPerson (Pronouns.normalizeWord first) then
    return (.person person, tail)
  let adjectives := words.takeWhile Morphology.adjectives.contains
  let noun :: rest := words.drop adjectives.length | none
  let phrase ← Morphology.readNounPhrase (adjectives ++ [noun])
  return (.nominal phrase, rest)

private def takeRole (marker : String) (words : List String) :
    Option (Option Participant × List String) := do
  if words.head? != some marker then return (none, words)
  let (value, rest) ← takeParticipant words.tail
  return (some value, rest)

def emotionalVerbs : List String := ["тим", "ро", "мэло", "рэл", "нэм", "мэу"]

def locationAdverbs : List String := ["боу", "ниу", "ину", "эну", "тоу", "воу"]

/-- Parse the complete tail. Missing markers, duplicate objects and extra tokens
    cannot be carried forward as uninterpreted lexical arguments. -/
def readArguments (subject : Person) (verb : String) (time : Time) (words : List String) :
    Option (List Argument) := do
  if verb == "мут" then none
  let (core, extra) ← match TemporalAdverbs.splitAdverb words with
    | some (adverb, rest) => do
      if adverb.place .final rest != words || (adverb.normalizeTime time).isNone then none
      pure (rest, [Argument.temporal adverb])
    | none => some (words, [])
  let transfer := (TransferAnswers.readAction verb).isSome
  let motion := [Travel.go, .move, .returnTo].any (·.word == verb)
  let (obj, rest) ← if core.isEmpty || core.head?.any (["куа", "эн", "ин"].contains ·) then
      some ([], core)
    else if verb == "ри" && core.length == 1 && core.head?.any locationAdverbs.contains then
      some ([Argument.location (core.headD "")], [])
    else if verb == "ри" && core.length == 1 && core.head?.any Morphology.adjectives.contains then
      some ([Argument.property (core.headD "")], [])
    else do
      if motion || verb == "но" || verb == "мэу" then none
      let (marked, tail) := takeFlag Voice.patientMarker core
      if let some link := tail.head?.bind (Binding.readLink subject) then
        if (Voice.readVerb verb).isNone then none
        pure ([Argument.bound link marked], tail.tail)
      else
        let (value, rest) ← takeParticipant tail
        if let .person person := value then
          if ((Voice.readVerb verb).isSome || emotionalVerbs.contains verb) &&
              !Binding.independent subject.word person.word then none
        pure ([Argument.object value marked], rest)
  if (transfer || verb == "сум") && obj.isEmpty then none
  let (source, rest) ← takeRole Relation.source.word rest
  let (goal, rest) ← takeRole Relation.direction.word rest
  let (place, rest) ← takeRole Relation.location.word rest
  if verb == "ри" && obj.isEmpty && place.isNone then none
  if !rest.isEmpty || (!(motion || transfer) && goal.isSome) then none
  let roles := if transfer then
      source.toList.map (Argument.transfer .source) ++ goal.toList.map (Argument.transfer .recipient)
    else source.toList.map (Argument.spatial .source) ++ goal.toList.map (Argument.spatial .direction)
  return obj ++ roles ++ place.toList.map (Argument.spatial .location) ++ extra

end Laiu.Modality
