import Laiu.TemporalAdverbs
import Laiu.TransferWords
import Laiu.Binding
import Laiu.Pronouns
import Laiu.MorphemeSemantics

namespace Laiu.Modality
open Syntax

inductive Participant where
  | person (value : Person)
  | nominal (phrase : Morphology.NounPhrase)
  deriving DecidableEq, Repr

def Participant.words : Participant → List String
  | .person value => [value.word]
  | .nominal phrase => phrase.words

structure PropertyPhrase where
  adjective : String
  degree : Option MorphemeSemantics.AdjectiveDegree
  reference : Option Participant
  deriving DecidableEq, Repr

def PropertyPhrase.meaning (property : PropertyPhrase) : Option MorphemeSemantics.AnyMeaning :=
  match property.degree with
  | none => MorphemeSemantics.lexicalRootMeaning property.adjective
  | some degree =>
    MorphemeSemantics.composeAdjectiveDegree degree property.adjective
      (property.reference.map Participant.words)

def PropertyPhrase.words (property : PropertyPhrase) : List String :=
  match property.degree with
  | none => [property.adjective]
  | some degree =>
      Morphology.AdjectiveDegree.words degree property.adjective
        (property.reference.map Participant.words)

/-- Roles in the supported active fragment. A direction and a recipient can
    share a marker, but the governing verb fixes which role it introduces. -/
inductive Argument where
  | bound (link : Binding.Link) (marked : Bool)
  | object (value : Participant) (marked : Bool)
  | transfer (role : TransferAnswers.Role) (value : Participant)
  | spatial (relation : Relation) (value : Participant)
  | temporal (adverb : TemporalAdverbs.Adverb)
  | property (phrase : PropertyPhrase)
  | location (adverb : String)
  deriving DecidableEq, Repr

def Argument.words : Argument → List String
  | .bound link marked => (if marked then [Voice.patientMarker] else []) ++ [link.word]
  | .object value marked => (if marked then [Voice.patientMarker] else []) ++ value.words
  | .transfer role value => role.marker :: value.words
  | .spatial relation value => relation.word :: value.words
  | .temporal adverb => adverb.place .final []
  | .property phrase => phrase.words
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
  match Morphology.nounPhrasePrefixCandidates words with
  | [(phrase, rest)] => some (.nominal phrase, rest)
  | _ => none

private def takeRole (marker : String) (words : List String) :
    Option (Option Participant × List String) := do
  if words.head? != some marker then return (none, words)
  let (value, rest) ← takeParticipant words.tail
  return (some value, rest)

private def takeMarkedReference (marker : String) (words : List String) :
    Option (Option Participant × List String) := do
  if words.head? != some marker then return (none, words)
  let (value, rest) ← takeParticipant words.tail
  return (some value, rest)

private def readSuperlativeAdjective (word : String) : Option String :=
  Morphology.adjectives.find? (fun adjective => Morphology.superlative adjective == word)

private def takePropertyPhrase (words : List String) :
    Option (PropertyPhrase × List String) := do
  let first :: tail := words | none
  if let some degree := Morphology.AdjectiveDegree.fromMarker first then
    let adjective :: rest := tail | none
    if !Morphology.adjectives.contains adjective then none
    let (reference, rest) ← match degree with
      | .more | .less => takeMarkedReference "эн" rest
      | .equative =>
        let (value, rest) ← takeParticipant rest
        some (some value, rest)
      | .superlative => some (none, rest)
    return (⟨adjective, some degree, reference⟩, rest)
  if Morphology.adjectives.contains first then
    return (⟨first, none, none⟩, tail)
  if let some adjective := readSuperlativeAdjective first then
    let (reference, rest) ← takeMarkedReference "ин" tail
    return (⟨adjective, some .superlative, reference⟩, rest)
  none

def emotionalVerbs : List String := ["тим", "ро", "мэло", "рэл", "нэм", "мэу"]

def locationAdverbs : List String := ["боу", "ниу", "ину", "эну", "тоу", "воу"]

private def beginsRole (word : String) : Bool :=
  [Relation.source.word, Relation.direction.word, Relation.location.word].contains word

/-- In ри сим ари the adjective modifies the noun. Only try this reading
    when the property has left a nonempty tail that cannot start a role.
    A degree reference has already been consumed by takePropertyPhrase. -/
private def copularHead (p : PropertyPhrase) (rest : List String) : Argument × List String :=
  if rest.isEmpty || rest.head?.any beginsRole then (.property p, rest)
  else match p.words, rest with
    | [a], n :: tail =>
      match Morphology.readNounPhrase [a,n] with
      | some group => (.object (.nominal group) false, tail)
      | none => (.property p, rest)
    | _, _ => (.property p, rest)

private theorem copular_property_preserved (p : PropertyPhrase) (rest : List String)
    (h : rest.isEmpty || rest.head?.any beginsRole) :
    copularHead p rest = (.property p, rest) := by
  simp [copularHead, h]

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
  let property := if verb == "ри" then takePropertyPhrase core else none
  let (obj, rest) ← if let some (phrase, rest) := property then
      let (arg, remaining) := copularHead phrase rest
      some ([arg], remaining)
    else if core.isEmpty || core.head?.any beginsRole then
      some ([], core)
    else if verb == "ри" && core.length == 1 && core.head?.any locationAdverbs.contains then
      some ([Argument.location (core.headD "")], [])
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
  -- A spoken message has an addressee, not a spatial destination.
  -- Keep source, place and bare speech outside this two-argument fragment.
  if verb == "мит" && goal.isSome then
    let [.object (.nominal _) false] := obj | none
    let some (.person p) := goal | none
    guard (source.isNone && place.isNone && rest.isEmpty)
    return obj ++ [.transfer .recipient (.person p)] ++ extra
  if !rest.isEmpty || (!(motion || transfer) && goal.isSome) then none
  let roles := if transfer then
      source.toList.map (Argument.transfer .source) ++ goal.toList.map (Argument.transfer .recipient)
    else source.toList.map (Argument.spatial .source) ++ goal.toList.map (Argument.spatial .direction)
  return obj ++ roles ++ place.toList.map (Argument.spatial .location) ++ extra

example : (readArguments .speaker "ри" .implicit ["сим","ари","ин","тив"]).map
    (fun args => args.map Argument.words) = some [["сим","ари"],["ин","тив"]] := by decide
example : (readArguments .speaker "ри" .past ["сиим","ари"]).map
    (fun args => args.map Argument.words) = some [["сиим","ари"]] := by decide
example : (readArguments .speaker "ри" .implicit ["сиим","ин","тив"]).map
    (fun args => args.map Argument.words) = some [["сиим","ин","тив"]] := by decide
example : (readArguments .speaker "ри" .implicit ["сим","ин","тив"]).map
    (fun args => args.map Argument.words) = some [["сим"],["ин","тив"]] := by decide

example : readArguments .speaker "мит" .implicit ["бэ","куа","а"] =
    some [.object (.nominal ⟨[],⟨"бэ",.singular⟩⟩) false,
      .transfer .recipient (.person .listener)] := by decide

example : readArguments .speaker "мит" .implicit ["куа","а"] = none ∧
    readArguments .speaker "мит" .implicit ["бэ","эн","у","куа","а"] = none ∧
    readArguments .speaker "мит" .implicit ["бэ","куа","а","куа","о"] = none := by decide

private def readPropertyMeaning (words : List String) : Option MorphemeSemantics.AnyMeaning :=
  (readArguments .speaker "ри" .implicit words).bind fun arguments =>
    arguments.head?.bind fun argument =>
      match argument with
      | .property property => property.meaning
      | _ => none

example : (readArguments .speaker "ри" .implicit ["ув", "лик", "эн", "а"]).map
    (List.flatMap Argument.words) = some ["ув", "лик", "эн", "а"] := by decide

example : (readArguments .speaker "ри" .implicit ["ов", "лик", "эн", "а"]).map
    (List.flatMap Argument.words) = some ["ов", "лик", "эн", "а"] := by decide

example : (readArguments .speaker "ри" .implicit ["нал", "лик", "а"]).map
    (List.flatMap Argument.words) = some ["нал", "лик", "а"] := by decide

example : (readArguments .speaker "ри" .implicit ["лиик", "ин", "ии"]).map
    (List.flatMap Argument.words) = some ["лиик", "ин", "ии"] := by decide

example : (readArguments .speaker "ри" .implicit
    ["ув", "лик", "эн", "сим", "ир"]).map
    (List.flatMap Argument.words) = some ["ув", "лик", "эн", "сим", "ир"] := by decide

example : readArguments .speaker "ри" .implicit ["ув", "лик", "эн"] = none := by decide
example : readArguments .speaker "ри" .implicit ["нал", "лик"] = none := by decide
example : readArguments .speaker "ри" .implicit ["лиик", "ин"] = none := by decide

example : (readArguments .speaker "мил" .implicit ["ув", "лик", "эн", "а", "ир"]).map
    (List.flatMap Argument.words) = some ["ув", "лик", "эн", "а", "ир"] := by decide

example : readPropertyMeaning ["ув", "лик", "эн", "а"] = some ⟨.adjective,
    .degree .more (.adjectiveRoot "лик") (some ["а"])⟩ := by decide

example : readPropertyMeaning ["ов", "лик", "эн", "а"] = some ⟨.adjective,
    .degree .less (.adjectiveRoot "лик") (some ["а"])⟩ := by decide

example : readPropertyMeaning ["нал", "лик", "а"] = some ⟨.adjective,
    .degree .equative (.adjectiveRoot "лик") (some ["а"])⟩ := by decide

example : readPropertyMeaning ["лиик", "ин", "ии"] = some ⟨.adjective,
    .degree .superlative (.adjectiveRoot "лик") (some ["ии"])⟩ := by decide

example : readPropertyMeaning ["ув", "лик", "эн", "сим", "ир"] =
    some ⟨.adjective, .degree .more (.adjectiveRoot "лик")
      (some ["сим", "ир"])⟩ := by decide

end Laiu.Modality
