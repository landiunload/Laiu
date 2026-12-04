import Laiu.Directives
import Laiu.Particles
import Laiu.Pronouns
import Laiu.Repetitions

namespace Laiu.Preference

open Directives

/-- A complete action already analysed in the speaker's frame of reference. -/
structure Action where
  first : String
  rest : List String
  deriving DecidableEq, Repr

def Action.words (action : Action) : List String := action.first :: action.rest

def short (address : Addressee) : List String := ["им", address.person.clearWord, "ми"]

def full (address : Addressee) (action : Action) : List String :=
  short address ++ ["тэ"] ++ action.words ++ ["эт"]

def named (address : Addressee) (action : Action) : List String :=
  short address ++ action.rest

private def predicateBody (words : List String) : List String :=
  let (_, body) := Syntax.takeFlag "ли" words
  let (_, body) := Syntax.takeFlag Repetitions.againWord body
  (Syntax.takePhase body).2

private def isSinglePredicate (words : List String) : Bool :=
  match predicateBody words with
  | verb :: rest =>
    let (_, rest) := Syntax.takeTime rest
    let (_, tail) := Syntax.takeFlag "ка" rest
    let predicateWords := ["тэ", "эт", "им", "ним", "мо", "ли", "тиа", "нэо", "ло", "лэ", "лу", "ка",
      Repetitions.againWord]
    Morphology.verbs.contains verb && tail.all fun word =>
      !Morphology.verbs.contains word && !predicateWords.contains word &&
        (Particles.readQuestion word).isNone && Morphology.reservedForms.contains word
  | [] => false

/-- A longer verb can sound like a shorter verb followed by another valid word,
    even when no sounds within either word are lengthened. -/
private def hasShiftableVerbBoundary (words : List String) : Bool :=
  match predicateBody words with
  | verb :: next :: rest => Morphology.verbs.any fun shorter =>
    match shorter.toList.isPrefixOf? verb.toList with
    | some (first :: suffix) => isSinglePredicate (shorter :: (String.ofList (first :: suffix) ++ next) :: rest)
    | _ => false
  | _ => false

def parse (reference : Option Action) : List String → Option (Addressee × Action)
  | ["им", listener, "ми"] => do
    let address ← readAddressee (Pronouns.normalizeWord listener)
    let action ← reference
    return (address, action)
  | "им" :: listener :: "ми" :: "тэ" :: first :: rest => do
    let address ← readAddressee (Pronouns.normalizeWord listener)
    if rest.getLast? == some "эт" then
      return (address, ⟨first, rest.dropLast⟩)
    else none
  | "им" :: listener :: "ми" :: predicate@(_ :: _) => do
    let address ← readAddressee (Pronouns.normalizeWord listener)
    if isSinglePredicate predicate then some (address, ⟨address.person.word, predicate⟩) else none
  | _ => none

private def clearNamed (reference : Option Action) (address : Addressee) (wanted : Action) : Bool :=
  let explicit := full address wanted
  let candidate := named address wanted
  wanted.first == address.person.word && !wanted.rest.isEmpty &&
    (Phonology.sharedVowelBoundaries candidate).length ≤ (Phonology.sharedVowelBoundaries explicit).length &&
    (Phonology.sharedConsonantBoundaries candidate).isEmpty && !hasShiftableVerbBoundary wanted.rest &&
    (Phonology.unwantedResemblance candidate).isNone && parse reference candidate == some (address, wanted)

def compact (reference : Option Action) (address : Addressee) (wanted : Action) : List String :=
  if reference = some wanted then short address
  else if clearNamed reference address wanted then named address wanted
  else full address wanted

private theorem read_clear_addressee (address : Addressee) :
    readAddressee (Pronouns.normalizeWord address.person.clearWord) = some address := by
  cases address <;> decide

theorem parse_short (reference : Option Action) (address : Addressee) :
    parse reference (short address) = reference.map fun action => (address, action) := by
  cases reference <;> simp [short, parse, read_clear_addressee]

theorem parse_full (reference : Option Action) (address : Addressee) (action : Action) :
    parse reference (full address action) = some (address, action) := by
  simp [full, short, Action.words, parse, read_clear_addressee]

theorem compact_preserves_preference (reference : Option Action) (address : Addressee)
    (wanted : Action) : parse reference (compact reference address wanted) = some (address, wanted) := by
  by_cases same : reference = some wanted
  · simp [compact, same, parse_short]
  · by_cases canName : clearNamed reference address wanted
    · simp [compact, same, canName]
      simp [clearNamed] at canName
      exact canName.2
    · simp [compact, same, canName, parse_full]

theorem compact_first_word (reference : Option Action) (address : Addressee) (wanted : Action) :
    (compact reference address wanted).head? = some "им" := by
  by_cases same : reference = some wanted <;>
    simp [compact, same, short, named, full]
  split <;> rfl

theorem other_subject_keeps_frame (reference : Option Action) (address : Addressee) (wanted : Action)
    (different : reference ≠ some wanted) (other : wanted.first ≠ address.person.word) :
    compact reference address wanted = full address wanted := by
  simp [compact, different, clearNamed, other]

theorem naming_predicate_saves_three (address : Addressee) (action : Action) :
    (named address action).length + 3 = (full address action).length := by
  simp [named, full, short, Action.words]

theorem cannot_shorten_to_a_different_action (reference : Option Action) (address : Addressee)
    (wanted : Action) (different : reference ≠ some wanted) :
    parse reference (short address) ≠ some (address, wanted) := by
  cases reference <;> simp_all [parse_short]

theorem different_action_stays_named (reference : Option Action) (address : Addressee)
    (wanted : Action) (different : reference ≠ some wanted) :
    compact reference address wanted ≠ short address := by
  intro dropped
  have recovered := compact_preserves_preference reference address wanted
  rw [dropped] at recovered
  exact cannot_shorten_to_a_different_action reference address wanted different recovered

theorem words_saved (address : Addressee) (action : Action) :
    (short address).length + action.words.length + 2 = (full address action).length := by
  simp [full, short]
  omega

example : parse (some ⟨"ила", ["ки", "лу"]⟩) ["им", "авэ", "ми"] =
    some (.polite, ⟨"ила", ["ки", "лу"]⟩) := by decide
example : compact (some ⟨"и", ["му", "ил", "куа", "а"]⟩) .one ⟨"а", ["нум"]⟩ =
    ["им", "а", "ми", "нум"] := by decide
example : parse none ["им", "а", "ми", "ву", "на", "нум"] = none := by decide
example : parse none ["им", "а", "ми", "и", "нум"] = none := by decide
example : parse none ["им", "а", "ми", "нум", "лу", "ло"] = none := by decide
example : compact none .one ⟨"а", ["мил", "ло"]⟩ = full .one ⟨"а", ["мил", "ло"]⟩ := by decide
example : compact none .one ⟨"а", ["мил", "о"]⟩ = full .one ⟨"а", ["мил", "о"]⟩ := by decide
set_option maxRecDepth 2000 in
example : compact none .one ⟨"а", ["мил", "ас", "о"]⟩ = ["им", "а", "ми", "мил", "ас", "о"] := by decide

end Laiu.Preference
