import Laiu.Morphology

namespace Laiu.MorphemeSemantics

open Morphology

inductive PartOfSpeech where
  | verb | noun | adjective | adverb | relational | vocative
  deriving DecidableEq, Repr

abbrev AdjectiveDegree := Morphology.AdjectiveDegree

/-! `Meaning` keeps lexical roots as atoms and stores each productive operator around
    the meaning it takes as input. The index rules out category errors in a composed
    analysis; the algebra below supplies model-specific denotations. -/
inductive Meaning : PartOfSpeech → Type where
  | verbRoot (form : String) : Meaning .verb
  | nounRoot (form : String) : Meaning .noun
  | adjectiveRoot (form : String) : Meaning .adjective
  | relationalRoot (form : String) : Meaning .relational
  | stateProcess (base : Meaning .verb) : Meaning .noun
  | agent (base : Meaning .verb) : Meaning .noun
  | role (base : Meaning .verb) : Meaning .noun
  | instrument (base : Meaning .verb) : Meaning .noun
  | location (base : Meaning .verb) : Meaning .noun
  | result (base : Meaning .verb) : Meaning .noun
  | quality (base : Meaning .adjective) : Meaning .noun
  | mannerFromAdjective (base : Meaning .adjective) : Meaning .adverb
  | mannerFromRelation (base : Meaning .relational) : Meaning .adverb
  | plural (base : Meaning .noun) : Meaning .noun
  | superlative (base : Meaning .adjective) : Meaning .adjective
  | degree (operator : AdjectiveDegree) (base : Meaning .adjective)
      (reference : Option (List String)) : Meaning .adjective
  | affectionateAddress (base : Meaning .noun) : Meaning .vocative
  deriving DecidableEq, Repr

abbrev AnyMeaning := Σ partOfSpeech, Meaning partOfSpeech

inductive Operator where
  | stateProcess | agent | role | instrument | location | result | quality
  | manner | plural | superlative | affectionate
  deriving DecidableEq, Repr

def Operator.fromSuffix (suffix : String) : Option Operator :=
  if suffix == Morphology.stateProcessSuffix then some .stateProcess else
  if suffix == Morphology.agentSuffix then some .agent else
  if suffix == Morphology.activityRoleSuffix then some .role else
  if suffix == Morphology.instrumentSuffix then some .instrument else
  if suffix == Morphology.locationSuffix then some .location else
  if suffix == Morphology.resultSuffix then some .result else
  if suffix == Morphology.qualitySuffix then some .quality else
  if suffix == Morphology.mannerSuffix then some .manner else
  if suffix == Morphology.pluralSuffix then some .plural else
  if suffix == Morphology.affectionateEnding then some .affectionate else
  none

def Operator.apply (operator : Operator) (base : AnyMeaning) : Option AnyMeaning :=
  match operator, base with
  | .stateProcess, ⟨.verb, .verbRoot word⟩ => some ⟨.noun, .stateProcess (.verbRoot word)⟩
  | .agent, ⟨.verb, .verbRoot word⟩ => some ⟨.noun, .agent (.verbRoot word)⟩
  | .role, ⟨.verb, .verbRoot word⟩ => some ⟨.noun, .role (.verbRoot word)⟩
  | .instrument, ⟨.verb, .verbRoot word⟩ => some ⟨.noun, .instrument (.verbRoot word)⟩
  | .location, ⟨.verb, .verbRoot word⟩ => some ⟨.noun, .location (.verbRoot word)⟩
  | .result, ⟨.verb, .verbRoot word⟩ => some ⟨.noun, .result (.verbRoot word)⟩
  | .quality, ⟨.adjective, .adjectiveRoot word⟩ =>
      some ⟨.noun, .quality (.adjectiveRoot word)⟩
  | .manner, ⟨.adjective, .adjectiveRoot word⟩ =>
      some ⟨.adverb, .mannerFromAdjective (.adjectiveRoot word)⟩
  | .manner, ⟨.relational, .relationalRoot word⟩ =>
      some ⟨.adverb, .mannerFromRelation (.relationalRoot word)⟩
  | .plural, ⟨.noun, .plural _⟩ => none
  | .superlative, ⟨.adjective, .superlative _⟩ => none
  | .plural, ⟨.noun, meaning⟩ => some ⟨.noun, .plural meaning⟩
  | .superlative, ⟨.adjective, meaning⟩ => some ⟨.adjective, .superlative meaning⟩
  | .affectionate, ⟨.noun, meaning⟩ => some ⟨.vocative, .affectionateAddress meaning⟩
  | _, _ => none

def Operator.form (operator : Operator) (base : String) : String :=
  match operator with
  | .stateProcess => Morphology.attach base Morphology.stateProcessSuffix
  | .agent => Morphology.attach base Morphology.agentSuffix
  | .role => Morphology.attach base Morphology.activityRoleSuffix
  | .instrument => Morphology.attach base Morphology.instrumentSuffix
  | .location => Morphology.attach base Morphology.locationSuffix
  | .result => Morphology.attach base Morphology.resultSuffix
  | .quality => Morphology.attach base Morphology.qualitySuffix
  | .manner => Morphology.attach base Morphology.mannerSuffix
  | .plural => Morphology.attach base Morphology.pluralSuffix
  | .superlative => Morphology.superlative base
  | .affectionate => Morphology.affectionateForm base

def composeAdjectiveDegree (degree : AdjectiveDegree) (adjective : String)
    (reference : Option (List String)) : Option AnyMeaning := do
  if !Morphology.adjectives.contains adjective then none
  some ⟨.adjective, .degree degree (.adjectiveRoot adjective) reference⟩

def lexicalRootMeaning (form : String) : Option AnyMeaning :=
  if Morphology.verbs.contains form then some ⟨.verb, .verbRoot form⟩ else
  if Morphology.nouns.contains form then some ⟨.noun, .nounRoot form⟩ else
  if Morphology.adjectives.contains form then some ⟨.adjective, .adjectiveRoot form⟩ else
  if Morphology.relationalAdverbBases.contains form then
    some ⟨.relational, .relationalRoot form⟩ else
  none

def adjectiveModifierMeaning (modifier : Morphology.AdjectiveModifier) : Option AnyMeaning :=
  match modifier.degree with
  | none => lexicalRootMeaning modifier.adjective
  | some degree =>
    composeAdjectiveDegree degree modifier.adjective
      (if modifier.reference.isEmpty then none else some modifier.reference)

def NounPhrase.adjectiveMeanings (phrase : Morphology.NounPhrase) : Option (List AnyMeaning) :=
  phrase.adjectives.mapM adjectiveModifierMeaning

def deriveFromRoot (base : String) (operator : Operator) : Option (String × AnyMeaning) := do
  let meaning ← lexicalRootMeaning base
  let derived ← operator.apply meaning
  return (operator.form base, derived)

/-! These are the five current dictionary entries that also have a productive analysis.
    Their semantic trees are computed by applying the same operators used by the rest of
    the model; the table supplies only the canonical base/operator analysis. -/
def sharedAnalysisSpecs : List (String × Operator) :=
  (sharedNounOrigins.filterMap fun (base, suffix) =>
    (Operator.fromSuffix suffix).map (base, ·)) ++ [("ви", .manner), ("наа", .manner)]

def sharedSemanticAliases : List (String × AnyMeaning) :=
  sharedAnalysisSpecs.filterMap fun (base, operator) => deriveFromRoot base operator

private def dictionaryMeaning (form : String) : Option AnyMeaning :=
  match sharedSemanticAliases.find? (fun entry => entry.1 == form) with
  | some entry => some entry.2
  | none => lexicalRootMeaning form

private def deriveEntry (base : String) (operator : Operator) : Option (String × AnyMeaning) := do
  let meaning ← dictionaryMeaning base
  let derived ← operator.apply meaning
  return (operator.form base, derived)

def operatorsForVerbForms : List Operator :=
  Morphology.verbNounSuffixes.filterMap Operator.fromSuffix

def deriveAll (bases : List String) (operators : List Operator) : List (String × AnyMeaning) :=
  bases.flatMap fun base => operators.filterMap (deriveEntry base)

def generatedMeaningForms : List (String × AnyMeaning) :=
  deriveAll Morphology.verbs operatorsForVerbForms ++
    deriveAll Morphology.nouns [.plural] ++
    deriveAll Morphology.adjectives [.quality, .manner, .superlative] ++
    deriveAll Morphology.relationalAdverbBases [.manner]

def appendPlural (entry : String × AnyMeaning) : Option (String × AnyMeaning) := do
  let pluralMeaning ← Operator.plural.apply entry.2
  return (entry.1 ++ Morphology.pluralSuffix, pluralMeaning)

def twoSuffixMeaningForms : List (String × AnyMeaning) :=
  (Morphology.verbs.flatMap fun base =>
    operatorsForVerbForms.filterMap fun operator =>
      (deriveEntry base operator).bind appendPlural) ++
    (Morphology.adjectives.filterMap fun base =>
      (deriveEntry base .quality).bind appendPlural)

def affectionateMeaningForms : List (String × AnyMeaning) :=
  Morphology.nouns.filterMap fun base => deriveEntry base .affectionate

def nounMeaning (analysis : NounAnalysis) : Option AnyMeaning := do
  let root ← lexicalRootMeaning analysis.root
  let stem ← match analysis.suffix with
    | none => some root
    | some suffix => do (← Operator.fromSuffix suffix).apply root
  if analysis.number == .plural then Operator.plural.apply stem else some stem

/-- Only legal chains are enumerated. Multiplicity is preserved up to the
    final choice, including collisions between a nickname and a noun. -/
def analyses (form : String) : List AnyMeaning :=
  let nominals := (nounAnalyses form).filterMap nounMeaning
  let roots := (lexicalRootMeaning form).toList.filter (·.1 != .noun)
  let other := (deriveAll adjectives [.manner, .superlative] ++
    deriveAll relationalAdverbBases [.manner] ++ affectionateMeaningForms).filterMap
      fun (word, meaning) => if word == form then some meaning else none
  nominals ++ roots ++ other

def meaningOfLexeme (form : String) : Option AnyMeaning :=
  match analyses form with
  | [reading] => some reading
  | _ => none

/-- Require the reverse analysis to recover the exact tree, not just the spelling. -/
def derive (base : String) (operator : Operator) : Option (String × AnyMeaning) := do
  let meaning ← meaningOfLexeme base
  let derived ← operator.apply meaning
  let word := operator.form base
  if meaningOfLexeme word = some derived then some (word, derived) else none

def meaningOfSurface (surface : String) (forms : List (String × AnyMeaning)) : Option AnyMeaning :=
  match forms.filter (fun entry => entry.1 == surface) with
  | [entry] => some entry.2
  | _ => none

structure Algebra where
  denotation : PartOfSpeech → Type
  verbRoot : String → denotation .verb
  nounRoot : String → denotation .noun
  adjectiveRoot : String → denotation .adjective
  relationalRoot : String → denotation .relational
  stateProcess : denotation .verb → denotation .noun
  agent : denotation .verb → denotation .noun
  role : denotation .verb → denotation .noun
  instrument : denotation .verb → denotation .noun
  location : denotation .verb → denotation .noun
  result : denotation .verb → denotation .noun
  quality : denotation .adjective → denotation .noun
  mannerFromAdjective : denotation .adjective → denotation .adverb
  mannerFromRelation : denotation .relational → denotation .adverb
  plural : denotation .noun → denotation .noun
  superlative : denotation .adjective → denotation .adjective
  /-- The reference remains a surface token list. Interpretations may assign scales;
      this interface does not fix a scale or prove lexical truth conditions. -/
  degree : AdjectiveDegree → denotation .adjective → Option (List String) → denotation .adjective
  affectionateAddress : denotation .noun → denotation .vocative

def Meaning.evaluate (algebra : Algebra) : {partOfSpeech : PartOfSpeech} →
    Meaning partOfSpeech → algebra.denotation partOfSpeech
  | .verb, .verbRoot form => algebra.verbRoot form
  | .noun, .nounRoot form => algebra.nounRoot form
  | .adjective, .adjectiveRoot form => algebra.adjectiveRoot form
  | .relational, .relationalRoot form => algebra.relationalRoot form
  | .noun, .stateProcess base => algebra.stateProcess (base.evaluate algebra)
  | .noun, .agent base => algebra.agent (base.evaluate algebra)
  | .noun, .role base => algebra.role (base.evaluate algebra)
  | .noun, .instrument base => algebra.instrument (base.evaluate algebra)
  | .noun, .location base => algebra.location (base.evaluate algebra)
  | .noun, .result base => algebra.result (base.evaluate algebra)
  | .noun, .quality base => algebra.quality (base.evaluate algebra)
  | .adverb, .mannerFromAdjective base => algebra.mannerFromAdjective (base.evaluate algebra)
  | .adverb, .mannerFromRelation base => algebra.mannerFromRelation (base.evaluate algebra)
  | .noun, .plural base => algebra.plural (base.evaluate algebra)
  | .adjective, .superlative base => algebra.superlative (base.evaluate algebra)
  | .adjective, .degree operator base reference =>
      algebra.degree operator (base.evaluate algebra) reference
  | .vocative, .affectionateAddress base => algebra.affectionateAddress (base.evaluate algebra)

def AnyMeaning.denotationType (algebra : Algebra) (meaning : AnyMeaning) : Type :=
  algebra.denotation meaning.1

def AnyMeaning.evaluate (algebra : Algebra) (meaning : AnyMeaning) :
    AnyMeaning.denotationType algebra meaning :=
  meaning.2.evaluate algebra

def evaluate (algebra : Algebra) (meaning : AnyMeaning) : AnyMeaning.denotationType algebra meaning :=
  meaning.2.evaluate algebra

@[simp] theorem Meaning.evaluate_stateProcess (algebra : Algebra) (base : Meaning .verb) :
    (Meaning.stateProcess base).evaluate algebra = algebra.stateProcess (base.evaluate algebra) := rfl

@[simp] theorem Meaning.evaluate_affection (algebra : Algebra) (base : Meaning .noun) :
    (Meaning.affectionateAddress base).evaluate algebra =
      algebra.affectionateAddress (base.evaluate algebra) := rfl

theorem shared_aliases_are_exact_dictionary_intersections :
    sharedSemanticAliases.map Prod.fst =
      Morphology.generated.filter ((Lexicon.forms Lexicon.entries).contains ·) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem generated_meaning_forms_cover_every_productive_form :
    generatedMeaningForms.map Prod.fst = Morphology.generated := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem two_suffix_meaning_forms_cover_every_productive_form :
    twoSuffixMeaningForms.map Prod.fst = Morphology.twoSuffixForms := by decide

theorem affectionate_meaning_forms_cover_every_nickname :
    affectionateMeaningForms.map Prod.fst = Morphology.affectionateForms := by decide

private def bothPluralPaths (word root : String) : Prop :=
  let expected : AnyMeaning := ⟨.noun, .plural (.stateProcess (.verbRoot root))⟩
  meaningOfSurface word generatedMeaningForms = some expected ∧
    meaningOfSurface word twoSuffixMeaningForms = some expected ∧
    meaningOfLexeme word = some expected

theorem shared_plural_paths_have_the_same_composed_meaning :
    bothPluralPaths "кириам" "ки" ∧ bothPluralPaths "рариам" "ра" ∧
    bothPluralPaths "мириам" "ми" := by
  unfold bothPluralPaths
  decide +kernel

example : derive "ки" .stateProcess =
    some ("кири", ⟨.noun, .stateProcess (.verbRoot "ки")⟩) := by decide

example : derive "ви" .manner =
    some ("виу", ⟨.adverb, .mannerFromAdjective (.adjectiveRoot "ви")⟩) := by decide

example : derive "кири" .plural =
    some ("кириам", ⟨.noun, .plural (.stateProcess (.verbRoot "ки"))⟩) := by decide

example : derive "наа" .manner =
    some ("наау", ⟨.adverb, .mannerFromRelation (.relationalRoot "наа")⟩) := by decide

example : derive "ну" .affectionate =
    some ("нулун", ⟨.vocative, .affectionateAddress (.nounRoot "ну")⟩) := by decide

example : derive "ну" .agent = none := by decide

example : Morphology.AdjectiveDegree.fromMarker "ув" = some .more ∧
    Morphology.AdjectiveDegree.fromMarker "ов" = some .less ∧
    Morphology.AdjectiveDegree.fromMarker "нал" = some .equative := by decide

example : composeAdjectiveDegree .more "лик" (some ["а"]) =
    some ⟨.adjective, .degree .more (.adjectiveRoot "лик") (some ["а"])⟩ := by decide

example : composeAdjectiveDegree .less "лик" (some ["а"]) =
    some ⟨.adjective, .degree .less (.adjectiveRoot "лик") (some ["а"])⟩ := by decide

example : composeAdjectiveDegree .equative "лик" (some ["а"]) =
    some ⟨.adjective, .degree .equative (.adjectiveRoot "лик") (some ["а"])⟩ := by decide

example : composeAdjectiveDegree .superlative "лик" (some ["ии"]) =
    some ⟨.adjective, .degree .superlative (.adjectiveRoot "лик") (some ["ии"])⟩ := by decide

example : composeAdjectiveDegree .more "ки" none = none := by decide

example : (Morphology.readNounPhrase ["ув", "лик", "эн", "а", "ир"]).bind
    NounPhrase.adjectiveMeanings = some
      [⟨.adjective, .degree .more (.adjectiveRoot "лик") (some ["а"])⟩] := by decide

example : (Morphology.readNounPhrase ["ов", "лик", "эн", "а", "ир"]).bind
    NounPhrase.adjectiveMeanings = some
      [⟨.adjective, .degree .less (.adjectiveRoot "лик") (some ["а"])⟩] := by decide

example : (Morphology.readNounPhrase ["нал", "лик", "а", "ир"]).bind
    NounPhrase.adjectiveMeanings = some
      [⟨.adjective, .degree .equative (.adjectiveRoot "лик") (some ["а"])⟩] := by decide

example : (Morphology.readNounPhrase ["лиик", "ин", "ии", "ир"]).bind
    NounPhrase.adjectiveMeanings = some
      [⟨.adjective, .degree .superlative (.adjectiveRoot "лик") (some ["ии"])⟩] := by decide

example : derive "ки" .agent = some ("киур", ⟨.noun, .agent (.verbRoot "ки")⟩) := by decide
example : derive "киур" .plural =
    some ("киурам", ⟨.noun, .plural (.agent (.verbRoot "ки"))⟩) := by decide
example : meaningOfLexeme "киэвэ" = some ⟨.noun, .role (.verbRoot "ки")⟩ := by decide
example : derive "киурам" .plural = none := by decide
example : derive "киур" .affectionate = none := by decide
example : meaningOfLexeme "киурамам" = none := by decide

end Laiu.MorphemeSemantics
