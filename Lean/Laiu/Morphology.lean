import Laiu.Lexicon
import Laiu.Syntax

namespace Laiu.Morphology

def verbs : List String :=
  ["ки", "роки", "ру", "но", "нум", "ву", "сум", "кэ", "му", "мут", "ко", "лиси", "пи", "би", "бис", "рис", "мит", "та", "ра", "мил", "ми", "мэру", "лип", "тал", "тил", "ри", "тим", "ро", "мэло", "рэл", "нэм", "мэу"]

def nouns : List String :=
  ["ар", "ну", "ари", "боа", "са", "со", "сок", "ти", "ил", "или", "лап", "бэ", "мон", "ир", "ур", "ор", "иру", "кам", "пэ", "кув", "ник", "вим", "тив", "там", "вус", "кири", "лури", "мири", "рари", "лиил", "савак", "тусар", "пэкат"]

def adjectives : List String :=
  ["ви", "мэли", "ва", "ал", "эл", "ул", "ол", "пар", "нар", "сим", "лик", "ма"]

inductive AdjectiveDegree where
  | more | less | equative | superlative
  deriving DecidableEq, Repr

def AdjectiveDegree.fromMarker (word : String) : Option AdjectiveDegree :=
  if word == "ув" then some .more else
  if word == "ов" then some .less else
  if word == "нал" then some .equative else
  none

def relationalAdverbBases : List String := ["наа"]

def digits : List String :=
  ["кати", "кити", "коти", "оти", "ото", "уки", "ики", "оки", "ати"]

def rankSuffixes : List String :=
  ["", "м", "ми", "к", "ки", "л", "ли"]

def activityRoleSuffix : String := "эвэ"

def stateProcessSuffix : String := "ри"
def agentSuffix : String := "ур"
def instrumentSuffix : String := "ас"
def locationSuffix : String := "ив"
def resultSuffix : String := "ум"
def qualitySuffix : String := "ал"
def mannerSuffix : String := "у"
def pluralSuffix : String := "ам"

def verbNounSuffixes : List String :=
  [stateProcessSuffix, agentSuffix, instrumentSuffix, locationSuffix, resultSuffix, activityRoleSuffix]

inductive NounNumber where
  | singular | plural
  deriving DecidableEq, Repr

structure NounForm where
  stem : String
  number : NounNumber
  deriving DecidableEq, Repr

def NounForm.word (form : NounForm) : String :=
  form.stem ++ (if form.number == .plural then pluralSuffix else "")

def nounForms : List NounForm :=
  nouns.map (fun stem => ⟨stem, .singular⟩) ++ nouns.map (fun stem => ⟨stem, .plural⟩)

/-- The suffix and its root are recovered before choosing a reading. A lexical
    entry with a documented productive origin contributes just that analysis. -/
structure NounAnalysis where
  root : String
  suffix : Option String
  number : NounNumber
  deriving DecidableEq, Repr

def NounAnalysis.form (a : NounAnalysis) : NounForm :=
  ⟨a.root ++ a.suffix.getD "", a.number⟩

def sharedNounOrigins : List (String × String) :=
  [("ки", stateProcessSuffix), ("ра", stateProcessSuffix), ("ми", stateProcessSuffix)]

private def singularAnalyses (stem : String) : List NounAnalysis :=
  let derived := (verbNounSuffixes ++ [qualitySuffix]).filterMap fun suffix => do
    let reversed ← suffix.toList.reverse.isPrefixOf? stem.toList.reverse
    let base := String.ofList reversed.reverse
    let roots := if suffix == qualitySuffix then adjectives else verbs
    if roots.contains base then some (NounAnalysis.mk base (some suffix) .singular) else none
  let shared := derived.any fun a => sharedNounOrigins.contains (a.root, a.suffix.getD "")
  if nouns.contains stem && !shared then ⟨stem, none, .singular⟩ :: derived else derived

def nounAnalyses (word : String) : List NounAnalysis :=
  let singular := singularAnalyses word
  if let some reversed := pluralSuffix.toList.reverse.isPrefixOf? word.toList.reverse then
    singular ++ (singularAnalyses (String.ofList reversed.reverse)).map
      (fun a => { a with number := .plural })
  else singular

def readNounForm (word : String) : Option NounForm :=
  match nounAnalyses word with
  | [a] => some a.form
  | _ => none

theorem noun_forms_roundtrip :
    nounForms.all (fun form => readNounForm form.word == some form) = true := by decide

theorem noun_forms_are_unambiguous :
    (nounForms.map NounForm.word).Nodup := by decide

theorem noun_plural_forms_avoid_other_lexical_classes :
    (nouns.map (fun noun => noun ++ pluralSuffix)).all fun plural =>
      !verbs.contains plural && !adjectives.contains plural && !digits.contains plural := by decide

def attach (base suffix : String) : String := base ++ suffix

structure ActivityRole where
  verb : String
  plural : Bool
  deriving DecidableEq, Repr

def ActivityRole.word (role : ActivityRole) : String :=
  attach role.verb (activityRoleSuffix ++ if role.plural then pluralSuffix else "")

def activityRoles : List ActivityRole :=
  verbs.flatMap fun verb => [⟨verb, false⟩, ⟨verb, true⟩]

def readActivityRole (word : String) : Option ActivityRole :=
  activityRoles.find? fun role => role.word == word

private def doubleFirstVowel : List Char → List Char
  | [] => []
  | first :: rest =>
    if Lexicon.vowels.contains first then first :: first :: rest
    else first :: doubleFirstVowel rest

def superlative (adjective : String) : String :=
  String.ofList (doubleFirstVowel adjective.toList)

def AdjectiveDegree.words (degree : AdjectiveDegree) (adjective : String)
    (reference : Option (List String)) : List String :=
  let base := match degree with
    | .more => ["ув", adjective]
    | .less => ["ов", adjective]
    | .equative => ["нал", adjective]
    | .superlative => [Laiu.Morphology.superlative adjective]
  let markedReference := match degree, reference with
    | .more, some words => "эн" :: words
    | .less, some words => "эн" :: words
    | .equative, some words => words
    | .superlative, some words => "ин" :: words
    | _, none => []
  base ++ markedReference

structure AdjectiveModifier where
  adjective : String
  degree : Option AdjectiveDegree
  reference : List String
  deriving DecidableEq, Repr

def AdjectiveModifier.words (modifier : AdjectiveModifier) : List String :=
  match modifier.degree with
  | none => [modifier.adjective]
  | some degree => degree.words modifier.adjective
      (if modifier.reference.isEmpty then none else some modifier.reference)

private def takeComparisonReference (words : List String) :
    Option (List String × List String) := do
  let first :: tail := words | none
  if Syntax.Person.all.any fun person => person.word == first || person.clearWord == first then
    return ([first], tail)
  if (readNounForm first).isSome then return ([first], tail)
  none

private def takeAdjectiveModifier (words : List String) :
    Option (AdjectiveModifier × List String) := do
  let first :: tail := words | none
  match AdjectiveDegree.fromMarker first with
  | some degree => do
    let adjective :: rest := tail | none
    if !adjectives.contains adjective then none
    match degree, rest with
    | .more, "эн" :: referenceWords => do
      let (reference, remaining) ← takeComparisonReference referenceWords
      some (⟨adjective, some degree, reference⟩, remaining)
    | .less, "эн" :: referenceWords => do
      let (reference, remaining) ← takeComparisonReference referenceWords
      some (⟨adjective, some degree, reference⟩, remaining)
    | .more, _ => some (⟨adjective, some degree, []⟩, rest)
    | .less, _ => some (⟨adjective, some degree, []⟩, rest)
    | .equative, [] => none
    | .equative, referenceWords => do
      let (reference, remaining) ← takeComparisonReference referenceWords
      some (⟨adjective, some degree, reference⟩, remaining)
    | .superlative, _ => none
  | none =>
    if let some adjective := adjectives.find? (fun root => superlative root == first) then
      match tail with
      | "ин" :: referenceWords => do
        let (reference, remaining) ← takeComparisonReference referenceWords
        some (⟨adjective, some .superlative, reference⟩, remaining)
      | _ => some (⟨adjective, some .superlative, []⟩, tail)
    else if adjectives.contains first then some (⟨first, none, []⟩, tail)
    else none

private def adjectiveModifierChain : Nat → List String →
    Option (List AdjectiveModifier × List String)
  | 0, words => some ([], words)
  | _fuel + 1, [] => some ([], [])
  | fuel + 1, words => do
    match takeAdjectiveModifier words with
    | none => some ([], words)
    | some (modifier, rest) =>
      if rest.length >= words.length then none
      let (modifiers, tail) ← adjectiveModifierChain fuel rest
      return (modifier :: modifiers, tail)

structure NounPhrase where
  adjectives : List AdjectiveModifier
  noun : NounForm
  deriving DecidableEq, Repr

def NounPhrase.words (phrase : NounPhrase) : List String :=
  phrase.adjectives.flatMap AdjectiveModifier.words ++ [phrase.noun.word]

def nounPhrasePrefixCandidates (words : List String) : List (NounPhrase × List String) :=
  match adjectiveModifierChain words.length words with
  | none => []
  | some (modifiers, rest) =>
    match rest with
    | [] => []
    | noun :: tail => (nounAnalyses noun).map fun analysis =>
        (⟨modifiers, analysis.form⟩, tail)

def nounPhraseCandidates (words : List String) : List NounPhrase :=
  (nounPhrasePrefixCandidates words).filterMap fun (phrase, rest) =>
    if rest.isEmpty then some phrase else none

def readNounPhrase (words : List String) : Option NounPhrase :=
  match nounPhraseCandidates words with
  | [phrase] => some phrase
  | _ => none

example : readNounPhrase ["ил"] = some ⟨[], ⟨"ил", .singular⟩⟩ := by decide
example : readNounPhrase ["ви", "там"] =
    some ⟨[⟨"ви", none, []⟩], ⟨"там", .singular⟩⟩ := by decide
example : readNounPhrase ["тамам"] = some ⟨[], ⟨"там", .plural⟩⟩ := by decide
example : (readNounPhrase ["ув", "лик", "эн", "там", "ир"]).map NounPhrase.words =
    some ["ув", "лик", "эн", "там", "ир"] := by decide
example : readNounPhrase ["ув", "лик", "эн", "сим", "ир", "ир"] = none := by decide

example : (adjectives.map superlative).Nodup := by decide
example : (adjectives.map superlative).all
    (fun form => !(Lexicon.forms Lexicon.entries).contains form) := by decide

/-- One productive operation on each listed stem, with its appropriate category. -/
def generated : List String :=
  (verbs.flatMap fun verb => verbNounSuffixes.map (attach verb)) ++
  (nouns.map fun noun => attach noun pluralSuffix) ++
  (adjectives.flatMap fun adjective =>
    [attach adjective qualitySuffix, attach adjective mannerSuffix, superlative adjective]) ++
  (relationalAdverbBases.map (attach · mannerSuffix))

/-- Plural of a derived noun. -/
def twoSuffixForms : List String :=
  (verbs.flatMap fun verb => verbNounSuffixes.map fun suffix => attach verb (suffix ++ pluralSuffix)) ++
  (adjectives.map fun adjective => attach adjective (qualitySuffix ++ pluralSuffix))

def higherNumericForms : List String :=
  digits.flatMap fun digit => (rankSuffixes.drop 1).map (attach digit)

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem one_step_forms_unique : generated.Nodup := by
  decide

/-- These forms have a single entry even when also reached by regular morphology. -/
theorem only_shared_dictionary_forms :
    generated.filter ((Lexicon.forms Lexicon.entries).contains ·) =
      ["кири", "рари", "мири", "виу", "наау"] := by
  decide

/-- The noun лури is stored as a lexical root; the productive rules do not derive it. -/
theorem luri_is_a_root_not_a_productive_form :
    nouns.contains "лури" = true ∧ generated.contains "лури" = false := by
  decide

theorem numeric_forms_do_not_collide :
    ((Lexicon.forms Lexicon.entries) ++ higherNumericForms).Nodup ∧
      higherNumericForms.filter (generated.contains ·) = [] := by
  decide

theorem two_suffix_forms_unique : twoSuffixForms.Nodup := by decide

theorem two_suffix_forms_do_not_collide_with_roots_or_numbers :
    twoSuffixForms.filter ((Lexicon.forms Lexicon.entries ++ higherNumericForms).contains ·) = [] := by
  decide

/-- These plurals already arise from the corresponding dictionary nouns. -/
theorem only_shared_two_suffix_forms :
    twoSuffixForms.filter (generated.contains ·) = ["кириам", "рариам", "мириам"] := by
  decide

def basicReservedForms : List String :=
  Lexicon.forms Lexicon.entries ++ generated ++ higherNumericForms ++ twoSuffixForms

def possessivePrefix : String := "сул"

def possessiveForm (person : Syntax.Person) : String := possessivePrefix ++ person.word

def possessiveForms : List String := Syntax.Person.all.map possessiveForm

theorem possessive_forms_are_distinct : possessiveForms.Nodup := by decide

theorem possessive_forms_are_fresh : possessiveForms.filter (basicReservedForms.contains ·) = [] := by
  decide

def clearPossessiveForm (person : Syntax.Person) : String := possessivePrefix ++ person.clearWord

def extraPersonForms : List String :=
  (Syntax.Person.all.filter (fun person => person.clearWord != person.word)).flatMap
    fun person => [person.clearWord, clearPossessiveForm person]

theorem extra_person_forms_are_distinct : extraPersonForms.Nodup := by decide

theorem extra_person_forms_are_fresh :
    extraPersonForms.filter ((basicReservedForms ++ possessiveForms).contains ·) = [] := by
  decide

def repetitionSuffix : String := "вэ"

def repetitionForms : List String :=
  (["нэ"] ++ digits ++ higherNumericForms ++ ["эмки"]).map (attach · repetitionSuffix)

theorem repetition_forms_are_fresh :
    repetitionForms.Nodup ∧
      repetitionForms.filter ((basicReservedForms ++ possessiveForms ++ extraPersonForms).contains ·) = [] := by
  decide

def nonAffectionateForms : List String :=
  basicReservedForms ++ possessiveForms ++ extraPersonForms ++ repetitionForms

def affectionateEnding : String := "ун"

def affectionateForm (noun : String) : String :=
  let onset := if noun.toList.getLast?.any Lexicon.vowels.contains then "л" else ""
  noun ++ onset ++ affectionateEnding

def affectionateForms : List String := nouns.map affectionateForm

/-- The nickname occupies its own vocative group, separated by a pause. -/
def readAffectionateAddress : List String → Option String
  | [word] => nouns.find? (fun noun => affectionateForm noun == word)
  | _ => none

theorem affectionate_addresses_roundtrip :
    nouns.all (fun noun => readAffectionateAddress [affectionateForm noun] == some noun) = true := by
  decide

theorem affectionate_forms_are_fresh :
    affectionateForms.Nodup ∧ affectionateForms.filter (nonAffectionateForms.contains ·) = [] := by
  decide

/-- The vowel-conditioned linker is not injective for every possible future root.
    The current noun inventory avoids this collision; adding `нул` as a root would duplicate
    the existing affectionate form `нулун` and fail `affectionate_forms_are_fresh`. -/
theorem affectionate_linker_blocks_a_future_root :
    affectionateForm "ну" = affectionateForm "нул" ∧
      !nouns.contains "нул" ∧ ¬ ((nouns ++ ["нул"]).map affectionateForm).Nodup := by
  decide

/-- Every vowel-final root `noun` collides with the hypothetical consonant-final root
    `noun + л` under the current linker rule. This is a structural collision class, not
    just the witness `ну` / `нул`; the accepted lexicon must keep such future roots out
    unless the formation rule itself changes. -/
theorem affectionate_linker_collision_for_vowel_final_root (noun : String)
    (endsInVowel : noun.toList.getLast?.any Lexicon.vowels.contains = true) :
    affectionateForm noun = affectionateForm (noun ++ "л") := by
  have linkerIsConsonant : 'л' ∉ Lexicon.vowels := by decide
  simp [affectionateForm, endsInVowel, linkerIsConsonant]

def reservedForms : List String := nonAffectionateForms ++ affectionateForms

/-- Sound controls in the affection study are absent from the current reserved-form inventory. -/
theorem affection_sound_controls_absent_from_reserved_forms :
    !reservedForms.contains "нулан" ∧ !reservedForms.contains "нумун" := by decide

theorem activity_roles_roundtrip :
    activityRoles.all (fun role => readActivityRole role.word == some role) = true := by decide

theorem activity_roles_are_reserved :
    activityRoles.all (fun role => reservedForms.contains role.word) = true := by decide

/-- A proposed compound must be fresh in the checked inventory. -/
def proposeCompound (left right : String) : Option String :=
  let spelling := attach left right
  if spelling ∈ reservedForms then none else some spelling

theorem proposed_compound_is_fresh {left right spelling : String}
    (accepted : proposeCompound left right = some spelling) :
    spelling ∉ reservedForms := by
  by_cases taken : attach left right ∈ reservedForms
  · simp [proposeCompound, taken] at accepted
  · have spellingEq : attach left right = spelling := by
      simpa [proposeCompound, taken] using accepted
    exact spellingEq ▸ taken

theorem approved_compound_preserves_dictionary_uniqueness {left right spelling : String}
    (accepted : proposeCompound left right = some spelling) :
    (spelling :: Lexicon.forms Lexicon.entries).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, Lexicon.entries_have_no_duplicate_forms⟩
  intro present
  apply proposed_compound_is_fresh accepted
  simp [reservedForms, nonAffectionateForms, basicReservedForms, present]

example : proposeCompound "ки" "ти" = none := by decide
example : proposeCompound "ко" "ти" = none := by decide
example : proposeCompound "ки" activityRoleSuffix = none := by decide
example : proposeCompound "сул" "и" = none := by decide

example : readActivityRole "мэруэвэам" = some ⟨"мэру", true⟩ := by decide
example : generated.length = 262 := by decide
example : twoSuffixForms.length = 204 := by decide
example : higherNumericForms.length = 54 := by decide
example : attach "но" "ас" = "ноас" := by rfl
example : attach "ви" "ал" = "виал" := by rfl
example : attach "ва" "ал" = "ваал" := by rfl
example : attach "ки" "ив" = "киив" := by rfl

end Laiu.Morphology
