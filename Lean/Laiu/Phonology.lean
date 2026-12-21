import Laiu.Morphology

namespace Laiu.Phonology

def isVowel (sound : Char) : Bool := Lexicon.vowels.contains sound

def consonants : List Char := ['п', 'б', 'т', 'к', 'в', 'с', 'м', 'н', 'р', 'л']

def hasSyllableShape (word : String) : Bool :=
  let sounds := word.toList
  let consonantRuns := (sounds.splitOnP isVowel)
  sounds.all (fun c => isVowel c || consonants.contains c) &&
    match consonantRuns with
    | onset :: (next :: rest) =>
      let following := next :: rest
      onset.length ≤ 1 && ((following.getLast?).getD []).length ≤ 1 &&
        following.dropLast.all (fun run => run.length ≤ 2)
    | _ => false

private def hasFourthRepeat : List Char → Bool
  | a :: b :: c :: d :: rest =>
    (a == b && b == c && c == d) || hasFourthRepeat (b :: c :: d :: rest)
  | _ => false

def fitsRepeatMarks (word : String) : Bool := !hasFourthRepeat word.toList

private def collapseRuns (collapse : Char → Bool) (previous : Option Char) : List Char → List Char
  | [] => []
  | sound :: rest =>
    let tail := collapseRuns collapse (some sound) rest
    if collapse sound && previous == some sound then tail else sound :: tail

/-- Models a listener hearing vowel quality while losing all duration information. -/
def withoutVowelLength (word : String) : String :=
  String.ofList (collapseRuns isVowel none word.toList)

def withoutConsonantLength (word : String) : String :=
  String.ofList (collapseRuns consonants.contains none word.toList)

def withoutSoundLength (word : String) : String :=
  String.ofList (collapseRuns (fun _ => true) none word.toList)

private theorem collapse_after_sound (xs rest : List Char) (c : Char) (prev : Option Char) :
    collapseRuns (fun _ => true) prev (xs ++ c :: rest) =
      collapseRuns (fun _ => true) prev (xs ++ [c]) ++
        collapseRuns (fun _ => true) (some c) rest := by
  induction xs generalizing prev with
  | nil => simp [collapseRuns]; split <;> simp
  | cons x xs ih =>
    simp only [List.cons_append, collapseRuns, ih]
    split <;> rfl

/-- A word consisting of the next word's initial sound can vanish completely,
    no matter which earlier sounds were retained. -/
theorem duplicate_initial (a : String) (c : Char) (rest : String) :
    withoutSoundLength (a ++ String.singleton c ++ String.singleton c ++ rest) =
      withoutSoundLength (a ++ String.singleton c ++ rest) := by
  simp only [← String.toList_inj, withoutSoundLength, String.toList_ofList,
    String.toList_append, String.toList_singleton, List.append_assoc, List.singleton_append]
  change collapseRuns _ none (a.toList ++ c :: c :: rest.toList) =
    collapseRuns _ none (a.toList ++ c :: rest.toList)
  rw [collapse_after_sound a.toList (c :: rest.toList), collapse_after_sound a.toList rest.toList]
  simp [collapseRuns]

/-- At a shared continuation, only its first sound can merge with the address.
    All later sounds contribute the same suffix, which cancels on both sides. -/
theorem same_continuation_iff (a b : String) (c : Char) (rest : String) :
    withoutSoundLength (a ++ String.singleton c ++ rest) =
      withoutSoundLength (b ++ String.singleton c ++ rest) ↔
    withoutSoundLength (a ++ String.singleton c) =
      withoutSoundLength (b ++ String.singleton c) := by
  simp only [← String.toList_inj, withoutSoundLength, String.toList_ofList,
    String.toList_append, String.toList_singleton, List.append_assoc, List.singleton_append]
  rw [collapse_after_sound a.toList, collapse_after_sound b.toList, List.append_cancel_right_eq]

/-- When two words already have no repeated sounds, a distinct
    boundary preserves their full concatenation under loss of length. -/
theorem join_unchanged {a b : String}
    (left : withoutSoundLength a = a) (right : withoutSoundLength b = b)
    (boundary : a.toList.getLast? ≠ b.toList.head?) :
    withoutSoundLength (a ++ b) = a ++ b := by
  simp only [← String.toList_inj, withoutSoundLength, String.toList_ofList, String.toList_append] at *
  cases last : a.toList.getLast? with
  | none => simpa [List.getLast?_eq_none_iff.mp last] using right
  | some c =>
    obtain ⟨xs, eq⟩ := List.getLast?_eq_some_iff.mp last
    rw [eq] at left ⊢
    rw [List.append_assoc, List.singleton_append, collapse_after_sound, left]
    rw [last] at boundary
    cases ys : b.toList with
    | nil => simp [collapseRuns]
    | cons h t =>
      rw [ys] at boundary right
      simp at boundary
      simp [collapseRuns, boundary] at right ⊢
      exact right

private theorem collapse_prefix (xs ys : List Char) (prev : Option Char) :
    collapseRuns (fun _ => true) prev xs <+:
      collapseRuns (fun _ => true) prev (xs ++ ys) := by
  induction xs generalizing prev with
  | nil => simp [collapseRuns]
  | cons x xs ih =>
    obtain ⟨suffix, eq⟩ := ih (some x)
    refine ⟨suffix, ?_⟩
    simp only [List.cons_append, collapseRuns]
    split <;> simp [eq]

theorem sound_prefix (a b : String) :
    (withoutSoundLength a).toList <+: (withoutSoundLength (a ++ b)).toList := by
  simp only [withoutSoundLength, String.toList_append, String.toList_ofList]
  exact collapse_prefix _ _ _

/-- Replace one sound by another in every form, modelling a categorical phoneme merger. -/
def mergeSound (source target : Char) (word : String) : String :=
  word.map fun sound => if sound == target then source else sound

def soundPairs (sounds : List Char) : List (Char × Char) :=
  sounds.zipIdx |>.flatMap fun (first, index) =>
    (sounds.drop (index + 1)).map (first, ·)

def mergerCollisionWitness (source target : Char) : Option (String × String) :=
  let forms := Morphology.reservedForms.eraseDups
  forms.findSome? fun first =>
    forms.findSome? fun second =>
      if first != second && mergeSound source target first == mergeSound source target second then
        some (first, second)
      else none

def vowelPairs : List (Char × Char) := soundPairs Lexicon.vowels

def consonantPairs : List (Char × Char) := soundPairs consonants

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def vowelCollisionWitnesses : List (String × String) :=
  [("а", "э"), ("и", "а"), ("а", "о"), ("а", "у"), ("и", "э"),
   ("о", "э"), ("инэ", "ину"), ("и", "о"), ("и", "у"), ("у", "о")]

def consonantCollisionWitnesses : List (String × String) :=
  [("ба", "па"), ("тэ", "пэ"), ("ка", "па"), ("пи", "ви"), ("сэ", "пэ"),
   ("лам", "лап"), ("ни", "пи"), ("пи", "ри"), ("ли", "пи"),
   ("ба", "та"), ("ка", "ба"), ("ба", "ва"), ("ба", "са"), ("мо", "бо"),
   ("ба", "на"), ("ба", "ра"), ("ла", "ба"), ("тэ", "кэ"), ("та", "ва"),
   ("тэ", "сэ"), ("эм", "эт"), ("тэ", "нэ"), ("тиа", "риа"), ("ли", "ти"),
   ("ка", "ва"), ("ка", "са"), ("лим", "лик"), ("ка", "на"), ("ка", "ра"),
   ("ли", "ки"), ("сии", "вии"), ("мо", "во"), ("наа", "ваа"), ("ув", "ур"),
   ("ли", "ви"), ("мо", "со"), ("сэ", "нэ"), ("ас", "ар"), ("ли", "си"),
   ("инэ", "имэ"), ("ам", "ар"), ("ли", "ми"), ("ин", "ир"), ("ли", "ни"),
   ("ли", "ри")]

def mergerWitnessValid (pair : Char × Char) (words : String × String) : Bool :=
  Morphology.reservedForms.contains words.1 && Morphology.reservedForms.contains words.2 &&
    words.1 != words.2 &&
      words.1.toList.map (fun sound => if sound == pair.2 then pair.1 else sound) ==
        words.2.toList.map (fun sound => if sound == pair.2 then pair.1 else sound)

def mergerWitnessesCover (sounds : List Char) (witnesses : List (String × String)) : Bool :=
  let pairs := soundPairs sounds
  pairs.length == witnesses.length && (pairs.zip witnesses).all fun (pair, words) =>
    mergerWitnessValid pair words

/-- Each listed minimal pair proves a collision for the corresponding vowel merger.
    The list covers all vowel pairs; the claim is finite and tied to today's inventory. -/
theorem every_vowel_merger_has_an_inventory_counterexample :
    mergerWitnessesCover Lexicon.vowels vowelCollisionWitnesses = true := by decide

/-- Explicit word pairs prove a collision for every merger of two current consonants. -/
theorem every_consonant_merger_has_an_inventory_counterexample :
    mergerWitnessesCover consonants consonantCollisionWitnesses = true := by decide

/-- Positive one-verb movement clauses used to check whether ordinary word boundaries
    protect short utterances from sounding like one existing word. -/
def simpleMovementClauses : List Syntax.Phrase :=
  Syntax.Person.all.flatMap fun person =>
    [Syntax.Travel.go, .returnTo, .move].map fun travel =>
      ⟨person, false, .neutral, travel, .implicit, false, none⟩

def lexicalBoundaryCollisions (normalize : String → String) : List (String × List String) :=
  simpleMovementClauses.flatMap fun clause =>
    let words := Syntax.render clause
    let spoken := normalize (String.join words)
    Morphology.reservedForms.eraseDups.filterMap fun form =>
      if Syntax.parse words == some clause && normalize form == spoken then some (form, words) else none

/-- A valid clause and the number seven have the same sound string without a word boundary. -/
theorem go_and_seven_merge_without_a_pause :
    Syntax.parse ["и", "ки"] = some ⟨.speaker, false, .neutral, .go, .implicit, false, none⟩ ∧
    Lexicon.entries.contains ("ики", "число 7") = true ∧ String.join ["и", "ки"] = "ики" := by decide

theorem man_goes_and_six_merge_without_a_pause :
    Syntax.parse ["у", "ки"] = some ⟨.man, false, .neutral, .go, .implicit, false, none⟩ ∧
    Lexicon.entries.contains ("уки", "число 6") = true ∧ String.join ["у", "ки"] = "уки" := by decide

theorem woman_goes_and_eight_merge_without_a_pause :
    Syntax.parse ["о", "ки"] = some ⟨.woman, false, .neutral, .go, .implicit, false, none⟩ ∧
    Lexicon.entries.contains ("оки", "число 8") = true ∧ String.join ["о", "ки"] = "оки" := by decide

theorem speaker_moves_and_child_merge_without_a_pause :
    Syntax.parse ["и", "ру"] = some ⟨.speaker, false, .neutral, .move, .implicit, false, none⟩ ∧
    Lexicon.entries.contains ("иру", "ребёнок") = true ∧ String.join ["и", "ру"] = "иру" := by decide

theorem duration_loss_preserves_onset (text : String) :
    (withoutVowelLength text).toList.head? = text.toList.head? := by
  cases sounds : text.toList <;> simp [withoutVowelLength, sounds, collapseRuns]

private theorem collapse_keeps_consonants (sounds : List Char) (previous : Option Char) :
    (collapseRuns isVowel previous sounds).filter (!isVowel ·) = sounds.filter (!isVowel ·) := by
  induction sounds generalizing previous with
  | nil => rfl
  | cons sound rest ih =>
    cases vowel : isVowel sound <;> simp [collapseRuns, vowel, ih]
    split <;> simp [vowel, ih]

theorem duration_loss_preserves_consonants (text : String) :
    (withoutVowelLength text).toList.filter (!isVowel ·) = text.toList.filter (!isVowel ·) := by
  simpa [withoutVowelLength] using collapse_keeps_consonants text.toList none

theorem distinct_consonants_survive_in_context (first second left right : String)
    (different : first.toList.filter (!isVowel ·) ≠ second.toList.filter (!isVowel ·)) :
    withoutVowelLength (left ++ first ++ right) ≠ withoutVowelLength (left ++ second ++ right) := by
  intro same
  have consonants := congrArg (fun text : String => text.toList.filter (!isVowel ·)) same
  simp only [duration_loss_preserves_consonants, String.toList_append, List.filter_append,
    List.append_assoc, List.append_cancel_left_eq, List.append_cancel_right_eq] at consonants
  exact different consonants

theorem distinct_consonant_counts_survive_in_context (first second left right : String)
    (different : (first.toList.filter (!isVowel ·)).length ≠ (second.toList.filter (!isVowel ·)).length) :
    withoutVowelLength (left ++ first ++ right) ≠ withoutVowelLength (left ++ second ++ right) :=
  distinct_consonants_survive_in_context first second left right
    (fun same => different (congrArg List.length same))

def glyphBases (word : String) : Nat := (collapseRuns (fun _ => true) none word.toList).length

def vowelBeats (word : String) : Nat := (word.toList.filter isVowel).length

def syllableCount (word : String) : Nat :=
  ((collapseRuns isVowel none word.toList).filter isVowel).length

/-- With maximal onset, a coda occurs before a two-consonant boundary or at word end. -/
def closedSyllableCount (word : String) : Nat :=
  let afterVowels := (word.toList.splitOnP isVowel).drop 1
  let internal := (afterVowels.dropLast.filter fun run => run.length == 2).length
  let final := if (afterVowels.getLast?.getD []).isEmpty then 0 else 1
  internal + final

def hasSameVowelBoundary (left right : String) : Bool :=
  match left.toList.getLast?, right.toList.head? with
  | some first, some second => isVowel first && first == second
  | _, _ => false

def sharedVowelBoundaries (words : List String) : List (String × String) :=
  (words.zip words.tail).filter fun (left, right) => hasSameVowelBoundary left right

def sharedConsonantBoundaries (words : List String) : List (String × String) :=
  (words.zip words.tail).filter fun (left, right) =>
    match left.toList.getLast?, right.toList.head? with
    | some first, some second => consonants.contains first && first == second
    | _, _ => false

example : sharedConsonantBoundaries ["ар", "ри", "лу", "боу"] = [("ар", "ри")] := by decide
example : withoutConsonantLength "арри" = "ари" := by decide
example : withoutSoundLength "аррилубоу" ≠ withoutSoundLength "аририлубоу" := by decide

/-- Selected unwanted resemblances, written using the sounds of Laiu. -/
private def avoidedProfiles : List String :=
  -- Russian, Spanish/Portuguese, then English (two approximations of /æ/).
  ["каки", "кака", "сука", "писун", "пута", "путо", "мэко", "мэку", "паки", "пэки",
   -- Italian, including documented variants with doubled consonants.
   "какка", "куло", "попо", "поппо",
   -- Japanese; the latter projects unrounded [ɯ] to the nearest Laiu vowel.
   "бака", "кусо"]

/-- Looks for complete words or runs of up to four words within one speech group. -/
def unwantedResemblance : List String → Option (List String)
  | [] => none
  | first :: rest =>
    let lengths := List.range' 1 (min 4 (rest.length + 1))
    let windows := lengths.map ((first :: rest).take ·)
    (windows.find? fun words => avoidedProfiles.contains (withoutVowelLength (String.join words)))
      <|> unwantedResemblance rest

example : unwantedResemblance ["а", "каа", "ки", "куа"] = some ["каа", "ки"] := by decide
example : unwantedResemblance ["ла", "пуу", "та"] = some ["пуу", "та"] := by decide
example : unwantedResemblance ["а", "ку", "ло", "ил"] = some ["ку", "ло"] := by decide
example : unwantedResemblance ["у", "пи", "пи", "ар"] = none := by decide
example : unwantedResemblance ["и", "кэ", "ло", "ка", "ил"] = none := by decide
example : unwantedResemblance ["баа", "ка"] = some ["баа", "ка"] := by decide
example : unwantedResemblance ["ку", "со"] = some ["ку", "со"] := by decide
example : unwantedResemblance ["ила", "мо", "ки"] = none := by decide
example : unwantedResemblance ["мо", "ли", "ки"] = none := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem imperative_distinct_without_vowel_length :
    Morphology.reservedForms.filter (fun word => withoutVowelLength word == "мо") = ["мо"] := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem checked_forms_follow_sound_inventory_and_syllable_shape :
    Morphology.reservedForms.all hasSyllableShape = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem checked_forms_fit_available_repeat_marks :
    Morphology.reservedForms.all fitsRepeatMarks = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem affectionate_addresses_keep_distinct_sounds :
    (Morphology.affectionateForms.map withoutSoundLength).Nodup ∧
      (Morphology.affectionateForms.map withoutSoundLength).all
        (fun profile => profile.toList.reverse.take 2 == Morphology.affectionateEnding.toList.reverse) = true ∧
      (Morphology.nonAffectionateForms.map withoutSoundLength).all (fun profile =>
        let reversed := profile.toList.reverse
        let ending := Morphology.affectionateEnding.toList.reverse
        !(reversed.take 2 == ending || ending.take profile.length == reversed)) = true := by
  decide

theorem affectionate_addresses_save_a_syllable :
    Morphology.nouns.all (fun noun =>
      let word := Morphology.affectionateForm noun
      syllableCount word + 1 == syllableCount "мэли" + syllableCount noun &&
        vowelBeats word + 1 == vowelBeats "мэли" + vowelBeats noun &&
        closedSyllableCount word == 1 &&
        unwantedResemblance [word] == none) = true := by
  decide

theorem activity_roles_have_distinct_profiles :
    (Morphology.activityRoles.map (withoutSoundLength ∘ Morphology.ActivityRole.word)).Nodup := by
  decide

theorem singular_activity_roles_have_only_open_syllables :
    Morphology.verbs.all (fun verb =>
      closedSyllableCount (⟨verb, false⟩ : Morphology.ActivityRole).word == 0) = true := by
  decide

theorem activity_role_uses_one_less_letter (verb : String) :
    (⟨verb, false⟩ : Morphology.ActivityRole).word.length + 1 = (verb ++ "урри").length := by
  change (verb ++ Morphology.activityRoleSuffix).length + 1 = (verb ++ "урри").length
  have suffixLength : Morphology.activityRoleSuffix.length + 1 = "урри".length := by decide
  simp only [String.length_append]
  omega

theorem activity_role_keeps_vowel_beats (verb : String) :
    vowelBeats (⟨verb, false⟩ : Morphology.ActivityRole).word = vowelBeats (verb ++ "урри") := by
  change vowelBeats (verb ++ Morphology.activityRoleSuffix) = vowelBeats (verb ++ "урри")
  have suffixBeats : vowelBeats Morphology.activityRoleSuffix = vowelBeats "урри" := by decide
  simp only [vowelBeats, String.toList_append, List.filter_append, List.length_append] at *
  rw [suffixBeats]

example : withoutVowelLength "и" = withoutVowelLength "ии" := by decide
example : syllableCount "нэлу" = 2 ∧ closedSyllableCount "нэлу" = 0 := by decide
example : syllableCount "мэви" = 2 ∧ closedSyllableCount "мэви" = 0 := by decide
example : syllableCount "киэвэ" = 3 ∧ closedSyllableCount "киэвэ" = 0 := by decide

/-- Fusing equal vowels erases the explicit third/first person in precisely
    the proposed question shortcut, whatever predicate follows. -/
theorem unsafe_questions (rest : String) :
    withoutVowelLength ("эмлу" ++ rest) = withoutVowelLength ("эмлуу" ++ rest) ∧
    withoutVowelLength ("эмри" ++ rest) = withoutVowelLength ("эмрии" ++ rest) ∧
    withoutVowelLength ("эмти" ++ rest) = withoutVowelLength ("эмтии" ++ rest) := by
  simp [withoutVowelLength, collapseRuns, isVowel, Lexicon.vowels]

end Laiu.Phonology
