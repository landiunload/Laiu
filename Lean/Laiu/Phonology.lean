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
  ["каки", "кака", "сука", "пута", "путо", "мэко", "мэку", "паки", "пэки",
   -- Italian, including documented variants with doubled consonants.
   "какка", "куло", "попо", "поппо",
   -- Japanese; the latter projects unrounded [ɯ] to the nearest Laiu vowel.
   "бака", "кусо",
   -- Russian, for affectionate names.
   "писун"]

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
        closedSyllableCount word == (if noun.toList.getLast? == some 'с' then 2 else 1) &&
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

end Laiu.Phonology
