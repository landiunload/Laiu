import Laiu.Possessives

namespace Laiu.Pronouns

open Syntax Morphology

def normalizeWord (word : String) : String :=
  match readClearPerson word with
  | some person => person.word
  | none =>
    let owner := Person.all.find? fun person => clearPossessiveForm person == word
    (owner.map possessiveForm).getD word

def normalize (words : List String) : List String := words.map normalizeWord

/- Only the previous subject crosses an independent clause boundary.
   The caller has already separated the clauses at the current depth. -/
def restoreSubject (previous : Person) (words : List String) : Option (List String) := do
  let first :: tail := words | none
  let normalized := normalizeWord first
  if (readPerson normalized).isSome then return normalized :: tail
  return previous.word :: words

def shareSubject (previous next : Person) (words : List String) : List String :=
  if previous == next then words.tail else words

theorem normalize_standard (person : Person) : normalizeWord person.word = person.word := by
  cases person <;> decide

theorem normalize_clear (person : Person) : normalizeWord person.clearWord = person.word := by
  simp [normalizeWord, read_clear_person_word]

theorem normalize_standard_possessor (person : Person) :
    normalizeWord (possessiveForm person) = possessiveForm person := by
  cases person <;> decide

theorem normalize_clear_possessor (person : Person) :
    normalizeWord (clearPossessiveForm person) = possessiveForm person := by
  cases person <;> decide

theorem pronoun_in_context (person : Person) (left right : List String) :
    normalize (left ++ person.clearWord :: right) = normalize (left ++ person.word :: right) := by
  simp [normalize, normalize_clear, normalize_standard]

theorem possessor_in_context (person : Person) (left right : List String) :
    normalize (left ++ clearPossessiveForm person :: right) =
      normalize (left ++ possessiveForm person :: right) := by
  simp [normalize, normalize_clear_possessor, normalize_standard_possessor]

theorem clear_pronouns_are_distinct_without_length (first second : Person) :
    Phonology.withoutSoundLength first.clearWord = Phonology.withoutSoundLength second.clearWord →
      first = second := by
  cases first <;> cases second <;> decide

theorem clear_possessors_are_distinct_without_length (first second : Person) :
    Phonology.withoutSoundLength (clearPossessiveForm first) =
        Phonology.withoutSoundLength (clearPossessiveForm second) → first = second := by
  cases first <;> cases second <;> decide

theorem marked_forms_have_two_open_syllables (person : Person) :
    person.clearWord ≠ person.word →
      Phonology.syllableCount person.clearWord = 2 ∧
      Phonology.closedSyllableCount person.clearWord = 0 ∧
      Phonology.vowelBeats person.clearWord ≤ Phonology.vowelBeats person.word := by
  cases person <;> decide

example : normalize ["амэ", "ки", "лу"] = ["аа", "ки", "лу"] := by decide
example : normalize ["авэ", "мо", "ки"] = ["ааа", "мо", "ки"] := by decide
example : Possessives.parseGroup ["тив", "сулимэ"] =
    some ⟨⟨"тив", by decide⟩, [], some .we⟩ ∧
    Possessives.parseGroup ["тив", "сулии"] =
      some ⟨⟨"тив", by decide⟩, [], some .we⟩ := by decide
example : Possessives.parseGroup ["тив", "си", "имэ"] =
    some ⟨⟨"тив", by decide⟩, [], some .we⟩ ∧
    Possessives.parseGroup ["тив", "си", "ии"] =
      some ⟨⟨"тив", by decide⟩, [], some .we⟩ := by decide

/-- Select the already established clear form, without introducing new words.
    Keep the original token if the proposed replacement changes normalization. -/
private def proposedClear (word : String) : String :=
  let normalized := normalizeWord word
  match readPerson normalized with
  | some person => person.clearWord
  | none =>
    let owner := Person.all.find? fun person => possessiveForm person == normalized
    (owner.map clearPossessiveForm).getD word

def clarifyWord (word : String) : String :=
  if normalizeWord (proposedClear word) = normalizeWord word then proposedClear word else word

def clarify (words : List String) : List String := words.map clarifyWord

theorem normalize_clarifyWord (word : String) :
    normalizeWord (clarifyWord word) = normalizeWord word := by
  by_cases h : normalizeWord (proposedClear word) = normalizeWord word
  · rw [clarifyWord, ite_eq_left h, h]
  · rw [clarifyWord, ite_eq_right h]

/-- Clear rendering preserves the normalized token sequence, not merely its length. -/
theorem normalize_clarify (words : List String) :
    normalize (clarify words) = normalize words := by
  induction words with
  | nil => rfl
  | cons word rest ih =>
    change normalizeWord (clarifyWord word) :: normalize (clarify rest) =
      normalizeWord word :: normalize rest
    rw [normalize_clarifyWord, ih]

theorem clarify_length (words : List String) :
    (clarify words).length = words.length := by
  simp [clarify]

example : clarify ["ии", "тим", "аа", "там", "сулии"] =
    ["имэ", "тим", "амэ", "там", "сулимэ"] := by decide
example : clarify ["имэ", "тим", "амэ", "там", "сулимэ"] =
    ["имэ", "тим", "амэ", "там", "сулимэ"] := by decide
example : clarify ["и", "мил", "а", "тив"] = ["и", "мил", "а", "тив"] := by decide

end Laiu.Pronouns
