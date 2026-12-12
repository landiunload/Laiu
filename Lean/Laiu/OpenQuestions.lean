import Laiu.Directives
import Laiu.Phonology
import Laiu.Pronouns
import Laiu.Repetitions

namespace Laiu.OpenQuestions

open Directives Syntax

/-- A missing listener can only precede a predicate. In particular, failure to
    recognize a subject is not positive evidence for an omitted one. -/
private def beginsPredicate (words : List String) : Bool :=
  let (_, words) := takeNegation words
  let (_, words) := takeFlag Repetitions.againWord words
  let (_, words) := takeFlag "сэ" words
  let (_, words) := takePhase words
  words.head?.any Morphology.verbs.contains

def restore (active : Option Addressee) : List String → List String
  | question :: head :: tail =>
    if active == some .one && ["эмбо", "эмкуа", "эмэн"].contains question &&
        (readPerson (Pronouns.normalizeWord head)).isNone && beginsPredicate (head :: tail) then
      question :: Person.listener.word :: head :: tail
    else question :: head :: tail
  | words => words

theorem restore_requires_singular_addressee (active : Option Addressee) (words : List String)
    (different : active ≠ some .one) : restore active words = words := by
  cases words with
  | nil => rfl
  | cons question rest =>
    cases rest with
    | nil => rfl
    | cons head tail => simp [restore, different]

theorem restore_preserves_explicit_person (active : Option Addressee) (question : String)
    (person : Person) (body : List String) :
    restore active (question :: person.word :: body) = question :: person.word :: body := by
  simp [restore, Pronouns.normalize_standard, readPerson_word]

theorem restore_preserves_clear_person (active : Option Addressee) (question : String)
    (person : Person) (body : List String) :
    restore active (question :: person.clearWord :: body) = question :: person.clearWord :: body := by
  simp [restore, Pronouns.normalize_clear, readPerson_word]

theorem unchanged_without_predicate (active : Option Addressee) (question head : String)
    (rest : List String) (absent : beginsPredicate (head :: rest) = false) :
    restore active (question :: head :: rest) = question :: head :: rest := by
  simp [restore, absent]

example : restore (some .one) ["эмбо", "киур", "ри"] = ["эмбо", "киур", "ри"] := by decide
example : restore (some .one) ["эмбо", "эмэ", "ри"] = ["эмбо", "эмэ", "ри"] := by decide
example : restore (some .one) ["эмкуа", "амэ", "ки"] = ["эмкуа", "амэ", "ки"] := by decide
example : restore (some .one) ["эмбо", "?"] = ["эмбо", "?"] := by decide

/-- Ask for a person's identity with an explicit subject. This is a
    predicate question, unlike эмир as the subject of an action. -/
structure Identity where
  person : Person
  time : Time
  deriving DecidableEq, Repr

def Identity.render (q : Identity) (clear : Bool) : List String :=
  ["эмир", if clear then q.person.clearWord else q.person.word, "ри"] ++ q.time.words

def readIdentity : List String → Option Identity
  | "эмир" :: subject :: "ри" :: rest => do
    let person ← readPerson (Pronouns.normalizeWord subject)
    let (time, tail) := takeTime rest
    if tail.isEmpty then some ⟨person, time⟩ else none
  | _ => none

theorem identity_roundtrip (q : Identity) (clear : Bool) :
    readIdentity (q.render clear) = some q := by
  rcases q with ⟨person, time⟩
  cases clear <;> cases time <;>
    simp [Identity.render, readIdentity, Time.words, takeTime, Pronouns.normalize_clear,
      Pronouns.normalize_standard, readPerson_word]

def identityProfile (q : Identity) (clear : Bool) : String :=
  Phonology.withoutSoundLength (String.join (q.render clear))

theorem identity_number_can_disappear :
    identityProfile ⟨.neutral, .implicit⟩ false =
    identityProfile ⟨.neutralPlural, .implicit⟩ false := by decide

theorem clear_identities_survive_duration_loss (time : Time) :
    (Person.all.map fun p => identityProfile ⟨p, time⟩ true).Nodup := by
  cases time <;> decide +kernel

example : readIdentity ["эмир", "эмэ", "ри"] = some ⟨.neutralPlural, .implicit⟩ := by decide
example : readIdentity ["эмир", "ри"] = none := by decide
example : readIdentity ["эмир", "эмэ", "ри", "эм"] = none := by decide

private def junctions (words : List String) : Nat :=
  (Phonology.sharedVowelBoundaries words).length

def compact (active : Option Addressee) (valid : List String → Bool) (words : List String) : List String :=
  let short := words.take 1 ++ words.drop 2
  if valid words = true ∧ restore active short = words ∧ junctions short ≤ junctions words then
    short
  else words

theorem compact_restores_original (active : Option Addressee) (valid : List String → Bool)
    (words : List String) (changed : compact active valid words ≠ words) :
    restore active (compact active valid words) = words := by
  dsimp only [compact] at *
  split
  · rename_i allowed
    exact allowed.2.1
  · rename_i rejected
    exact False.elim (changed (ite_eq_right rejected))

theorem compact_adds_no_junctions (active : Option Addressee) (valid : List String → Bool)
    (words : List String) :
    (Phonology.sharedVowelBoundaries (compact active valid words)).length ≤
      (Phonology.sharedVowelBoundaries words).length := by
  change junctions (compact active valid words) ≤ junctions words
  dsimp only [compact]
  split
  · rename_i allowed
    exact allowed.2.2
  · exact Nat.le_refl _

end Laiu.OpenQuestions
