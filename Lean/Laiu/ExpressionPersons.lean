import Laiu.Expression

/-! EXPR-01 · two independently selected pronouns in one shared-content frame.
    All counts describe closed sets of strings, not listening performance. -/
namespace Laiu.ExpressionPersons
open Syntax (Person)
open Expression
open Phonology (withoutSoundLength)

def personWord (loss : Bool) (peers : List Person) (p : Person) : Option String :=
  let collision := peers.any fun q =>
    q != p && withoutSoundLength q.word == withoutSoundLength p.word
  if p ∈ peers then some (if loss && collision then p.clearWord else p.word) else none

theorem normalize_choice {loss : Bool} {peers : List Person} {p : Person} {s : String}
    (h : personWord loss peers p = some s) : Pronouns.normalizeWord s = p.word := by
  simp [personWord] at h
  obtain ⟨_, rfl⟩ := h
  split
  · exact Pronouns.normalize_clear _
  · exact Pronouns.normalize_standard _

private theorem changed_is_new (p q : Person) (h : p.clearWord ≠ p.word) :
    withoutSoundLength p.clearWord ≠ withoutSoundLength q.word := by
  cases p <;> cases q <;> revert h <;> decide

/-- Only under a shared domain and selection rule. Does not segment a stream. -/
theorem distinguish {peers : List Person} {p q : Person} {x y : String}
    (hp : personWord true peers p = some x) (hq : personWord true peers q = some y)
    (same : withoutSoundLength x = withoutSoundLength y) : p = q := by
  simp [personWord] at hp hq
  obtain ⟨pm, rfl⟩ := hp
  obtain ⟨qm, rfl⟩ := hq
  apply Decidable.byContradiction
  intro diff
  have eq : withoutSoundLength p.word = withoutSoundLength q.word := by
    split at same <;> split at same
    · exact False.elim (diff (Pronouns.clear_pronouns_are_distinct_without_length _ _ same))
    · by_cases h : p.clearWord = p.word
      · rwa [h] at same
      exact False.elim (changed_is_new p q h same)
    · by_cases h : q.clearWord = q.word
      · rwa [h] at same
      exact False.elim (changed_is_new q p h same.symm)
    · exact same
  rw [ite_eq_left ⟨q, qm, Ne.symm diff, eq.symm⟩, ite_eq_left ⟨p, pm, diff, eq⟩] at same
  exact diff (Pronouns.clear_pronouns_are_distinct_without_length _ _ same)

def form (p q a b : String) (tail : Words) : Words :=
  [p,"лэ",a,"на",b,"тэ",q] ++ tail ++ ["эт"]

theorem choice_preserves {lo li : Bool} {outer inner : List Person}
    {p q : Person} {x y : String} (a b : String) (tail : Words)
    (hp : personWord lo outer p = some x) (hq : personWord li inner q = some y) :
    readShort (form x y a b tail) = readShort (form p.word q.word a b tail) := by
  have child : EmotionalContent.parse (y :: tail) = EmotionalContent.parse (q.word :: tail) := by
    simp [EmotionalContent.parse, Pronouns.normalize, normalize_choice hq, Pronouns.normalize_standard]
  change readShort (x :: "лэ" :: a :: "на" :: b :: "тэ" :: ((y :: tail) ++ ["эт"])) =
    readShort (p.word :: "лэ" :: a :: "на" :: b :: "тэ" :: ((q.word :: tail) ++ ["эт"]))
  have last (t : Words) : (t ++ ["эт"]).getLast? = some "эт" := by simp
  have drop (t : Words) : (t ++ ["эт"]).dropLast = t := by simp
  simp only [readShort, normalize_choice hp, Pronouns.normalize_standard, last, drop, child]

example : Person.all.all (fun p =>
    personWord false Person.all p == some p.word &&
    personWord true Person.all p == some p.clearWord &&
    personWord true [p] p == some p.word) ∧
    personWord true [.youPlural,.polite] .youPlural = some "амэ" ∧
    personWord true [.youPlural,.women] .youPlural = some "аа" ∧
    personWord true [.speaker] .we = none := by native_decide

private def profile (words : Words) := withoutSoundLength (String.join words)

def matrix : Option (Nat × Nat × Nat) := do
  let mut ordinary : Std.HashSet String := {}
  let mut clear : Std.HashSet String := {}
  let mut count := 0
  let verbs := ["мэу","нэм","та","ро","тим","ра"]
  for p in Person.all do
    for q in Person.all do
      for a in verbs do
        for b in verbs do
          if a == b then continue
          for action in ["но","ру","ки","роки"] do
            for time in ["ло","лэ","лу"] do
              for neg in [[], ["ли"]] do
                let tail := neg ++ [action, time]
                let plain := form p.word q.word a b tail
                let expanded := form p.clearWord q.clearWord a b tail
                let thought ← readShort plain
                guard (thought.short == plain && readShort expanded == some thought)
                ordinary := ordinary.insert (profile plain)
                clear := clear.insert (profile expanded)
                count := count + 1
  return (count, ordinary.size, clear.size)

example : matrix = some (121680, 35280, 121680) := by native_decide

end Laiu.ExpressionPersons
