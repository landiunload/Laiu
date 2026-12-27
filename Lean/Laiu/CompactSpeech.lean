import Laiu.FlatSpeech

namespace Laiu.CompactSpeech

open Syntax Modality EmotionalContent FlatSpeech

/- One positive relation, separately asserted for each direct object.
   This does not distribute a collective action or a scoped negation. -/
private def verbs := ["мил", "рэл", "мэло", "тим", "ро", "нэм", "пи"]
private def nouns := ["там", "тив", "ти", "ар", "ну", "мон", "ир", "ари"]

private def direct (a : SimpleAction) : Option Participant := do
  let [.object p false] := a.arguments | none
  let [word] := p.words | none
  guard (word != a.subject.word && (nouns.contains word || (readPerson word).isSome))
  return p

private def further (a : SimpleAction) (words : List String) : Option Participant := do
  let [word] := words | none
  let args ← readArguments a.subject a.verb.word a.time [Pronouns.normalizeWord word]
  direct {a with arguments := args}

structure Row where
  head : SimpleAction
  second : Participant
  rest : List Participant

def Row.atObject (row : Row) (p : Participant) : Statement :=
  .simple {row.head with arguments := [.object p false]}

def Row.chain (row : Row) : Chain :=
  ⟨.all, .simple row.head, row.atObject row.second, row.rest.map row.atObject⟩

/-- Only the initial clause has a predicate. Recover each following argument
    directly, without passing an invented complete sentence to the full parser. -/
def parseShort (words : List String) : Option Row := do
  let first :: second :: rest := words.splitOn "на" | none
  guard (rest.length ≤ 2)
  let .simple a ← EmotionalContent.parse first | none
  guard (verbs.contains a.verb.word && !a.negative && !a.again &&
    !a.continuing && !a.result && a.phase == .neutral)
  let obj ← direct a
  let next ← further a second
  let tail ← rest.mapM (further a)
  guard (obj :: next :: tail).Nodup
  return ⟨a, next, tail⟩

/-- Evaluate each statement in its own right. No group argument is introduced. -/
def meaning {W : Type} (m : Model W) (w : W) (c : Chain) : Prop :=
  c.connector = .all ∧ ∀ s ∈ c.members, Statement.meaning m s w

theorem distribute {W : Type} (m : Model W) (w : W) (r : Row) :
    meaning m w r.chain ↔
      Statement.meaning m (.simple r.head) w ∧
      ∀ p ∈ r.second :: r.rest, Statement.meaning m (r.atObject p) w := by
  simp [meaning, Row.chain, Chain.members]

private def render (c : Chain) : Option (List String) := do
  let tail ← (c.second :: c.rest).mapM fun s => do
    let .simple a := s | none
    return (← direct a).words
  return Pronouns.clarify (["на"].intercalate (c.first.render :: tail))

def beats (words : List String) : Nat := Phonology.vowelBeats (String.join words)

def sound (words : List String) := Phonology.withoutSoundLength (String.join words)

/-- Local exclusions for the mixed pronoun channel. Python enumerates both
    grammars on the entire collapsed signal, including changed subjects. -/
def stable (words : List String) (a : SimpleAction) : Bool :=
  sound words == String.join words && (Phonology.unwantedResemblance words).isNone &&
    words.all (fun word => !["и", "а", "у", "о", "э"].contains word) &&
    [Time.implicit, .past, .present, .future].all (fun t =>
      t == a.time || sound (Pronouns.clarify a.render) !=
        sound (Pronouns.clarify {a with time := t}.render))

theorem distinct_time {a : SimpleAction} {words : List String} (safe : stable words a = true)
    {t : Time} (different : t ≠ a.time) :
    sound (Pronouns.clarify a.render) ≠ sound (Pronouns.clarify {a with time := t}.render) := by
  simp only [stable, Bool.and_eq_true, List.all_eq_true] at safe
  simpa [different] using safe.2 t (by cases t <;> simp)

private def verified (xs ys : List String) (c : Chain) (row : Row) : Prop :=
  c = row.chain ∧ FlatSpeech.parse ys = none ∧ stable ys row.head = true ∧
  beats ys < beats xs ∧ beats ys < beats (Pronouns.clarify c.renderShared)

private instance (xs ys : List String) (c : Chain) (row : Row) : Decidable (verified xs ys c row) := by
  unfold verified
  infer_instance

/-- Read the original with the existing clause grammar. An affirmative
    shared head is proposed only when both parses agree in every role. -/
def shorten? (xs : List String) : Option (List String) := do
  let c ← FlatSpeech.parse xs
  let ys ← render c
  let row ← parseShort ys
  if verified xs ys c row then some ys else none

theorem checked {xs ys : List String} (ok : shorten? xs = some ys) :
    ∃ r, FlatSpeech.parse xs = some r.chain ∧ parseShort ys = some r ∧
      FlatSpeech.parse ys = none ∧ stable ys r.head = true ∧
      beats ys < beats xs ∧ beats ys < beats (Pronouns.clarify r.chain.renderShared) := by
  unfold shorten? at ok
  cases src : FlatSpeech.parse xs with
  | none => simp [src] at ok
  | some c =>
    cases out : render c with
    | none => simp [src, out] at ok
    | some raw =>
      cases dst : parseShort raw with
      | none => simp [src, out, dst] at ok
      | some r =>
        simp only [src, out, dst, bind, Option.bind] at ok
        split at ok
        · rename_i h
          obtain ⟨rfl', noOther, safe, less, shared⟩ := h
          cases ok
          subst c
          exact ⟨r, rfl, dst, noOther, safe, less, shared⟩
        · contradiction

/-- Positive success, never equality of two failures. -/
theorem preserves {W : Type} (m : Model W) (w : W) {xs ys : List String}
    (ok : shorten? xs = some ys) :
    ∃ r, parseShort ys = some r ∧
      (FlatSpeech.parse xs).map (meaning m w) = some (meaning m w r.chain) := by
  obtain ⟨r, src, dst, _⟩ := checked ok
  exact ⟨r, dst, by rw [src]; rfl⟩

theorem negation_counterexample :
    ¬ ((¬ (True ∧ False)) ↔ (¬ True ∧ ¬ False)) := by simp

example : shorten? ["ила","пи","ар","на","ила","пи","ну"] =
    some ["ила","пи","ар","на","ну"] ∧
    shorten? ["имэ","мэло","лу","там","на","имэ","мэло","лу","тив",
      "на","имэ","мэло","лу","ти"] = some ["имэ","мэло","лу","там","на","тив","на","ти"] ∧
    shorten? ["инэ","ро","лу","тив","на","инэ","ро","лу","там"] =
      some ["инэ","ро","лу","тив","на","там"] ∧
    shorten? ["авэ","рэл","имэ","на","авэ","рэл","омэ"] =
      some ["авэ","рэл","имэ","на","омэ"] ∧
    shorten? ["ила","мил","там","на","ила","мил","тив"] =
      some ["ила","мил","там","на","тив"] := by native_decide

example : shorten? ["ила","пи","там","на","а","пи","тив"] = none ∧
    shorten? ["ила","пи","там","на","ро","тив"] = none ∧
    shorten? ["ила","пи","ло","там","на","пи","тив"] = none ∧
    shorten? ["ила","мил","там","на","ли","мил","тив"] = none ∧
    shorten? ["ила","мил","там","на","мил","там"] = none ∧
    shorten? ["и","пи","там","на","пи","тив"] = none ∧
    shorten? ["ила","мил","там","на","мил","ар"] = none ∧
    shorten? ["авэ","рэл","умэ","на","авэ","рэл","омэ"] = none := by native_decide

example : sound ["авэ","рэл","умэ","на","омэ"] = sound ["авэ","рэл","лу","умэ","на","омэ"] ∧
    sound ["ила","пи","там","на","а","пи","тив"] =
      sound ["ила","пи","там","на","пи","тив"] := by decide

end Laiu.CompactSpeech
