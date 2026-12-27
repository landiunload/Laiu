import Laiu.FlatSpeech
import Laiu.SharedObject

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

private def affirmative (a : SimpleAction) : Bool :=
  verbs.contains a.verb.word && !a.negative && !a.again &&
    !a.continuing && !a.result && a.phase == .neutral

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
  guard (affirmative a)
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

/-- Every occurrence makes its own choice of pronoun. Even before checking
    the acoustic channel, the usual forms cannot improve on all-clear cost. -/
theorem clear_cheapest (roles : List (Person × Bool)) :
    (roles.map fun p => Phonology.vowelBeats p.1.clearWord).sum ≤
      (roles.map fun p => Phonology.vowelBeats (if p.2 then p.1.clearWord else p.1.word)).sum := by
  induction roles with
  | nil => exact Nat.le_refl _
  | cons role rest ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    obtain ⟨person, clear⟩ := role
    cases clear <;> cases person <;> decide

def sound (words : List String) := Phonology.withoutSoundLength (String.join words)

/-- Local exclusions for the mixed pronoun channel. Python enumerates both
    grammars on the entire collapsed signal, including changed subjects. -/
private def clearJoins (words : List String) : Bool :=
  sound words == String.join words && (Phonology.unwantedResemblance words).isNone &&
    words.all (fun word => !["и", "а", "у", "о", "э"].contains word)

private def distinctClock (a : SimpleAction) (resolved : Time) : Bool :=
    [Time.implicit, .past, .present, .future].all (fun t =>
      t == a.time || t == resolved || sound (Pronouns.clarify a.render) !=
        sound (Pronouns.clarify {a with time := t}.render))

def stable (words : List String) (a : SimpleAction) : Bool :=
  clearJoins words && distinctClock a a.time

theorem distinct_time {a : SimpleAction} {words : List String} (safe : stable words a = true)
    {t : Time} (different : t ≠ a.time) :
    sound (Pronouns.clarify a.render) ≠ sound (Pronouns.clarify {a with time := t}.render) := by
  simp only [stable, distinctClock, Bool.and_eq_true, List.all_eq_true] at safe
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

/- The enclosing тэ … эт fixes the actor and time. A new verb starts a
   new object list. A bare object continues only the innermost current list. -/
structure Actions where
  chain : Chain
  /-- Before inheriting the clock. This matters when an omitted time
      sounds identical to an explicit one after loss of length. -/
  spoken : List SimpleAction

/-- In the frame, an inaudible repetition of the inherited time is harmless.
    A different time with the same sound still blocks the contraction. -/
def Actions.stableClocks (row : Actions) : Bool :=
  match row.spoken with
  | [] => false
  | first :: rest =>
    distinctClock first first.time && rest.all (fun a => distinctClock a first.time)

def parseActions (words : List String) : Option Actions := do
  guard (words.getLast? == some "эт")
  let who :: "тэ" :: body := words.dropLast | none
  let first :: second :: third :: tail := body.splitOn "на" | none
  guard (tail.length ≤ 1)
  let .simple head ← EmotionalContent.parse (who :: first) | none
  guard (affirmative head)
  let obj ← direct head
  let mut seen := [obj]
  let mut spoken := [head]
  let mut current := head
  let mut members := []
  for group in second :: third :: tail do
    let next ← match group with
      | [_] => do
        let p ← further current group
        pure {current with arguments := [.object p false]}
      | [verb, target] => do
        let .simple a ← EmotionalContent.parse [who, verb, target] | none
        guard (affirmative a && a.verb.word != current.verb.word && a.time == .implicit)
        pure a
      | _ => none
    let p ← direct next
    guard (!seen.contains p)
    seen := p :: seen
    if next.verb != current.verb then spoken := next :: spoken
    current := {next with time := head.time}
    members := Statement.simple current :: members
  guard (1 < spoken.length && spoken.length < seen.length)
  let second :: rest := members.reverse | none
  return ⟨⟨.all, .simple head, second, rest⟩, spoken.reverse⟩

private def renderActions (c : Chain) : Option (List String) := do
  guard (1 ≤ c.rest.length && c.rest.length ≤ 2)
  let .simple head := c.first | none
  let mut words := [head.subject.word, "тэ"] ++ head.render
  let mut prior := head.verb
  for s in c.second :: c.rest do
    let .simple a := s | none
    let obj ← direct a
    words := words ++ ["на"] ++ (if a.verb == prior then [] else [a.verb.word]) ++ obj.words
    prior := a.verb
  return Pronouns.clarify (words ++ ["эт"])

/-- Reject competing parses, including the frame with a shared external object.
    The baseline already removes all eligible repeated subjects. -/
def shortenActions? (xs : List String) : Option (List String) := do
  let c ← FlatSpeech.parse xs
  let ys ← renderActions c
  let row ← parseActions ys
  if c = row.chain ∧ FlatSpeech.parse ys = none ∧ parseShort ys = none ∧
      SharedObject.parse ys = none ∧ EmotionalContent.parse ys = none ∧
      clearJoins ys = true ∧ row.stableClocks = true ∧ beats ys < beats xs ∧
      beats ys < beats (Pronouns.clarify c.renderShared) then some ys else none

theorem checked_actions {xs ys : List String} (ok : shortenActions? xs = some ys) :
    ∃ r, FlatSpeech.parse xs = some r.chain ∧ parseActions ys = some r ∧
      FlatSpeech.parse ys = none ∧ parseShort ys = none ∧ SharedObject.parse ys = none ∧
      EmotionalContent.parse ys = none ∧ clearJoins ys = true ∧ r.stableClocks = true ∧
      beats ys < beats xs ∧ beats ys < beats (Pronouns.clarify r.chain.renderShared) := by
  simp only [shortenActions?, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨c, src, raw, _, r, dst, accepted⟩ := ok
  split at accepted
  · rename_i h
    cases accepted
    obtain ⟨rowEq, rest⟩ := h
    subst c
    exact ⟨r, src, dst, rest⟩
  · contradiction

theorem preserves_actions {W : Type} (m : Model W) (w : W) {xs ys : List String}
    (ok : shortenActions? xs = some ys) :
    ∃ r, parseActions ys = some r ∧
      (FlatSpeech.parse xs).map (meaning m w) = some (meaning m w r.chain) := by
  obtain ⟨r, src, dst, _⟩ := checked_actions ok
  exact ⟨r, dst, by rw [src]; rfl⟩

example : shortenActions? ["ила","пи","лу","ар","на","ила","пи","лу","ну","на","ила",
    "ро","лу","там","на","ила","ро","лу","тив"] =
    some ["ила","тэ","пи","лу","ар","на","ну","на","ро","там","на","тив","эт"] ∧
    shortenActions? ["имэ","мэло","лу","там","на","имэ","мэло","лу","тив","на",
      "имэ","ро","лу","мон"] =
    some ["имэ","тэ","мэло","лу","там","на","тив","на","ро","мон","эт"] ∧
    shortenActions? ["имэ","мэло","там","на","имэ","мэло","тив","на","имэ","мэло",
      "ти","на","имэ","ро","мон"] =
    some ["имэ","тэ","мэло","там","на","тив","на","ти","на","ро","мон","эт"] ∧
    shortenActions? ["имэ","пи","лу","ар","на","имэ","пи","лу","ну","на","имэ","ро",
      "лу","тив","на","имэ","мэло","лу","там"] =
    some ["имэ","тэ","пи","лу","ар","на","ну","на","ро","тив","на","мэло","там","эт"] := by
  native_decide

example : shortenActions? ["ила","пи","лу","ар","на","пи","лу","ну","на","ро","там"] = none ∧
    shortenActions? ["ила","пи","лу","ар","на","пи","лу","ну","на","ли","ро","лу","там"] = none ∧
    shortenActions? ["ила","пи","лу","ар","на","пи","лу","ну","на","инэ","ро","лу","там"] = none ∧
    shortenActions? ["ила","пи","лу","ар","на","пи","лу","ну","на","рэл","лу","омэ",
      "на","рэл","лу","ир"] = none ∧
    shortenActions? ["ила","пи","лу","ар","на","пи","лу","ну","на","рэл","лу","умэ",
      "на","рэл","лу","ир"] =
      some ["ила","тэ","пи","лу","ар","на","ну","на","рэл","умэ","на","ир","эт"] ∧
    parseActions ["о","тэ","би","на","бис","эт","мэли","мон"] = none := by native_decide

end Laiu.CompactSpeech
