import Laiu.Pronouns

namespace Laiu.Attempt

open Syntax

def word : String := "мэру"

structure Head where
  person : Person
  negative : Bool
  time : Time
  finished : Bool
  deriving DecidableEq, Repr

structure Clause where
  head : Head
  target : Phrase
  deriving DecidableEq, Repr

def explicitTime : Time → Time
  | .implicit => .present
  | time => time

def inheritedTime (outer inner : Time) : Time :=
  if inner == .implicit then explicitTime outer else inner

def meaning (clause : Clause) : Clause :=
  ⟨{ clause.head with time := explicitTime clause.head.time },
    { clause.target with time := explicitTime clause.target.time }⟩

def Head.render (head : Head) : List String :=
  [head.person.word] ++ (if head.negative then ["ли"] else []) ++ [word] ++ head.time.words ++
    (if head.finished then ["ка"] else [])

def render (clause : Clause) : List String :=
  clause.head.render ++ ("тэ" :: (Syntax.render clause.target ++ ["эт"]))

def shortTarget (clause : Clause) : Phrase :=
  let requested := explicitTime clause.target.time
  { clause.target with time := if requested = explicitTime clause.head.time then .implicit else requested }

private def shortBody (clause : Clause) : List String := (Syntax.render (shortTarget clause)).tail

def short (clause : Clause) : List String := clause.head.render ++ shortBody clause

def sharedFrame (clause : Clause) : List String :=
  clause.head.render ++ ("тэ" :: (shortBody clause ++ ["эт"]))

def compact (clause : Clause) : List String :=
  if clause.head.person != clause.target.person then render clause
  else if (Phonology.unwantedResemblance (short clause)).isNone then short clause
  else if (Phonology.unwantedResemblance (sharedFrame clause)).isNone then sharedFrame clause
  else render clause

private def parseHead (written : List String) : Option (Head × List String) := do
  let personWord :: rest := written | none
  let person ← readPerson (Pronouns.normalizeWord personWord)
  let (negative, rest) := takeNegation rest
  let marker :: rest := rest | none
  if marker != word then none
  else
    let (time, rest) := takeTime rest
    let (finished, rest) := takeFlag "ка" rest
    return (⟨person, negative, time, finished⟩, rest)

private def parseFramed : List String → Option Phrase
  | [] => none
  | subject :: rest => Syntax.parse (Pronouns.normalizeWord subject :: rest)

private def readSharedTarget (head : Head) (words : List String) : Option Phrase :=
  (Syntax.parse (head.person.word :: words)).map fun target =>
    { target with time := inheritedTime head.time target.time }

private def readTarget (head : Head) (words : List String) : Option Phrase :=
  if words.head? = some "тэ" then
    if words.getLast? = some "эт" then
      let body := words.tail.dropLast
      ((parseFramed body).map fun target => { target with time := explicitTime target.time }).orElse
        fun _ => readSharedTarget head body
    else none
  else readSharedTarget head words

def parse (written : List String) : Option Clause := do
  let (head, rest) ← parseHead written
  let target ← readTarget head rest
  return ⟨{ head with time := explicitTime head.time }, target⟩

private theorem parseHead_render (head : Head) (tail : List String)
    (first : ∀ marker ∈ ["ло", "лэ", "лу", "ка"], tail.head? ≠ some marker) :
    parseHead (head.render ++ tail) = some (head, tail) := by
  obtain ⟨person, negative, time, finished⟩ := head
  cases tail with
  | nil =>
    cases negative <;> cases time <;> cases finished <;>
      simp [Head.render, parseHead, Pronouns.normalize_standard, readPerson_word, word, takeTime, Time.words, takeFlag,
        takeNegation, takeNegationCount]
  | cons token rest =>
    simp at first
    obtain ⟨past, present, future, result⟩ := first
    cases negative <;> cases time <;> cases finished <;>
      simp [Head.render, parseHead, Pronouns.normalize_standard, readPerson_word, word, takeTime, Time.words, takeFlag,
        takeNegation, takeNegationCount, past, present, future, result]

private theorem render_subject (phrase : Phrase) :
    phrase.person.word :: (Syntax.render phrase).tail = Syntax.render phrase := by
  simp [Syntax.render]

private theorem parseFramed_render (phrase : Phrase) :
    parseFramed (Syntax.render phrase) = some phrase := by
  rw [← render_subject phrase]
  simp only [parseFramed, Pronouns.normalize_standard, render_subject, Syntax.parse_render]

theorem parse_render (clause : Clause) : parse (render clause) = some (meaning clause) := by
  unfold render parse
  rw [parseHead_render _ _ (by simp)]
  have last : ("тэ" :: (Syntax.render clause.target ++ ["эт"])).getLast? = some "эт" := by
    exact List.getLast?_concat (l := "тэ" :: Syntax.render clause.target)
  simp [readTarget, last, meaning, parseFramed_render]

private theorem inherited_short_time (outer inner : Time) :
    inheritedTime outer (if explicitTime inner = explicitTime outer then .implicit else explicitTime inner) =
      explicitTime inner := by
  cases outer <;> cases inner <;> rfl

private theorem rendered_tail_marker (phrase : Phrase) (marker : String)
    (member : marker ∈ ["ло", "лэ", "лу", "ка", "тэ"]) :
    (Syntax.render phrase).tail.head? ≠ some marker := by
  obtain ⟨person, negative, phase, travel, time, result, spatial⟩ := phrase
  simp at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;>
    cases negative <;> cases phase <;> cases travel <;> simp [Syntax.render, Phase.words, Travel.word]

private theorem readShared_shortBody (clause : Clause) (same : clause.head.person = clause.target.person) :
    readSharedTarget clause.head (shortBody clause) = some (meaning clause).target := by
  have start : clause.head.person.word :: shortBody clause = Syntax.render (shortTarget clause) := by
    rw [same]
    exact render_subject (shortTarget clause)
  rw [readSharedTarget, start, Syntax.parse_render]
  simp [meaning, shortTarget, inherited_short_time]

theorem parse_short (clause : Clause) (same : clause.head.person = clause.target.person) :
    parse (short clause) = some (meaning clause) := by
  unfold short parse
  rw [parseHead_render]
  · have first : (shortBody clause).head? ≠ some "тэ" :=
      rendered_tail_marker (shortTarget clause) "тэ" (by decide)
    change (readTarget clause.head (shortBody clause)).bind
      (fun target => some (⟨(meaning clause).head, target⟩ : Clause)) = _
    rw [readTarget, ite_eq_right first, readShared_shortBody clause same]
    cases clause
    rfl
  · intro marker member
    exact rendered_tail_marker _ _ (by
      simp at member ⊢
      rcases member with rfl | rfl | rfl | rfl <;> decide)

private theorem parseFramed_shortBody (clause : Clause) : parseFramed (shortBody clause) = none := by
  have start (subject : String) (rest : List String)
      (notPerson : readPerson (Pronouns.normalizeWord subject) = none) :
      parseFramed (subject :: rest) = none := by simp [parseFramed, Syntax.parse, notPerson]
  unfold shortBody shortTarget
  obtain ⟨head, ⟨person, negative, phase, travel, time, result, spatial⟩⟩ := clause
  cases negative <;> cases phase <;> cases travel <;>
    apply start <;> rfl

theorem parse_sharedFrame (clause : Clause) (same : clause.head.person = clause.target.person) :
    parse (sharedFrame clause) = some (meaning clause) := by
  unfold sharedFrame parse
  rw [parseHead_render _ _ (by simp)]
  have last : ("тэ" :: (shortBody clause ++ ["эт"])).getLast? = some "эт" :=
    List.getLast?_concat (l := "тэ" :: shortBody clause)
  change (readTarget clause.head ("тэ" :: (shortBody clause ++ ["эт"]))).bind
    (fun target => some (⟨(meaning clause).head, target⟩ : Clause)) = _
  simp [readTarget, last, parseFramed_shortBody, readShared_shortBody clause same]

theorem compact_preserves_reading (clause : Clause) :
    parse (compact clause) = some (meaning clause) := by
  by_cases same : clause.head.person = clause.target.person
  · by_cases plain : (Phonology.unwantedResemblance (short clause)).isNone
    · simp [compact, same, plain, parse_short]
    · by_cases framed : (Phonology.unwantedResemblance (sharedFrame clause)).isNone
      · simp [compact, same, plain, framed, parse_sharedFrame]
      · simp [compact, same, plain, framed, parse_render]
  · simp [compact, same, parse_render]

theorem short_saves_at_least_two_words (clause : Clause) :
    (short clause).length + 2 ≤ (render clause).length := by
  have length := Syntax.render_length (shortTarget clause)
  have original : (Syntax.render clause.target).length =
      (Syntax.render { clause.target with time := .implicit }).length + clause.target.time.words.length :=
    Syntax.render_length clause.target
  have timeBound (time : Time) : time.words.length ≤ 1 := by cases time <;> decide
  have timeLength : (shortTarget clause).time.words.length ≤ clause.target.time.words.length + 1 := by
    have := timeBound (shortTarget clause).time
    omega
  simp only [short, shortBody, render, List.length_append, List.length_cons,
    List.length_nil, List.length_tail]
  change _ = (Syntax.render { clause.target with time := .implicit }).length +
    (shortTarget clause).time.words.length at length
  rw [length, original]
  omega

theorem compact_never_adds_words (clause : Clause) :
    (compact clause).length ≤ (render clause).length := by
  have length := short_saves_at_least_two_words clause
  have frameLength : (sharedFrame clause).length = (short clause).length + 2 := by
    simp only [sharedFrame, short, List.length_append, List.length_cons, List.length_nil]
    omega
  unfold compact
  split
  · exact Nat.le_refl _
  · split
    · omega
    · split
      · omega
      · exact Nat.le_refl _

/-- An effort and reaching its target are independently observable. -/
inductive Effort where
  | absent | underway | finished
  deriving DecidableEq, Repr

def describesEffort (finished : Bool) (observed : Effort) : Bool :=
  if finished then observed == .finished else observed != .absent

theorem outcome_does_not_follow_from_effort (ended : Bool) :
    ∃ observations : List (Effort × Bool),
      observations.length = 2 ∧ observations.all (fun (effort, _) => describesEffort ended effort) = true ∧
      observations.map Prod.snd = [true, false] := by
  exact ⟨[(.finished, true), (.finished, false)], by cases ended <;> decide⟩

example : (parse ["и", "ли", "мэру", "ло", "ки"]).map (·.head.negative) = some true := by decide
example : (parse ["и", "мэру", "ло", "ли", "ки"]).map (·.target.negative) = some true := by decide
example : (parse ["и", "мэру", "ло", "ка", "ки"]).map (·.head.finished) = some true := by decide
example : (parse ["и", "мэру", "ло", "ки", "ка"]).map (·.target.result) = some true := by decide
example : (parse ["авэ", "мэру", "лу", "роки"]).map (·.head.person) = some .polite := by decide
example : compact ⟨⟨.speaker, false, .past, true⟩, ⟨.speaker, false, .neutral, .go, .past, false, none⟩⟩ =
    ["и", "мэру", "ло", "ка", "тэ", "ки", "эт"] := by decide

end Laiu.Attempt
