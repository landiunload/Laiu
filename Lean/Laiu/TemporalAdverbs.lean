import Laiu.Particles

namespace Laiu.TemporalAdverbs

open Particles

inductive Moment where
  | now | soon | recently | atNight | byDay
  deriving DecidableEq, Repr

def Moment.word : Moment → String
  | .now => "лэлэ"
  | .soon => "лулу"
  | .recently => "лоло"
  | .atNight => "нуу"
  | .byDay => "аруу"

def Moment.tense : Moment → Option Logic.Tense
  | .now => some .present
  | .soon => some .future
  | .recently => some .past
  | .atNight | .byDay => none

private def readMoment : String → Option Moment
  | "лэлэ" => some .now
  | "лулу" => some .soon
  | "лоло" => some .recently
  | "нуу" => some .atNight
  | "аруу" => some .byDay
  | _ => none

private theorem read_moment_word (moment : Moment) : readMoment moment.word = some moment := by
  cases moment <;> rfl

private theorem read_moment_on_person (person : Syntax.Person) : readMoment person.word = none := by
  cases person <;> rfl

private theorem read_question_on_moment (moment : Moment) : readQuestion moment.word = none := by
  cases moment <;> rfl

inductive Adverb where
  | at (moment : Moment)
  | briefly
  | brieflyAt (moment : Moment)
  deriving DecidableEq, Repr

def Adverb.tense : Adverb → Option Logic.Tense
  | .at moment | .brieflyAt moment => moment.tense
  | .briefly => none

def Adverb.normalizeTime (adverb : Adverb) (written : Syntax.Time) : Option Syntax.Time :=
  match adverb.tense with
  | none => some written
  | some tense =>
    let time := match tense with
      | .past => Syntax.Time.past
      | .present => .present
      | .future => .future
    if written == .implicit || written == time then some time else none

theorem normalized_time_matches_resolution (adverb : Adverb) (written : Syntax.Time)
    (fallback : Logic.Tense) :
    (adverb.normalizeTime written).map (·.written.getD fallback) =
      Logic.resolveTense fallback written.written adverb.tense := by
  cases fixed : adverb.tense with
  | none => cases written <;> simp [Adverb.normalizeTime, fixed, Syntax.Time.written, Logic.resolveTense]
  | some tense => cases tense <;> cases written <;> simp [Adverb.normalizeTime, fixed,
      Syntax.Time.written, Logic.resolveTense]

def durationWord : String := "луви"

inductive Position where
  | initial | final
  deriving DecidableEq, Repr

structure TimedUtterance where
  body : Utterance
  adverb : Adverb
  deriving DecidableEq, Repr

def TimedUtterance.resolvedTime (utterance : TimedUtterance) (fallback : Logic.Tense) : Option Logic.Tense :=
  Logic.resolveTense fallback utterance.body.clause.time.written utterance.adverb.tense

def TimedUtterance.withoutTimeParticle (utterance : TimedUtterance) : TimedUtterance :=
  { utterance with body := { utterance.body with clause := { utterance.body.clause with time := .implicit } } }

/-- A contradictory sentence has no compact form. Preserve the particle whenever the time would change. -/
def compact (utterance : TimedUtterance) (fallback : Logic.Tense) : Option TimedUtterance := do
  let time ← utterance.resolvedTime fallback
  let unmarked := utterance.withoutTimeParticle
  if unmarked.resolvedTime fallback = some time then some unmarked else some utterance

theorem compact_preserves_contents (utterance shortened : TimedUtterance) (fallback : Logic.Tense)
    (accepted : compact utterance fallback = some shortened) :
    shortened.withoutTimeParticle = utterance.withoutTimeParticle ∧
      shortened.resolvedTime fallback = utterance.resolvedTime fallback := by
  obtain ⟨time, resolved, output⟩ := Option.bind_eq_some_iff.mp accepted
  dsimp only at output
  split at output
  · rename_i unchanged
    obtain rfl := Option.some.inj output
    exact ⟨rfl, unchanged.trans resolved.symm⟩
  · obtain rfl := Option.some.inj output
    exact ⟨rfl, rfl⟩

theorem compact_drops_matching_particle (utterance : TimedUtterance) (fallback fixed : Logic.Tense)
    (written : utterance.body.clause.time.written = some fixed) (adverb : utterance.adverb.tense = some fixed) :
    compact utterance fallback = some utterance.withoutTimeParticle := by
  have full : utterance.resolvedTime fallback = some fixed := by
    simp [TimedUtterance.resolvedTime, written, adverb, Logic.resolveTense]
  have short : utterance.withoutTimeParticle.resolvedTime fallback = some fixed := by
    simp [TimedUtterance.resolvedTime, TimedUtterance.withoutTimeParticle, adverb,
      Syntax.Time.written, Logic.resolveTense]
  simp [compact, full, short]

def Adverb.place (adverb : Adverb) (position : Position) (core : List String) : List String :=
  match adverb, position with
  | .at moment, .initial => moment.word :: core
  | .at moment, .final => core ++ [moment.word]
  | .briefly, .initial => durationWord :: core
  | .briefly, .final => core ++ [durationWord]
  | .brieflyAt moment, .initial => moment.word :: core ++ [durationWord]
  | .brieflyAt moment, .final => core ++ [durationWord, moment.word]

def render (utterance : TimedUtterance) (position : Position) : List String :=
  utterance.adverb.place position (Syntax.render utterance.body.clause) ++
    utterance.body.question.toList.map Question.word

private def takeDuration (words : List String) : Bool × List String :=
  if words.getLast? == some durationWord then (true, words.dropLast) else (false, words)

/-- Separate time and duration markers from a clause before analysing its predicate. -/
def splitAdverb : List String → Option (Adverb × List String)
  | [] => none
  | first :: rest =>
    if first == durationWord then some (.briefly, rest)
    else if let some moment := readMoment first then
      let (brief, core) := takeDuration rest
      some (if brief then .brieflyAt moment else .at moment, core)
    else if let some moment := (first :: rest).getLast?.bind readMoment then
      let (brief, core) := takeDuration (first :: rest).dropLast
      some (if brief then .brieflyAt moment else .at moment, core)
    else
      let (brief, core) := takeDuration (first :: rest)
      if brief then some (.briefly, core) else none

def parse (words : List String) : Option TimedUtterance := do
  let question := words.getLast?.bind readQuestion
  let body := if question.isSome then words.dropLast else words
  let (adverb, core) ← splitAdverb body
  let clause ← Syntax.parse core
  return ⟨⟨clause, question⟩, adverb⟩

private theorem clause_does_not_contain_duration (clause : Syntax.Phrase) :
    durationWord ∉ Syntax.render clause := by
  have person : durationWord ≠ clause.person.word := by cases clause.person <;> decide
  have phase : durationWord ∉ clause.phase.words := by cases clause.phase <;> decide
  have travel : durationWord ≠ clause.travel.word := by cases clause.travel <;> decide
  have time : durationWord ∉ clause.time.words := by cases clause.time <;> decide
  have spatial : durationWord ∉ Syntax.spatialWords clause.spatial := by
    cases clause.spatial with
    | none => decide
    | some pair => rcases pair with ⟨relation, point⟩; cases relation <;> cases point <;> decide
  cases clause.negative <;> cases clause.result <;>
    simp_all [Syntax.render, durationWord]

private theorem split_place (clause : Syntax.Phrase) (adverb : Adverb) (position : Position) :
    splitAdverb (adverb.place position (Syntax.render clause)) = some (adverb, Syntax.render clause) := by
  have person : clause.person.word ≠ durationWord := by cases clause.person <;> decide
  have momentWord (moment : Moment) : moment.word ≠ durationWord := by cases moment <;> decide
  have noMoment : readMoment durationWord = none := rfl
  have noDuration : (Syntax.render clause).getLast? ≠ some durationWord := fun last =>
    clause_does_not_contain_duration clause (List.mem_of_getLast? last)
  cases written : Syntax.render clause with
  | nil => simp [Syntax.render] at written
  | cons subject rest =>
    have head := congrArg List.head? written
    simp [Syntax.render] at head
    subst subject
    rw [written] at noDuration
    simp only [List.getLast?_cons] at noDuration
    have lastDifferent : rest.getLast?.getD clause.person.word ≠ durationWord :=
      fun equal => noDuration (congrArg some equal)
    have dropOne (word : String) : (clause.person.word :: (rest ++ [word])).dropLast =
        clause.person.word :: rest := by
      change ((clause.person.word :: rest) ++ [word]).dropLast = _
      exact List.dropLast_concat
    have dropTwo (first last : String) : (clause.person.word :: (rest ++ [first, last])).dropLast =
        clause.person.word :: (rest ++ [first]) := by
      change ((clause.person.word :: rest) ++ [first, last]).dropLast = _
      rw [List.dropLast_append_of_ne_nil (by simp)]
      rfl
    cases adverb <;> cases position <;>
      simp [Adverb.place, splitAdverb, takeDuration, momentWord, read_moment_word, noMoment, lastDifferent,
        read_moment_on_person, beq_iff_eq, person, List.getLast?_cons, dropOne, dropTwo]

private theorem placed_has_no_question (clause : Syntax.Phrase) (adverb : Adverb) (position : Position) :
    (adverb.place position (Syntax.render clause)).getLast?.bind readQuestion = none := by
  have written : Syntax.render clause ≠ [] := by simp [Syntax.render]
  have duration : readQuestion durationWord = none := rfl
  cases adverb <;> cases position <;>
    simp [Adverb.place, clause_last_is_not_question, read_question_on_moment, duration,
      List.getLast?_cons_of_ne_nil written, List.getLast?_cons]

theorem parse_render (utterance : TimedUtterance) (position : Position) :
    parse (render utterance position) = some utterance := by
  rcases utterance with ⟨⟨clause, question⟩, adverb⟩
  cases question <;>
    simp [render, parse, placed_has_no_question, read_question_word, split_place, Syntax.parse_render]

def boundaryCount (words : List String) : Nat :=
  (Phonology.sharedVowelBoundaries words).length

private def consonantBoundaries (words : List String) : Nat :=
  (Phonology.sharedConsonantBoundaries words).length

def compactForSpeech (utterance : TimedUtterance) (fallback : Logic.Tense)
    (position : Position) : Option TimedUtterance := do
  let shortened ← compact utterance fallback
  let full := render utterance position
  let short := render shortened position
  if boundaryCount short ≤ boundaryCount full && consonantBoundaries short ≤ consonantBoundaries full
  then some shortened else some utterance

theorem compact_for_speech_uses_clear_candidate (utterance candidate : TimedUtterance)
    (fallback : Logic.Tense) (position : Position)
    (compacted : compact utterance fallback = some candidate)
    (vowels : boundaryCount (render candidate position) ≤ boundaryCount (render utterance position))
    (consonants : consonantBoundaries (render candidate position) ≤ consonantBoundaries (render utterance position)) :
    compactForSpeech utterance fallback position = some candidate := by
  simp [compactForSpeech, compacted, vowels, consonants]

theorem compact_for_speech_preserves_contents (utterance shortened : TimedUtterance)
    (fallback : Logic.Tense) (position : Position)
    (accepted : compactForSpeech utterance fallback position = some shortened) :
    shortened.withoutTimeParticle = utterance.withoutTimeParticle ∧
      shortened.resolvedTime fallback = utterance.resolvedTime fallback ∧
      boundaryCount (render shortened position) ≤ boundaryCount (render utterance position) ∧
      consonantBoundaries (render shortened position) ≤ consonantBoundaries (render utterance position) := by
  obtain ⟨candidate, compacted, selected⟩ := Option.bind_eq_some_iff.mp accepted
  dsimp only at selected
  split at selected
  · rename_i clear
    obtain rfl := Option.some.inj selected
    have same := compact_preserves_contents _ _ _ compacted
    simp at clear
    exact ⟨same.1, same.2, clear.1, clear.2⟩
  · obtain rfl := Option.some.inj selected
    exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩

def Moment.forTense : Logic.Tense → Moment
  | .past => .recently
  | .present => .now
  | .future => .soon

/-- Minimize vowel junctions, leaving the adverb at the end on a tie. -/
def smootherPosition (utterance : TimedUtterance) : Position :=
  if boundaryCount (render utterance .initial) < boundaryCount (render utterance .final)
    then .initial else .final

theorem smoother_position_is_minimal (utterance : TimedUtterance) (other : Position) :
    boundaryCount (render utterance (smootherPosition utterance)) ≤ boundaryCount (render utterance other) := by
  cases other <;> dsimp only [smootherPosition] <;> split <;> omega

theorem near_time_repeats_particle (time : Syntax.Time) (tense : Logic.Tense)
    (written : time.written = some tense) :
    (Moment.forTense tense).word = String.join (time.words ++ time.words) := by
  cases time <;> cases tense <;> simp_all [Syntax.Time.written, Syntax.Time.words, Moment.forTense, Moment.word]

theorem near_time_has_two_open_syllables (tense : Logic.Tense) :
    Phonology.syllableCount (Moment.forTense tense).word = 2 ∧
      Phonology.closedSyllableCount (Moment.forTense tense).word = 0 ∧
      Phonology.vowelBeats (Moment.forTense tense).word = 2 := by
  cases tense <;> decide

theorem near_time_distinct_from_particle (time : Syntax.Time) (tense : Logic.Tense)
    (written : time.written = some tense) (left right : String) :
    Phonology.withoutVowelLength (left ++ (Moment.forTense tense).word ++ right) ≠
      Phonology.withoutVowelLength (left ++ String.join time.words ++ right) := by
  apply Phonology.distinct_consonant_counts_survive_in_context
  cases time <;> cases tense <;> simp_all [Syntax.Time.written] <;> decide

theorem smoother_position_preserves_parse (utterance : TimedUtterance) :
    parse (render utterance (smootherPosition utterance)) = some utterance :=
  parse_render utterance _

theorem positions_use_same_word_count (utterance : TimedUtterance) :
    (render utterance .initial).length = (render utterance .final).length := by
  cases h : utterance.adverb <;> simp [render, Adverb.place, h] <;> omega

theorem brief_duration_preserves_tense (body : Utterance) (fallback : Logic.Tense) :
    (TimedUtterance.mk body .briefly).resolvedTime fallback =
      some (body.clause.time.written.getD fallback) := by
  exact Logic.resolved_without_fixed_adverb fallback body.clause.time.written

theorem brief_duration_costs_one_word (body : Utterance) (position : Position) :
    (render ⟨body, .briefly⟩ position).length = (renderUtterance body).length + 1 := by
  cases position <;> simp [render, Adverb.place, renderUtterance] <;> omega

theorem brief_duration_differs_from_frequency_in_context (left right : String) :
    Phonology.withoutVowelLength (left ++ durationWord ++ right) ≠
      Phonology.withoutVowelLength (left ++ "вилу" ++ right) :=
  Phonology.distinct_consonants_survive_in_context _ _ _ _ (by decide)

theorem brief_duration_has_two_open_syllables :
    Phonology.syllableCount durationWord = 2 ∧
      Phonology.closedSyllableCount durationWord = 0 := by decide

theorem removing_written_particle_saves_one (utterance : TimedUtterance) (position : Position)
    (written : utterance.body.clause.time ≠ .implicit) :
    (render utterance.withoutTimeParticle position).length + 1 = (render utterance position).length := by
  have words : utterance.body.clause.time.words.length = 1 := by
    cases time : utterance.body.clause.time <;> simp_all [Syntax.Time.words]
  have length : (Syntax.render utterance.body.clause).length =
      (Syntax.render { utterance.body.clause with time := .implicit }).length + 1 := by
    rw [Syntax.render_length, words]
  cases h : utterance.adverb <;> cases position <;>
    simp [render, Adverb.place, TimedUtterance.withoutTimeParticle, h, length] <;> omega

example : parse ["лэлэ", "а", "ки", "лэлэ", "эм"] = none := by decide
example : parse ["а", "ки", "эм", "лэлэ"] = none := by decide
example : (parse ["лулу", "и", "ки"]).bind (·.resolvedTime .present) = some .future := by decide
example : (parse ["и", "ки", "ло", "лулу"]).bind (·.resolvedTime .present) = none := by decide
example : (parse ["и", "ки", "нуу"]).bind (·.resolvedTime .past) = some .past := by decide
example : (parse ["и", "ки", "лулу"]).bind (·.resolvedTime .past) = some .future := by decide
example : parse ["а", "ки", "эм", "луви"] = none := by decide
example : parse ["луви", "а", "ки", "луви", "эм"] = none := by decide
example : (parse ["и", "ки", "ло", "ка", "луви"]).map (·.body.clause.result) = some true := by decide
example : parse ["ила", "ки", "лулу", "луви", "эм"] = none := by decide
example : parse ["лулу", "ила", "ки", "луви", "лоло", "эм"] = none := by decide
example : parse ["лулу", "ила", "ки", "луви", "луви", "эм"] = none := by decide

example : Phonology.withoutSoundLength "акилулуэм" ≠
    Phonology.withoutSoundLength "акилуэм" := by decide

end Laiu.TemporalAdverbs
