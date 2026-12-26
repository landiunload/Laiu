import Laiu.YesNoQuestions
import Laiu.Possessives

/-! Explicit present-neutral questions with ри. No implicit person or time is restored. -/
namespace Laiu.CopularQuestions

inductive Complement where
  | quality (adjective : String)
  | inside (place : Syntax.Place)
  | nominal (phrase : Morphology.NounPhrase) (owner : Option Syntax.Person)
  deriving DecidableEq, Repr

def Complement.words : Complement → List String
  | .quality a => [a]
  | .inside place => ["ин", place.word]
  | .nominal phrase owner => phrase.words ++ owner.toList.flatMap Possessives.renderShort

structure Reading where
  subject : String
  complement : Complement
  question : Particles.Question
  deriving DecidableEq, Repr

def Reading.render (r : Reading) : List String :=
  [r.subject, "ри"] ++ r.complement.words ++ [r.question.word]

/-- Consider the entire phrase and every possible possessive boundary.
    A future overlap between categories must not be resolved by priority. -/
def candidates (ws : List String) : List Complement :=
  let qualities := match ws with
    | [a] =>
      if Morphology.adjectives.contains a ||
          Morphology.adjectives.any (fun root => Morphology.superlative root == a)
      then [.quality a] else []
    | _ => []
  let places := match ws with
    | ["ин", place] => (Syntax.readPlace place).toList.map Complement.inside
    | _ => []
  let nouns := (Morphology.nounPhrasePrefixCandidates ws).flatMap fun (phrase, tail) =>
    match tail with
    | [] => [Complement.nominal phrase none]
    | [_] => (Possessives.parse tail).toList.map (fun p => .nominal phrase (some p))
    | _ => []
  qualities ++ places ++ nouns

def read (ws : List String) : Option Reading := do
  let subject :: "ри" :: rest := ws | none
  if !Voice.isParticipant subject then none
  let marker ← rest.getLast? >>= Particles.readQuestion
  let [c] := candidates rest.dropLast | none
  return ⟨subject, c, marker⟩

/-- This extra fragment cannot silently take over a reading of the main parser. -/
def parse (ws : List String) : Option Reading := do
  let r ← read ws
  if r.render == ws && (YesNoQuestions.parseCandidates ws.dropLast).isEmpty then
    some r
  else none

theorem faithful {ws : List String} {r : Reading} (h : parse ws = some r) :
    r.render = ws ∧ YesNoQuestions.parseCandidates ws.dropLast = [] := by
  unfold parse at h
  obtain ⟨x, _, rest⟩ := Option.bind_eq_some_iff.mp h
  split at rest
  · rename_i valid
    obtain rfl := Option.some.inj rest
    simpa using valid
  · contradiction

theorem distinct_inputs {xs ys : List String} {r : Reading}
    (hx : parse xs = some r) (hy : parse ys = some r) : xs = ys :=
  (faithful hx).1.symm.trans (faithful hy).1

example : parse ["ил", "ри", "нар", "эм"] =
    some ⟨"ил", .quality "нар", .neutral⟩ := by decide

/-- No one-word degree reading competes with a nominal or a place. -/
theorem simple_qualities :
    (Morphology.adjectives ++ Morphology.adjectives.map Morphology.superlative).all
      (fun a => candidates [a] == [.quality a]) = true := by decide

/-- For canonical pronouns, noun roots and non-local deictics the central
    question parser has no competing reading of the bare quality. -/
theorem bare_quality_questions :
    (Syntax.Person.all.map Syntax.Person.word ++ Morphology.nouns ++ ["то","во","том","вом"]).all (fun s =>
      (Morphology.adjectives ++ Morphology.adjectives.map Morphology.superlative).all
        (fun a => (YesNoQuestions.parseCandidates [s, "ри", a]).isEmpty)) = true := by decide

example : parse ["и", "ри", "сиим", "эм"] =
    some ⟨"и", .quality "сиим", .neutral⟩ := by decide
example : parse ["тив", "ри", "ваа", "эм"] =
    some ⟨"тив", .quality "ваа", .neutral⟩ := by decide
example : parse ["там", "ри", "сиим", "эм"] =
    some ⟨"там", .quality "сиим", .neutral⟩ := by decide
example : (parse ["то", "ри", "сиим", "ари", "эм"]).map Reading.render =
    some ["то", "ри", "сиим", "ари", "эм"] := by decide
example : parse ["там", "ри", "сииим", "эм"] = none ∧
    parse ["там", "ри", "сиим", "ин", "тив", "эм"] = none := by decide
example : parse ["а", "ри", "ин", "там", "эм"] =
    some ⟨"а", .inside .house, .neutral⟩ := by decide
example : parse ["то", "ри", "там", "сула", "эм"] =
    some ⟨"то", .nominal ⟨[], ⟨"там", .singular⟩⟩ (some .listener), .neutral⟩ := by decide

example : parse ["ри", "нар", "эм"] = none ∧
    parse ["ил", "ри", "нар", "пар", "эм"] = none ∧
    parse ["вимун", "ри", "сим", "эм"] = none ∧
    parse ["то", "ри", "сула", "эм"] = none ∧
    parse ["то", "ри", "там", "сула", "сули", "эм"] = none ∧
    parse ["а", "ри", "ин", "эм"] = none := by decide

end Laiu.CopularQuestions
