import Laiu.Deixis
import Laiu.MorphemeSemantics
import Laiu.Coordination

namespace Laiu.PointedNoun
open Morphology MorphemeSemantics

/-- Only use inside a single, already delimited noun phrase.
    A demonstrative used as a standalone pronoun is not a modifier. -/
structure Reading where
  distance : Deixis.Distance
  phrase : Morphology.NounPhrase
  deriving DecidableEq, Repr

def parse (xs : List String) : Option Reading := do
  let d :: words := xs | none
  let (distance, role) ← Deixis.read d
  let np ← readNounPhrase words
  guard (np.words == words)
  match role with
  | .place => none
  | .one =>
    guard (np.noun.number == .singular)
    return ⟨distance,np⟩
  | .many =>
    return ⟨distance, {np with noun.number := .plural}⟩

abbrev Sense := Deixis.Distance × List AnyMeaning × AnyMeaning

def interpret (xs : List String) : Option Sense := do
  let r ← parse xs
  let [analysis] := nounAnalyses r.phrase.noun.word | none
  guard (analysis.form == r.phrase.noun)
  return (r.distance, ← MorphemeSemantics.NounPhrase.adjectiveMeanings r.phrase,
          ← nounMeaning analysis)

/-- Number is supplied by the demonstrative, independently of compact?.
    Require each printed noun phrase to have a unique morphological reading. -/
theorem many_reading (d : Deixis.Distance) (p : Morphology.NounPhrase)
    (ok : readNounPhrase p.words = some p) :
    parse (Deixis.word d .many :: p.words) =
      some ⟨d, {p with noun.number := .plural}⟩ := by
  simp [parse, Deixis.read_word, ok, guard]

theorem same_number (d : Deixis.Distance) (p : Morphology.NounPhrase)
    (q : Morphology.NounPhrase) (bare : q = {p with noun.number := .singular})
    (fullOk : readNounPhrase p.words = some p) (shortOk : readNounPhrase q.words = some q)
    {m : Sense} (meaning : interpret (Deixis.word d .many :: p.words) = some m) :
    interpret (Deixis.word d .many :: q.words) = some m := by
  unfold interpret at meaning ⊢
  rw [many_reading d p fullOk] at meaning
  rw [many_reading d q shortOk, bare]
  exact meaning

private def candidate (xs : List String) : Option (List String) := do
  let r ← parse xs
  guard (r.phrase.noun.number == .plural)
  let bare := {r.phrase with noun.number := NounNumber.singular}
  return Deixis.word r.distance .many :: bare.words

def compact? (xs : List String) : Option (List String) := do
  let ys ← candidate xs
  let m ← interpret xs
  if parse ys = parse xs ∧ interpret ys = some m ∧
      Coordination.syllables ys < Coordination.syllables xs then some ys
  else none

theorem recovers {xs ys : List String} (ok : compact? xs = some ys) :
    (∃ r, parse xs = some r ∧ parse ys = some r) ∧
    (∃ m, interpret xs = some m ∧ interpret ys = some m) ∧
    Coordination.syllables ys < Coordination.syllables xs := by
  unfold compact? at ok
  cases h : candidate xs with
  | none => simp [h] at ok
  | some short =>
    cases m : interpret xs with
    | none => simp [h,m] at ok
    | some meaning =>
      simp only [h, m, bind, Option.bind] at ok
      split at ok
      · rename_i valid
        cases ok
        cases src : parse xs with
        | none => simp [candidate, src] at h
        | some r => exact ⟨⟨r,rfl,valid.1.trans src⟩, ⟨meaning,rfl,valid.2.1⟩,valid.2.2⟩
      · contradiction

example : interpret ["том","пиур"] =
    some (.near, [], ⟨.noun, .plural (.agent (.verbRoot "пи"))⟩) := by native_decide
example : compact? ["том","ирам"] = some ["том","ир"] ∧
    compact? ["вом","мэли","пиурам"] = some ["вом","мэли","пиур"] ∧
    compact? ["том","ир"] = none ∧ parse ["во","ирам"] = none ∧
    parse ["воу","ир"] = none ∧ parse ["том","ри","тиам"] = none ∧
    parse ["том","ир","ир"] = none ∧ parse ["том","ам","ир"] = none ∧
    parse ["том"] = none := by native_decide

end Laiu.PointedNoun
