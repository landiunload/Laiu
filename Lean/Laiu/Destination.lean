import Laiu.Syntax
import Laiu.ShortJoin

namespace Laiu.Destination
open Syntax

/-- Only the sole final place of a simple movement clause. The old grammar
    must reject the bare tail and accept its prefix without a spatial role. -/
def implicitGoal (words : List String) : Option Phrase := do
  let place ← readPlace (← words.getLast?)
  guard (ShortJoin.clearJoin (← words.dropLast.getLast?) place.word)
  let event ← Syntax.parse words.dropLast
  guard event.spatial.isNone
  return {event with spatial := some (.direction, place)}

def read (words : List String) : Option Phrase :=
  match Syntax.parse words, implicitGoal words with
  | some p, none | none, some p => some p
  | _, _ => none

def compact (words : List String) : List String := Id.run do
  let some event := Syntax.parse words | return words
  let some (.direction, place) := event.spatial | return words
  let short := words.dropLast.dropLast ++ [place.word]
  if read short == some event && words.dropLast.getLast? == some "куа" &&
      words.getLast? == some place.word && (Phonology.unwantedResemblance short).isNone then
    return short
  return words

/-- Recovery is by parsing the movement first, not by guessing a missing label. -/
theorem goal_reading {words : List String} {place : Place} {event : Phrase}
    (valid : Syntax.parse words = some event) (single : event.spatial = none)
    {last : String} (endWord : words.getLast? = some last)
    (clear : ShortJoin.clearJoin last place.word = true) :
    implicitGoal (words ++ [place.word]) = some {event with spatial := some (.direction,place)} := by
  simp [implicitGoal, valid, single, guard, endWord, clear]

example : compact ["и","ки","куа","тив"] = ["и","ки","тив"] ∧
    compact ["и","роки","лу","куа","тив"] = ["и","роки","лу","тив"] ∧
    compact ["и","ки","ин","тив"] = ["и","ки","ин","тив"] ∧
    compact ["и","ки","эн","тив"] = ["и","ки","эн","тив"] ∧
    read ["и","ки","ти"] = none ∧ read ["и","ки","ло","ка","ти"] = none ∧
    compact ["и","ки","куа","ти"] = ["и","ки","куа","ти"] ∧
    read ["и","ки","тив","там"] = none ∧
    read ["и","ки","ин","тив","там"] = none ∧
    read ["и","му","ил","там"] = none ∧ read ["и","ки","а"] = none := by native_decide
end Laiu.Destination