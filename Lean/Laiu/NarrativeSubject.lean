import Laiu.Syntax

namespace Laiu.NarrativeSubject
open Syntax
abbrev Words := List String

private def person (w : String) : Option Person :=
  readPerson w <|> readClearPerson w

def third (p : Person) := [Person.man,.woman,.neutral].contains p

/-- Require a positive verb identification. Unknown names do not license a gap. -/
def onset (verb : String → Bool) (words : Words) : Bool :=
  let (_, words) := takeFlag "ли" words
  let (_, words) := takeFlag "сэ" words
  let (_, words) := takePhase words
  words.head?.any verb

def assertion (words : Words) : Bool :=
  words.getLast? == some "." && !words.any (["!","?","«","»","мо"].contains ·)

/-- Select only the final independent assertion. A new paragraph must start
    with no context. Titles can supply a referent but cannot be elided. -/
def anchor (verb : String → Bool) (words : Words) : Option Person := do
  guard (assertion words)
  let first :: tail := (words.dropLast.splitOn ".").getLast?.getD [] | none
  let p ← readPerson (match first with | "у·" => "у" | "о·" => "о" | w => w)
  guard (third p && onset verb tail && !tail.any fun w =>
    w == "рэн" || w == "," || (person w).any (· != p))
  return p

def restore (verb : String → Bool) (previous : Option Person) (words : Words) : Words :=
  match previous with
  | none => words
  | some p =>
    if third p && assertion words && onset verb words &&
        !(words.head?.bind person).isSome then p.word :: words else words

/-- Co-reference is checked by the speaker. Grammatical gender alone cannot establish it.
    The listener never receives this flag. -/
def compact (verb : String → Bool) (previous : Option Person) (words : Words)
    (sameReferent : Bool) : Words :=
  if sameReferent && restore verb previous words.tail == words then words.tail else words

theorem recover {verb : String → Bool} {previous : Option Person} {words : Words}
    {same : Bool} (cut : compact verb previous words same ≠ words) :
    restore verb previous (compact verb previous words same) = words := by
  unfold compact at *
  split
  · simp_all
  · simp_all

/-- The listener uses the current clause for tense, aspect, polarity and goal.
    A successful independent parse of the original is required. -/
theorem same_motion {verb : String → Bool} {previous : Option Person} {words : Words}
    {event : Phrase} (valid : Syntax.parse words.dropLast = some event)
    {same : Bool} (cut : compact verb previous words same ≠ words) :
    Syntax.parse (restore verb previous (compact verb previous words same)).dropLast = some event := by
  rw [recover cut, valid]

private def movement (w : String) := ["ки","ру","роки"].contains w

example : anchor movement ["у","ки","."] = some .man ∧
    compact movement (some .man) ["у","ки","."] false = ["у","ки","."] ∧
    compact movement (some .man) ["у","ли","роки","лу","."] true = ["ли","роки","лу","."] ∧
    compact movement (some .man) ["о","ки","."] true = ["о","ки","."] ∧
    compact movement (some .man) ["у","ки","эм","?"] true = ["у","ки","эм","?"] ∧
    anchor movement ["у","ки",".","о","ру","."] = some .woman ∧
    anchor movement ["у","ки","рэн","ир","."] = none ∧
    anchor movement ["у","ки","куа","авэ","."] = none ∧
    anchor movement ["«","у","ки",".","»"] = none ∧
    restore movement none ["ки","."] = ["ки","."] ∧
    restore movement (some .man) ["мо","ки","."] = ["мо","ки","."] ∧
    restore movement (some .man) ["тиа","тиа","ки","."] = ["тиа","тиа","ки","."] := by native_decide
end Laiu.NarrativeSubject
