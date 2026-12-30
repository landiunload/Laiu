import Laiu.DialogueTrial

/- A single open time question to one listener. Both turns share the
   reference day. An explicit tense survives the change from you to I. -/
namespace Laiu.WeekDay

open DialogueTrial (Day readDay read_day)
open Logic (Tense resolveTense)

abbrev Words := List String

def motion (v : String) : Bool :=
  [Syntax.Travel.go.word, Syntax.Travel.move.word, Syntax.Travel.returnTo.word, "пунат"].contains v

def tense (marker : String) := (Syntax.takeTime [marker]).1.written

def fixed : Day → Option Tense
  | .yesterday => some .past
  | .today => none
  | .tomorrow => some .future

def expand : Words → Words → Option Words
  | ["эмлу", "а", v, marker], [day] => do
    guard (motion v)
    let t ← tense marker
    let d ← readDay day
    let _ ← resolveTense .present (some t) (fixed d)
    return [day, "и", v, marker]
  | _, _ => none

/-- Read the whole answer from scratch. This reader does not see the prompt. -/
def interpret (anchor : Int) : Words → Option (String × Int × Tense)
  | [day, "и", v, marker] => do
    guard (motion v)
    let d ← readDay day
    return (v, d.atDate anchor, ← tense marker)
  | _ => none

/-- Days are coarser than instants. An earlier or later event can be today. -/
def possible (anchor date : Int) : Tense → Bool
  | .past => decide (date ≤ anchor)
  | .present => decide (date = anchor)
  | .future => decide (anchor ≤ date)

theorem preserves_time (anchor : Int) (d : Day) (v marker : String) (t : Tense)
    (known : motion v = true) (explicit : tense marker = some t) :
    (expand ["эмлу", "а", v, marker] [d.word]).bind (interpret anchor) =
      if possible anchor (d.atDate anchor) t then some (v, d.atDate anchor, t) else none := by
  cases d <;> cases t <;>
    simp [expand, interpret, known, explicit, read_day, resolveTense, fixed, possible, guard] <;>
    simp [Day.atDate] <;> omega

example : expand ["эмлу", "а", "ру", "ло"] ["тумлэ"] = some ["тумлэ", "и", "ру", "ло"] ∧
    expand ["эмлу", "а", "ру", "ло"] ["тумлу"] = none ∧
    expand ["эмлу", "и", "ру", "ло"] ["тумло"] = none ∧
    expand ["эмлу", "а", "но", "лу"] ["тумлу"] = none := by decide

end Laiu.WeekDay

def main : IO Unit := do
  let input ← IO.getStdin
  for line in (← input.readToEnd).splitOn "\n" do
    unless line.trimAscii.isEmpty do
      let [question, answer] := line.trimAscii.toString.splitOn "|" |
        throw (IO.userError "Expected question|answer")
      let words := Laiu.WeekDay.expand (question.splitOn " ") (answer.splitOn " ")
      IO.println ((words.map (String.intercalate " ")).getD "-")
