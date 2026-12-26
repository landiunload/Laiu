import Laiu.ShortReading
import Laiu.FinalManner

/-! Test-only adapter. One delimited phrase per line, no conversational context.
    Punctuation checks the reading and never supplies a question particle. -/

open Laiu

/- A group must not become an assertion just because it has a final period.
   Check the category and neighbouring readers before projecting to two fields. -/
#guard [("ирман там", ShortReading.Kind.group), ("ирам ин там", .group),
        ("ва мав ну", .group), ("ааму ва ну", .group), ("и ал мав", .statement),
        ("у нонки ло", .statement), ("и ки тив", .statement), ("ила мо ки сок", .request),
        ("и ли рунки лу эм", .question), ("а ки тив эм", .question)].all fun (line, kind) =>
  let words := line.splitOn " "
  (ShortReading.read words).map (·.kind) == some kind &&
    (PlainState.parse true words).isNone && (FinalManner.parse true words).isNone &&
    (YesNoQuestions.parseCandidates words).isEmpty &&
    (EmotionalContent.candidatesFuel (words.length + 1) words).isEmpty

#guard (PlainState.parse true ["и", "лик"]).isSome && (ShortReading.parse ["и", "лик"]).isNone &&
  (FinalManner.parse true ["и", "ки", "лик"]).isSome && (ShortReading.parse ["и", "ки", "лик"]).isNone

private def readLine (line : String) : Option String := do
  let question := line.endsWith "?"
  let period := line.endsWith "."
  let body := if question || period then (line.dropEnd 1).toString else line
  let r ← ShortReading.read (body.splitOn " ")
  guard (!(question || period) || question == (r.kind == .question))
  return r.family ++ "|" ++ String.intercalate " " r.full

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println ((readLine line.trimAscii.toString).getD "reject")
