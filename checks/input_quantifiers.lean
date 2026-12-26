import Laiu.PolarityAnswers
import Laiu.YesNoQuestions

/-! Test-only adapter for a named subject and a quantified object. Keep the
    two scopes of negation separate. No HTML, fixtures or expected rows enter
    this reader. The response particle does not rename any participants. -/
open Laiu

private def withoutPeriod (text : String) : String :=
  if text.endsWith "." then (text.dropEnd 1).toString else text

private def readLine (text : String) : Option String := do
  let (words, questionMark, tail) ← match text.splitOn "?" with
    | [phrase] => some ((withoutPeriod phrase).splitOn " ", false, "")
    | [phrase, reply] => some (phrase.splitOn " ", true, reply)
    | _ => none
  let marker := words.getLast?.bind Particles.readQuestion
  guard (!questionMark || marker.isSome)
  let body := if marker.isSome then words.dropLast else words
  let clause ← Quantifiers.parse body
  let .named who := clause.agent | none
  let person ← Syntax.readPerson who
  let .quantified quantity noun negative := clause.patient | none
  let predicate := clause.predicate
  guard (!clause.passive && !clause.jointly && predicate.phase == .neutral &&
    !predicate.result && predicate.spatial.isNone)
  -- Quantifiers.parse normalizes both the marker and repeated negatives.
  -- Require an exact rendering apart from the spelling of a clear pronoun.
  let normalized := Pronouns.normalize body
  let marked := normalized == clause.render true
  guard (marked || normalized == clause.render false)
  let scope ← clause.coverage
  let mut answer := ""
  let mut reply := ""
  if let some question := marker then
    let reading ← YesNoQuestions.parse words
    guard (reading.question == question && reading.predicate == .event (.quantified clause))
    if !tail.isEmpty then
      let action ← PolarityAnswers.readQuestionedAction [] words
      guard (action == .quantified clause none)
      let agreement ← PolarityAnswers.readAgreement (some action) ((withoutPeriod tail).trimAscii.toString.splitOn " ")
      guard (!agreement.thanks)
      answer := agreement.answer.word
      let updated ← (PolarityAnswers.quantifiedAnswer agreement.answer clause).coverage
      reply := updated.word
  return String.intercalate "|" [person.word, if predicate.negative then "ли" else "",
    predicate.verb.word, String.join predicate.time.words, if marked then "ас" else "",
    noun, quantity.word, if negative then "ли" else "",
    (marker.map Particles.Question.word).getD "", answer, scope.word, reply]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println ((readLine line.trimAscii.toString).getD "reject")
