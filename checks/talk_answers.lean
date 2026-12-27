import Laiu.SpatialAnswers
import Laiu.TransferAnswers
import Laiu.ConditionalReplies
import Laiu.ModalReplies
import Laiu.NarrativeSubject

/- Independent reference readings for tests of the dialogue page. A record
   contains a family, zero or more questions, and a short answer. Never use
   a browser expansion as an input to a Lean reader. -/
namespace TalkAnswers

open Laiu

abbrev Words := List String

def resolve (family : String) (questions : List Words) (answer : Words) : Option Words := do
  if family == "spatial" then
    let contexts ← questions.mapM (fun q => SpatialAnswers.readQuestion q (some .one))
    return ← SpatialAnswers.recoverFrom contexts answer
  let [question] := questions | none
  match family with
  | "transfer" =>
    TransferAnswers.recover (TransferAnswers.readForReply question (some .one)) answer
  | "polar" =>
    (PolarityAnswers.recover (PolarityAnswers.readContext question) answer).map Syntax.render
  | "correction" =>
    (PolarityAnswers.readReply (PolarityAnswers.readContext question) answer).map Syntax.render
  | "agreement" => do
    let action := PolarityAnswers.readQuestionedActionAddressed (some .one) [] question
    let agreement ← PolarityAnswers.readAgreement action answer
    let claim ← ConditionalReplies.anchor agreement
    return claim.words ++ if agreement.thanks then [",", Particles.Courtesy.thank.word] else []
  | "modal" | "modalShared" =>
    (ModalReplies.expand [(⟨1,2,0⟩,question)] ⟨2,1,0⟩ (family == "modalShared") answer).map
      Modality.Clause.render
  | _ => none

/-- Anchor spells out present in a continuing action. Permit the shorter
    spelling only if the two complete actions parse to the same value.
    Keep the thanks and the pause outside the predicate. -/
def implicitPresent (words : Words) : Option Words := do
  let action := words.takeWhile (· != ",")
  guard (action.contains "лэ")
  let shorter := action.erase "лэ"
  let read := fun body => PolarityAnswers.readQuestionedAction [] (body ++ ["эм"])
  let explicit ← read action
  guard (explicit.aspect == .continuing && read shorter == some explicit)
  return shorter ++ words.drop action.length

/-- The writer alone can confirm co-reference. The independent reading of
    the bare continuation uses only the preceding assertion. Return both
    the selected short form and the reading of a hypothetical omission. -/
def narrative (previous continuation : Words) (movement : Bool) : IO String := do
  let verb := fun w => Morphology.verbs.contains w
  let actor := NarrativeSubject.anchor verb previous
  let compact := NarrativeSubject.compact verb actor continuation true
  let restored := NarrativeSubject.restore verb actor compact
  let bare := NarrativeSubject.restore verb actor continuation.tail
  unless restored == continuation &&
      NarrativeSubject.compact verb actor continuation false == continuation do
    throw (IO.userError "Narrative subject did not round-trip")
  if movement then
    let some event := Syntax.parse continuation.dropLast | throw (IO.userError "Invalid motion")
    unless Syntax.parse restored.dropLast == some event do
      throw (IO.userError "Changed movement")
  return String.intercalate "|" [(actor.map Syntax.Person.word).getD "-",
    String.intercalate " " compact, String.intercalate " " bare]

def evaluate (line : String) : IO String := do
  let [family,context,response] := line.splitOn "|" | throw (IO.userError "Malformed test record")
  if family == "motion" || family == "story" then
    let previous := if context.isEmpty then [] else context.splitOn " "
    return ← narrative previous (response.splitOn " ") (family == "motion")
  let questions := if context.isEmpty then [] else (context.splitOn ";").map (·.splitOn " ")
  match resolve family questions (response.splitOn " ") with
  | some words =>
    let other := if family == "agreement" then (implicitPresent words).toList else []
    return String.intercalate "|" ((words :: other).map (String.intercalate " "))
  | none => return "-"

end TalkAnswers

def main : IO Unit := do
  let input ← IO.getStdin
  for line in (← input.readToEnd).splitOn "\n" do
    unless line.trimAscii.isEmpty do
      IO.println (← TalkAnswers.evaluate line.trimAscii.toString)
