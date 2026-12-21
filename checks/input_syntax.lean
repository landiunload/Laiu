import Laiu.EmotionalContent
import Laiu.PolarityAnswers

/-! Test-only adapter. Read the actual syntax trees, not a table of expected
    phrases. Emit one line per input. Unsupported constructors stay distinct
    from a parser rejection. -/
open Laiu EmotionalContent

private def participant (p : Modality.Participant) :=
  match p with
  | .person who => "person:" ++ who.word
  | .nominal n => "noun:" ++ String.intercalate " " n.words

private def role : Modality.Argument → String
  | .object p marked => (if marked then "ас:" else "object:") ++ participant p
  | .location w => "location:" ++ w
  | .spatial rel p =>
    (match rel with
      | .direction => "goal:"
      | .source => "source:"
      | .location => "place:") ++ participant p
  | .transfer k p => (if k == .recipient then "recipient:" else "giver:") ++ participant p
  | _ => "outside"

private def fields (who : Syntax.Person) (neg : Bool) (verb : String) (t : Syntax.Time)
    (args : List Modality.Argument) (question : Option Particles.Question) :=
  String.intercalate "|" ([who.word, if neg then "ли" else "", verb, String.join t.words,
    (question.map Particles.Question.word).getD ""] ++ args.map role)

private def simple (s : Statement) (q : Option Particles.Question) :=
  match s with
  | .simple a =>
    if a.again || a.phase != Syntax.Phase.neutral || a.continuing || a.result then "outside"
    else fields a.subject a.negative a.verb.word a.time a.arguments q
  | _ => "outside"

private def nested (h : Header) (outer : Option Particles.Question) (s : Statement)
    (inner : Option Particles.Question) :=
  if h.phase != Syntax.Phase.neutral || h.result then "outside"
  else fields h.subject h.negative h.verb.word h.time [] outer ++ "/" ++ simple s inner

private def structureOf (s : Statement) (q : Option Particles.Question) :=
  match s with
  | .content h child => nested h q child none
  | .contentQuestion h child question => nested h q child (some question)
  | _ => simple s q

private def inspect (xs : List String) : String := Id.run do
  if let some a := PolarityAnswers.readAnswer xs then return "answer:" ++ a.word
  if let [w] := xs then
    if let some c := Particles.readCourtesy w then return "courtesy:" ++ c.word
  match parseFinishedUtterance xs with
  | some (.assertion s) => return "statement:" ++ structureOf s none
  | some (.question s q) => return "question:" ++ structureOf s (some q)
  | none => return "reject"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    IO.println (inspect (row.trimAscii.toString.splitOn " "))
