import Laiu.BoundOwner

/-! Read an already shortened assertion. BoundOwner.read alone also admits
    noun subjects. Recover a possible personal expansion and require the
    authorised reduction to return the same words, allowing only the two
    spellings of a pronoun. The expansion is a test witness, not a rewrite. -/
open Laiu

private def reading (text : String) : Option String := do
  let words := (if text.endsWith "." then (text.dropEnd 1).toString else text).splitOn " "
  let c ← BoundOwner.read words
  let .pronoun person := c.actor | none
  let pred := c.predicate
  let expansion : OwnedAction.Reading := ⟨c.actor, pred, c.item, c.actor⟩
  let expected := person.clearWord :: words.drop 1
  guard (BoundOwner.compact BoundOwner.aligned expansion.render == expected)
  let other := BoundOwner.compact BoundOwner.another expansion.render
  guard (other == if person == .woman then expansion.render else expected)
  return String.intercalate "|" [person.word, if pred.negative then "ли" else "",
    String.join pred.phase.words, pred.verb.word, String.join pred.time.words,
    if pred.result then "ка" else "", c.item.word, "сул"]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println ((reading line.trimAscii.toString).getD "reject")
