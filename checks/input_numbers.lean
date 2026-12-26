import Laiu.Repetitions
import Laiu.Voice

/-! Independent adapter for whole inputs. Role widths count original tokens.
    The two positions of a count compose the existing numeral, repetition,
    noun and active-voice readers. No conversational context is supplied. -/
open Laiu

private abbrev Words := List String

private def part (role : String) (size : Nat := 1) (value : String := "") : String :=
  role ++ ":" ++ toString size ++ if value.isEmpty then "" else ":" ++ value

private def number (ws : Words) : Option Words := do
  match ← NumberWords.parseQuantity ws with
  | .cardinal value => return [part "count" ws.length (toString value)]
  | .ordinal prior => return [part "order", part "index" ws.tail.length (toString prior.succ)]
  | .fraction n prior =>
    return [part "numerator" (NumberWords.spell n).length (toString n), part "divider",
      part "denominator" (NumberWords.spell prior.succ).length (toString prior.succ)]

private def nounGroup (ws : Words) : Option Words := do
  let final ← ws.getLast?
  let some analysis := Morphology.readNounForm final | none
  let preceding := ws.dropLast.reverse
  let modifiers := preceding.takeWhile Morphology.adjectives.contains
  let phrase ← Morphology.readNounPhrase (modifiers.reverse ++ [final])
  guard (phrase.noun == analysis && phrase.adjectives.all (·.degree.isNone))
  let before := (preceding.drop modifiers.length).reverse
  let amount ← if before.isEmpty then some [] else do
    guard (analysis.number == .singular)
    number before
  let noun := if analysis.number == .singular then "noun" else "plural"
  return amount ++ phrase.adjectives.map (fun _ => part "quality") ++ [part noun]

private def owned (ws : Words) : Option Words := do
  let group ← Possessives.parseGroup ws
  guard (!group.owners.isEmpty || group.person.isSome)
  let owners := group.owners.map (fun _ => part "owner" 2)
  let remaining := ws.drop (1 + 2 * group.owners.length)
  return [part "owned"] ++ owners ++ group.person.toList.map (fun _ => part "owner" remaining.length)

private def group (ws : Words) : Option Words := do
  let pronoun := match ws with
    | [w] => (Syntax.readPerson (Pronouns.normalizeWord w)).map (fun _ => [part "person"])
    | _ => none
  let count := (Repetitions.parse ws).map (fun n => [part "events" ws.length (toString n)])
  let [reading] := [pronoun, number ws, count, nounGroup ws, owned ws].filterMap id | none
  return "group" :: reading

private def seeing (ws : Words) : Option Words := do
  let first :: body := ws | none
  let person ← Syntax.readPerson (Pronouns.normalizeWord first)
  let (events, rest) := Repetitions.takeCount body
  let (false, predicate, tail) ← Voice.readPredicate rest | none
  guard (predicate.verb == .see && !predicate.negative && predicate.phase == .neutral)
  let patient ← tail.getLast?
  guard ((Morphology.readNounForm patient).any (·.number == .singular))
  let core := Voice.predicateWords predicate false
  let base := person.word :: (core ++ [patient])
  guard (Voice.parse base == some (.active person.word patient predicate))
  let time := predicate.time.words.map (fun t => part t)
  let action := [part "verb"] ++ time ++ (if predicate.result then [part "result"] else [])
  let (before, after) ← match events with
    | some n => do
      let words := Repetitions.spell n
      guard (body == words ++ core ++ [patient])
      pure ([part "events" words.length (toString n)], [])
    | none => do
      let n ← NumberWords.parse tail.dropLast
      guard (n > 0 && body == core ++ NumberWords.spell n ++ [patient])
      pure ([], [part "items" tail.dropLast.length (toString n)])
  return ["statement", part "who"] ++ before ++ action ++ after ++ [part "object"]

private def readLine (line : String) : Option String := do
  guard (line.length ≤ 4096)
  let body := if line.endsWith "." then (line.dropEnd 1).toString else line
  let ws := body.splitOn " "
  let [reading] := [group ws, seeing ws].filterMap id | none
  return String.intercalate "|" reading

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println ((readLine line.trimAscii.toString).getD "reject")
