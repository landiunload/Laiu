import Laiu.ConversationRoute

/-! Each record describes routing only, independently of the Laiu clauses.
    A>B and A!B are understood and unresolved turns. A alone is public.
    A slash starts a new scene, brackets delimit quoted turns. -/
namespace RouteCheck
open Laiu.ConversationRoute

def parseTurn (s : String) : IO Turn := do
  if let [a,b] := s.splitOn ">" then return .addressed a b true
  if let [a,b] := s.splitOn "!" then return .addressed a b false
  if s.length == 1 then return .broadcast s
  throw (IO.userError ("Malformed turn: " ++ s))

def route (record : String) : IO String := do
  let mut outer : List Text := []
  let mut current := Text.empty
  for s in record.splitOn " " do
    match s with
    | "/" => current := .seq current .paragraph
    | "[" =>
      outer := current :: outer
      current := .empty
    | "]" =>
      let parent :: rest := outer | throw (IO.userError "Unexpected end quote")
      current := .seq parent (.quote current)
      outer := rest
    | _ => current := .seq current (.line (← parseTurn s))
  unless outer.isEmpty do throw (IO.userError "Unclosed quote")
  return String.intercalate " " ((read current []).2.map fun n => toString (n.getD 0))

end RouteCheck

def main : IO Unit := do
  let input ← IO.getStdin
  for line in (← input.readToEnd).splitOn "\n" do
    unless line.trimAscii.isEmpty do
      IO.println (← RouteCheck.route line.trimAscii.toString)
