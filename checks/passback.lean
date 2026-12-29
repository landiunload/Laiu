import Laiu.PassBack

open Laiu
open WarmTurns (History Words)
open EmotionalReplies (Turn)

private def turn (s : String) : Option Turn := do
  let [who,toWhom,time] := s.splitOn " " | none
  return ⟨← who.toNat?, ← toWhom.toNat?, ← time.toNat?⟩

private def words (s : String) : Words :=
  let marked := [",",".","?","!"].foldl (fun text p => text.replace p (" " ++ p)) s
  marked.splitOn " "

private def spell (ws : Words) : String :=
  [",",".","?"].foldl (fun text p => text.replace (" " ++ p) p) (String.intercalate " " ws)

-- The reader gets the actual messages, including the first question.
-- Neither the verb, the mode nor the two internal sentence boundaries are inputs.
private def evaluate (past : History) (now last : Turn) (line response : Words) : Option String := do
  let m ← PassBack.read past now line
  let full := m.say false
  let short := m.say true
  guard (PassBack.exchange past now true short == some full)
  guard (PassBack.exchange past now false full == some short)
  let reply := PassBack.answer m last response
  let initial := (m.opening.say (PassBack.slot m.verb)).dropLast ++ ["?"]
  return String.intercalate "|" [if m.mode == .polar then "polar" else "open",
    spell initial, spell (m.verb :: m.item), spell full, spell short,
    (reply.map fun r => spell r.say).getD "-"]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let record ← input.getLine
    if record.isEmpty then break
    let [first,prior,middle,line,last,response] := record.trimAscii.toString.splitOn "|" |
      throw (IO.userError "Expected three labelled turns")
    let some earlier := turn first | throw (IO.userError "Invalid initial turn")
    let some now := turn middle | throw (IO.userError "Invalid middle turn")
    let some finalTurn := turn last | throw (IO.userError "Invalid response turn")
    let past := if prior.isEmpty then [] else (prior.splitOn "~").map (fun q => (earlier,words q))
    IO.println ((evaluate past now finalTurn (words line) (words response)).getD "-")
