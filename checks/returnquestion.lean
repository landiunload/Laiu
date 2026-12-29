import Laiu.ReturnQuestion

open Laiu
open WarmTurns (History Words)
open EmotionalReplies (Turn)
open ReturnQuestion (ask prompt statement)

private def turn (s : String) : Option Turn := do
  let [who,toWhom,time] := s.splitOn " " | none
  return ⟨← who.toNat?, ← toWhom.toNat?, ← time.toNat?⟩

private def words (s : String) : Words :=
  let marked := [",",".","?","!"].foldl (fun text p => text.replace p (" " ++ p)) s
  marked.splitOn " "

private def spell (ws : Words) : String :=
  [",",".","?"].foldl (fun text p => text.replace (" " ++ p) p) (String.intercalate " " ws)

-- Read both polarities independently. No predicate or direction of exchange is supplied.
private def evaluate (past : History) (now last : Turn) (line response : Words) : Option String := do
  let m ← ReturnQuestion.read past now line
  guard (ReturnQuestion.exchange past now true (m.say true) == some (m.say false))
  guard (ReturnQuestion.exchange past now false (m.say false) == some (m.say true))
  let reply := ReturnQuestion.answer m last response
  return String.intercalate "|" [spell (ask m.opening (prompt m.content)),
    spell (statement m.response m.polarity m.content), spell (ask m.follow (prompt m.content)),
    spell (ask m.follow WarmTurns.prompt),
    (reply.map fun (call,a) => spell (statement call a m.content)).getD "-"]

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
