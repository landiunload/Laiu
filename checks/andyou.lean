import Laiu.AndYou

open Laiu
open WarmTurns (Words)
open EmotionalReplies (Turn)

private def turn (s : String) : Option Turn := do
  let [who,toWhom,time] := s.splitOn " " | none
  return ⟨← who.toNat?, ← toWhom.toNat?, ← time.toNat?⟩

private def words (s : String) : Words :=
  let marked := [",",".","?","!"].foldl (fun text p => text.replace p (" " ++ p)) s
  marked.splitOn " "

private def spell (ws : Words) : String :=
  [",",".","?"].foldl (fun text p => text.replace (" " ++ p) p) (String.intercalate " " ws)

private def name : MeToo.Call → String
  | .plain => ""
  | .before stem => Morphology.affectionateForm stem ++ ","
  | .after stem => "," ++ Morphology.affectionateForm stem

-- No clause boundary, expected predicate or direction of exchange is supplied.
private def evaluate (first second : Turn) (line response : Words) : Option String := do
  let [(brief,other)] := [true,false].filterMap (fun b =>
    (AndYou.exchange first b line).map (fun ws => (b,ws))) | none
  let m ← AndYou.read first brief line
  let reply := AndYou.answer [(first,line)] second brief response
  return String.intercalate "|" [if brief then "expand" else "shorten", spell other,
    spell m.content, name m.firstCall, name m.questionCall,
    toString m.turn.speaker, toString m.turn.listener, toString m.turn.referenceTime,
    (reply.map fun r => spell r.say).getD "-"]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let record ← input.getLine
    if record.isEmpty then break
    let [first,line,second,response] := record.trimAscii.toString.splitOn "|" |
      throw (IO.userError "Expected two participants, a message and a reply")
    let some ask := turn first | throw (IO.userError "Invalid first turn")
    let some answer := turn second | throw (IO.userError "Invalid second turn")
    IO.println ((evaluate ask answer (words line) (words response)).getD "-")
