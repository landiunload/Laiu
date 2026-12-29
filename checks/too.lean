import Laiu.MeToo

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
  ((String.intercalate " " ws).replace " ," ",").replace " ." "."

private def name : MeToo.Call → String
  | .plain => ""
  | .before stem => Morphology.affectionateForm stem ++ ","
  | .after stem => "," ++ Morphology.affectionateForm stem

-- Neither the desired direction nor any missing words are inputs.
private def evaluate (past : History) (now : Turn) (spoken : Words) : Option String := do
  let [(brief,other)] := [true,false].filterMap (fun b =>
    (MeToo.exchange past now b spoken).map (fun ws => (b,ws))) | none
  let m ← MeToo.read past now brief spoken
  return String.intercalate "|" [if brief then "expand" else "shorten", spell other,
    spell m.content, name m.earlierCall, name m.replyCall,
    toString m.turn.speaker, toString m.turn.listener, toString m.turn.referenceTime]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [first,second,prior,answer] := line.trimAscii.toString.splitOn "|" |
      throw (IO.userError "Expected two speakers, a statement and a reply")
    let some earlier := turn first | throw (IO.userError "Invalid first turn")
    let some now := turn second | throw (IO.userError "Invalid second turn")
    let past := if prior.isEmpty then [] else (prior.splitOn "~").map (fun q => (earlier,words q))
    IO.println ((evaluate past now (words answer)).getD "-")
