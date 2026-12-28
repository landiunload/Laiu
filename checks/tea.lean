import Laiu.Tea

open Laiu
open WarmTurns (Words History)
open EmotionalReplies (Turn)

private def turn (s : String) : Option Turn := do
  let [who,toWhom,time] := s.splitOn " " | none
  return ⟨← who.toNat?, ← toWhom.toNat?, ← time.toNat?⟩

private def words (s : String) : Words :=
  let marked := [",",".","?","!"].foldl (fun text p => text.replace p (" " ++ p)) s
  marked.splitOn " "

private def spell (ws : Words) : String :=
  ((String.intercalate " " ws).replace " ," ",").replace " ." "."

-- The input contains only the two turns and their participants.
-- Determine the direction from the utterance, never from a supplied answer.
private def evaluate (past : History) (now : Turn) (spoken : Words) : Option String := do
  let [(brief,other)] := [true,false].filterMap (fun b =>
    (Tea.exchange past now b spoken).map (fun ws => (b,ws))) | none
  let m ← Tea.read past now brief spoken
  let intent := match m.intent with
    | .choose => "choose"
    | .yes => "yes"
    | .no => "no"
  let call := fun stem => (stem.map Morphology.affectionateForm).getD ""
  return String.intercalate "|" [if brief then "expand" else "shorten", spell other, intent,
    spell m.object, call m.askedAs, call (m.replyTo.map Prod.snd), toString m.turn.speaker,
    toString m.turn.listener]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [first,second,questions,answer] := line.trimAscii.toString.splitOn "|" |
      throw (IO.userError "Expected two turns, questions and an answer")
    let some earlier := turn first | throw (IO.userError "Invalid first turn")
    let some now := turn second | throw (IO.userError "Invalid second turn")
    let past := if questions.isEmpty then [] else
      (questions.splitOn "~").map (fun q => (earlier,words q))
    IO.println ((evaluate past now (words answer)).getD "-")
