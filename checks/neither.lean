import Laiu.Neither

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

-- Neither a target predicate nor the direction of expansion is supplied.
private def evaluate (past : History) (now : Turn) (line : Words) : Option String := do
  let [(brief,other)] := [true,false].filterMap (fun b =>
    (Neither.exchange past now b line).map (fun ws => (b,ws))) | none
  let m ← Neither.read past now brief line
  let r := m.prior
  return String.intercalate "|" [if brief then "expand" else "shorten", spell other,
    spell (ReturnQuestion.statement r.call r.polarity r.content)]

private def decode : List String → History → Option String
  | [speaker,last],past => do evaluate past (← turn speaker) (words last)
  | speaker :: line :: rest,past => do decode rest (past ++ [(← turn speaker,words line)])
  | _,_ => none

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let record ← input.getLine
    if record.isEmpty then break
    IO.println ((decode (record.trimAscii.toString.splitOn "|") []).getD "-")
