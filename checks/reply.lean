import Laiu.ShortReply

open Laiu

def earlier : EmotionalReplies.Turn := ⟨0, 1, 0⟩
def later : EmotionalReplies.Turn := ⟨1, 0, 0⟩

def expand (question spoken : List String) (shared : Bool) : Option (List String) := do
  let history := [(earlier,question)]
  let initial := (ShortReply.read history later spoken shared).map fun e => spoken.take 2 ++ e.statement
  let candidates := [initial, ShortReply.extend history later spoken shared,
    ShortReply.reference history later spoken shared, ShortReply.personal history later spoken shared,
    ShortReply.contact history later spoken, ShortReply.both history later spoken,
    ShortReply.taking history later spoken, ShortReply.feeling history later spoken,
    ShortReply.dreamWish history later spoken]
  let [full] := candidates.filterMap id | none
  return full

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [q,a,shared] := line.trimAscii.toString.splitOn "|" | break
    -- Statements keep their boundary. A request can end in a full stop
    -- or an exclamation without being mistaken for a neutral question.
    let source := if q.endsWith "." || q.endsWith "!" then
        ((q.dropEnd 1).toString.splitOn " ") ++ ["."]
      else q.splitOn " "
    let result := expand source (a.splitOn " ") (shared == "1")
    IO.println (String.intercalate " " (result.getD ["-"]))
