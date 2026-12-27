import Laiu.ShortReply

open Laiu

def earlier : EmotionalReplies.Turn := ⟨0, 1, 0⟩
def later : EmotionalReplies.Turn := ⟨1, 0, 0⟩

def expand (question spoken : List String) (shared : Bool) : Option (List String) := do
  let history := [(earlier,question)]
  match ShortReply.read history later spoken shared, ShortReply.extend history later spoken shared with
  | some e, none => return spoken.take 2 ++ e.statement
  | none, some full => return full
  | _, _ => none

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
