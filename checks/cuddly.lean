import Laiu.Cuddly

open Laiu

/-- Input starts with a space-separated noun inventory. Each later line is a
    tokenised question, a tab, and the reply. Never accept a missing turn. -/
def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let inventory :: turns := input.crlfToLf.trimAsciiEnd.toString.splitOn "\n"
    | throw (IO.userError "missing inventory")
  let nouns := Std.HashSet.ofList (inventory.splitOn " ")
  for turn in turns do
    let [q,a] := turn.splitOn "\t" | throw (IO.userError "bad turn")
    match Cuddly.answer nouns.contains (q.splitOn " ") (a.splitOn " ") with
    | none => IO.println "-"
    | some r => IO.println (String.intercalate "\t" [r.nameStem,r.object,
        String.intercalate " " (r.words false),String.intercalate " " (r.words true)])
