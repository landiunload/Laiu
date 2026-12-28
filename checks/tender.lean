import Laiu.Tender

open Laiu

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let names := (input.replace "\r\n" "\n").splitOn "\n" |>.filter (· != "")
  let allowed := Std.HashSet.ofList names
  for stem in names do
    let form := Morphology.affectionateForm stem
    let back := Tender.read allowed.contains form
    IO.println (stem ++ "\t" ++ form ++ "\t" ++ back.getD "-")
