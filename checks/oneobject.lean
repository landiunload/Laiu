import Laiu.OneObject

open Laiu OneObject

def main : IO Unit := do
  let input ← IO.getStdin
  let inventory := (← input.getLine).trimAscii.toString.splitOn " "
  let pool := Std.HashSet.ofList (inventory.map Phonology.withoutSoundLength)
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let xs := line.trimAscii.toString.splitOn " "
    let some (reading, full) := expand pool xs | IO.println "-"; continue
    unless frame full == some reading do throw (IO.userError "inconsistent reading")
    IO.println (String.intercalate " " full)
