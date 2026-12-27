import Laiu.PlainState
import Laiu.FinalManner

/-! Test adapter. Read the actual closed forms, verify restoration against the
    open readers and report both the original and the wider spelling inventory.
    The second column is a finite integration check, not a new Lean grammar. -/
open Laiu

abbrev Words := List String

private def state (ws : Words) : Option Words := do
  let [_,_] := ws | none
  let found ← PlainState.parse true ws
  let full := [found.who.clearWord, "ри", found.quality]
  guard ((PlainState.parse false ws).isNone && PlainState.parse false full == some found)
  guard (PlainState.compact full == ws)
  return full

private def manner (ws : Words) : Option Words := do
  let found ← FinalManner.parse true ws
  guard (ws.getLast? == some found.base && (FinalManner.parse false ws).isNone)
  let full := FinalManner.expand ws
  guard (FinalManner.parse false full == some found && FinalManner.compact true full == ws)
  guard ((FinalManner.manner found).isSome)
  return full

private def widened (pool : Std.HashSet String) (adjs : Words) (ws : Words)
    (original : Option Words) : Option Words := do
  match ws with
  | [p, a] =>
    -- parseWith consults ShortJoin.occupied. Larger inventories can only
    -- introduce more occupied seams. Include those here, including lexicalOnly.
    let found ← PlainState.parseWith adjs true ws
    guard (!pool.contains (Phonology.withoutSoundLength (p ++ a)))
    let full := [found.who.clearWord, "ри", found.quality]
    guard (PlainState.parseWith adjs false full == some found)
    return full
  | _ =>
    -- No new manner roots are licensed here. Only recheck the stock against
    -- which the former motion/adjective boundary must remain distinguishable.
    let full ← original
    let a ← ws.getLast?
    let left ← ws.dropLast.getLast?
    guard (FinalManner.clear pool adjs left a)
    return full

private def report (result : Option Words) : String :=
  (result.map (String.intercalate " ")).getD "-"

def main : IO Unit := do
  let input ← IO.getStdin
  let stock := (← input.getLine).trimAscii.toString.splitOn " "
  let pool := Std.HashSet.ofList (stock.map Phonology.withoutSoundLength)
  let adjs := (← input.getLine).trimAscii.toString.splitOn " "
  IO.println (String.intercalate " " Morphology.adjectives)
  IO.println (String.intercalate " " Morphology.reservedForms)
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let words := line.trimAscii.toString.splitOn " "
    let original := if words.length == 2 then state words else manner words
    let current := widened pool adjs words original
    IO.println (report original ++ "|" ++ report current)
