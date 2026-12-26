import Laiu.PhaseJoin
import Laiu.PluralInside
import Laiu.ClauseLink

/-! Независимый эталон для JS. На входе «правило слева справа₁ справа₂ …».
    Печатаем один бит на стык. Для safe проверяется вся группа. -/
open Laiu

private def bit (b : Bool) : Char := if b then '1' else '0'

private def predicate : String → Option (String → String → Bool)
  | "phase" => some (PhaseJoin.clear PhaseJoin.stock)
  | "inside" => some PluralInside.usable
  | "degree" => some HighDegree.seam
  | "goal" => some ShortJoin.clearJoin
  | "owner" => some (PhaseJoin.clear ClauseLink.stock)
  | _ => none

def main : IO Unit := do
  let reserved := Morphology.reservedForms.eraseDups
  IO.println (String.intercalate " " reserved)
  IO.println (String.intercalate " " (reserved.map Phonology.withoutSoundLength))
  IO.println (String.intercalate " " ClauseLink.stock.toList)
  IO.println (String.intercalate " " (PhaseJoin.table.map fun (w, op, v) => w ++ ":" ++ op ++ ":" ++ v))
  IO.println (String.intercalate " " (PluralInside.inventory.map fun (w, h) => w ++ ":" ++ h))
  IO.println (bit HighDegree.eligible)
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    match row.trimAscii.toString.splitOn " " with
    | "safe" :: ws => IO.println (bit (Phonology.unwantedResemblance ws).isNone)
    | rule :: a :: bs =>
      let some test := predicate rule | throw (IO.userError "Неизвестный стык")
      IO.println (String.ofList (bs.map fun b => bit (test a b)))
    | _ => throw (IO.userError "Пустая проба")
