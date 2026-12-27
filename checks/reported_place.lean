import Laiu.ReportedPlace
import Lean.Data.Json

/-! The first input line lists the ordered pairs to query. Each subsequent
    line is a separate chronological scene, with no expected answers. -/
namespace ReportedPlaceCheck
open Laiu.ReportedPlace

deriving instance Lean.FromJson for Turn

def answers (pairs : List (String × String)) (h : Scene) : List Nat :=
  pairs.map fun (speaker, listener) => resolve h speaker listener

end ReportedPlaceCheck

def main : IO Unit := do
  let input ← IO.getStdin
  let first :: scenes := (← input.readToEnd).splitOn "\n" | throw (IO.userError "Missing pairs")
  let pairs ← IO.ofExcept (Lean.fromJson? (← IO.ofExcept (Lean.Json.parse first)))
  for line in scenes do
    unless line.trimAscii.isEmpty do
      let record ← IO.ofExcept (Lean.Json.parse line)
      let scene ← IO.ofExcept (Lean.fromJson? record)
      IO.println (Lean.toJson (ReportedPlaceCheck.answers pairs scene)).compress
