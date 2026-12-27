import Laiu.ImplicitTurn
import Lean.Data.Json

/-! The fixture contains utterance roles and answers, never a choice of source. -/
namespace ImplicitCheck
open Laiu.ImplicitTurn

deriving instance Lean.FromJson for Turn

structure Query where
  history : Scene
  speaker : String
  listener : String
  roles : List String
  deriving Lean.FromJson

def answers (query : Query) : List Nat :=
  query.roles.map (resolve query.history query.speaker query.listener)

end ImplicitCheck

def main : IO Unit := do
  let input ← IO.getStdin
  for line in (← input.readToEnd).splitOn "\n" do
    unless line.trimAscii.isEmpty do
      let record ← IO.ofExcept (Lean.Json.parse line)
      let query : ImplicitCheck.Query ← IO.ofExcept (Lean.fromJson? record)
      IO.println (Lean.toJson (ImplicitCheck.answers query)).compress
