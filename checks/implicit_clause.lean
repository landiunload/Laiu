import Laiu.ImplicitClause
import Lean.Data.Json

/-! Compare source coordinates, without passing the expected answers. -/
namespace ImplicitClauseCheck
open Laiu.ImplicitClause

deriving instance Lean.FromJson for Turn

structure Query where
  history : Scene
  speaker : String
  listener : String
  roles : List String
  deriving Lean.FromJson

def answers (query : Query) : List Reference :=
  query.roles.map (resolve query.history query.speaker query.listener)

end ImplicitClauseCheck

def main : IO Unit := do
  let input ← IO.getStdin
  for line in (← input.readToEnd).splitOn "\n" do
    unless line.trimAscii.isEmpty do
      let record ← IO.ofExcept (Lean.Json.parse line)
      let query : ImplicitClauseCheck.Query ← IO.ofExcept (Lean.fromJson? record)
      IO.println (Lean.toJson (ImplicitClauseCheck.answers query)).compress
