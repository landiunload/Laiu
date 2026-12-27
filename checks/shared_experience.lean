import Laiu.SharedExperience
import Lean.Data.Json

/-! Send identical normalized records and queries to Lean and JavaScript.
    No expected results or preferred episode numbers enter the selector. -/
namespace SharedExperienceCheck
open Laiu.SharedExperience

deriving instance Lean.FromJson for Laiu.TopicReturn.Turn

structure Queries where
  pairs : List (String × String)
  topics : List String
  deriving Lean.FromJson

def answers (q : Queries) (h : History) : List Int :=
  q.pairs.flatMap fun (s, l) => q.topics.map (resolve h s l)

end SharedExperienceCheck

def main : IO Unit := do
  let input ← IO.getStdin
  let first :: histories := (← input.readToEnd).splitOn "\n" | throw (IO.userError "Missing queries")
  let queries ← IO.ofExcept (Lean.fromJson? (← IO.ofExcept (Lean.Json.parse first)))
  for line in histories do
    unless line.trimAscii.isEmpty do
      let record ← IO.ofExcept (Lean.Json.parse line)
      let history ← IO.ofExcept (Lean.fromJson? record)
      IO.println (Lean.toJson (SharedExperienceCheck.answers queries history)).compress
