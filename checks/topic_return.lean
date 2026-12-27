import Laiu.TopicReturn
import Lean.Data.Json

/-! Consume one normalized scene per record. The test driver supplies
    the same choices to both implementations, never the expected result. -/
namespace TopicReturnCheck
open Laiu.TopicReturn

deriving instance Lean.FromJson for Turn

structure Query where
  history : Scene
  speaker : String
  listener : String
  topics : List String
  numbers : List Nat
  deriving Lean.FromJson

def answers (query : Query) : List Nat :=
  let cues := query.topics.map Cue.topic ++ query.numbers.map Cue.number
  cues.map (resolve query.history query.speaker query.listener)

end TopicReturnCheck

def main : IO Unit := do
  let input ← IO.getStdin
  for line in (← input.readToEnd).splitOn "\n" do
    unless line.trimAscii.isEmpty do
      let record ← IO.ofExcept (Lean.Json.parse line)
      let query : TopicReturnCheck.Query ← IO.ofExcept (Lean.fromJson? record)
      IO.println (Lean.toJson (TopicReturnCheck.answers query)).compress
