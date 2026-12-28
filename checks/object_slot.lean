import Laiu.ObjectSlot

/- Each row contains an original question, an original fragment and a
   separately supplied full response. Tokens have no final punctuation.
   An empty output field means refusal, never an omitted test case. -/
namespace ObjectSlotCheck

open Laiu.ObjectSlot

def printWords (words : Option Words) : String :=
  String.intercalate " " (words.getD [])

def evaluate (record : String) : IO String := do
  let [question, answer, line] := record.splitOn "|" | throw (IO.userError "Malformed input")
  let q := question.splitOn " "
  let obj := answer.splitOn " "
  let full := recover q obj
  let restored := full.bind (extract q)
  let supplied := extract q (line.splitOn " ")
  return String.intercalate "|" [printWords full, printWords restored, printWords supplied]

end ObjectSlotCheck

def main : IO Unit := do
  for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    unless line.trimAscii.isEmpty do
      IO.println (← ObjectSlotCheck.evaluate line.trimAsciiEnd.toString)
