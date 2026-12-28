import Laiu.EpisodeAnswer

open Laiu.EpisodeAnswer

def main : IO Unit := do
  for s in [State.pending, .shared, .revoked] do
    for i in [:32] do
      let action := Laiu.EpisodeAnswer.decide s
        ⟨i.testBit 4, i.testBit 3, i.testBit 2, i.testBit 1, i.testBit 0⟩
      IO.println (match action with
        | .skip => "skip" | .keep => "keep" | .withdraw => "withdraw" | .confirm => "confirm")
