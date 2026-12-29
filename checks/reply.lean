import Laiu.PairedQuality

open Laiu

def earlier : EmotionalReplies.Turn := ⟨0, 1, 0⟩
def later : EmotionalReplies.Turn := ⟨1, 0, 0⟩

def expand (lex : ShortReply.Sight) (plurals : Std.HashSet String)
    (question spoken : List String) (shared : Bool) : Option (List String) := do
  let history := [(earlier,question)]
  let initial := (ShortReply.read history later spoken shared).map fun e => spoken.take 2 ++ e.statement
  let candidates := [initial, ShortReply.extend history later spoken shared,
    ShortReply.reference history later spoken shared, ShortReply.personal history later spoken shared,
    ShortReply.contact history later spoken, ShortReply.both history later spoken,
    ShortReply.taking history later spoken, ShortReply.feeling history later spoken,
    ShortReply.dreamWish history later spoken, ShortReply.invitation history later spoken,
    ShortReply.manner history later spoken,
    (PairedQuality.read lex plurals history later spoken).map (·.full),
    ShortReply.approaching lex.topics history later spoken, ShortReply.granting lex.topics history later spoken,
    ShortReply.storyFollowUp lex.topics history later spoken, ShortReply.sightReport lex history later spoken]
  let [full] := candidates.filterMap id | none
  return full

def main : IO Unit := do
  let input ← IO.getStdin
  let core := ShortReply.Topics.ofWords Morphology.nouns Morphology.reservedForms
  let mut lex := ShortReply.Sight.ofWords core
    (Morphology.verbs.map (· ++ Morphology.agentSuffix)) Morphology.adjectives
  let mut plurals : Std.HashSet String := {}
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [q,a,shared] := line.trimAscii.toString.splitOn "|" | break
    -- Optional input supplies the active dictionary, never a list of readings.
    if q == "@topics" then
      lex := {lex with topics := ShortReply.Topics.ofWords (a.splitOn " ") (shared.splitOn " ")}
      continue
    if q == "@plurals" then
      plurals := Std.HashSet.ofList (a.splitOn " ")
      continue
    if q == "@sight" then
      lex := ShortReply.Sight.ofWords lex.topics (a.splitOn " ") (shared.splitOn " ")
      continue
    -- Statements keep their boundary. A request can end in a full stop
    -- or an exclamation without being mistaken for a neutral question.
    let source := if q.endsWith "." || q.endsWith "!" then
        ((q.dropEnd 1).toString.splitOn " ") ++ ["."]
      else q.splitOn " "
    let result := expand lex plurals source (a.splitOn " ") (shared == "1")
    IO.println (String.intercalate " " (result.getD ["-"]))
