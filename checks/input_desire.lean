import Laiu.DesireContrast

/-! Line protocol for the independent input check. A final full stop is optional.
    Emit subject|scope|reconstruction with standard pronouns, or reject. -/

private def readLine (line : String) : Option String := do
  let body := if line.endsWith "." then (line.dropEnd 1).toString else line
  let reading ← Laiu.DesireContrast.parse (body.splitOn " ")
  return String.intercalate "|" [reading.subject.word, reading.scope.word,
    String.intercalate " " reading.render]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println ((readLine line.trimAscii.toString).getD "reject")
