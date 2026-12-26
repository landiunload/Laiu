import Laiu.ExpressionMixture

/-! Independent reader for just the EXPR-01/04 common-moment examples.
    Full reports may keep different subjects, negation, or embedded clocks. -/

open Laiu Laiu.ExpressionMixture

-- This also covers a joint utterance with third-person pronouns. Expanding it
-- preserves the parsed meaning. The converse suggestion needs compact? below.
private theorem expansion {p : Pair} {xs : Expression.Words}
    (source : parse xs = some p) (expanded : parse p.full = some p)
    {W : Type} (m : Model W) (w : W) (a b : Option EventTime.Span) :
    interpret m w a b xs = interpret m w a b p.full := by
  simp [interpret, source, expanded]

private def readLine (line : String) : Option String := do
  guard (line.length ≤ 4096)
  let body := if line.endsWith "." then (line.dropEnd 1).toString else line
  let ws := body.splitOn " "
  let p ← parse ws
  guard (p.link == .together && p.left.verb != p.right.verb)
  let .thought (.simple _) := p.left.target | none
  let .thought (.simple _) := p.right.target | none
  guard (parse p.full == some p)
  let full := String.intercalate " " p.full
  if ws.head? == some "лэлэ" then
    guard (Pronouns.normalize ws == p.full)
    let short := ((compact? p).map (String.intercalate " ")).getD ""
    return "full|" ++ full ++ "|" ++ short
  return "short|" ++ full ++ "|"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println ((readLine line.trimAscii.toString).getD "reject")
