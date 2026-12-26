import Laiu.MayFrame
open Laiu

-- Structural check on corpus tokens only. Each external name is one token.
private def scopes (level offset : Nat) : Frames.Segment → List String
  | .empty => []
  | .word w rest =>
    let found := match rest with
      | .frame inside _ =>
        if w.token == "эли" then [s!"{level}:{offset}:{offset + (Frames.render inside).length + 2}"] else []
      | _ => []
    found ++ scopes level (offset+1) rest
  | .frame inside rest =>
    scopes (level+1) (offset+1) inside ++ scopes level (offset+(Frames.render inside).length+2) rest

private def inspect : List String → Option String
  | "#" :: xs => do
    let tree ← Frames.parse xs
    guard (Frames.render tree == xs)
    return String.intercalate "|" ("ranges" :: scopes 0 0 tree)
  | xs => do
    let p ← MayFrame.parse (Pronouns.normalize xs)
    let label := if p.scope == .together then "joint" else "each"
    let line (s : Syntax.Phrase) := String.intercalate " " (Syntax.render s)
    return String.intercalate "|" [label,line p.left,line p.right,String.intercalate " " p.render]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println ((inspect (line.trimAscii.toString.splitOn " ")).getD "reject")
