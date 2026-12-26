import Laiu.ReferenceReview
import Laiu.Compared

/-! The reference parser checks scope and restores the tree. Limit the web
    fragment to one relative, an explicit link and at most one time per verb.
    No contraction of the copula or of a frame is assumed. -/
open Laiu Syntax
abbrev Words := List String

def degree (xs : Words) : Option Words := do
  let who :: "ри" :: rest := xs | none
  let a ← readPerson who
  let b ← readPerson (← rest.getLast?)
  let ys := [a.clearWord, "ри"] ++ rest.dropLast ++ [b.clearWord]
  let r ← Compared.parse false ys
  let .pronoun p := r.subject | none
  let marker := match r.degree with
    | .gt => "ув"
    | .eq => "нал"
    | .lt => "ов"
  return ["statement", p.word, marker, r.adjective, r.reference.word]

def outcomes (c : Logic.Connector) (n : Nat) : String :=
  String.join ((List.range (2 ^ n)).map fun mask =>
    if c.eval ((List.range n).map mask.testBit) then "1" else "0")

example : outcomes .one 3 = "01101000" := by decide

def alternatives (xs : Words) : Option Words := do
  let "куа" :: a :: marker :: "куа" :: b :: more := xs | none
  let c ← Logic.readConnector marker
  guard (c != .all)
  let tail ← match more with
    | [] => some []
    | [link,"куа",w] => do
      guard (link == c.word)
      pure [w]
    | _ => none
  let places ← (a :: b :: tail).mapM readPlace
  guard (places.eraseDups.length == places.length)
  return ["group", c.word] ++ places.map Place.word ++ [outcomes c places.length]

def person (w : String) := (readPerson w).isSome
def motion (v : String) := [Travel.go, .move, .returnTo].any (·.word == v)
def noun (w : String) := Morphology.nouns.contains w

def roleWord : ReferenceReview.Role → String
  | .subject => "subject"
  | .object => "object"
  | .location => "location"
  | .direction => "direction"
  | .recipient => "recipient"

def relative (xs : Words) : Option Words := do
  let h :: "тэ" :: s :: v :: more := xs | none
  guard (["ир","ор","ур"].contains h || (readPlace h).isSome)
  let r ← (ReferenceReview.parse xs).toOption
  let [link] := r.tree.links | none
  guard (link.target == 0 && link.depth == 1)
  let (_, rest) := takeTime more
  let args := rest.takeWhile (· != "эт")
  let "эт" :: tail := rest.drop args.length | none
  let kind ← match r.category, tail with
    | .nominal, [] => some "group"
    | .clause, m :: words => do
      guard (motion m && (takeTime words).2.isEmpty)
      pure "statement"
    | _, _ => none
  let valid : Bool := match link.role, args with
    | .subject, [o] => s == "тэр" && (Voice.readVerb v).isSome && noun o
    | .object, ["тэр"] => person s && (Voice.readVerb v).isSome
    | .recipient, [o, "куа", "тэр"] => person s && noun o && v == "му"
    | .direction, ["куа","тэр"] | .location, ["ин","тэр"] => person s && motion v
    | _, _ => false
  guard valid
  return [kind,roleWord link.role,String.intercalate " " r.tree.render]

def readLine (line : String) : Option Words := do
  let line := if line.endsWith "." then (line.dropEnd 1).toString else line
  let xs := Pronouns.normalize (line.splitOn " ")
  match xs with
  | "куа" :: _ => alternatives xs
  | _ :: "ри" :: _ => degree xs
  | _ => relative xs

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let words := readLine line.trimAscii.toString
    IO.println (String.intercalate "|" (words.getD ["reject"]))
