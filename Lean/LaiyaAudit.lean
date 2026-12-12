/- Исчерпывающий конечный перебор интегрированного разговорного фрагмента Laiu.
   В каталоге Lean после lake build --wfail
   lake env lean --run LaiyaAudit.lean
   Источник набора рядов — checks/laiya_pass12.mjs.
   Вложенные фразы проверяются только в указанном фрагменте.
-/
import Laiu
open Laiu

def clauses : List (List String) := Id.run do
  let mut result := []
  for person in ["и","а","у"] do
    for neg in [[], ["ли"]] do
      for verb in ["ки","роки","мил","рэл"] do
        for time in [["ло"], [], ["лу"]] do
          for obj in (if ["мил","рэл"].contains verb then [["ну"],["а"],["и"]] else [[]]) do
            if obj == [person] then continue
            result := (person :: (neg ++ [verb] ++ time ++ obj)) :: result
  return result

def check (seq : List (List String)) (op : String) : IO Nat := do
  let full := [op].intercalate seq
  let mut short := seq.headD []
  let mut prev := short.head?
  for part in seq.tail do
    short := short ++ [op] ++ (if prev == part.head? then part.tail else part)
    prev := part.head?
  let some parsed := FlatSpeech.parse full | throw (IO.userError s!"not parsed {full}")
  unless parsed.renderFull == full && parsed.compact? == some short &&
    FlatSpeech.parseFinished short == some parsed do
    throw (IO.userError s!"failed {full} / {short}")
  return full.length - short.length

def checkChains : IO Unit := do
  let subset := clauses.filter (fun row => row[1]? == some "ки" ||
    (row[1]? == some "ли" && row[2]? == some "роки"))
  let mut counts := 0
  let mut saved := 0
  for op in ["на","эу","эла"] do
    for a in clauses do
      for b in clauses do
        saved := saved + (← check [a,b] op)
        counts := counts + 1
    for a in subset do
      for b in subset do
        for c in subset do
          saved := saved + (← check [a,b,c] op)
          counts := counts + 1
  IO.println s!"{clauses.length}, {subset.length}, chains {counts}, saved {saved}"
  unless counts == 60696 && saved == 26352 do throw (IO.userError "counts")

open Laiu EmotionalContent

def times : List (List String) := [[], ["ло"], ["лэ"], ["лу"]]
def polarities : List (List String) := [[], ["ли"]]
def questions : List (List String) := [[], ["эм"], ["лам"], ["лим"]]

def checkScopes : IO Unit := do
  let mut total := 0
  let mut negatives := 0
  let mut saved := 0
  for verb in ["та","мит","ра","тим","ро","нэм","мэу"] do
    for outer in times do
      for inner in times do
        for neg in polarities do
          for neg2 in polarities do
            for phase in [[], ["тиа"], ["нэо"]] do
              for result in [[], ["ка"]] do
                let h := ["и"] ++ neg ++ phase ++ [verb] ++ outer ++ result ++ ["тэ"]
                let child := ["а"] ++ neg2 ++ ["рэл"] ++ inner ++ ["и"]
                for inside in questions do
                  for outside in questions do
                    let full := h ++ child ++ inside ++ ["эт"] ++ outside
                    if verb != "та" && !inside.isEmpty then
                      unless (parseUtterance full).isNone do throw (IO.userError s!"scope {full}")
                      negatives := negatives + 1
                      continue
                    let some u := parseUtterance full | throw (IO.userError s!"parse {full}")
                    let short := if outside.isEmpty then full.dropLast else full
                    unless u.render == full && u.compact? == some short &&
                        parseFinishedUtterance short == some u do
                      throw (IO.userError s!"not reversible {full}")
                    let stmt := match u with
                      | .question s _ => s
                      | .assertion s => s
                    let scopeMatches := match stmt with
                      | .content head (.simple a) | .contentQuestion head (.simple a) _ =>
                        head.time.words == outer && a.time.words == inner &&
                          head.negative == !neg.isEmpty && a.negative == !neg2.isEmpty &&
                          head.phase.words == phase && head.result == !result.isEmpty
                      | _ => false
                    unless scopeMatches do throw (IO.userError s!"scope lost {full}")
                    total := total+1
                    saved := saved + (full.length - short.length)
  IO.println s!"{total} roundtrips incl {saved} reduced, {negatives} outside fragment"
  unless total == 15360 && saved == 3840 && negatives == 27648 do throw (IO.userError "counts")

def main : IO Unit := do
  checkChains
  checkScopes
