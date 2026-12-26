import Laiu.Conversation
import Laiu.StoryQuestion

/-! Independent, test-only projection of the additional dialogue frames.
No loading of the dialogue deck, stock changes or context from earlier turns. -/
open Laiu Syntax
namespace DialogueCheck

abbrev Words := List String

private def field (label value : String) := label ++ ":" ++ value
private def head (p v : String) := [field "who" p, field "verb" v]
private def simple (ws : Words) : Option (Person × Words) := do
  let .simple a ← EmotionalContent.parse ws | none
  let [.object (.person p) marked] := a.arguments | none
  guard (!marked && !a.again && !a.continuing && !a.result && a.phase == .neutral)
  return (a.subject, head a.subject.word a.verb.word ++
    (if a.negative then ["negative:ли"] else []) ++ a.time.words.map (field "time") ++ [field "object" p.word])

private def contrast (ws : Words) : Option Words := do
  let [left,right] := ws.splitOn "эна" | none
  let (who, first) ← simple left
  let full ← Pronouns.restoreSubject who right
  let (_, second) ← simple full
  guard (["би","бис","пи"].any (fun v => first.contains (field "verb" v)) &&
         ["тим","рэл","нэм","мил"].any (fun v => second.contains (field "verb" v)))
  return ["contrast","joint:эна"] ++ first ++
    [if full == right then "/" else "/restored"] ++ second

private def pair (single : Bool) (ws : Words) : Option Words := do
  let [[d,"ри",n],right] := ws.splitOn "." | none
  let some (_, .one) := Deixis.read d | none
  let [.nominal group none] := CopularQuestions.candidates [n] | none
  guard (Morphology.nouns.contains n)
  let who :: action :: item :: "эм" :: [] ←
    (if right.length == 3 && single then some ("а" :: right) else some right) | none
  let p ← readPerson who
  let .active actor target pred ← Voice.parse [p.word,action,item] | none
  let (_, .one) ← Deixis.read target | none
  guard (pred.verb.word == "пи")
  return ["pair"] ++ head d "ри" ++ [field "object" group.noun.word,
    if right.length == 3 then "/supplied" else "/"] ++ head actor pred.verb.word ++
    [field "object" target,"question:эм"]

private def roles (ws : Words) : Option Words := do
  let values ← DialogueTrial.readRoles ws
  return values.map fun (r,w) => field (match r with
    | .beside => "beside" | .behind => "behind" | .until => "until"
    | .companion => "companion" | .recipient => "recipient" | .topic => "topic") w

private def action (p : Person) (verb : String) (extra : Words) (directive modal : Bool) : Words :=
  (if modal then head p.word "тал" ++ ["/shared"] else []) ++ head p.word verb ++
    (if directive then ["directive:мо"] else []) ++ extra

private def trial (single question : Bool) (body : Words) : Option Words := do
  if let some w := DialogueTrial.readWish body then
    guard (!question && w.theme == "мэми")
    return [field "quality" w.quality, field "object" (w.theme ++ Morphology.pluralSuffix), "recipient:а"]
  if let some d := DialogueTrial.repeatRequest body then
    guard (single && !question)
    return ["polite:малэ", "supplied"] ++ head "а" "мит" ++ ["directive:мо","again:ролу",field "object" d.stem]
  if question then
    if let some (p,place,_) := DialogueTrial.alreadyHere (body ++ ["эм"]) then
      return head p.word "ри" ++ ["moment:мэс",field "location" place]
    if let [.tired who _] := Conversation.candidates true (body ++ ["эм"]) then
      return head who.word "ри" ++ [field "property" DialogueTrial.trialAdjective]
  let first :: tail := body | none
  if let some day := DialogueTrial.readDay first then
    let [who,v] := (if tail.getLast? == some "нуу" then tail.dropLast else tail) | none
    let motion ← Syntax.parse [who,v]
    return head motion.person.word motion.travel.word ++ [field "day" day.word] ++
      (if tail.length == 3 then ["moment:нуу"] else [])
  if !question then
    if let [holder,"ри",m,landmark] := tail then
      guard (Morphology.nouns.contains first && Morphology.nouns.contains landmark && ["лав","нэн"].contains m)
      let owner ← Possessives.parse [holder]
      return head first "ри" ++ [field "holder" owner.word] ++ (← roles [m, landmark])
  let p ← readPerson first
  if let ["ри",m,landmark] := tail then
    guard (!question && Morphology.nouns.contains landmark && ["лав","нэн"].contains m)
    return head p.word "ри" ++ (← roles [m,landmark])
  let (directive, rest) := takeFlag "мо" tail
  guard (!directive || (p == .listener && !question))
  let (modal, words) := takeFlag "тал" rest
  guard (!(directive && modal))
  let make := fun v extra => action p v extra directive modal
  if let some c := DialogueTrial.readAction p words then
    guard (!directive || !c.future)
    return make c.verb.word ((if c.future then ["time:лу"] else []) ++ [field "object" c.whom.word])
  match words with
  | ["ки","лан",other] =>
    guard (modal && (readPerson other).isSome)
    return make "ки" (← roles words.tail)
  | ["ри","лан",other,"рэв","пур"] =>
    guard (directive && (readPerson other).isSome)
    return make "ри" (← roles words.tail)
  | "мит" :: "мэра" :: "куа" :: other :: rest =>
    guard (!modal && (readPerson other).isSome)
    if !rest.isEmpty then
      let ["лэм",n] := rest | none
      guard (Morphology.nouns.contains n)
    return make "мит" (["object:мэра"] ++ (← roles (words.drop 2)))
  | _ => none

private def storyFields (q : StoryQuestion.Query) : Words :=
  let t := q.story
  let holder := match q.scope with
    | .wants p => head p.word "ми" ++ ["/"]
    | _ => []
  let time := if q.scope == .future then ["time:лу"] else []
  let topic := match t.topic with
    | some n => [field "topic" n]
    | none => []
  ["question"] ++ holder ++ head t.teller.word "мит" ++ time ++
    ["object:мэра",field "recipient" t.recipient.word] ++ topic ++ ["question:эм"]

def parse (single : Bool) (xs : Words) : Option Words := do
  let ending := xs.getLast?
  let raw := if ending.any ([".","!","?"].contains ·) then xs.dropLast else xs
  if let some q := StoryQuestion.parse raw then return storyFields q
  let ws := Pronouns.normalize raw
  if let some answer := pair single ws then return answer
  if let some result := contrast ws then
    guard (ending != some "?")
    return result
  let (preface, rest) := match ws with
    | a :: sep :: more => if ["ли","ла"].contains a && [",","."].contains sep
      then ([field "preface" a],more) else ([],ws)
    | _ => ([],ws)
  let (addr, rest) ← match rest with
    | a :: "," :: more => do
      if a == "малэ" then pure ([], a :: more)
      else
        guard ((Morphology.readAffectionateAddress [a]).isSome && (DialogueTrial.readWish more).isSome)
        pure ([field "address" a], more)
    | _ => do
      guard (rest.head? != some "малэ")
      pure ([],rest)
  let closing := rest.reverse.take 2 == ["малэ",","]
  let question := rest.getLast? == some "эм"
  guard (question || ending != some "?")
  let body := if question then rest.dropLast else if closing then rest.dropLast.dropLast else rest
  if closing then guard ((body.drop 1).take 2 == ["тал","вэл"])
  let reading ← trial single question body
  let kind := if question then "question" else if reading.contains "directive:мо" then "directive"
    else if (DialogueTrial.readWish body).isSome then "wish" else "statement"
  return [kind] ++ preface ++ addr ++ (if closing then ["polite:малэ"] else []) ++ reading ++
    (if question then ["question:эм"] else [])

end DialogueCheck

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let ws := row.trimAscii.toString.splitOn " "
    let (active, words) := Laiu.Syntax.takeFlag "@" ws
    IO.println (((DialogueCheck.parse active words).map (String.intercalate " ")).getD "reject")
