import Lean.Data.Json
import Laiu.ExpressionMixture
import Laiu.ExpressionPerspective
import Laiu.ObjectHearing
import Laiu.RestrictionReview
import Laiu.StoryBoundary

/-! The second EXPR listening set. Derive a choice from a parsed stimulus,
    independently of its label, its presentation order, and its answer key. -/
namespace Laiu.ExpressionHearing

abbrev Words := List String

private def action (a : Modality.SimpleAction) (v : String) : Bool :=
  a.subject == .speaker && a.verb.word == v && a.phase == .neutral &&
  !a.again && !a.continuing && !a.result

private def seesListener (a : Modality.SimpleAction) : Bool :=
  action a "пи" && a.arguments == [.object (.person .listener) false]

private def ability (ws : Words) : Option String := do
  match ← EmotionalContent.parse ws with
  | .modal m =>
    guard (m.operator == .ability && m.subject == .speaker && !m.negative)
    let .action (.simple a) := m.complement | none
    guard (seesListener a && !a.negative)
    return "0"
  | .simple a =>
    guard (seesListener a && a.negative)
    return "1"
  | _ => none

private def voice (ws : Words) : Option String := do
  let some ⟨.event (.quantified e),.neutral⟩ := QuestionSpeech.read ws | none
  guard (!e.passive && !e.predicate.negative && e.agent == .named "и")
  match e.predicate.verb, e.patient with
  | .hear, .named "са" => some "0"
  | .listen, .named "а" => some "1"
  | .listen, .named "са" => some "2"
  | _, _ => none

private def understands (ws : Words) : Option String := do
  let some ⟨.emotion a,.neutral⟩ := QuestionSpeech.read ws | none
  guard (action a "тим" && !a.negative)
  match a.arguments with
  | [] => some "unsaid"
  | [.object (.person .listener) _] => some "0"
  | [.object (.person .neutral) _] => some "1"
  | _ => none

private def afraid (ws : Words) : Option String := do
  let f ← ExpressionMixture.readFeeling ws
  guard (f.who == .speaker && f.verb == .fear && !f.negative && f.strength == some .strong)
  match f.target with
  | .unspecified => some "unsaid"
  | .person .listener => some "0"
  | _ => none

private def feelings (ws : Words) (intensity : Bool) : Option String := do
  let p ← ExpressionMixture.parse ws
  let x := p.left
  let y := p.right
  guard (x.verb == .hope && y.verb == .fear && !x.negative && !y.negative &&
         x.who == .speaker && y.who == .speaker && x.target == y.target)
  if intensity then
    guard (p.link == .together)
    let .thought (.simple a) := x.target | none
    guard (a.subject == .listener && a.verb.word == "роки" && !a.negative && a.time == .future)
    match x.strength, y.strength with
    | some .strong, some .weak => some "0"
    | some .weak, some .strong => some "1"
    | _, _ => none
  else
    match p.link with
    | .together => some "0"
    | .after => some "1"
    | _ => none

private def expectsReply (ws : Words) : Option String := do
  let (h,reply) ← match ← EmotionalContent.parseFinishedUtterance ws with
    | .assertion (.contentQuestion h _ .neutral) => some (h, "0")
    | .question (.content h _) .neutral => some (h, "1")
    | _ => none
  guard (h.subject == .speaker && h.verb == .know && h.negative)
  return reply

private def only (ws : Words) : Option String := do
  let ⟨.report h focus none (.transfer leaf),none⟩ ← RestrictionReview.parse ws | none
  guard (h.verb == .say && !h.negative && !leaf.event.negative && leaf.event.item == .water)
  match focus, leaf.scope with
  | none, some .recipient => some "0"
  | some .content, none => some "1"
  | _, _ => none

private def observer (ws : Words) : Option String := do
  let .stance s (.stance r (.stance i (.stance f (.lasting _)))) ← ExpressionFrames.read ws | none
  guard (s.mode == .report .say && r.mode == .report .remember && f.mode == .miss)
  match i.mode with
  | .imagine .present => some "0"
  | .imagine .future => some "1"
  | _ => none

def choice (item : Nat) (text : String) : Option String := do
  let raw := text.splitOn " "
  guard (raw.length ≤ 64 && !raw.contains "")
  let ws := if item == 19 then raw.map (fun x => if x == "·" then "," else x)
            else raw.filter (· != "·")
  match item with
  | 12 => feelings ws true
  | 13 => expectsReply ws
  | 14 => only ws
  | 15 => voice ws
  | 16 => understands ws
  | 17 => afraid ws
  | 18 => ability ws
  | 19 => feelings ws false
  | 20 => observer ws
  | _ => none

private def source := include_str "../../Звучание/expr-edges.js"

def check : Except String Nat := do
  let [_,body] := source.splitOn "window.laiuExpressionEdges = " | throw "нет карточек"
  let deck ← (← Lean.Json.parse (body.trimAsciiEnd.dropEnd 1).toString).getArr?
  let mut count := 0
  for card in deck do
    let id ← card.getObjValAs? Nat "id"
    for row in ← card.getObjValAs? (List Lean.Json) "variants" do
      let text ← row.getObjValAs? String "text"
      let some result := choice id text | throw s!"не разобрано {id} — {text}"
      let raw ← row.getObjVal? "key"
      let key := raw.getStr?.toOption.getD raw.compress
      if result != key then throw s!"{id} — {text}, разбор {result}, ожидали {key}"
      count := count + 1
  return count

example : choice 18 "и лип пи а" = some "0" ∧
    choice 18 "и ли пи а" = some "1" ∧
    choice 18 "и ли лип пи а" = none ∧
    ObjectHearing.heard ["и","лип","пи","а"] = ObjectHearing.heard ["и","ли","пи","а"] ∧
    ObjectHearing.heard ["и","лип","лэ","пи","а"] ≠ ObjectHearing.heard ["и","ли","пи","а"] ∧
    choice 13 "и ли та тэ у роки лу эт эм эт" = none ∧
    choice 14 "о бу мит тэ а му лу ил куа и бу эт" = none ∧
    choice 15 "и пи са эм" = none ∧
    choice 19 "и мэу лэ на и нэм лэ" = none := by native_decide

example : check.toOption = some 36 := by native_decide

end Laiu.ExpressionHearing
