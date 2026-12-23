import Laiu.EmotionalContent

/-! Scene 06. An optional pronunciation for a listener who may take
    the final marker for a request. Keep the existing completion rule. -/
namespace Laiu.StoryBoundary
open EmotionalContent

abbrev Words := List String

private def isStatement : Utterance → Bool
  | .assertion _ => true
  | .question .. => false

def protect (u : Utterance) : Option Words :=
  u.compact?.map fun short =>
    let candidate := short ++ ["эт"]
    if isStatement u &&
       (short.getLast?.bind Particles.readQuestion).isSome &&
       parseFinishedUtterance candidate == some u then candidate else short

theorem recovers {u : Utterance} {xs : Words} (ok : protect u = some xs) :
    parseFinishedUtterance xs = some u := by
  obtain ⟨short,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  dsimp only
  split
  · rename_i keep
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp keep).2
  · exact utterance_compact_recovers h

private def clause := ["и","ли","та","тэ","у","роки","лу"]

example : (match parseFinishedUtterance (clause ++ ["эм"]) with
  | some u@(.assertion (.contentQuestion h _ .neutral)) =>
      h.negative && h.verb == .know && protect u == some (clause ++ ["эм","эт"])
  | _ => false) = true := by native_decide

-- Generate both scopes. A question outside the frame must stay outside.
private def scopes (body : Words) (q : String) : Bool := Id.run do
  let inside := body ++ [q]
  let complete := inside ++ ["эт"]
  let outside := body ++ ["эт",q]
  let some inner@(.assertion (.contentQuestion _ _ iq)) := parseFinishedUtterance inside
    | return false
  let some outer@(.question (.content _ _) oq) := parseFinishedUtterance outside
    | return false
  return iq.word == q && oq.word == q && parseUtterance complete == some inner &&
    protect inner == some complete && protect outer == some outside

def check : Option Nat := do
  let mut count := 0
  for p in Syntax.Person.all do
    for a in Syntax.Person.all do
      for neg in [[], ["ли"]] do
        for q in ["эм","лам","лим"] do
          guard (scopes ([p.word] ++ neg ++ ["та","тэ",a.word,"роки","лу"]) q)
          count := count + 1
  return count

example : check = some 1014 := by native_decide
example : (parseFinishedUtterance ["и","мэу","тэ","у","роки","лу"]).bind protect =
    some ["и","мэу","тэ","у","роки","лу"] := by native_decide
example : (parseFinishedUtterance (["о","мит","тэ"] ++ clause ++ ["эм"])).bind protect =
    some (["о","мит","тэ"] ++ clause ++ ["эм","эт"]) := by native_decide

end Laiu.StoryBoundary
