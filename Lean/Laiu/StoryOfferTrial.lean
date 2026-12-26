import Laiu.StoryQuestion
import Laiu.QuestionContextReview
import Laiu.Conversation

/-! TALK 094 · эксперимент. Проверяется уточнение просьбы о сказке в разговоре
    двоих. Участников, опорное время и номер сцены поставляет контекст.
    Связь между ходами не определяет ответа на вопрос. -/
namespace Laiu.StoryOfferTrial

open StoryQuestion (Story Query Words)
open QuestionContextReview (Pending Scene)
open Conversation (members)

/-- Only direct requests from the listener of the future story.
    Remove the imperative marker and use the same story grammar as the question.
    Checking the resulting scope prevents a hidden future or desire clause. -/
def request : Words → Option Story
  | p :: "мо" :: "мит" :: body =>
    match StoryQuestion.parse (p :: "мит" :: (body ++ ["эм"])) with
    | some ⟨.current, s⟩ =>
      if s.teller = .listener ∧ s.recipient = .speaker then some s else none
    | _ => none
  | _ => none

theorem request_roles {words : Words} {s : Story} (ok : request words = some s) :
    s.teller = .listener ∧ s.recipient = .speaker := by
  unfold request at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
        assumption
      · contradiction
    · contradiction
  · contradiction

/-- A named topic must be repeated. The general request can be narrowed,
    or left general. Only the original requester can be the holder of a wish. -/
def check (live : Pending) (now : Scene) (reply : Words) : Option Query :=
  match live with
  | .one before words => do
    let s ← request words
    let q ← StoryQuestion.parse reply
    if before.topic = now.topic ∧ now.turn.reverses before.turn ∧
        q.story.teller = .speaker ∧ q.story.recipient = .listener ∧
        (s.topic = none ∨ q.story.topic = s.topic) ∧
        (q.scope = .current ∨ q.scope = .future ∨ q.scope = .wants .listener)
    then some q else none
  | _ => none

theorem preserved {live : Pending} {now : Scene} {reply : Words} {q : Query}
    (ok : check live now reply = some q) :
    ∃ before words s, live = .one before words ∧ request words = some s ∧
      StoryQuestion.parse reply = some q ∧
      before.topic = now.topic ∧ before.turn.referenceTime = now.turn.referenceTime ∧
      before.turn.speaker ≠ before.turn.listener ∧
      members now.turn q.story.teller = members before.turn s.teller ∧
      members now.turn q.story.recipient = members before.turn s.recipient ∧
      (s.topic = none ∨ q.story.topic = s.topic) ∧
      ∀ p, q.scope = .wants p → members now.turn p = [before.turn.speaker] := by
  cases live with
  | zero | many => contradiction
  | one before words =>
    unfold check at ok
    obtain ⟨s, req, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨query, parsed, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · cases ok
      rename_i valid
      obtain ⟨same, rev, teller, recipient, topic, scope⟩ := valid
      obtain ⟨ne, sp, rc, time⟩ := EmotionalReplies.reversed_roles rev
      obtain ⟨tell, hear⟩ := request_roles req
      refine ⟨before, words, s, rfl, req, parsed, same, time.symm, ne, ?_, ?_, topic, ?_⟩
      · simp [teller, tell, members, sp]
      · simp [recipient, hear, members, rc]
      · intro p holder
        rcases scope with h | h | h <;> simp [h] at holder
        subst p
        simp [members, rc]
    · contradiction

/-- Either truth value is compatible with the same successful clarification. -/
theorem open_answer {live : Pending} {now : Scene} {reply : Words} {q : Query}
    (ok : check live now reply = some q) (b : Bool) :
    ∃ world, StoryQuestion.hear world reply = some b := by
  obtain ⟨_, _, _, _, _, parsed, _⟩ := preserved ok
  refine ⟨⟨fun _ => b, fun _ => b, fun _ _ => b⟩, ?_⟩
  cases scope : q.scope <;> simp [StoryQuestion.hear, parsed, StoryQuestion.answer, scope]

private def first : Scene := ⟨⟨6,8,2⟩,9⟩
private def ask := ["а","мо","мит","мэра","куа","и"]
private def moon := ["и","мит","мэра","куа","а","лэм","ну","эм"]

#guard (check (.one first ask) first.reverse moon).isSome
#guard (check (.one first (ask ++ ["лэм","ну"])) first.reverse moon).isSome
#guard (check (.one first (ask ++ ["лэм","там"])) first.reverse moon).isNone
#guard (check (.many first) first.reverse moon).isNone
#guard (check (.one first ask) first moon).isNone
#guard (check (.one first ask) first.reverse ("а" :: "ми" :: "тэ" :: moon.dropLast ++ ["эт","эм"])).isSome
#guard (check (.one first ask) first.reverse ("и" :: "ми" :: "тэ" :: moon.dropLast ++ ["эт","эм"])).isNone

/-- Reusing the request's pronouns verbatim reverses the people. The resulting
    question is well formed in isolation but cannot clarify this request. -/
example : StoryQuestion.parse ["а","мит","мэра","куа","и","эм"] =
      some ⟨.current,.listener,.speaker,none⟩ ∧
    check (.one first ask) first.reverse ["а","мит","мэра","куа","и","эм"] = none := by decide

end Laiu.StoryOfferTrial
