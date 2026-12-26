import Laiu.DialogueTrial
import Laiu.QuestionContextReview

/-! TALK 078 · эксперимент. Проверяем только прямой утвердительный ответ
    о взаимности у двух известных участников. Полный ответ можно произнести
    и вне этой сцены. Связь с конкретным вопросом проверяется отдельно. -/
namespace Laiu.PairReplyTrial

open DialogueTrial (askPair orderedAnswers ordered_answers_spec)
open QuestionContextReview (Pending Scene)
open WarmTurns (Words)

def reciprocal (v : Voice.Verb) : Binding.Clause :=
  ⟨.inclusive, ⟨v,false,.neutral,.implicit,false,none⟩, .eachOther⟩

def matchReply (question reply : Words) : Option Voice.Verb := do
  let v ← askPair question
  if Binding.parse reply = some (reciprocal v) then some v else none

theorem match_iff (question reply : Words) (v : Voice.Verb) :
    matchReply question reply = some v ↔
      askPair question = some v ∧ Binding.parse reply = some (reciprocal v) := by
  cases h : askPair question with
  | none => simp [matchReply,h]
  | some w =>
    by_cases ok : Binding.parse reply = some (reciprocal w)
    · simp [matchReply,h,ok]
      intro same
      exact congrArg reciprocal same
    · simp [matchReply,h,ok]
      rintro rfl
      exact ok

/-- The domain of the question can be wider than the known referents of ила.
    The two sets are supplied by the interlocutors, never inferred from the verb. -/
def grounded (before now : Scene) (people group : List Nat) : Bool :=
  let x := now.turn.speaker
  let y := now.turn.listener
  before.topic == now.topic && now.turn.reverses before.turn &&
    people.contains x && people.contains y && (group == [x,y] || group == [y,x])

abbrev Facts := Voice.Verb → Nat → Nat → Bool

/-- None means the link is unsupported. Some false means the linked claim
    is false in the given complete model. Neither gives a negative reply. -/
def check (live : Pending) (now : Scene) (people group : List Nat) (reply : Words)
    (facts : Facts) : Option Bool := do
  let .one before question := live | none
  if !grounded before now people group then none
  let v ← matchReply question reply
  return facts v now.turn.speaker now.turn.listener && facts v now.turn.listener now.turn.speaker

theorem accepted {live now people group reply facts value}
    (ok : check live now people group reply facts = some value) :
    ∃ before question v, live = .one before question ∧
      grounded before now people group = true ∧
      askPair question = some v ∧ Binding.parse reply = some (reciprocal v) ∧
      value = (facts v now.turn.speaker now.turn.listener &&
        facts v now.turn.listener now.turn.speaker) := by
  cases live with
  | zero | many => simp [check] at ok
  | one before question =>
    cases hg : grounded before now people group with
    | false => simp [check,hg] at ok
    | true =>
      cases hm : matchReply question reply with
      | none => simp [check,hg,hm] at ok
      | some v =>
        obtain ⟨asked, parsed⟩ := (match_iff ..).mp hm
        exact ⟨before,question,v,rfl,hg,asked,parsed,by simpa [check,hg,hm] using ok.symm⟩

/-- This answers the two directed edges for this pair only. Other edges
    in the question's domain, including self-directed edges, stay open. -/
theorem meaning {before now people group question reply v}
    (ready : grounded before now people group = true)
    (matched : matchReply question reply = some v) (facts : Facts) :
    let x := now.turn.speaker
    let y := now.turn.listener
    let solutions := orderedAnswers people (facts v)
    let yes := check (.one before question) now people group reply facts = some true
    (yes ↔ (x,y) ∈ solutions ∧ (y,x) ∈ solutions) ∧
    (yes ↔ Binding.relates (reciprocal v).link (· ∈ group) (fun a b => facts v a b)) := by
  have ctx := ready
  simp [grounded] at ctx
  obtain ⟨⟨⟨⟨_,rev⟩,hx⟩,hy⟩,members⟩ := ctx
  obtain ⟨distinct,hs,hl,_⟩ := EmotionalReplies.reversed_roles rev
  have ne : now.turn.speaker ≠ now.turn.listener := by rw [hs,hl]; exact distinct.symm
  dsimp only
  constructor
  · simp [check,ready,matched,ordered_answers_spec,hx,hy]
  · have same : ∀ a, a ∈ group ↔ a = now.turn.speaker ∨ a = now.turn.listener := by
      intro a
      rcases members with rfl | rfl <;> simp [or_comm]
    have pair := Binding.reciprocal_pair ne (fun a b => facts v a b = true)
    simpa [check,ready,matched,reciprocal,same] using pair.symm

private def asked : Scene := ⟨⟨1,2,0⟩,0⟩
private def question := ["эмир","мил","эмир"]
private def reply := ["ила","мил","наа"]

/-- A one-sided feeling is a solution to the question, but cannot make
    the reciprocal reply true. Reversing the relation changes the answer. -/
private def oneWay (a b : Nat) : Facts := fun v x y => v == .love && x == a && y == b

example : askPair question = some .love ∧
    orderedAnswers [1,2] (oneWay 1 2 .love) = [(1,2)] ∧
    orderedAnswers [1,2] (oneWay 2 1 .love) = [(2,1)] ∧
    check (.one asked question) asked.reverse [1,2] [2,1] reply (oneWay 1 2) =
      some false := by decide

example : matchReply question reply = some .love ∧
    matchReply question ["ила","пи","наа"] = none ∧
    matchReply question ["ила","мил","сии"] = none ∧
    matchReply question ["ила","ли","мил","наа"] = none ∧
    matchReply question ["инэ","мил","наа"] = none := by decide

end Laiu.PairReplyTrial
