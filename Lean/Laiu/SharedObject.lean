import Laiu.FlatSpeech
import Laiu.Coordination

namespace Laiu.SharedObject

open Syntax EmotionalContent Modality FlatSpeech

/- One definite referent, stated after a framed series of simple actions.
   A bare predicate outside this frame never acquires an object. -/
private def part (s : Statement) : Option (SimpleAction × Morphology.NounPhrase) := do
  let .simple a := s | none
  let [.object (.nominal np) false] := a.arguments | none
  guard (a.verb.word != "ри")
  return (a, np)

private def readMember (p : Person) (prior : Time) (np : Morphology.NounPhrase)
    (words : List String) : Option SimpleAction := do
  let someAction ← EmotionalContent.parse (p.word :: (words ++ np.words))
  let (a, found) ← part someAction
  guard (np == found && {a with arguments := []}.render == words)
  let expanded := if a.time == .implicit then {a with time := prior} else a
  guard (EmotionalContent.parse (p.word :: expanded.render) == some (.simple expanded))
  return expanded

def parse (words : List String) : Option Chain := do
  let who :: "тэ" :: rest := words | none
  let p ← readPerson who
  let [group, tail] := rest.splitOn "эт" | none
  let np ← Morphology.readNounPhrase tail
  guard (np.words == tail && !group.contains "тэ")
  let op :: other := group.filterMap Logic.readConnector | none
  guard (other.all (· == op))
  let mut prior := Time.implicit
  let mut clauses : List Statement := []
  for member in group.splitOn op.word do
    let a ← readMember p prior np member
    clauses := .simple a :: clauses
    prior := a.time
  let first :: second :: more := clauses.reverse | none
  return ⟨op, first, second, more⟩

private def render (c : Chain) : Option (List String) := do
  let (head, np) ← part c.first
  let mut prior := Time.implicit
  let mut members := []
  for s in c.members do
    let (a, obj) ← part s
    guard (a.subject == head.subject && obj == np)
    let t := if a.time == prior then Time.implicit else a.time
    members := {a with arguments := [], time := t}.render :: members
    prior := a.time
  return [head.subject.word,"тэ"] ++ [c.connector.word].intercalate members.reverse ++
    ["эт"] ++ np.words

/-- Referent IDs come from context, never from spelling equality.
    Supply one per clause. Unknown identity leaves the original intact. -/
def shorten? (c : Chain) (refs : List Nat) : Option (List String) := do
  let words ← render c
  if refs = List.replicate c.members.length (refs.headD 0) ∧
      FlatSpeech.parse c.renderShared = some c ∧ parse words = some c ∧
      Coordination.syllables words < Coordination.syllables c.renderShared then
    some words
  else none

theorem checked {c : Chain} {refs : List Nat} {words : List String}
    (h : shorten? c refs = some words) :
    refs = List.replicate c.members.length (refs.headD 0) ∧
    FlatSpeech.parse c.renderShared = some c ∧ parse words = some c ∧
    Coordination.syllables words < Coordination.syllables c.renderShared := by
  unfold shorten? at h
  cases e : render c with
  | none => simp [e] at h
  | some raw =>
    simp only [e, bind, Option.bind] at h
    split at h
    · rename_i ok
      cases h
      exact ok
    · contradiction

/-- Compare the original with separately assigned references to a single
    referent applied across the recovered list, preserving connector scope. -/
def evaluate (truth : Nat → Statement → Bool) (refs : List Nat) (c : Chain) : Bool :=
  c.connector.eval (refs.zipWith truth c.members)

theorem same_meaning {c : Chain} {refs : List Nat} {words : List String}
    (truth : Nat → Statement → Bool) (h : shorten? c refs = some words) :
    (parse words).map (fun r =>
      evaluate truth (List.replicate r.members.length (refs.headD 0)) r) =
    some (evaluate truth refs c) := by
  obtain ⟨shared, _, recovered, _⟩ := checked h
  rw [recovered]
  simp only [Option.map_some, ← shared]

private def choose (words : List String) (refs : List Nat) : Option (List String) := do
  let c ← FlatSpeech.parse words
  shorten? c refs

example : choose ["о","би","мэли","мон","на","бис","мэли","мон"] [2,2] =
    some ["о","тэ","би","на","бис","эт","мэли","мон"] ∧
    choose ["о","би","мэли","мон","на","бис","мэли","мон"] [] = none ∧
    choose ["о","би","мэли","мон","на","бис","мэли","мон"] [2] = none ∧
    choose ["о","би","мон","на","бис","мон"] [2,2] = none ∧
    choose ["о","би","мэли","мон","на","а","бис","мэли","мон"] [2,2] = none ∧
    choose ["о","би","мэли","мон","на","бис","мэли","бэ"] [2,2] = none := by native_decide

example : parse ["и","тэ","ки","на","мил","эт","ну"] = none ∧
    parse ["и","тэ","би","на","а","бис","эт","мон"] = none ∧
    parse ["и","тэ","би","мон","на","бис","эт","мон"] = none ∧
    parse ["и","тэ","би","на","бис","эу","ро","эт","мон"] = none ∧
    parse ["и","тэ","би","на","бис","эт"] = none := by native_decide

example : (parse ["и","тэ","би","ло","на","бис","бис","на","ро","лэ","эт","мэли","мон"]).map
    Chain.renderShared = some ["и","би","ло","мэли","мон","на","бис","ло","бис","мэли","мон",
      "на","ро","лэ","мэли","мон"] := by native_decide

end Laiu.SharedObject
