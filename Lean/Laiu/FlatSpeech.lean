import Laiu.EmotionalContent

namespace Laiu.FlatSpeech

open Syntax EmotionalContent

/-- Independent clauses joined at one level by one connector.
    An omitted subject repeats the immediately preceding subject;
    clocks and all other arguments remain independent. -/
structure Chain where
  connector : Logic.Connector
  first : Statement
  second : Statement
  rest : List Statement
  deriving DecidableEq, Repr

def subjectOf : Statement → Person
  | .simple action => action.subject
  | .modal clause => clause.subject
  | .content header _ => header.subject
  | .contentQuestion header _ _ => header.subject

def Chain.members (c : Chain) : List Statement :=
  c.first :: c.second :: c.rest

def Chain.renderFull (c : Chain) : List String :=
  [c.connector.word].intercalate (c.members.map Statement.render)

private def sharedTail (previous : Statement) : List Statement → List (List String)
  | [] => []
  | next :: rest =>
    (if subjectOf previous == subjectOf next then next.render.tail else next.render) ::
      sharedTail next rest

def Chain.renderShared (c : Chain) : List String :=
  [c.connector.word].intercalate
    (c.first.render :: sharedTail c.first (c.second :: c.rest))

private def readRest (previous : Statement) :
    List (List String) → Option (List Statement)
  | [] => some []
  | words :: rest => do
    let first :: _ := words | none
    let explicit := (readPerson (Pronouns.normalizeWord first)).isSome
    let full := if explicit then words else (subjectOf previous).word :: words
    let next ← EmotionalContent.parse full
    return next :: (← readRest next rest)

/-- Only split at the current level. A connector in a nested frame is
    never used as an outer separator. Mixed connectors are not supported. -/
def parse (words : List String) : Option Chain := do
  let frames ← Frames.parse words
  let chunks := Frames.chunks frames
  let connectors := chunks.filterMap fun chunk =>
    match chunk with
    | [word] => Logic.readConnector word
    | _ => none
  let connector :: _ := connectors | none
  if !connectors.all (· == connector) then none else
    let first :: second :: rest := chunks.splitOn [connector.word] | none
    let initial ← EmotionalContent.parse first.flatten
    let next :: tail ← readRest initial ((second :: rest).map List.flatten) | none
    return ⟨connector, initial, next, tail⟩

def parseFinished (words : List String) : Option Chain :=
  (EmotionalContent.finish words).bind parse

/-- Compare only shorter encodings which recover the complete chain.
    Never remove a subject at a change of participant. -/
def Chain.compact? (c : Chain) : Option (List String) :=
  if parseFinished (terminalShort c.renderShared) = some c then
    some (terminalShort c.renderShared)
  else if parseFinished c.renderFull = some c then some c.renderFull
  else none

theorem compact_recovers {c : Chain} {words : List String}
    (h : c.compact? = some words) : parseFinished words = some c := by
  unfold Chain.compact? at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    exact ok
  · split at h
    · rename_i ok
      obtain rfl := Option.some.inj h
      exact ok
    · contradiction

/-- Evaluate a same-level n-ary connector without changing the operand list. -/
def Chain.eval (c : Chain) (truth : Statement → Bool) : Bool :=
  c.connector.eval (c.members.map truth)

theorem compact_preserves_truth {c : Chain} {words : List String}
    (truth : Statement → Bool) (h : c.compact? = some words) :
    (parseFinished words).map (fun recovered => recovered.eval truth) =
      some (c.eval truth) := by
  rw [compact_recovers h]
  rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 0

example : (match parse ["и", "мил", "а", "на", "рэл", "а"] with
  | some c => c.compact? == some ["и", "мил", "а", "на", "рэл", "а"]
  | none => false) = true := by decide
example : (match parse ["и", "мил", "а", "на", "а", "мил", "и"] with
  | some c => c.compact? == some ["и", "мил", "а", "на", "а", "мил", "и"]
  | none => false) = true := by decide
example : (match parse ["и", "ки", "ло", "на", "роки"] with
  | some ⟨_, .simple a, .simple b, []⟩ =>
    a.time.resolved == .past && b.time.resolved == .present
  | _ => false) = true := by decide
example : (match parse ["и", "ки", "ло", "на", "роки", "ло"] with
  | some ⟨_, .simple a, .simple b, []⟩ =>
    a.time.resolved == .past && b.time.resolved == .past
  | _ => false) = true := by decide
example : (match parse ["и", "ки", "эла", "роки", "эла", "ру"] with
  | some c => c.connector == .one && c.members.length == 3
  | none => false) = true := by decide
example : parse ["и", "ки", "на", "роки", "эу", "ру"] = none := by decide
example : parse ["ки", "на", "роки"] = none := by decide
example : parse ["и", "ки", "на"] = none := by decide
example : (match parseFinished ["и", "тим", "а", "на", "мэу", "тэ", "а", "роки", "лу"] with
  | some c => c.compact? == some ["и", "тим", "а", "на", "мэу", "тэ", "а", "роки", "лу"]
  | none => false) = true := by decide
example : (match parse ["и", "мэу", "тэ", "а", "роки", "лу", "эт", "на", "рэл", "а"] with
  | some c => c.compact? == some ["и", "мэу", "тэ", "а", "роки", "лу", "эт", "на", "рэл", "а"]
  | none => false) = true := by decide
example : (match parse ["и", "ми", "тэ", "ву", "на", "нум", "эт", "на", "но"] with
  | some c => c.members.length == 2
  | none => false) = true := by decide

-- An explicit clear pronoun must not become an omitted subject.
example : (match parse ["и", "мил", "а", "на", "имэ", "тим", "о"] with
  | some c => subjectOf c.first == .speaker &&
      subjectOf c.second == .we &&
      parse c.renderShared == some c &&
      c.renderShared == ["и", "мил", "а", "на", "ии", "тим", "о"]
  | none => false) = true := by decide
example : (match parse ["имэ", "тим", "о", "на", "ии", "рэл", "а"] with
  | some c => c.renderShared == ["ии", "тим", "о", "на", "рэл", "а"] &&
      parse c.renderShared == some c
  | none => false) = true := by decide

end Laiu.FlatSpeech
