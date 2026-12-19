import Laiu.CopularQuestions

namespace Laiu.DialogueDetails

open Syntax Particles Morphology

inductive Pace where
  | slow | fast
  deriving DecidableEq, Repr

def Pace.word : Pace → String
  | .slow => "носу"
  | .fast => "сиу"

def readPace : String → Option Pace
  | "носу" => some .slow
  | "сиу" => some .fast
  | _ => none

/-- Ownership belongs to the remembered object. Pace modifies the entire motion. -/
inductive Detail where
  | motion (clause : Phrase) (pace : Pace)
  | remember (subject : Person) (object : NounForm) (owner : Person)
  deriving DecidableEq, Repr

def Detail.words (short : Bool) : Detail → List String
  | .motion clause pace => Syntax.render clause ++ [pace.word]
  | .remember subject object owner =>
    [subject.word, "ро", object.word] ++
      (if short then Possessives.renderShort owner else Possessives.renderFull owner)

def readDetail (ws : List String) : Option Detail := do
  match ws with
  | person :: "ро" :: noun :: rest =>
    let subject ← readPerson person
    let object ← readNounForm noun
    let owner ← Possessives.parse rest
    return .remember subject object owner
  | _ =>
    let pace ← ws.getLast? >>= readPace
    let movement ← Syntax.parse ws.dropLast
    return .motion movement pace

def parse (ws : List String) : Option (Detail × Question) := do
  let marker ← ws.getLast? >>= readQuestion
  let detail ← readDetail ws.dropLast
  return (detail, marker)

def write (short : Bool) (x : Detail) (marker : Question) :=
  x.words short ++ [marker.word]

theorem question_roundtrip {ws : List String} {x : Detail}
    (h : readDetail ws = some x) (q : Question) :
    parse (ws ++ [q.word]) = some (x, q) := by
  simp [parse, read_question_word, h]

theorem ownership_roundtrip (short : Bool) (p o : Person) (n : NounForm)
    (hn : readNounForm n.word = some n) (q : Question) :
    parse (write short (.remember p n o) q) = some (.remember p n o, q) := by
  apply question_roundtrip
  cases short <;> simp [Detail.words, readDetail, readPerson_word, hn,
    Possessives.parse_full, Possessives.parse_short]

theorem ownership_cost (p o : Person) (n : NounForm) (q : Question) :
    (write true (.remember p n o) q).length + 1 =
    (write false (.remember p n o) q).length := rfl

private theorem motion_unfold (m : Phrase) (speed : Pace) :
    readDetail (Syntax.render m ++ [speed.word]) = do
      let pace ← (Syntax.render m ++ [speed.word]).getLast? >>= readPace
      let movement ← Syntax.parse (Syntax.render m ++ [speed.word]).dropLast
      return .motion movement pace := by
  cases m with
  | mk person negative phase travel time result spatial =>
    cases negative <;> cases phase <;> cases travel <;> rfl

theorem motion_roundtrip (short : Bool) (m : Phrase) (speed : Pace) (q : Question) :
    parse (write short (.motion m speed) q) = some (.motion m speed, q) := by
  apply question_roundtrip
  have pace : readPace speed.word = some speed := by cases speed <;> rfl
  simp [Detail.words, motion_unfold, pace, Syntax.parse_render]

example : parse ["а", "ро", "мон", "сули", "сула", "эм"] = none ∧
    parse ["а", "ки", "сиу", "носу", "эм"] = none ∧
    parse ["а", "ро", "мон", "си", "эм"] = none ∧
    parse ["а", "ки", "сиу"] = none := by decide

/-- Only restore a subject after checking for an independent reading of
    the fragment. Keep the explicit version when other parsers compete. -/
def parseAddressed (active : Option Directives.Addressee) (ws : List String) :
    Option (Detail × Question) := do
  if let some reading := parse ws then return reading
  if active != some .one || !YesNoQuestions.canRestore ws ||
      (YesNoQuestions.parseAddressed active ws).isSome || (CopularQuestions.parse ws).isSome ||
      !(YesNoQuestions.parseCandidates ("а" :: ws.dropLast)).isEmpty then none
  parse ("а" :: ws)

theorem restored_question {active : Option Directives.Addressee} {ws : List String}
    {reading : Detail × Question} (missing : parse ws = none)
    (h : parseAddressed active ws = some reading) :
    active = some .one ∧ parse ("а" :: ws) = some reading := by
  simp [parseAddressed, missing] at h
  exact ⟨h.1.1.1.1.1, h.2⟩

end Laiu.DialogueDetails
