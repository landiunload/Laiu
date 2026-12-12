import Laiu.EmotionalReplies

namespace Laiu.EmotionalCorrectionExperiment

open EmotionalReplies EmotionalContent Modality Syntax YesNoQuestions

/-! Experimental reader for the proposal in Laiya's dialogue-research-20 branch.
It reuses the established question and emotional-clause parsers. It does not
change the grammar or the canonical reply API. -/

private def respondentSubject : Person → Option Person
  | .speaker => some .listener
  | .listener => some .speaker
  | _ => none

private def hasTenseAdverb (action : SimpleAction) : Bool :=
  action.arguments.any fun argument =>
    match argument with
    | .temporal adverb => adverb.tense.isSome
    | _ => false

/-- Only an absent tense marker inherits from the question. Tense-bearing
    adverbs are rejected here until their interaction with contextual tense is
    decided. Other reply fields remain local. -/
def completeAction (asked reply : SimpleAction) : SimpleAction :=
  if reply.time == .implicit then
    { reply with time := asked.time }
  else reply

theorem completion_preserves_reply_content (asked reply : SimpleAction) :
    let completed := completeAction asked reply
    completed.subject = reply.subject ∧
    completed.negative = reply.negative ∧
    completed.again = reply.again ∧
    completed.phase = reply.phase ∧
    completed.verb = reply.verb ∧
    completed.continuing = reply.continuing ∧
    completed.result = reply.result ∧
    completed.arguments = reply.arguments ∧
    completed.time = (if reply.time == .implicit then asked.time else reply.time) := by
  by_cases h : reply.time == .implicit <;> simp [completeAction, h]

private def readEmotionalQuestion (words : List String) : Option SimpleAction := do
  let utterance ← YesNoQuestions.parseAddressed (some .one) words
  match utterance.predicate with
  | .emotion action => if hasTenseAdverb action then none else pure action
  | _ => none

private def subjectOmitted (words : List String) : Bool :=
  match words with
  | [] => false
  | first :: _ => (readPerson (Pronouns.normalizeWord first)).isNone

private def readReplyAction (subject : Person) (words : List String) : Option SimpleAction := do
  if !subjectOmitted words then none
  let statement ← EmotionalContent.parse (subject.word :: words)
  let .simple action := statement | none
  if !Modality.emotionalVerbs.contains action.verb.word then none
  if hasTenseAdverb action then none
  let full := action.subject.word :: action.render
  if YesNoQuestions.readPredicate full != some (.emotion action) then none
  pure action

/-- The context must contain exactly one addressed emotional question at the
    same reference time. Only binary speaker/listener subjects can be shifted.
    The omitted subject is restored first; the existing full clause parser then
    checks the reply. An answer with another subject needs its full form. -/
def recover (context : Context) (words : List String) : Option SimpleAction := do
  if !context.sameReferenceTime then none
  let [pending] := context.pending | none
  let asked ← readEmotionalQuestion pending
  let subject ← respondentSubject asked.subject
  let reply ← readReplyAction subject words
  let completed := completeAction asked reply
  let full := completed.subject.word :: completed.render
  if EmotionalContent.parse full != some (.simple completed) then none
  if YesNoQuestions.readPredicate full != some (.emotion completed) then none
  pure completed

def expand (context : Context) (words : List String) : Option (List String) :=
  (recover context words).map fun action => action.subject.word :: action.render

/-- Return a subjectless reply only when the strict reader reconstructs exactly
    the requested action. Resetting time to implicit allows the question's time
    to be omitted when it is already shared. -/
private def compactCandidate (target : SimpleAction) : List String :=
  { target with time := .implicit }.render

def compact? (context : Context) (target : SimpleAction) : Option (List String) :=
  if recover context (compactCandidate target) = some target then
    some (compactCandidate target)
  else none

theorem compact_recovers {context : Context} {target : SimpleAction} {words : List String}
    (h : compact? context target = some words) : recover context words = some target := by
  unfold compact? at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    exact ok
  · contradiction

theorem compact_saves_subject {context : Context} {target : SimpleAction} {words : List String}
    (h : compact? context target = some words) :
    words.length < (target.subject.word :: target.render).length := by
  unfold compact? at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    simp only [List.length_cons]
    have shorter : (compactCandidate target).length ≤ target.render.length := by
      cases target.time <;> simp [compactCandidate, SimpleAction.render, Time.words]
    omega
  · contradiction

/-- Apply the experimental shorthand only after the dialogue metadata confirms
    a reversed speaker/listener pair and the same reference time. -/
def correctionTurn (pending : List (Turn × List String)) (speaker : Turn)
    (reply : List String) : Option (List String) := do
  let [(question, words)] := pending | none
  if !speaker.reverses question then none
  expand ⟨[words], true⟩ reply

/-- A single entry point for the existing polarity replies plus this experiment.
    If both readers ever accept one surface form with different expansions,
    fail closed instead of choosing by precedence. -/
def answerTurn (pending : List (Turn × List String)) (speaker : Turn)
    (reply : List String) : Option (List String) :=
  match EmotionalReplies.answerTurn pending speaker reply, correctionTurn pending speaker reply with
  | some ordinary, none => some ordinary
  | none, some correction => some correction
  | some ordinary, some correction => if ordinary == correction then some ordinary else none
  | none, none => none

set_option maxRecDepth 8192
set_option maxHeartbeats 0

example : (expand ⟨[["а", "рэл", "лу", "и", "эм"]], true⟩ ["рэл", "лу", "а"]).map
    (fun words => String.intercalate " " words) = some "и рэл лу а" := by decide

example : (expand ⟨[["а", "рэл", "лу", "и", "эм"]], true⟩ ["тим", "а"]).map
    (fun words => String.intercalate " " words) = some "и тим лу а" := by decide

example : (expand ⟨[["а", "ли", "рэл", "лу", "и", "эм"]], true⟩ ["рэл"]).map
    (fun words => String.intercalate " " words) = some "и рэл лу" := by decide

example : (expand ⟨[["а", "рэл", "лу", "и", "эм"]], true⟩ ["ли", "рэл"]).map
    (fun words => String.intercalate " " words) = some "и ли рэл лу" := by decide

example : (expand ⟨[["а", "рэл", "лу", "и", "эм"]], true⟩ ["рэл", "ло"]).map
    (fun words => String.intercalate " " words) = some "и рэл ло" := by decide

example : (expand ⟨[["а", "рэл", "ло", "и", "эм"]], true⟩ ["рэл", "луви"]).map
    (fun words => String.intercalate " " words) = some "и рэл ло луви" := by decide

example : expand ⟨[["а", "рэл", "лу", "и", "эм"]], true⟩ ["рэл", "лоло"] = none := by decide

example : expand ⟨[["а", "рэл", "лу", "лоло", "эм"]], true⟩ ["рэл"] = none := by decide

example : (expand ⟨[["и", "рэл", "лу", "а", "эм"]], true⟩ ["рэл", "лу", "и"]).map
    (fun words => String.intercalate " " words) = some "а рэл лу и" := by decide

example : expand ⟨[["а", "рэл", "лу", "и", "эм"], ["а", "тим", "эм"]], true⟩
    ["рэл", "лу", "а"] = none := by decide

example : expand ⟨[["а", "рэл", "лу", "и", "эм"]], false⟩ ["рэл", "лу", "а"] = none := by decide

example : expand ⟨[["а", "ки", "эм"]], true⟩ ["рэл"] = none := by decide

def rootTimePolarityMatrix : Bool :=
  let times : List (List String × Time) :=
    [([], .implicit), (["ло"], .past), (["лэ"], .present), (["лу"], .future)]
  Modality.emotionalVerbs.all fun verb =>
    times.all fun (timeWords, expectedTime) =>
      ["и", "а"].all fun questionSubject =>
        [false, true].all fun questionNegative =>
          [false, true].all fun replyNegative =>
            let answerSubject := if questionSubject == "и" then "а" else "и"
            let questionObject := if verb == "мэу" then [] else [answerSubject]
            let question := [questionSubject] ++ (if questionNegative then ["ли"] else []) ++
              [verb] ++ timeWords ++ questionObject ++ ["эм"]
            let reply := (if replyNegative then ["ли"] else []) ++ [verb]
            match recover ⟨[question], true⟩ reply with
            | some action => action.subject.word == answerSubject && action.verb.word == verb &&
                action.time == expectedTime && action.negative == replyNegative && action.arguments.isEmpty
            | none => false

example : rootTimePolarityMatrix = true := by decide

example : correctionTurn [(⟨1, 2, 0⟩, ["а", "рэл", "лу", "и", "эм"])]
    ⟨2, 1, 0⟩ ["тим", "а"] = some ["и", "тим", "лу", "а"] := by decide

example : correctionTurn [(⟨1, 2, 0⟩, ["а", "рэл", "лу", "и", "эм"])]
    ⟨3, 1, 0⟩ ["тим", "а"] = none := by decide

example : correctionTurn [(⟨1, 2, 0⟩, ["а", "рэл", "лу", "и", "эм"])]
    ⟨2, 1, 1⟩ ["тим", "а"] = none := by decide

example : answerTurn [(⟨1, 2, 0⟩, ["а", "рэл", "лу", "и", "эм"])]
    ⟨2, 1, 0⟩ ["тим", "а"] = some ["и", "тим", "лу", "а"] := by decide

example : answerTurn [(⟨1, 2, 0⟩, ["а", "рэл", "лу", "и", "эм"])]
    ⟨2, 1, 0⟩ ["ла"] = some ["и", "рэл", "лу", "а"] := by decide

end Laiu.EmotionalCorrectionExperiment
