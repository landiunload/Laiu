import Laiu.EmotionalContent
import Laiu.PolarityAnswers

/-! Exact finite witnesses using the actual token parsers. The punctuation
    separates a short answer from its clause, as in the browser fragment.
    Checking these tokens does not infer a listener's intended meaning. -/
open Laiu EmotionalContent

private def fields : Option EmotionalContent.Utterance → Option (List String × List (List String))
  | some (.assertion (.simple action)) =>
      some ([action.subject.word, action.verb.word], action.arguments.map Modality.Argument.words)
  | _ => none

private def core := EmotionalContent.parseFinishedUtterance

example : PolarityAnswers.readAnswer ["ла"] = some .confirm ∧
    PolarityAnswers.readAnswer ["ли"] = some .deny := by decide

example : fields (core ["и", "бис", "а"]) = some (["и", "бис"], [["а"]]) ∧
    fields (core ["и", "би", "са"]) = some (["и", "би"], [["са"]]) := by decide

example : fields (core ["и", "нэм", "ил"]) = some (["и", "нэм"], [["ил"]]) ∧
    fields (core ["инэ", "мил"]) = some (["инэ", "мил"], []) := by decide

example : core ["и", "бис", "а"] ≠ core ["и", "би", "са"] ∧
    core ["и", "нэм", "ил"] ≠ core ["инэ", "мил"] := by decide

private def timing := TemporalAdverbs.parse
private def questioned := PolarityAnswers.readQuestionedAction []

-- Actual temporal parser ignores the initial/final placement of the three
-- moments in these concrete sentences; the separate answer-context parser
-- also retains the same question about an action.
example : (timing ["а", "ки", "лэлэ", "эм"]).isSome = true ∧
    timing ["а", "ки", "лэлэ", "эм"] = timing ["лэлэ", "а", "ки", "эм"] ∧
    (questioned ["а", "ки", "лэлэ", "эм"]).isSome = true ∧
    questioned ["а", "ки", "лэлэ", "эм"] = questioned ["лэлэ", "а", "ки", "эм"] := by decide

example : (timing ["у", "ки", "лулу", "эм"]).isSome = true ∧
    timing ["у", "ки", "лулу", "эм"] = timing ["лулу", "у", "ки", "эм"] ∧
    (questioned ["у", "ки", "лулу", "эм"]).isSome = true ∧
    questioned ["у", "ки", "лулу", "эм"] = questioned ["лулу", "у", "ки", "эм"] := by decide

example : (timing ["о", "ки", "лоло", "эм"]).isSome = true ∧
    timing ["о", "ки", "лоло", "эм"] = timing ["лоло", "о", "ки", "эм"] ∧
    (questioned ["о", "ки", "лоло", "эм"]).isSome = true ∧
    questioned ["о", "ки", "лоло", "эм"] = questioned ["лоло", "о", "ки", "эм"] := by decide

-- The obvious internally split alternatives are not temporal adverbs in
-- these two parsers. This is not a rejection in the entire language.
example : timing ["а", "ки", "лэ", "лэ", "эм"] = none ∧
    timing ["лэ", "лэ", "а", "ки", "эм"] = none ∧
    timing ["у", "ки", "лу", "лу", "эм"] = none ∧
    timing ["лу", "лу", "у", "ки", "эм"] = none ∧
    timing ["о", "ки", "ло", "ло", "эм"] = none ∧
    timing ["ло", "ло", "о", "ки", "эм"] = none := by decide

-- Complete 25-path lexical enumeration in the six existing preferences.
private def temporalPaths : List (List String) :=
  [["а", "ки", "лэ", "лэ", "эм"],
   ["а", "ки", "лэлэ", "эм"],
   ["лэ", "лэ", "а", "ки", "эм"],
   ["лэлэ", "а", "ки", "эм"],
   ["у", "ки", "лу", "лу", "эм"],
   ["у", "ки", "лулу", "эм"],
   ["уки", "лу", "лу", "эм"],
   ["уки", "лулу", "эм"],
   ["укил", "у", "лу", "эм"],
   ["укил", "ул", "у", "эм"],
   ["укил", "улу", "эм"],
   ["лу", "лу", "у", "ки", "эм"],
   ["лу", "лу", "уки", "эм"],
   ["лулу", "у", "ки", "эм"],
   ["лулу", "уки", "эм"],
   ["о", "ки", "ло", "ло", "эм"],
   ["о", "ки", "лоло", "эм"],
   ["оки", "ло", "ло", "эм"],
   ["оки", "лоло", "эм"],
   ["окил", "о", "ло", "эм"],
   ["окил", "ол", "о", "эм"],
   ["ло", "ло", "о", "ки", "эм"],
   ["ло", "ло", "оки", "эм"],
   ["лоло", "о", "ки", "эм"],
   ["лоло", "оки", "эм"]]
private def originalTemporalPaths : List (List String) :=
  [["а", "ки", "лэлэ", "эм"],
   ["лэлэ", "а", "ки", "эм"],
   ["у", "ки", "лулу", "эм"],
   ["лулу", "у", "ки", "эм"],
   ["о", "ки", "лоло", "эм"],
   ["лоло", "о", "ки", "эм"]]

example : temporalPaths.filter (fun words => (timing words).isSome) = originalTemporalPaths := by decide
example : temporalPaths.filter (fun words => (questioned words).isSome) = originalTemporalPaths := by decide
