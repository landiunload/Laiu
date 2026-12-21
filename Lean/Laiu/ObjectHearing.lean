import Lean.Data.Json
import Laiu.QuestionSpeech
import Laiu.EmotionalContent

/-! SOUND-01 and LAB31-01. The focus positions belong to the separate
    pass-42 experiment. Check the underlying neutral question with its
    ordinary parser, without licensing a focus construction by projection. -/
namespace Laiu.ObjectHearing

abbrev Words := List String

def heard (ws : Words) := Phonology.withoutSoundLength (String.join ws)

/-- Even after *any* preceding pause, the rest of the two signals
    can coincide. A pause after э is possible only for the longer form. -/
theorem shadow (part : String) :
    Phonology.withoutSoundLength (part ++ "э" ++ "эм") =
    Phonology.withoutSoundLength (part ++ "эм") := by
  have one : String.singleton 'э' = "э" := by decide
  have endWord : "э" ++ "м" = "эм" := by decide
  simpa only [String.append_assoc,one,endWord] using Phonology.duplicate_initial part 'э' "м"

def competitors (x y : Words) : Bool := Id.run do
  let some a := QuestionSpeech.read x | return false
  let some b := QuestionSpeech.read y | return false
  return a != b && heard x == heard y

theorem distinct {x y : Words} (ok : competitors x y = true) :
    ∃ a b, QuestionSpeech.read x = some a ∧ QuestionSpeech.read y = some b ∧
      a ≠ b ∧ heard x = heard y := by
  simp only [competitors, Id.run] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  change (_ && _) = true at ok
  simp_all

example :
    competitors ["и","би","са","эм"] ["и","бис","а","эм"] ∧
    competitors ["и","бис","ас","а","эм"] ["и","бис","ас","са","эм"] ∧
    competitors ["и","тим","эм"] ["и","тим","э","эм"] ∧
    competitors ["и","тим","лэ","эм"] ["и","тим","лэ","э","эм"] ∧
    competitors ["и","бис","а","эм"] ["и","бис","са","эм"] ∧
    !competitors ["и","бис","а","эм"] ["и","бис","ас","а","эм"] ∧
    !competitors ["и","рис","а","эм"] ["и","рис","са","эм"] := by native_decide

-- The two entry points implement different fragments, including with an
-- explicitly supplied subject. Do not recover a missing object by guessing.
example : (QuestionSpeech.read ["бис","эм"]).isNone ∧
    (QuestionSpeech.read ["а","бис","эм"]).isNone ∧
    (QuestionSpeech.read ["бис","и","эм"]).isSome ∧
    (QuestionSpeech.read ["бис","э","эм"]).isSome ∧
    heard ["бис","эм"] = heard ["бис","э","эм"] ∧
    (QuestionSpeech.read ["а","бис","э","эм"]).isSome ∧
    heard ["а","бис","эм"] = heard ["а","бис","э","эм"] ∧
    (EmotionalContent.parseUtterance ["а","бис","эм"]).isSome ∧
    (QuestionSpeech.read ["у","бис","у","эм"]).isSome ∧
    (QuestionSpeech.read ["и","бис","и","эм"]).isNone := by native_decide

-- Read only the published axes, never the counts or the assignment.
private def fixture := include_str "../../checks/laiya_pass42.mjs"

private def axis (name : String) : Option Words := do
  let [_,tail] := fixture.splitOn ("const " ++ name ++ "=") | none
  let raw ← (tail.splitOn ";").head?
  let j ← (Lean.Json.parse raw).toOption
  (Lean.fromJson? j).toOption

/-- Hypothesis used by the independent sound search, checked for every
    spelling against QuestionSpeech.read. Repeated third persons are possible. -/
private def hypothesis (p v o : String) :=
  Binding.independent p o &&
  (Modality.emotionalVerbs.contains v ||
    ((Voice.readVerb v).isSome && !o.isEmpty && !o.contains ' '))

def check : Except String (Nat × Nat × Nat) := do
  let some actors := axis "persons" | throw "persons"
  let some objects := axis "objects" | throw "objects"
  let some verbs := axis "verbs" | throw "verbs"
  let mut checked := 0
  let mut allowed := 0
  let mut withScope := 0
  for p in actors do
    for v in verbs do
      for t in [[], ["ло"],["лэ"],["лу"]] do
        for neg in [[],["ли"]] do
          let head := [p] ++ neg ++ [v] ++ t
          for obj in objects do
            let tail := (if obj.isEmpty then [] else obj.splitOn " ") ++ ["эм"]
            let raw := QuestionSpeech.read (head ++ tail)
            if raw.isSome != hypothesis p v obj then
              throw s!"unsupported hypothesis {head ++ tail} {repr raw}"
            if !obj.isEmpty then
              let marked := QuestionSpeech.read (head ++ ["ас"] ++ tail)
              if raw != marked then throw s!"marker changes reading {head ++ tail}"
            checked := checked + 1
            if raw.isSome then
              allowed := allowed + 1
              withScope := withScope + (if obj.isEmpty then 3 else 4)
  return (checked,allowed,withScope)

example : check.toOption = some (73008,53400,213080) := by native_decide

end Laiu.ObjectHearing
