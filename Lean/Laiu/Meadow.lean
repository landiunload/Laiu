import Laiu.Tea

/-! Занятия и встречи. Определяем число и роль по звукам цельного имени,
    прежде чем сопоставлять разбор со словарной статьёй. -/
namespace Laiu.Meadow

open Everyday (Entry family wellFormed separate)
open Morphology Phonology

def entries := (Everyday.load (include_str "../../Корпус/meadow.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family

def readWord (word : String) : Option Entry :=
  if word ∈ forms then entries.find? (·.word == word) else Tea.readWord word

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Tea.readWord w := by simp [readWord,absent]

private def previous := Everyday.protectedWords ++ Everyday.forms ++ Practical.forms ++
  Friendly.forms ++ Company.forms ++ Moments.forms ++ Living.forms ++ Daily.forms ++
  Scenes.forms ++ Together.forms ++ Discovery.forms ++ Kindness.forms ++ Strong.forms ++
  Cozy.forms ++ Cuddly.forms ++ Nearby.forms ++ Tea.forms

#guard entries.length == 31 && forms.eraseDups.length == forms.length && productive.isEmpty
#guard entries.all fun e => e.group == "Производные" && readWord e.word == some e &&
  wellFormed e.word && withoutSoundLength e.word == e.word
#guard [3,4].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [25,6]
#guard separate forms previous
#guard [false,true].all fun loss =>
  Standard.splits (previous ++ forms) forms loss == forms &&
  Standard.splits (previous ++ forms) previous loss == Standard.splits previous previous loss

private def detach (w ending : String) : Option String := do
  let rev ← ending.toList.reverse.isPrefixOf? w.toList.reverse
  return String.ofList rev.reverse

private def readings (stem : String) (num : NounNumber) : List NounAnalysis :=
  let simple := if (Tea.readWord stem).any (·.group == "Существительные") then
    [NounAnalysis.mk stem none num] else []
  let derived := verbNounSuffixes.filterMap fun suffix => do
    let root ← detach stem suffix
    guard (root == Standard.Entry.change.word || (Tea.readWord root).any (·.group == "Глаголы"))
    return NounAnalysis.mk root (some suffix) num
  simple ++ derived

private def choose (word : String) : List NounAnalysis → Option NounAnalysis
  | [a] => if a.form.word = word then some a else none
  | _ => none

/-- Отдельно проверяем обе возможности для конечного «ам». Требуем
    ровно один разбор и проверяем обратный порядок сборки слова. -/
def analyse (word : String) : Option NounAnalysis :=
  let plural := match detach word pluralSuffix with
    | some stem => readings stem .plural
    | none => []
  choose word (readings word .singular ++ plural)

theorem restore {w : String} {a : NounAnalysis} (h : analyse w = some a) :
    a.form.word = w := by
  have sound (xs : List NounAnalysis) (hx : choose w xs = some a) : a.form.word = w := by
    unfold choose at hx
    split at hx
    · split at hx
      · cases hx
        assumption
      · contradiction
    · contradiction
  exact sound _ h

#guard entries.all fun e =>
  match analyse e.word with
  | some a =>
    let direct := if a.number == .plural then a.form.stem else a.root
    e.base == direct && (a.number != .plural || (readWord direct).isSome)
  | none => false

#guard analyse "тэлонур" == some ⟨"тэлон",some agentSuffix,.singular⟩
#guard analyse "тэлонурам" == some ⟨"тэлон",some agentSuffix,.plural⟩
#guard analyse "бибонумам" == some ⟨"бибон",some resultSuffix,.plural⟩
#guard analyse "рувэриам" == some ⟨"рувэ",some stateProcessSuffix,.plural⟩
#guard analyse "лэпури" == some ⟨"лэпу",some stateProcessSuffix,.singular⟩
#guard analyse "бавикам" == some ⟨"бавик",none,.plural⟩
#guard ["тэлон урам","тэлонамур","тэлонурамам","бавикамам"].all fun w => (analyse w).isNone

end Laiu.Meadow
