import Laiu.Cuddly

/-! О людях и делах. Восстанавливаем корень и роль до сверки
с зарегистрированным множественным числом. -/
namespace Laiu.Nearby

open Everyday (Entry family wellFormed separate)
open Morphology Phonology

def entries := (Everyday.load (include_str "../../Корпус/nearby.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family

def readWord (word : String) : Option Entry :=
  if word ∈ forms then entries.find? (·.word == word) else Cuddly.readWord word

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Cuddly.readWord w := by simp [readWord,absent]

private def previous := Everyday.protectedWords ++ Everyday.forms ++ Practical.forms ++
  Friendly.forms ++ Company.forms ++ Moments.forms ++ Living.forms ++ Daily.forms ++
  Scenes.forms ++ Together.forms ++ Discovery.forms ++ Kindness.forms ++ Strong.forms ++
  Cozy.forms ++ Cuddly.forms
private def reserved := previous ++ Everyday.earlierFamilies ++ Everyday.productive ++
  Practical.productive ++ Friendly.productive ++ Company.productive ++ Moments.productive ++
  Living.productive ++ Daily.productive ++ Scenes.productive ++ Together.productive ++
  Discovery.productive ++ Kindness.productive ++ Cozy.productive ++ Cuddly.productive

#guard entries.length == 27 && forms.eraseDups.length == forms.length
#guard entries.all fun e => readWord e.word == some e && wellFormed e.word &&
  withoutSoundLength e.word == e.word
#guard [2,3,4].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [4,4,19]
#guard separate forms previous && separate productive reserved
#guard productive.length == 28 && (productive.map withoutSoundLength).eraseDups.length == 28 &&
  productive.all wellFormed

private def plurals := entries.filter (·.group == "Производные")
#guard plurals.length == 21
#guard [false,true].all fun loss =>
  Standard.splits (previous ++ forms) forms loss == plurals.map Entry.word &&
  Standard.splits (previous ++ forms) previous loss == Standard.splits previous previous loss

-- Окончание -ам отсекается у целого слова. Существительное в единственном
-- числе уже должно быть известно. Для отглагольного имени проверяем суффикс.
private def unpack (word : String) : Option NounAnalysis := do
  let rev ← pluralSuffix.toList.reverse.isPrefixOf? word.toList.reverse
  let stem ← readWord (String.ofList rev.reverse)
  if stem.group == "Существительные" then
    return ⟨stem.word,none,.plural⟩
  guard (stem.group == "Производные")
  -- Как и в Everyday.validOrigin, две основы курса пришли из Standard.
  guard ([Standard.Entry.live.word, Standard.Entry.suppose.word].contains stem.base ||
    (readWord stem.base).any (·.group == "Глаголы"))
  let [op] := verbNounSuffixes.filter (fun s => stem.base ++ s == stem.word) | none
  return ⟨stem.base,some op,.plural⟩

/-- Морфологическая проверка только для цельного слова с заданными границами.
    Разбор возможной производной сам по себе не вводит её в словарь. -/
def parsePlural (word : String) : Option NounAnalysis :=
  match unpack word with
  | none => none
  | some a => if a.form.word = word then some a else none

theorem restore {w : String} {a : NounAnalysis} (h : parsePlural w = some a) :
    a.form.word = w := by
  unfold parsePlural at h
  split at h
  · contradiction
  · split at h
    · cases h
      assumption
    · contradiction

#guard plurals.all fun e =>
  match parsePlural e.word with
  | some a => a.form.stem == e.base && a.form.word == e.word && a.number == .plural
  | none => false
#guard parsePlural "тувэлурам" == some ⟨"тувэл",some agentSuffix,.plural⟩
#guard parsePlural "тутиумам" == some ⟨"тути",some resultSuffix,.plural⟩
#guard parsePlural "мэбариам" == some ⟨"мэба",some stateProcessSuffix,.plural⟩
#guard parsePlural "тэлонивам" == some ⟨"тэлон",some locationSuffix,.plural⟩
#guard parsePlural "тулоам" == some ⟨"туло",none,.plural⟩
#guard ["тувэл урам","тувэлур","тувэлурамам","тувэлам","ам"].all fun w =>
  (parsePlural w).isNone

end Laiu.Nearby
