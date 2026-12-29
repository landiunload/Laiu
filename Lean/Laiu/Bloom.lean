import Laiu.Ripple

/-! Наречие, качество и три разных имени действия или его участников.
    Поиск основы идёт по уже изученным словам, до чтения новой статьи. -/
namespace Laiu.Bloom

open Everyday (Entry family wellFormed separate)
open Morphology Phonology

def entries := (Everyday.load (include_str "../../Корпус/bloom.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family

def readWord (word : String) : Option Entry :=
  if word ∈ forms then entries.find? (·.word == word) else Ripple.readWord word

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Ripple.readWord w := by simp [readWord,absent]

private def previous := Everyday.protectedWords ++ Everyday.forms ++ Practical.forms ++
  Friendly.forms ++ Company.forms ++ Moments.forms ++ Living.forms ++ Daily.forms ++
  Scenes.forms ++ Together.forms ++ Discovery.forms ++ Kindness.forms ++ Strong.forms ++
  Cozy.forms ++ Cuddly.forms ++ Nearby.forms ++ Tea.forms ++ Meadow.forms ++ Ripple.forms

#guard entries.length == 29 && forms.eraseDups.length == forms.length && productive.isEmpty
#guard entries.all fun e => e.group == "Производные" && readWord e.word == some e &&
  wellFormed e.word && withoutSoundLength e.word == e.word
#guard [3,4].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [23,6]
#guard separate forms previous
#guard [false,true].all fun loss =>
  Standard.splits (previous ++ forms) forms loss == forms.erase "мэвоум" &&
  Standard.splits (previous ++ forms) previous loss == Standard.splits previous previous loss

inductive Reading where
  | noun (a : NounAnalysis)
  | manner (adjective : String)
  deriving DecidableEq, Repr

def Reading.root : Reading → String
  | .noun a => a.root
  | .manner adj => adj

def Reading.base : Reading → String
  | .noun a => if a.number == .plural then a.form.stem else a.root
  | .manner adj => adj

def Reading.word : Reading → String
  | .noun a => a.form.word
  | .manner adj => adj ++ mannerSuffix

private def detach (w ending : String) : Option String := do
  let rev ← ending.toList.reverse.isPrefixOf? w.toList.reverse
  return String.ofList rev.reverse

private def belongs (root group : String) : Bool :=
  (Ripple.readWord root).any (·.group == group)

private def names (stem : String) (num : NounNumber) : List Reading :=
  let simple := if belongs stem "Существительные" then
    [Reading.noun ⟨stem, none, num⟩] else []
  let derived := (qualitySuffix :: verbNounSuffixes).filterMap fun suffix => do
    let root ← detach stem suffix
    guard (belongs root (if suffix == qualitySuffix then "Прилагательные" else "Глаголы"))
    return Reading.noun ⟨root, some suffix, num⟩
  simple ++ derived

private def readings (word : String) : List Reading :=
  let plural := match detach word pluralSuffix with
    | some stem => names stem .plural
    | none => []
  let adverb := match detach word mannerSuffix with
    | some root => if belongs root "Прилагательные" then [Reading.manner root] else []
    | none => []
  names word .singular ++ plural ++ adverb

/-- Допускаем ровно один разбор и проверяем обратную сборку. -/
def analyse (word : String) : Option Reading :=
  match readings word with
  | [a] => if a.word = word then some a else none
  | _ => none

theorem restore {w : String} {a : Reading} (h : analyse w = some a) :
    a.word = w ∧ readings w = [a] := by
  unfold analyse at h
  split at h
  · split at h
    · cases h
      constructor <;> assumption
    · contradiction
  · contradiction

#guard entries.all fun e => (analyse e.word).any (fun a =>
  e.base == a.base && (readWord a.base).isSome)
#guard analyse "мулому" == some (.manner "мулом")
#guard analyse "павунал" == some (.noun ⟨"павун", some qualitySuffix, .singular⟩)
#guard analyse "кутоалам" == some (.noun ⟨"куто", some qualitySuffix, .plural⟩)
#guard analyse "бибонур" == some (.noun ⟨"бибон", some agentSuffix, .singular⟩)
#guard analyse "бибонриам" == some (.noun ⟨"бибон", some stateProcessSuffix, .plural⟩)
#guard analyse "бибонумам" == some (.noun ⟨"бибон", some resultSuffix, .plural⟩)
#guard ["муломуам","муломур","бибонал","бибон урам","бибонамур","мэвоумамам"].all fun w =>
  (analyse w).isNone

end Laiu.Bloom
