import Laiu.Friendly

/-! Общение и рассказы. Словарь состоит из строк TSV. Отдельно проверяем
место для производных, которые ещё не получили самостоятельной карточки. -/
namespace Laiu.Company
open Everyday (Entry family wellFormed separate)
open Phonology

def entries := (Everyday.load (include_str "../../Корпус/company.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family
private def prior := Everyday.entries ++ Practical.entries ++ Friendly.entries

def readWord (word : String) : Option Entry :=
  match (prior ++ entries).filter (·.word == word) with
  | [e] => some e
  | _ => none

theorem read_word_iff (w : String) (e : Entry) :
    readWord w = some e ↔ (prior ++ entries).filter (·.word == w) = [e] := by
  unfold readWord
  split <;> simp_all

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Friendly.readWord w := by
  have empty : entries.filter (·.word == w) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e mem
    exact fun h => absent (List.mem_map.mpr ⟨e, mem, eq_of_beq h⟩)
  unfold readWord
  rw [List.filter_append, empty, List.append_nil]
  rfl

#guard entries.length == 57 && (entries.filter (·.base != "")).length == 10
#guard (prior ++ entries).all (fun e => readWord e.word == some e)
#guard forms.all fun w => wellFormed w && withoutSoundLength w == w
#guard [2,3].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [30,27]

private def ordered : Bool := Id.run do
  let mut known := prior
  for e in entries do
    if e.base.isEmpty then
      unless (family e).contains e.word do return false
      known := e :: known
    else
      unless known.any (fun b => b.word == e.base && b.word != e.word &&
        (family b).contains e.word) do return false
  return true

#guard ordered
private def previous := Everyday.protectedWords ++ Everyday.forms ++ Practical.forms ++ Friendly.forms
private def reserved := previous ++ Everyday.earlierFamilies ++ Everyday.productive ++
  Practical.productive ++ Friendly.productive
#guard separate forms previous && separate productive reserved
#guard productive.length == 205 && (Std.HashSet.ofList productive).size == productive.length &&
  productive.all wellFormed

-- После утраты долготы у четырёх основ на «у» совпадает также наречие.
private def adjectives := (entries.filter (·.group == "Прилагательные")).map Entry.word
private def endingU := adjectives.filter (·.endsWith "у")
#guard endingU == ["лату","путэву","бэрипу","нисэку"]
#guard (productive.map withoutSoundLength).eraseDups.length ==
  productive.length - adjectives.length - endingU.length
#guard adjectives.length == 10 && adjectives.all fun a =>
  let readings := productive.filter (fun w => withoutSoundLength w == a)
  readings == (if endingU.contains a then [a,a ++ "у",Morphology.superlative a]
               else [a,Morphology.superlative a]) &&
  (readings.filter (fun w => (readWord w).isSome)) == [a]

private def enlarged := previous ++ forms
private def derived := (entries.filter (·.base != "")).map Entry.word
#guard Standard.splits enlarged forms false == derived.erase "бипунум"
#guard Standard.splits enlarged forms true == derived
#guard [false,true].all fun loss =>
  Standard.splits enlarged previous loss == Standard.splits previous previous loss

example : withoutSoundLength (String.join ["бипун","нум"]) = "бипунум" ∧
    String.join ["бипун","нум"] ≠ "бипунум" := by decide

end Laiu.Company
