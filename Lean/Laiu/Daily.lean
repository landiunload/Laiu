import Laiu.Living

/-! Близкие люди, чувства и повседневные занятия. Только явно указанные строки TSV дают
словарное чтение. Остальные производные участвуют в проверке коллизий. -/
namespace Laiu.Daily
open Everyday (Entry family wellFormed separate)
open Phonology

def entries := (Everyday.load (include_str "../../Корпус/daily.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family
private def prior := Everyday.entries ++ Practical.entries ++ Friendly.entries ++
  Company.entries ++ Moments.entries ++ Living.entries

def readWord (word : String) : Option Entry :=
  match (prior ++ entries).filter (·.word == word) with
  | [e] => some e
  | _ => none

theorem read_word_iff (w : String) (e : Entry) :
    readWord w = some e ↔ (prior ++ entries).filter (·.word == w) = [e] := by
  unfold readWord
  split <;> simp_all

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Living.readWord w := by
  have empty : entries.filter (·.word == w) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e mem
    exact fun h => absent (List.mem_map.mpr ⟨e, mem, eq_of_beq h⟩)
  unfold readWord
  rw [List.filter_append, empty, List.append_nil]
  rfl

#guard entries.length == 81
#guard (prior ++ entries).all (fun e => readWord e.word == some e)
#guard forms.all wellFormed && (forms.map withoutSoundLength).eraseDups.length == forms.length
#guard [2,3].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [49,32]
#guard forms.filter (fun w => withoutSoundLength w != w) == ["мопэрри"]
#guard readWord "мопэрри" == some ⟨"мопэрри","Производные","мопэр"⟩ && (readWord "мопэри").isNone

private def ordered : Bool := Id.run do
  -- У «мэтиум» и «тэпуам» основы из словаря точных описаний.
  let mut known := ⟨Standard.Entry.imagine.word,"Глаголы",""⟩ ::
                   ⟨Standard.Entry.manner.word,"Существительные",""⟩ :: prior
  for e in entries do
    if e.base.isEmpty then
      unless (family e).contains e.word do return false
      known := e :: known
    else
      unless known.any (fun b => b.word == e.base && b.word != e.word &&
        (family b).contains e.word) do return false
  return true

#guard ordered
private def previous := Everyday.protectedWords ++ Everyday.forms ++ Practical.forms ++
  Friendly.forms ++ Company.forms ++ Moments.forms ++ Living.forms
private def reserved := previous ++ Everyday.earlierFamilies ++ Everyday.productive ++
  Practical.productive ++ Friendly.productive ++ Company.productive ++ Moments.productive ++ Living.productive
#guard separate forms previous && separate productive reserved
#guard productive.length == 285 && (Std.HashSet.ofList productive).size == productive.length &&
  productive.all wellFormed

-- При утрате долготы проверяем, что из пары со степенью в словаре только основа.
private def adjectives := (entries.filter (·.group == "Прилагательные")).map Entry.word
#guard adjectives.length == 5
#guard (productive.map withoutSoundLength).eraseDups.length == productive.length - adjectives.length
#guard adjectives.all fun a =>
  let readings := productive.filter (fun w => withoutSoundLength w == a)
  readings == [a,Morphology.superlative a] &&
  (readings.filter (fun w => (readWord w).isSome)) == [a]

private def enlarged := previous ++ forms
private def derived := (entries.filter (·.base != "")).map Entry.word
#guard derived.length == 16
-- «ум» не является отдельным словом ни при одном режиме учёта долготы.
#guard [false,true].all fun loss =>
  Standard.splits enlarged forms loss == derived.filter (· != "мэтиум") &&
  Standard.splits enlarged previous loss == Standard.splits previous previous loss

end Laiu.Daily
