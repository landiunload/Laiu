import Laiu.Together

/-! Самочувствие, материалы, занятия и наблюдения. Только явно указанные строки TSV дают
словарное чтение. Остальные производные участвуют в проверке коллизий. -/
namespace Laiu.Discovery
open Everyday (Entry family wellFormed separate)
open Phonology

def entries := (Everyday.load (include_str "../../Корпус/discovery.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family
private def prior := Everyday.entries ++ Practical.entries ++ Friendly.entries ++
  Company.entries ++ Moments.entries ++ Living.entries ++ Daily.entries ++ Scenes.entries ++ Together.entries

def readWord (word : String) : Option Entry :=
  match (prior ++ entries).filter (·.word == word) with
  | [e] => some e
  | _ => none

theorem read_word_iff (w : String) (e : Entry) :
    readWord w = some e ↔ (prior ++ entries).filter (·.word == w) = [e] := by
  unfold readWord
  split <;> simp_all

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Together.readWord w := by
  have empty : entries.filter (·.word == w) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e mem
    exact fun h => absent (List.mem_map.mpr ⟨e, mem, eq_of_beq h⟩)
  unfold readWord
  rw [List.filter_append, empty, List.append_nil]
  rfl

#guard entries.length == 100
#guard (prior ++ entries).all (fun e => readWord e.word == some e)
#guard forms.all wellFormed && (forms.map withoutSoundLength).eraseDups.length == forms.length
#guard [2,3,4].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [50,43,7]
#guard forms.all fun w => withoutSoundLength w == w
#guard readWord "рэконури" == some ⟨"рэконури","Производные","рэкону"⟩
#guard readWord "сипобиам" == some ⟨"сипобиам","Производные","сипоби"⟩
#guard (readWord "сипобилун").isNone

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
private def previous := Everyday.protectedWords ++ Everyday.forms ++ Practical.forms ++
  Friendly.forms ++ Company.forms ++ Moments.forms ++ Living.forms ++ Daily.forms ++ Scenes.forms ++ Together.forms
private def reserved := previous ++ Everyday.earlierFamilies ++ Everyday.productive ++
  Practical.productive ++ Friendly.productive ++ Company.productive ++ Moments.productive ++
  Living.productive ++ Daily.productive ++ Scenes.productive ++ Together.productive
#guard separate forms previous && separate productive reserved
#guard productive.length == 359 && (Std.HashSet.ofList productive).size == productive.length &&
  productive.all wellFormed

-- При утрате долготы проверяем, что из пары со степенью в словаре только основа.
private def adjectives := (entries.filter (·.group == "Прилагательные")).map Entry.word
#guard adjectives.length == 10 && adjectives.filter (·.endsWith "у") == ["босу"]
#guard (productive.map withoutSoundLength).eraseDups.length == productive.length - adjectives.length - 1
#guard adjectives.all fun a =>
  let readings := productive.filter (fun w => withoutSoundLength w == a)
  readings == (if a.endsWith "у" then [a,a ++ "у",Morphology.superlative a]
               else [a,Morphology.superlative a]) &&
  (readings.filter (fun w => (readWord w).isSome)) == [a]

private def enlarged := previous ++ forms
private def derived := (entries.filter (·.base != "")).map Entry.word
#guard derived.length == 27
-- Для новых основ разрезов нет. Только производные допускают разбиение.
#guard [false,true].all fun loss =>
  Standard.splits enlarged forms loss == derived &&
  Standard.splits enlarged previous loss == Standard.splits previous previous loss

end Laiu.Discovery
