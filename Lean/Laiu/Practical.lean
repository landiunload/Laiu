import Laiu.Everyday

/-! Вторая сотня. Чтение объединяет две словарные подборки с сохранением
границ. Формы в продуктивных семьях не получают самостоятельного чтения
без отдельной записи. -/
namespace Laiu.Practical

open Everyday (Entry family wellFormed separate)
open Phonology

def entries := (Everyday.load (include_str "../../Корпус/practical.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family

/-- При совпадении двух записей не выбираем одну по порядку включения. -/
def readWord (word : String) : Option Entry :=
  match (Everyday.entries ++ entries).filter (·.word == word) with
  | [e] => some e
  | _ => none

theorem read_word_iff (w : String) (e : Entry) :
    readWord w = some e ↔ (Everyday.entries ++ entries).filter (·.word == w) = [e] := by
  unfold readWord
  split <;> simp_all

/-- Для любого слова вне добавления прежний ответ сохраняется, включая отказ. -/
theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Everyday.readWord w := by
  have empty : entries.filter (·.word == w) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e mem
    exact fun h => absent (List.mem_map.mpr ⟨e, mem, eq_of_beq h⟩)
  simp only [readWord, List.filter_append, empty, List.append_nil, Everyday.readWord]
  split <;> simp_all

#guard entries.length == 100 && (entries.filter (·.base != "")).length == 16
#guard (Everyday.entries ++ entries).all (fun e => readWord e.word == some e)
#guard forms.all wellFormed && (forms.map withoutSoundLength).eraseDups.length == forms.length
-- Две доли на стыке «тува» и -ам. Укороченное написание не принимается.
#guard forms.filter (fun w => withoutSoundLength w != w) == ["туваам"]
#guard (readWord "тувам").isNone
#guard (forms.filter (fun w => vowelBeats w == 2)).length == 79 &&
  (forms.filter (fun w => vowelBeats w == 3)).length == 21

/-- Слово «рувэри» опирается на «рувэ» из точных описаний.
Проверяем основы в порядке введения, до предъявления производного. -/
private def checkOrigins : Bool := Id.run do
  let mut known := (⟨Standard.Entry.change.word, "Глаголы", ""⟩ : Entry) :: Everyday.entries
  for e in entries do
    if e.base.isEmpty then
      unless (family e).contains e.word do return false
      known := e :: known
    else
      unless known.any (fun b => b.word == e.base && b.word != e.word &&
        (family b).contains e.word) do return false
  return true

#guard checkOrigins
private def previous := Everyday.protectedWords ++ Everyday.forms
private def reserved := previous ++ Everyday.earlierFamilies ++ Everyday.productive
#guard separate forms previous && separate productive reserved
#guard productive.length == 462 && (Std.HashSet.ofList productive).size == productive.length &&
  productive.all wellFormed

-- При снятии долготы только прилагательные теряют противопоставление
-- превосходной степени. Сами девять превосходных форм не входят в сотню.
private def reduced := productive.map withoutSoundLength
private def adjectives := (entries.filter (·.group == "Прилагательные")).map Entry.word
#guard reduced.eraseDups.length == productive.length - 9
#guard adjectives.length == 9 && adjectives.all fun a =>
  (productive.filter (fun w => withoutSoundLength w == a)) == [a, Morphology.superlative a] &&
  (readWord (Morphology.superlative a)).isNone

-- Здесь разрез означает только совпадение цепочки звуков.
-- Для «вэмаур» и «вэма ур» контекст различает врача и объект лечения.
private def enlarged := previous ++ forms
private def splitForms := ["вэварам","мабанал","вэмаур","тувэлри","тисэку","мэпонам",
  "кипосам","туваам","вуконри","кэнанри","рувэри","нэкусам"]
#guard Standard.splits enlarged forms false == splitForms
#guard Standard.splits enlarged forms true == ["комэ","савэ","варэ","лурэ"] ++ splitForms
#guard [false,true].all fun loss =>
  Standard.splits enlarged previous loss == Standard.splits previous previous loss

example : "вэмаур" = String.join ["вэма","ур"] ∧
    "рувэри" = String.join ["рувэ","ри"] ∧ "рувэри" = String.join ["ру","вэри"] := by decide

end Laiu.Practical
