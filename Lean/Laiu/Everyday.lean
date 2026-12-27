import Laiu.Standard

/-! Словарь читается из того же файла, что и Атлас. Проверяем одиночное
слово с явными границами. Продуктивные формы резервируем для проверки
коллизий, сами по себе они не расширяют список разобранных слов. -/
namespace Laiu.Everyday

open Morphology Phonology

structure Entry where
  word : String
  group : String
  base : String
  deriving DecidableEq, Repr

private def load (tsv : String) : Option (List Entry) := do
  let "form\tgroup\tru\ten\tbase" :: rows :=
    tsv.crlfToLf.trimAsciiEnd.toString.splitOn "\n" | none
  rows.mapM fun row => do
    let [word,group,ru,en,base] := row.splitOn "\t" | none
    guard (!ru.isEmpty && !en.isEmpty && !base.isEmpty)
    guard ((group == "Производные") == (base != "—"))
    return ⟨word,group,if base == "—" then "" else base⟩

def entries := (load (include_str "../../Корпус/everyday.tsv")).getD []
def forms := entries.map Entry.word

/-- При нескольких допустимых чтениях не выбираем первое. -/
def readWord (word : String) : Option Entry :=
  match entries.filter (·.word == word) with
  | [e] => some e
  | _ => none

theorem read_word_iff (w : String) (e : Entry) :
    readWord w = some e ↔ entries.filter (·.word == w) = [e] := by
  unfold readWord
  split <;> simp_all

theorem read_word_sound {w : String} {e : Entry} (h : readWord w = some e) :
    e ∈ entries ∧ e.word = w := by
  have mem : e ∈ entries.filter (·.word == w) := by
    rw [(read_word_iff w e).mp h]
    simp
  simpa using List.mem_filter.mp mem

private def wellFormed (w : String) : Bool :=
  hasSyllableShape w && fitsRepeatMarks w && (unwantedResemblance [w]).isNone

#guard entries.length == 100 && entries.all fun e =>
  wellFormed e.word && readWord e.word == some e && withoutSoundLength e.word == e.word
#guard (forms.filter (fun w => vowelBeats w == 2)).length == 88 &&
  (forms.filter (fun w => vowelBeats w == 3)).length == 12

private def nounFamily (n : String) := [n, n ++ pluralSuffix, affectionateForm n]

private def family (e : Entry) : List String :=
  let w := e.word
  match e.group with
  | "Существительные" => nounFamily w
  | "Глаголы" => CompoundExperiment.verbFamily w
  | "Прилагательные" =>
    [w, w ++ qualitySuffix, w ++ qualitySuffix ++ pluralSuffix, w ++ mannerSuffix, superlative w]
  | "Производные" => []
  | "Предлоги" | "Другие наречия" | "Частицы" => [w]
  | _ => []

def productive := entries.flatMap family

/-- Для производного нужна именно указанная основа. Две основы
встречались в точных описаниях до расширения словаря. -/
private def validOrigin (e : Entry) : Bool :=
  if e.base.isEmpty then (family e).contains e.word
  else
    let roots := entries ++ [⟨Standard.Entry.live.word,"Глаголы",""⟩,
                              ⟨Standard.Entry.suppose.word,"Глаголы",""⟩]
    roots.any fun b => e.base == b.word && e.word != b.word && (family b).contains e.word

#guard entries.all validOrigin
#guard (entries.filter (·.base != "")).length == 6
#guard productive.length == 540 && productive.all wellFormed &&
  (Std.HashSet.ofList productive).size == productive.length

private def protectedWords := Morphology.reservedForms ++ Standard.forms ++
  Standard.localNames ++ ["вэну","нонки","рунки","мав","ирман","сул"]

private def earlierFamilies := DialogueTrial.proposed ++
  [Standard.Entry.personState, .manner, .event].flatMap (nounFamily ·.word) ++
  [Standard.Entry.danger, .live, .change, .keep, .suppose, .imagine].flatMap
    (CompoundExperiment.verbFamily ·.word)

private def separate (newWords oldWords : List String) : Bool :=
  let occupied := Std.HashSet.ofList (oldWords.map withoutSoundLength)
  newWords.all fun word => !occupied.contains (withoutSoundLength word)

-- Различимость после удаления долготы также исключает точное совпадение.
#guard separate forms protectedWords
#guard separate productive (protectedWords ++ earlierFamilies)

-- В продуктивной семье прилагательного пропадает превосходная степень.
-- У «току» теряется и последняя доля наречия, образованного с помощью -у.
private def reduced := productive.map withoutSoundLength
private def adjectivesHere := (entries.filter (·.group == "Прилагательные")).map Entry.word
#guard reduced.eraseDups.length == productive.length - 9
#guard adjectivesHere.length == 8 && adjectivesHere.all fun a =>
  (productive.filter (fun w => withoutSoundLength w == a)) ==
    (if a == "току" then [a,"токуу",superlative a] else [a,superlative a])

example : withoutSoundLength "токуу" = withoutSoundLength "тооку" ∧
    withoutSoundLength "токуу" = "току" ∧ "токуу" ≠ "тооку" := by decide

-- Возможные разрезы звуковой цепочки. Допустимость получившихся
-- последовательностей в конкретной фразе проверяется отдельно.
private def enlarged := protectedWords ++ forms
#guard Standard.splits enlarged forms false ==
  ["тумо","токума","туми","мэсо","вэрири","киранри","тумоам","бэпорам","тэнусум"]
#guard Standard.splits enlarged forms true ==
  ["тумо","токума","лирэ","моту","туми","кавэ","мэсо","лувэ","морэ",
   "вэрири","киранри","тумоам","бэпорам","тэнусум"]
#guard [false,true].all fun loss =>
  Standard.splits enlarged protectedWords loss == Standard.splits protectedWords protectedWords loss

example : "тумоам" = String.join ["тум","о","ам"] ∧
    "тумоам" = String.join ["тумо","ам"] ∧ "тумо" = Standard.Entry.day.word ++ "о" := by decide

end Laiu.Everyday
