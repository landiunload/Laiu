import Laiu.NumberWords
import Laiu.Phonology

/- Локальная числовая проба. Вход — слова без подсказки о числе и длине его записи.
   Маркеры строк выбирают проверяемую схему. Они не входят в язык. -/
namespace NumberEdges

open Laiu

theorem one_ten_before_m (tail : String) :
    Phonology.withoutSoundLength (String.join (NumberWords.spell 10) ++ "м" ++ tail) =
    Phonology.withoutSoundLength (String.join (NumberWords.spell 1) ++ "м" ++ tail) := by
  have ten : String.join (NumberWords.spell 10) = "кати" ++ String.singleton 'м' := by
    rw [NumberWords.spell, Numbers.encode, Numbers.encodeLowFirst]
    decide
  have one : String.join (NumberWords.spell 1) = "кати" := by
    rw [NumberWords.spell, Numbers.encode, Numbers.encodeLowFirst]
    decide
  have onset : "м" = String.singleton 'м' := by decide
  rw [ten, one, onset]
  exact Phonology.duplicate_initial "кати" 'м' tail

/-- Перебор всех границ внутри заданного диапазона. Одно число занимает до двух слов. -/
def counted (words : List String) : Option (Nat × Morphology.NounPhrase) := do
  let choices := [1, 2].filterMap fun k => do
    let n ← NumberWords.parse (words.take k)
    guard (1 ≤ n && n ≤ 99)
    let group ← Morphology.readNounPhrase (words.drop k)
    guard (group.noun.number == .singular && group.adjectives.length ≤ 1 &&
      group.adjectives.all (fun a => a.degree.isNone))
    guard (NumberWords.spell n ++ group.words == words)
    return (n, group)
  let [reading] := choices | none
  return reading

-- Предел выборки. Обе степени разбираются, а потеря долготы внутри
-- прилагательного сохраняет совпадение при любых границах слов.
#guard (Morphology.readNounPhrase ["ва", "ти"]).isSome
#guard (Morphology.readNounPhrase ["ваа", "ти"]).isSome
#guard Phonology.withoutSoundLength "кати|ва|ти" ==
       Phonology.withoutSoundLength "кати|ваа|ти"

/-- Схема пробы PUD с явными минутами. Обе единицы считаются заданными. -/
def clock (hourWord : String) (words : List String) : Option (Nat × Nat) := do
  let [hs, ms] := words.splitOn hourWord | none
  let [minutes, []] := ms.splitOn "тилис" | none
  let h ← NumberWords.parse hs
  let m ← NumberWords.parse minutes
  guard (h < 24 && m < 60)
  return (h, m)

def inspect (row : List String) : Option String := do
  let mode :: words := row | none
  let key := Phonology.withoutSoundLength (String.join words)
  if mode == "edge" then
    let tail ← words.getLast?
    let n ← NumberWords.parse words.dropLast
    guard (1 ≤ n && n ≤ 99)
    return s!"{n}\t{tail}\t{key}"
  if mode == "q" then
    let (n, group) ← counted words
    let adj := (group.adjectives.head?.map (·.adjective)).getD "-"
    return s!"{n}\t{adj}\t{group.noun.stem}\t{key}"
  guard (mode == "h" || mode == "control")
  let (h, m) ← clock (if mode == "h" then "томис" else "торик") words
  return s!"{h}\t{m}\t{key}"

end NumberEdges

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    IO.println ((NumberEdges.inspect (row.trimAscii.toString.splitOn " ")).getD "reject")
