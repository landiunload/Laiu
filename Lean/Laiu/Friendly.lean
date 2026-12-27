import Laiu.Practical

/-! Близкие, дом, прогулка и музыка. В словаре только явно записанные
формы. Учитываем продуктивные семьи при проверке занятых звучаний. -/
namespace Laiu.Friendly
open Everyday (Entry family wellFormed separate)
open Phonology

def entries := (Everyday.load (include_str "../../Корпус/friendly.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family
private def prior := Everyday.entries ++ Practical.entries

def readWord (word : String) : Option Entry :=
  match (prior ++ entries).filter (·.word == word) with
  | [e] => some e
  | _ => none

theorem read_word_iff (w : String) (e : Entry) :
    readWord w = some e ↔ (prior ++ entries).filter (·.word == w) = [e] := by
  unfold readWord
  split <;> simp_all

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Practical.readWord w := by
  have empty : entries.filter (·.word == w) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e mem
    exact fun h => absent (List.mem_map.mpr ⟨e, mem, eq_of_beq h⟩)
  simp only [readWord, List.filter_append, empty, List.append_nil, prior, Practical.readWord]
  split <;> simp_all

#guard entries.length == 63 && (entries.filter (·.base != "")).length == 8
#guard (prior ++ entries).all (fun e => readWord e.word == some e)
#guard forms.all wellFormed && (forms.map withoutSoundLength).eraseDups.length == forms.length
#guard [1,2,3].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [2,45,16]

-- В «мэпуум» и «бакэрри» долгота на стыке морфем сохраняется.
#guard forms.filter (fun w => withoutSoundLength w != w) == ["мэпуум","бакэрри"]
#guard (readWord "мэпум").isNone && (readWord "бакэри").isNone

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
private def previous := Everyday.protectedWords ++ Everyday.forms ++ Practical.forms
private def reserved := previous ++ Everyday.earlierFamilies ++ Everyday.productive ++ Practical.productive
#guard separate forms previous && separate productive reserved
#guard productive.length == 231 && (Std.HashSet.ofList productive).size == productive.length &&
  productive.all wellFormed

private def reduced := productive.map withoutSoundLength
private def adjectives := (entries.filter (·.group == "Прилагательные")).map Entry.word
#guard reduced.eraseDups.length == productive.length - adjectives.length
#guard adjectives.length == 10 && adjectives.all fun a =>
  (productive.filter (fun w => withoutSoundLength w == a)) == [a, Morphology.superlative a] &&
  (readWord (Morphology.superlative a)).isNone

-- Все точные разрезы совпадают с морфемными швами производных.
-- После снятия долготы добавляются «нувэ» / «ну ув э» и «вавэ» / «ва авэ».
private def enlarged := previous ++ forms
private def splitForms := ["биросур","биросри","мэбари","бакэрри","биромам","тасонам","тулэам"]
#guard Standard.splits enlarged forms false == splitForms
#guard Standard.splits enlarged forms true == ["нувэ","вавэ"] ++ splitForms
#guard [false,true].all fun loss =>
  Standard.splits enlarged previous loss == Standard.splits previous previous loss

example : withoutSoundLength (String.join ["ну","ув","э"]) = "нувэ" ∧
    String.join ["ну","ув","э"] ≠ "нувэ" := by decide

end Laiu.Friendly
