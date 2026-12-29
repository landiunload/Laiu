import Laiu.Nest

/-! Вкус, цвет и ощущение. Защищаем основы и производные. При утрате долготы не угадываем степень. -/
namespace Laiu.Petal

open Everyday (Entry family wellFormed separate)
open Morphology Phonology

def entries := (Everyday.load (include_str "../../Корпус/petal.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family

def readWord (word : String) : Option Entry :=
  if word ∈ forms then entries.find? (·.word == word) else Nest.readWord word

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Nest.readWord w := by simp [readWord,absent]

def previous := Nest.previous ++ Nest.forms
def reserved := Nest.reserved ++ Nest.productive

#guard entries.length == 28 && entries.all fun e => e.group == "Прилагательные" &&
  e.base.isEmpty && readWord e.word == some e && wellFormed e.word && withoutSoundLength e.word == e.word
#guard [2,3].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [5,23]
#guard separate forms previous && separate productive reserved
#guard productive.length == 140 && productive.all wellFormed && productive.eraseDups.length == 140
#guard [false,true].all fun loss =>
  (Standard.splits (previous ++ forms) forms loss).isEmpty &&
  Standard.splits (previous ++ forms) previous loss == Standard.splits previous previous loss

-- «Момос» и «моомос» остаются двумя чтениями при ненадёжной долготе.
def candidates (heard : String) : List String :=
  productive.filter fun w => withoutSoundLength w == withoutSoundLength heard

#guard forms.all fun w => candidates w == [w,superlative w]
#guard (productive.map withoutSoundLength).eraseDups.length == 112
#guard candidates "момос" == ["момос","моомос"] && candidates "момосу" == ["момосу"]

-- Соседство «бипуви» портило границу «би пувил».
#guard forms.contains "нипуни" && forms.contains "бипуби" &&
  !forms.contains "бипуви" && !forms.contains "мимос"

end Laiu.Petal
