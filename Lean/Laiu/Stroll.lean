import Laiu.Petal

/-! Предметы на прогулке. Уменьшение размера и ласковое обращение
    различимы, даже когда имя и предмет имеют общую основу. -/
namespace Laiu.Stroll

open Everyday (Entry family wellFormed separate)
open Morphology Phonology

def entries := (Everyday.load (include_str "../../Корпус/stroll.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family

def readWord (word : String) : Option Entry :=
  if word ∈ forms then entries.find? (·.word == word) else Petal.readWord word

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Petal.readWord w := by simp [readWord,absent]

def previous := Petal.previous ++ Petal.forms
def reserved := Petal.reserved ++ Petal.productive

#guard entries.length == 32 && entries.all fun e => e.group == "Существительные" &&
  e.base.isEmpty && readWord e.word == some e && wellFormed e.word && withoutSoundLength e.word == e.word
#guard [2,3].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [11,21]
#guard separate forms previous && separate productive reserved
#guard productive.length == 96 && (productive.map withoutSoundLength).eraseDups.length == 96 &&
  productive.all wellFormed

private def spoken := forms ++ forms.map affectionateForm
#guard [false,true].all fun loss =>
  (Standard.splits (previous ++ spoken) spoken loss).isEmpty &&
  Standard.splits (previous ++ spoken) previous loss == Standard.splits previous previous loss

def noun (w : String) : Bool :=
  nouns.contains w || (readWord w).any (·.group == "Существительные")

def callsClear (allowed : String → Bool) : Bool :=
  forms.all fun w => Tender.read allowed (affectionateForm w) == some w

#guard callsClear noun && Nest.callsClear noun
#guard forms.all noun
-- Сохраняем вопрос «лэм рипот эм?» без второго стыка «ри потэм».
#guard forms.contains "повэм" && !forms.contains "потэм"
#guard Tender.read noun "папонун" == some "папон"
#guard Tender.read noun "лубаполун" == some "лубапо"
#guard Tender.read noun "лубапоун" == none
#guard Tender.read noun "папонлун" == none
#guard !callsClear (fun w => noun w || w == "лубапол")

theorem reply {allowed : String → Bool} (clear : callsClear allowed = true)
    {name obj : String} (inSet : name ∈ forms) (known : allowed obj = true)
    (first short : Bool) :
    let r : Cuddly.Reply := ⟨name,obj,first⟩
    Cuddly.answer allowed ["эмас","а","пи","?"] (r.words short) = some r := by
  apply Cuddly.restore _ _ _ _ _ known
  exact eq_of_beq (List.all_eq_true.mp clear name inSet)

private def see := Cuddly.answer noun ["эмас","а","пи","?"]
#guard see ["папонун",",","ви","папон","."] == some ⟨"папон","папон",true⟩
#guard see ["и","пи","ви","папон",",","лубаполун","."] == some ⟨"лубапо","папон",false⟩
#guard see ["витупулун",",","ви","папон","."] == some ⟨"витупу","папон",true⟩
#guard see ["ви","папонун",",","лубаполун","."] == none
#guard see ["лубаполун","ви","папон","."] == none

end Laiu.Stroll
