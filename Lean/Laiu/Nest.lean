import Laiu.Mochi

/-! Дом, игры и питомцы. Проверяем, кому адресована ласка,
    что видит говорящий и в каком порядке они названы. -/
namespace Laiu.Nest

open Everyday (Entry family wellFormed separate)
open Morphology Phonology

def entries := (Everyday.load (include_str "../../Корпус/nest.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family

def readWord (word : String) : Option Entry :=
  if word ∈ forms then entries.find? (·.word == word) else Mochi.readWord word

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Mochi.readWord w := by simp [readWord,absent]

def previous := Everyday.protectedWords ++ Everyday.forms ++ Practical.forms ++
  Friendly.forms ++ Company.forms ++ Moments.forms ++ Living.forms ++ Daily.forms ++
  Scenes.forms ++ Together.forms ++ Discovery.forms ++ Kindness.forms ++ Strong.forms ++
  Cozy.forms ++ Cuddly.forms ++ Nearby.forms ++ Tea.forms ++ Meadow.forms ++ Ripple.forms ++ Bloom.forms ++
  Lantern.forms ++ Orchard.forms ++ Mochi.forms
def reserved := previous ++ Everyday.earlierFamilies ++ Everyday.productive ++
  Practical.productive ++ Friendly.productive ++ Company.productive ++ Moments.productive ++
  Living.productive ++ Daily.productive ++ Scenes.productive ++ Together.productive ++
  Discovery.productive ++ Kindness.productive ++ Cozy.productive ++ Cuddly.productive ++ Nearby.productive ++
  Tea.productive ++ Meadow.productive ++ Ripple.productive ++ Bloom.productive ++ Lantern.productive ++
  Orchard.productive ++ Mochi.productive

#guard entries.length == 40 && entries.all fun e => e.group == "Существительные" &&
  e.base.isEmpty && readWord e.word == some e && wellFormed e.word && withoutSoundLength e.word == e.word
#guard [2,3].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [9,31]
#guard separate forms previous && separate productive reserved
#guard productive.length == 120 && (productive.map withoutSoundLength).eraseDups.length == 120 &&
  productive.all wellFormed

private def spoken := forms ++ forms.map affectionateForm
#guard [false,true].all fun loss =>
  (Standard.splits (previous ++ spoken) spoken loss).isEmpty &&
  Standard.splits (previous ++ spoken) previous loss == Standard.splits previous previous loss

/-- Допускаем также прежние существительные. Проверяем единственность
    разбора на всём выбранном словаре, включая новые основы. -/
def noun (w : String) : Bool :=
  nouns.contains w || (readWord w).any (·.group == "Существительные")

def callsClear (allowed : String → Bool) : Bool :=
  forms.all fun w => Tender.read allowed (affectionateForm w) == some w

#guard callsClear noun
#guard forms.all noun
#guard Tender.read noun "витупулун" == some "витупу"
#guard Tender.read noun "мувэрун" == some "мувэр"
#guard Tender.read noun "витупуун" == none
#guard Tender.read noun "мувэрлун" == none
#guard !callsClear (fun w => noun w || w == "витупул")

theorem reply {allowed : String → Bool} (clear : callsClear allowed = true)
    {name obj : String} (inSet : name ∈ forms) (known : allowed obj = true)
    (first short : Bool) :
    let r : Cuddly.Reply := ⟨name,obj,first⟩
    Cuddly.answer allowed ["эмас","а","пи","?"] (r.words short) = some r := by
  apply Cuddly.restore _ _ _ _ _ known
  exact eq_of_beq (List.all_eq_true.mp clear name inSet)

private def see := Cuddly.answer noun ["эмас","а","пи","?"]
#guard see ["витупулун",",","ви","мувэр","."] == some ⟨"витупу","мувэр",true⟩
#guard see ["и","пи","ви","витупу",",","мувэрун","."] == some ⟨"мувэр","витупу",false⟩
#guard see ["ви","мунису",",","витупулун","."] == some ⟨"витупу","мунису",false⟩
#guard see ["ви","мувэрун",",","витупулун","."] == none
#guard see ["витупулун","ви","мувэр","."] == none

end Laiu.Nest
