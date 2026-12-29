import Laiu.Lantern

/-! В саду. Различаем цветок, лепесток и бутон, а в диалоге
    также ласковое обращение и предмет ответа. -/
namespace Laiu.Orchard

open Everyday (Entry family wellFormed separate)
open Morphology Phonology

def entries := (Everyday.load (include_str "../../Корпус/orchard.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family

def readWord (word : String) : Option Entry :=
  if word ∈ forms then entries.find? (·.word == word) else Lantern.readWord word

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Lantern.readWord w := by simp [readWord,absent]

private def previous := Everyday.protectedWords ++ Everyday.forms ++ Practical.forms ++
  Friendly.forms ++ Company.forms ++ Moments.forms ++ Living.forms ++ Daily.forms ++
  Scenes.forms ++ Together.forms ++ Discovery.forms ++ Kindness.forms ++ Strong.forms ++
  Cozy.forms ++ Cuddly.forms ++ Nearby.forms ++ Tea.forms ++ Meadow.forms ++ Ripple.forms ++ Bloom.forms ++
  Lantern.forms
private def reserved := previous ++ Everyday.earlierFamilies ++ Everyday.productive ++
  Practical.productive ++ Friendly.productive ++ Company.productive ++ Moments.productive ++
  Living.productive ++ Daily.productive ++ Scenes.productive ++ Together.productive ++
  Discovery.productive ++ Kindness.productive ++ Cozy.productive ++ Cuddly.productive ++ Nearby.productive ++
  Tea.productive ++ Meadow.productive ++ Ripple.productive ++ Bloom.productive ++ Lantern.productive

#guard entries.length == 24 && entries.all fun e => e.group == "Существительные" &&
  e.base.isEmpty && readWord e.word == some e && wellFormed e.word && withoutSoundLength e.word == e.word
#guard [2,3].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [5,19]
#guard separate forms previous && separate productive reserved
#guard productive.length == 72 && (productive.map withoutSoundLength).eraseDups.length == 72 &&
  productive.all wellFormed
private def spoken := forms ++ forms.map affectionateForm
#guard [false,true].all fun loss =>
  (Standard.splits (previous ++ spoken) spoken loss).isEmpty &&
  Standard.splits (previous ++ spoken) previous loss == Standard.splits previous previous loss

-- Не принимаем первое подходящее членение окончания «лун».
#guard forms.all fun w => Tender.read forms.contains (affectionateForm w) == some w
#guard Tender.read forms.contains "вакиполун" == some "вакипо"
#guard Tender.read forms.contains "мотонун" == some "мотон"
#guard Tender.read forms.contains "вакипоун" == none
#guard Tender.read forms.contains "мотонлун" == none
#guard Tender.read (fun w => forms.contains w || w == "вакипол") "вакиполун" == none

private def see := Cuddly.answer forms.contains ["эмас","а","пи","?"]
#guard see ["вакиполун",",","ви","бонапо","."] == some ⟨"вакипо","бонапо",true⟩
#guard see ["и","пи","ви","вакипо",",","бонаполун","."] == some ⟨"бонапо","вакипо",false⟩
#guard see ["ви","бонаполун",",","вакиполун","."] == none
#guard see ["вакиполун","ви","бонапо","."] == none

end Laiu.Orchard
