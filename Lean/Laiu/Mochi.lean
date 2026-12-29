import Laiu.Orchard

/-! Угощения и напитки. Слово и обе регулярные формы
    сохраняют различия при утрате долготы. -/
namespace Laiu.Mochi

open Everyday (Entry family wellFormed separate)
open Morphology Phonology

def entries := (Everyday.load (include_str "../../Корпус/mochi.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family

def readWord (word : String) : Option Entry :=
  if word ∈ forms then entries.find? (·.word == word) else Orchard.readWord word

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Orchard.readWord w := by simp [readWord,absent]

private def previous := Everyday.protectedWords ++ Everyday.forms ++ Practical.forms ++
  Friendly.forms ++ Company.forms ++ Moments.forms ++ Living.forms ++ Daily.forms ++
  Scenes.forms ++ Together.forms ++ Discovery.forms ++ Kindness.forms ++ Strong.forms ++
  Cozy.forms ++ Cuddly.forms ++ Nearby.forms ++ Tea.forms ++ Meadow.forms ++ Ripple.forms ++ Bloom.forms ++ Lantern.forms ++ Orchard.forms
private def reserved := previous ++ Everyday.earlierFamilies ++ Everyday.productive ++
  Practical.productive ++ Friendly.productive ++ Company.productive ++ Moments.productive ++
  Living.productive ++ Daily.productive ++ Scenes.productive ++ Together.productive ++
  Discovery.productive ++ Kindness.productive ++ Cozy.productive ++ Cuddly.productive ++ Nearby.productive ++
  Tea.productive ++ Meadow.productive ++ Ripple.productive ++ Bloom.productive ++ Lantern.productive ++ Orchard.productive

#guard entries.length == 28 && entries.all fun e => e.group == "Существительные" &&
  e.base.isEmpty && readWord e.word == some e && wellFormed e.word && withoutSoundLength e.word == e.word
#guard [2,3].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [9,19]
#guard separate forms previous && separate productive reserved
#guard productive.length == 84 && (productive.map withoutSoundLength).eraseDups.length == 84 &&
  productive.all wellFormed
#guard [false,true].all fun loss =>
  (Standard.splits (previous ++ forms) forms loss).isEmpty &&
  Standard.splits (previous ++ forms) previous loss == Standard.splits previous previous loss

end Laiu.Mochi
