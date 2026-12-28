import Laiu.Cozy
import Laiu.Tender

/-! Животные, дом и ласковое обращение в ответе о маленьком предмете. -/
namespace Laiu.Cuddly

open Everyday (Entry family wellFormed separate)
open Phonology

def entries := (Everyday.load (include_str "../../Корпус/cuddly.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family

private def previous := Everyday.protectedWords ++ Everyday.forms ++ Practical.forms ++
  Friendly.forms ++ Company.forms ++ Moments.forms ++ Living.forms ++ Daily.forms ++
  Scenes.forms ++ Together.forms ++ Discovery.forms ++ Kindness.forms ++ Strong.forms ++ Cozy.forms
private def reserved := previous ++ Everyday.earlierFamilies ++ Everyday.productive ++
  Practical.productive ++ Friendly.productive ++ Company.productive ++ Moments.productive ++
  Living.productive ++ Daily.productive ++ Scenes.productive ++ Together.productive ++
  Discovery.productive ++ Kindness.productive ++ Cozy.productive

#guard entries.length == 16 && entries.all fun e => e.group == "Существительные" && e.base.isEmpty
#guard [2,3].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [10,6]
#guard separate forms previous && separate productive reserved
#guard productive.length == 48 && (productive.map withoutSoundLength).eraseDups.length == 48 &&
  productive.all wellFormed
#guard [false,true].all fun loss =>
  (Standard.splits (previous ++ forms) forms loss).isEmpty &&
  Standard.splits (previous ++ forms) previous loss == Standard.splits previous previous loss

def readWord (word : String) : Option Entry :=
  if word ∈ forms then entries.find? (·.word == word) else Cozy.readWord word

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Cozy.readWord w := by simp [readWord,absent]

#guard entries.all fun e => readWord e.word == some e

/-- Only the question “What do you see?” licenses this ellipsis. The answer
    makes a size claim about the object. Affection belongs to the addressee. -/
structure Reply where
  nameStem : String
  object : String
  nameFirst : Bool
  deriving BEq, Repr, DecidableEq

def Reply.words (r : Reply) (short : Bool) : List String :=
  let name := Morphology.affectionateForm r.nameStem
  let statement := (if short then [] else ["и","пи"]) ++ ["ви",r.object]
  if r.nameFirst then [name,","] ++ statement ++ ["."] else statement ++ [",",name,"."]

private def roles (noun : String → Bool) (call obj : String) (first : Bool) : Option Reply := do
  guard (noun obj)
  let stem ← Tender.read noun call
  return ⟨stem,obj,first⟩

def answer (noun : String → Bool) (question reply : List String) : Option Reply :=
  if question != ["эмас","а","пи","?"] then none else
    match reply with
    | [call,",","ви",obj,"."] | [call,",","и","пи","ви",obj,"."] => roles noun call obj true
    | ["ви",obj,",",call,"."] | ["и","пи","ви",obj,",",call,"."] => roles noun call obj false
    | _ => none

theorem restore (noun : String → Bool) (name obj : String) (first short : Bool)
    (licensed : noun obj = true)
    (unique : Tender.read noun (Morphology.affectionateForm name) = some name) :
    let r : Reply := ⟨name,obj,first⟩
    answer noun ["эмас","а","пи","?"] (r.words short) = some r := by
  cases first <;> cases short <;>
    simp [answer,Reply.words,roles,guard,licensed,unique]

private def inLesson (w : String) := ["пува","ари"].contains w || forms.contains w
#guard answer inLesson ["эмас","а","пи","?"] ["ви","ари",",","пувалун","."] ==
  some ⟨"пува","ари",false⟩
#guard answer inLesson ["эмас","а","пи","?"] ["арилун",",","и","пи","ви","пува","."] ==
  some ⟨"ари","пува",true⟩
#guard (answer inLesson ["эмас","а","ми","?"] ["ви","ари",",","пувалун","."]).isNone
#guard (answer inLesson ["эмас","а","пи","?"] ["пувалун",",","ви","арилун","."]).isNone

end Laiu.Cuddly
