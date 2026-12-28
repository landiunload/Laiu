import Laiu.Nearby
import Laiu.Tender
import Laiu.WarmTurns

/-! Вежливый выбор. Только один текущий вопрос в той же сцене.
    При обращении основа имени хранится отдельно от выбранного предмета. -/
namespace Laiu.Tea

open Everyday (Entry family wellFormed separate)
open Morphology Phonology
open WarmTurns (History Words)
open EmotionalReplies (Turn)

def entries := (Everyday.load (include_str "../../Корпус/picnic.tsv")).getD []
def forms := entries.map Entry.word
def productive := entries.flatMap family

def readWord (word : String) : Option Entry :=
  if word ∈ forms then entries.find? (·.word == word) else Nearby.readWord word

theorem prior_reading {w : String} (absent : w ∉ forms) :
    readWord w = Nearby.readWord w := by simp [readWord,absent]

private def previous := Everyday.protectedWords ++ Everyday.forms ++ Practical.forms ++
  Friendly.forms ++ Company.forms ++ Moments.forms ++ Living.forms ++ Daily.forms ++
  Scenes.forms ++ Together.forms ++ Discovery.forms ++ Kindness.forms ++ Strong.forms ++
  Cozy.forms ++ Cuddly.forms ++ Nearby.forms
private def reserved := previous ++ Everyday.earlierFamilies ++ Everyday.productive ++
  Practical.productive ++ Friendly.productive ++ Company.productive ++ Moments.productive ++
  Living.productive ++ Daily.productive ++ Scenes.productive ++ Together.productive ++
  Discovery.productive ++ Kindness.productive ++ Cozy.productive ++ Cuddly.productive ++ Nearby.productive

#guard entries.length == 16 && entries.all fun e => e.group == "Существительные" &&
  e.base.isEmpty && readWord e.word == some e && wellFormed e.word && withoutSoundLength e.word == e.word
#guard [2,3].map (fun n => (forms.filter (fun w => vowelBeats w == n)).length) == [9,7]
#guard separate forms previous && separate productive reserved
#guard productive.length == 48 && (productive.map withoutSoundLength).eraseDups.length == 48 &&
  productive.all wellFormed
#guard [false,true].all fun loss =>
  (Standard.splits (previous ++ forms) forms loss).isEmpty &&
  Standard.splits (previous ++ forms) previous loss == Standard.splits previous previous loss

private def noun (w : String) : Bool :=
  nouns.contains w || (readWord w).any (·.group == "Существительные")

private def item : Words → Bool
  | [n] => noun n
  | [a,n] => (adjectives.contains a || (readWord a).any (·.group == "Прилагательные")) && noun n
  | _ => false

private def address (words : Words) : Option String × Words :=
  match words with
  | form :: "," :: rest =>
    match Tender.read noun form with
    | some stem => (some stem,rest)
    | none => (none,words)
  | _ => (none,words)

#guard forms.all fun w => Tender.read noun (affectionateForm w) == some w

structure Question where
  call : Option String
  offered : Option Words
  deriving DecidableEq, Repr

def ask (words : Words) : Option Question := do
  let (call,body) := address words
  match body with
  | ["эмас","а","ми","?"] => return ⟨call,none⟩
  | "ми" :: rest | "а" :: "ми" :: rest =>
    let "?" :: "эм" :: rev := rest.reverse | none
    -- «мэли ир, малэ» может быть обращением к собеседнику.
    guard (item rev.reverse && !rev.contains "мэли" && !rev.contains "ир")
    return ⟨call,some rev.reverse⟩
  | _ => none

inductive Intent where
  | choose | yes | no
  deriving DecidableEq, Repr

inductive Position where
  | first | beforeCourtesy | last
  deriving DecidableEq, Repr

abbrev Call := Position × String

def replyAddress (line : Words) : Option Call × Words :=
  match address line with
  | (some stem,body) => (some (.first,stem),body)
  | (none,_) =>
    match line.reverse with
    | "." :: y :: "," :: x :: "," :: rev =>
      match Tender.read noun x, Tender.read noun y with
      | some stem, none => (some (.beforeCourtesy,stem),rev.reverse ++ [",",y,"."])
      | none, some stem => (some (.last,stem),rev.reverse ++ [",",x,"."])
      | _, _ => (none,line)
    | _ => (none,line)

structure Meaning where
  turn : Turn
  askedAs : Option String
  replyTo : Option Call
  object : Words
  intent : Intent
  deriving DecidableEq, Repr

def Meaning.question (m : Meaning) : Question :=
  ⟨m.askedAs, if m.intent == .choose then none else some m.object⟩

/-- Отказ отрицает желание отвечающего сейчас. Вежливость и оба
    обращения сохраняются, но не становятся частью названия предмета. -/
def Meaning.claim (m : Meaning) (wants : Nat → Nat → Words → Prop) : Prop :=
  let p := wants m.turn.speaker m.turn.referenceTime m.object
  if m.intent == .no then ¬p else p

def Meaning.say (m : Meaning) (brief : Bool) : Words :=
  let courtesy := if m.intent == .no then "малу" else "малэ"
  let body := if brief then
      match m.intent with
      | .choose => m.object
      | .yes => ["ла"]
      | .no => ["ли"]
    else (if m.intent == .no then ["и","ли","ми"] else ["и","ми"]) ++ m.object
  match m.replyTo with
  | none => body ++ [",",courtesy,"."]
  | some (.first,s) => [affectionateForm s,","] ++ body ++ [",",courtesy,"."]
  | some (.beforeCourtesy,s) => body ++ [",",affectionateForm s,",",courtesy,"."]
  | some (.last,s) => body ++ [",",courtesy,",",affectionateForm s,"."]

/-- Предмет при выборе произносится. При ответе «да» или «нет» он
    восстанавливается только из конкретного предложения. -/
private def fragment (q : Question) (body : Words) : Option (Words × Intent) := do
  match q.offered, body with
  | some obj, ["ла",",","малэ","."] => return (obj,.yes)
  | some obj, ["ли",",","малу","."] => return (obj,.no)
  | none, _ =>
    let "." :: "малэ" :: "," :: rev := body.reverse | none
    -- «мэли ир, малэ» может быть обращением к собеседнику.
    guard (item rev.reverse && !rev.contains "мэли" && !rev.contains "ир")
    return (rev.reverse,.choose)
  | _, _ => none

/-- В полной реплике предмет и полярность читаются из неё самой. -/
private def statement (q : Question) (body : Words) : Option (Words × Intent) := do
  let "." :: courtesy :: "," :: rev := body.reverse | none
  match rev.reverse, courtesy with
  | "и" :: "ми" :: obj, "малэ" =>
    guard (item obj)
    return (obj,if q.offered.isSome then .yes else .choose)
  | "и" :: "ли" :: "ми" :: obj, "малу" =>
    guard (item obj)
    return (obj,.no)
  | _, _ => none

/-- Список текущих вопросов передаётся до отбора по теме. Другие
    грамматичные реплики могут не иметь взаимно обратимой краткой пары. -/
def read (past : History) (now : Turn) (brief : Bool) (words : Words) : Option Meaning := do
  let ws ← WarmTurns.single past now
  let q ← ask ws
  let (call,body) := replyAddress words
  let (obj,intent) ← (if brief then fragment else statement) q body
  let m : Meaning := ⟨now,q.call,call,obj,intent⟩
  guard (m.question == q)
  return m

theorem current {past now brief line m} (h : read past now brief line = some m) :
    ∃ earlier ws, past = [(earlier,ws)] ∧ ask ws = some m.question ∧ m.turn = now ∧
      earlier.speaker ≠ earlier.listener ∧ now.speaker = earlier.listener ∧
      now.listener = earlier.speaker ∧ now.referenceTime = earlier.referenceTime := by
  simp [read,Option.bind_eq_some_iff,guard] at h
  obtain ⟨ws,one,q,hq,_,_,_,valid,rfl⟩ := h
  obtain ⟨earlier,hist,roles⟩ := WarmTurns.single_roles one
  exact ⟨earlier,ws,hist,by rw [valid,hq],rfl,roles⟩

/-- В открытом вопросе предмет должен быть назван самим отвечающим. -/
theorem choice {earlier ws now line m call}
    (h : read [(earlier,ws)] now true line = some m)
    (asked : ask ws = some ⟨call,none⟩) :
    m.askedAs = call ∧ m.intent = .choose ∧
      (replyAddress line).2 = m.object ++ [",","малэ","."] := by
  simp [read,WarmTurns.single,Option.bind_eq_some_iff,guard] at h
  obtain ⟨_,⟨_,rfl⟩,q,hq,obj,intent,part,_,rfl⟩ := h
  rw [asked] at hq
  cases hq
  simp only [fragment] at part
  split at part
  · rename_i rev cut
    simp [guard,Option.bind_eq_some_iff] at part
    obtain ⟨_,rfl,rfl⟩ := part
    simpa using congrArg List.reverse cut
  · contradiction

theorem offer {earlier ws now brief line m call obj}
    (h : read [(earlier,ws)] now brief line = some m)
    (asked : ask ws = some ⟨call,some obj⟩) (wants : Nat → Nat → Words → Prop) :
    m.askedAs = call ∧ m.object = obj ∧ m.intent ≠ .choose ∧
      (m.claim wants ↔ if m.intent = .no then ¬wants earlier.listener earlier.referenceTime obj
        else wants earlier.listener earlier.referenceTime obj) := by
  obtain ⟨_,_,hist,hq,ht,_,hs,_,href⟩ := current h
  cases hist
  rw [asked] at hq
  cases hi : m.intent <;> simp [Meaning.question,hi] at hq <;>
    simp [Meaning.claim,hi,ht,hs,href,← hq.1,← hq.2]

def exchange (past : History) (now : Turn) (brief : Bool) (line : Words) : Option Words :=
  match read past now brief line with
  | none => none
  | some m =>
    if m.say brief = line ∧ read past now (!brief) (m.say (!brief)) = some m
    then some (m.say (!brief)) else none

theorem reversible {past now brief line other} (h : exchange past now brief line = some other) :
    exchange past now (!brief) other = some line ∧
    ∃ m, read past now brief line = some m ∧ read past now (!brief) other = some m := by
  unfold exchange at h
  split at h
  · contradiction
  · rename_i m parsed
    split at h
    · rename_i valid
      cases h
      exact ⟨by simp [exchange,valid.2,valid.1,parsed],m,parsed,valid.2⟩
    · contradiction

#guard [true,false].all fun brief =>
  let words := (if brief then ["ла"] else ["и","ми","нэпу"]) ++ [",","малэ","."]
  let q := ["ми","нэпу","эм","?"]
  (exchange [] ⟨1,0,0⟩ brief words).isNone &&
  (exchange [(⟨0,0,0⟩,q)] ⟨0,0,0⟩ brief words).isNone

end Laiu.Tea
