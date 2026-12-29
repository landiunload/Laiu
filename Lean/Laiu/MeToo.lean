import Laiu.Lantern
import Laiu.WarmTurns

/-! «Мэсо» после личного высказывания. Оба собеседника говорят от
    собственного лица. Обращения не входят в повторяемую часть. -/
namespace Laiu.MeToo

open WarmTurns (History Words)
open EmotionalReplies (Turn)
open Morphology

private def noun (w : String) : Bool :=
  (nouns.contains w && !["тусар","савак","пэкат"].contains w) ||
  (Standard.readWord w).any (fun e => match e with
    | .dream false | .tale | .morning | .day | .personState | .manner | .event => true
    | _ => false) ||
  (Lantern.readWord w).any (·.group == "Существительные")

-- У обращения свои правила. Его основой может быть, например, «коур».
private def nameStem (w : String) : Bool :=
  noun w || (readNounForm w).any (·.number == .singular) ||
  (Lantern.readWord w).any fun e =>
    e.group == "Производные" && !e.base.isEmpty &&
    (verbNounSuffixes ++ [qualitySuffix]).any (fun ending => e.base ++ ending == w)

private def adjective (w : String) : Bool :=
  adjectives.contains w || Standard.readWord w == some .tired ||
  (Lantern.readWord w).any (·.group == "Прилагательные")

private def object : Words → Bool
  | [n] => n != "ир" && noun n
  | [a,n] => a != "мэли" && adjective a && n != "ир" && noun n
  | _ => false

/-- Переносится всё сказуемое, включая один явно названный признак. -/
def licensed : Words → Bool
  | ["ми","но"] | ["ми","ки"] | ["ри","вэн"] | ["ри","мабан"] | ["ри","мэнат"] => true
  | v :: tail => ["ми","мил","пи","би","бис","мэло","ро","нэм","ву","нум"].contains v && object tail
  | _ => false

inductive Call where
  | plain
  | before (stem : String)
  | after (stem : String)
  deriving DecidableEq, Repr

def Call.say (call : Call) (words : Words) : Words :=
  match call with
  | .plain => words ++ ["."]
  | .before stem => [affectionateForm stem,","] ++ words ++ ["."]
  | .after stem => words ++ [",",affectionateForm stem,"."]

def unpack (words : Words) : Option (Call × Words) := do
  let "." :: rev := words.reverse | none
  let line := rev.reverse
  -- В «мэсо, пувалун» запятая одновременно вторая и предпоследняя.
  if let form :: "," :: tail := line then
    if let some stem := Tender.read nameStem form then return (.before stem,tail)
  if let form :: "," :: rest := rev then
    return (.after (← Tender.read nameStem form),rest.reverse)
  return (.plain,line)

def source (words : Words) : Option (Call × Words) := do
  let (call,"и" :: tail) ← unpack words | none
  -- В обычной речи уже есть «и вэн».
  let p := if tail == ["вэн"] then ["ри","вэн"] else tail
  guard (licensed p)
  return (call,p)

theorem licensed_source {ws call p} (h : source ws = some (call,p)) :
    licensed p = true := by
  unfold source at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,h⟩ := h
  split at h
  · simp [guard,Option.bind_eq_some_iff] at h
    obtain ⟨ok,_,rfl⟩ := h
    exact ok
  · contradiction

structure Meaning where
  turn : Turn
  earlierCall : Call
  replyCall : Call
  content : Words
  deriving DecidableEq, Repr

/-- Пара утверждений при данной интерпретации сказуемого.
    Из «мэсо» не следует совместное действие. -/
def Meaning.claims (m : Meaning) (p : Nat → Nat → Words → Prop) : Prop :=
  p m.turn.listener m.turn.referenceTime m.content ∧
  p m.turn.speaker m.turn.referenceTime m.content

def body (brief : Bool) (p : Words) : Words :=
  if brief then ["мэсо"] else ["и","мэсо"] ++ p

def Meaning.say (m : Meaning) (brief : Bool) : Words :=
  m.replyCall.say (body brief m.content)

def read (past : History) (now : Turn) (brief : Bool) (line : Words) : Option Meaning := do
  let ws ← WarmTurns.single past now
  let (earlier,p) ← source ws
  let (own,spoken) ← unpack line
  guard (spoken == body brief p)
  return ⟨now,earlier,own,p⟩

/-- Оба обращения извлечены из своих реплик. Вся первая предикация
    сохраняется при смене говорящего и неизменном времени отсчёта. -/
theorem faithful {past now brief line m} (h : read past now brief line = some m) :
    ∃ earlier ws, past = [(earlier,ws)] ∧ m.turn = now ∧
      earlier.speaker ≠ earlier.listener ∧ now.speaker = earlier.listener ∧
      now.listener = earlier.speaker ∧ now.referenceTime = earlier.referenceTime ∧
      source ws = some (m.earlierCall,m.content) ∧ licensed m.content = true ∧
      unpack line = some (m.replyCall, body brief m.content) := by
  simp [read,Option.bind_eq_some_iff,guard] at h
  obtain ⟨ws,one,_,_,hfirst,_,_,hsecond,rfl,rfl⟩ := h
  obtain ⟨earlier,hist,distinct,hs,hl,hr⟩ := WarmTurns.single_roles one
  exact ⟨earlier,ws,hist,rfl,distinct,hs,hl,hr,hfirst,licensed_source hfirst,hsecond⟩

theorem two_speakers {earlier ws now brief line m}
    (h : read [(earlier,ws)] now brief line = some m) (p : Nat → Nat → Words → Prop) :
    m.claims p ↔ p earlier.speaker earlier.referenceTime m.content ∧
      p now.speaker earlier.referenceTime m.content := by
  obtain ⟨_,_,hist,ht,_,_,hl,hr,_⟩ := faithful h
  cases hist
  simp [Meaning.claims,ht,hl,hr]

def exchange (past : History) (now : Turn) (brief : Bool) (line : Words) : Option Words := do
  let m ← read past now brief line
  guard (m.say brief == line && read past now (!brief) (m.say (!brief)) == some m)
  return m.say (!brief)

theorem reversible {past now brief line other} (h : exchange past now brief line = some other) :
    exchange past now (!brief) other = some line ∧
    ∃ m, read past now brief line = some m ∧ read past now (!brief) other = some m := by
  simp [exchange,guard,Option.bind_eq_some_iff] at h
  obtain ⟨m,parsed,⟨own,back⟩,rfl⟩ := h
  exact ⟨by simp [exchange,guard,back,own,parsed],m,parsed,back⟩

private def first : Turn := ⟨0,1,7⟩
private def second : Turn := ⟨1,0,7⟩
private def notice := ["арун",",","и","пи","ви","вимуку","."]
private def short := ["мэсо",",","пувалун","."]

#guard exchange [(first,notice)] second true short ==
  some ["и","мэсо","пи","ви","вимуку",",","пувалун","."]
#guard (exchange [(first,notice)] second false ["и","мэсо","пи","вимуку","."]).isNone
#guard (exchange [(first,notice)] second true ["и","мэсо","."]).isNone
#guard (exchange [(first,notice)] ⟨1,0,8⟩ true short).isNone
#guard (exchange [(first,notice)] ⟨1,2,7⟩ true short).isNone
#guard (exchange [] second true short).isNone
#guard (exchange [(first,notice),(first,notice)] second true short).isNone

end Laiu.MeToo
