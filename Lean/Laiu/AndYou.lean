import Laiu.MeToo

/-! «И мил нувэ. А эм?» В одной реплике говорящий утверждает что-то о себе
    и спрашивает о собеседнике. Роли меняются только при ответе. -/
namespace Laiu.AndYou

open WarmTurns (History Words)
open EmotionalReplies (Turn)
open MeToo (Call)
open Particles (Answer)

structure Prompt where
  turn : Turn
  statement : Words
  firstCall : Call
  questionCall : Call
  content : Words
  deriving DecidableEq, Repr

def body (brief : Bool) (p : Words) : Words :=
  if brief then ["а","эм"] else ["а"] ++ p ++ ["эм"]

def question (ws : Words) : Option (Call × Words) := do
  let "?" :: rest := ws.reverse | none
  MeToo.unpack (rest.reverse ++ ["."])

def Prompt.ask (m : Prompt) (brief : Bool) : Words :=
  (m.questionCall.say (body brief m.content)).dropLast ++ ["?"]

theorem saved (m : Prompt) : WarmTurns.beats (m.ask false) =
    WarmTurns.beats (m.ask true) + WarmTurns.beats m.content := by
  cases h : m.questionCall <;>
    simp only [Prompt.ask,MeToo.Call.say,h,List.dropLast_append_cons] <;>
    simp [body,WarmTurns.beats] <;> omega

/-- Читаем всю соседнюю пару фраз из одного хода. Не выбираем опору
    из истории. Сохраняем исходную первую фразу даже при пропуске «ри». -/
def read (now : Turn) (brief : Bool) (line : Words) : Option Prompt := do
  guard (now.speaker != now.listener)
  let n := (line.takeWhile (· != ".")).length + 1
  let (first,p) ← MeToo.source (line.take n)
  let (own,spoken) ← question (line.drop n)
  guard (spoken == body brief p)
  return ⟨now,line.take n,first,own,p⟩

theorem faithful {now brief line m} (h : read now brief line = some m) :
    m.turn = now ∧ now.speaker ≠ now.listener ∧
    MeToo.source m.statement = some (m.firstCall,m.content) ∧
    MeToo.licensed m.content = true ∧
    ∃ ws, line = m.statement ++ ws ∧ question ws = some (m.questionCall,body brief m.content) := by
  simp [read,Option.bind_eq_some_iff,guard] at h
  obtain ⟨distinct,_,_,source,_,_,ask,rfl,rfl⟩ := h
  exact ⟨rfl,distinct,source,MeToo.licensed_source source,_,(List.take_append_drop _ _).symm,ask⟩

def exchange (now : Turn) (brief : Bool) (line : Words) : Option Words := do
  let m ← read now brief line
  let other := m.statement ++ m.ask (!brief)
  guard (m.statement ++ m.ask brief == line && read now (!brief) other == some m)
  return other

theorem reversible {now brief line other} (h : exchange now brief line = some other) :
    exchange now (!brief) other = some line ∧
    ∃ m, read now brief line = some m ∧ read now (!brief) other = some m := by
  simp [exchange,guard,Option.bind_eq_some_iff] at h
  obtain ⟨m,parsed,⟨own,back⟩,rfl⟩ := h
  exact ⟨by simp [exchange,guard,back,own,parsed],m,parsed,back⟩

structure Reply where
  prompt : Prompt
  turn : Turn
  call : Call
  polarity : Answer
  deriving DecidableEq, Repr

def Reply.say (r : Reply) : Words :=
  let subject := if r.polarity == .confirm then ["и"] else ["и","ли"]
  r.call.say (subject ++ r.prompt.content)

def answer (past : History) (now : Turn) (brief : Bool) (line : Words) : Option Reply := do
  let [(earlier,pair)] := past | none
  guard (now.reverses earlier)
  let m ← read earlier brief pair
  let (own,spoken) ← MeToo.unpack line
  let polarity ← PolarityAnswers.readAnswer spoken
  return ⟨m,now,own,polarity⟩

theorem same_answer {earlier brief line other} (h : exchange earlier brief line = some other)
    (now : Turn) (spoken : Words) :
    answer [(earlier,line)] now brief spoken = answer [(earlier,other)] now (!brief) spoken := by
  obtain ⟨_,m,left,right⟩ := reversible h
  simp [answer,left,right]

/-- Собеседник может отрицать только вторую предикацию. Первое
    высказывание остаётся утверждением от лица первого участника. -/
def Reply.claims (r : Reply) (p : Nat → Nat → Words → Prop) : Prop :=
  p r.prompt.turn.speaker r.prompt.turn.referenceTime r.prompt.content ∧
    (if r.polarity == .confirm then p r.turn.speaker r.turn.referenceTime r.prompt.content
     else ¬p r.turn.speaker r.turn.referenceTime r.prompt.content)

theorem perspective {past now brief line r} (h : answer past now brief line = some r) :
    ∃ earlier ws spoken, past = [(earlier,ws)] ∧ read earlier brief ws = some r.prompt ∧
      r.turn = now ∧ now.speaker = earlier.listener ∧ now.listener = earlier.speaker ∧
      now.referenceTime = earlier.referenceTime ∧
      MeToo.unpack line = some (r.call,spoken) ∧ PolarityAnswers.readAnswer spoken = some r.polarity ∧
      ∀ p, r.claims p ↔ p earlier.speaker earlier.referenceTime r.prompt.content ∧
        (if r.polarity == .confirm then p earlier.listener earlier.referenceTime r.prompt.content
         else ¬p earlier.listener earlier.referenceTime r.prompt.content) := by
  match past with
  | [(earlier,ws)] =>
    simp [answer,guard,Option.bind_eq_some_iff] at h
    obtain ⟨rev,m,parsed,_,_,unpacked,_,polarity,rfl⟩ := h
    obtain ⟨_,hs,hl,hr⟩ := EmotionalReplies.reversed_roles rev
    exact ⟨earlier,ws,_,rfl,parsed,rfl,hs,hl,hr,unpacked,polarity,
      by simp [Reply.claims,(faithful parsed).1,hs,hr]⟩
  | [] | _ :: _ :: _ => simp [answer] at h

private def first : Turn := ⟨2,3,7⟩
private def pair := ["арун",",","и","мил","нувэ",".","а","эм",",","вимун","?"]
#guard exchange first true pair ==
  some ["арун",",","и","мил","нувэ",".","а","мил","нувэ","эм",",","вимун","?"]
#guard (answer [(first,pair)] ⟨3,2,7⟩ true ["ли",",","пувалун","."]).map Reply.say ==
  some ["и","ли","мил","нувэ",",","пувалун","."]
#guard (answer [(first,pair)] ⟨3,2,8⟩ true ["ла","."]).isNone
#guard (answer [(first,pair)] ⟨4,2,7⟩ true ["ла","."]).isNone
#guard (answer [(first,pair),(first,pair)] ⟨3,2,7⟩ true ["ла","."]).isNone
#guard (read first true ["и","мил","а",".","а","эм","?"]).isNone
#guard (read first true ["и","мил","нувэ",".","мали",".","а","эм","?"]).isNone
#guard (read first false ["и","мил","нувэ",".","а","мил","ну","эм","?"]).isNone

end Laiu.AndYou
