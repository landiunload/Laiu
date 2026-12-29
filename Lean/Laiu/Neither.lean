import Laiu.ReturnQuestion

/-! «Пи випику эм? / Ли. / Мэсо ли.»
    Оба говорят о себе. Содержание берём из вопроса, отрицание
    читаем в каждом ответе независимо. -/
namespace Laiu.Neither

open WarmTurns (History Words beats)
open EmotionalReplies (Turn reversed_roles)
open Particles (Answer)
open MeToo (Call)

structure Report where
  turn : Turn
  opening : Option Call
  call : Call
  polarity : Answer
  content : Words
  deriving DecidableEq, Repr

/-- Предыдущее утверждение уже называет действие. -/
def direct (who : Turn) (line : Words) : Option Report := do
  if let some (name,p) := MeToo.source line then
    return ⟨who,none,name,.confirm,p⟩
  let (name,"и" :: "ли" :: p) ← MeToo.unpack line | none
  guard (MeToo.licensed p)
  return ⟨who,none,name,.deny,p⟩

/-- После краткого ответа нужен один явный вопрос без отрицания.
    Обращение из вопроса не переносится в ответ. -/
def answered (who : Turn) (line : Words) (guest : Turn) (reply : Words) : Option Report := do
  guard (guest.reverses who)
  let (opening,q) ← AndYou.question line
  let p := (if q.head? == some "а" then q.drop 1 else q).dropLast
  guard (MeToo.licensed p && ReturnQuestion.direct q p)
  let (name,answer) ← MeToo.unpack reply
  let polarity ← PolarityAnswers.readAnswer answer
  return ⟨guest,some opening,name,polarity,p⟩

/-- Только соседнее утверждение или единственная пара вопрос-ответ
    в той же сцене. При нескольких открытых вопросах нужен переспрос. -/
def report : History → Option Report
  | [(guest,reply)] => direct guest reply
  | [(who,line),(guest,reply)] => answered who line guest reply
  | _ => none

structure Agreement where
  prior : Report
  turn : Turn
  call : Call
  deriving DecidableEq, Repr

def core : Answer → Words
  | .confirm => ["мэсо"]
  | .deny => ["мэсо","ли"]

def body (brief : Bool) (a : Answer) (p : Words) : Words :=
  if brief then core a else ["и"] ++ core a ++ p

def Agreement.say (m : Agreement) (brief : Bool) : Words :=
  m.call.say (body brief m.prior.polarity m.prior.content)

def read (past : History) (now : Turn) (brief : Bool) (line : Words) : Option Agreement := do
  let source ← report past
  guard (now.reverses source.turn)
  let (name,spoken) ← MeToo.unpack line
  guard (spoken == body brief source.polarity source.content)
  return ⟨source,now,name⟩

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

theorem saved (m : Agreement) :
    beats (m.say false) = beats (m.say true) + 1 + beats m.prior.content := by
  have one : Phonology.vowelBeats "и" = 1 := by decide
  cases h : m.call <;> simp [Agreement.say,MeToo.Call.say,h,body,beats,one] <;> omega

theorem faithful {past now brief line m} (h : read past now brief line = some m) :
    report past = some m.prior ∧ m.turn = now ∧ now.reverses m.prior.turn = true ∧
    MeToo.unpack line = some (m.call,body brief m.prior.polarity m.prior.content) := by
  simp [read,Option.bind_eq_some_iff,guard] at h
  obtain ⟨_,src,rev,_,_,reply,rfl,rfl⟩ := h
  exact ⟨src,rfl,rev,reply⟩

theorem question_source {who question guest reply now brief line m}
    (h : read [(who,question),(guest,reply)] now brief line = some m) :
    now = who ∧ m.prior.turn = guest ∧ guest.reverses who = true ∧
    ∃ name q a, m.prior.opening = some name ∧ AndYou.question question = some (name,q) ∧
      ReturnQuestion.direct q m.prior.content = true ∧ MeToo.licensed m.prior.content = true ∧
      MeToo.unpack reply = some (m.prior.call,a) ∧
      PolarityAnswers.readAnswer a = some m.prior.polarity := by
  obtain ⟨src,_,rev,_⟩ := faithful h
  simp [report,answered,Option.bind_eq_some_iff,guard] at src
  obtain ⟨guestRev,_,_,q,⟨licensed,prompt⟩,_,_,replyRead,_,ans,e⟩ := src
  have gt : m.prior.turn = guest := by rw [← e]
  rw [gt] at rev
  have eq : now = who := by
    obtain ⟨_,s,l,t⟩ := reversed_roles guestRev
    obtain ⟨_,s',l',t'⟩ := reversed_roles rev
    cases now
    cases who
    simp_all only
  exact ⟨eq,gt,guestRev,by rw [← e]; exact ⟨_,_,_,rfl,q,prompt,licensed,replyRead,ans⟩⟩

/-- Сверяем первое и второе высказывания на любом толковании
    сказуемого. Ни одно не утверждает тождество двух предметов. -/
def correct (m : Agreement) (p : Nat → Nat → Words → Bool) : Bool :=
  let check := fun (t : Turn) =>
    m.prior.polarity.correct (p t.speaker t.referenceTime m.prior.content)
  check m.prior.turn && check m.turn

theorem both {past now line m}
    (h : read past now true line = some m) (p : Nat → Nat → Words → Bool) :
    now.listener ≠ now.speaker ∧
    (correct m p = true ↔
      (MeToo.unpack line = some (m.call,["мэсо"]) ∧
        p now.listener now.referenceTime m.prior.content = true ∧
        p now.speaker now.referenceTime m.prior.content = true) ∨
      (MeToo.unpack line = some (m.call,["мэсо","ли"]) ∧
        p now.listener now.referenceTime m.prior.content = false ∧
        p now.speaker now.referenceTime m.prior.content = false)) := by
  obtain ⟨_,ht,rev,said⟩ := faithful h
  obtain ⟨distinct,hs,hl,hr⟩ := reversed_roles rev
  refine ⟨by rw [hl,hs]; exact distinct,?_⟩
  rw [said]
  cases pol : m.prior.polarity <;> simp [correct,body,core,pol,Answer.correct,ht,hl,hr]

private def mia : Turn := ⟨0,1,7⟩
private def lia : Turn := ⟨1,0,7⟩
private def q := ["пи","випику","эм","?"]
private def no := ["ли","."]
private def neither := ["мэсо","ли","."]
#guard exchange [(mia,q),(lia,no)] mia true neither == some ["и","мэсо","ли","пи","випику","."]
#guard (read [(mia,q),(lia,no)] mia true ["мэсо","."]).isNone
#guard (read [(mia,q),(lia,["ла","."])] mia true neither).isNone
#guard (read [(mia,q),(lia,no)] ⟨0,1,8⟩ true neither).isNone
#guard (read [(mia,q),(mia,q),(lia,no)] mia true neither).isNone
#guard (read [(mia,q),(lia,no)] ⟨2,1,7⟩ true neither).isNone

end Laiu.Neither
