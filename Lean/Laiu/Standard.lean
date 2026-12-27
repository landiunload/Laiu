import Laiu.SelectionTrial
import Laiu.PairReplyTrial
import Laiu.StoryOfferTrial
import Laiu.ContactPermission
import Laiu.MorningTrial
import Laiu.ExpressionFrames
import Laiu.ExpressionHandover
import Laiu.CopularQuestions

/-! Граница разговорного словаря Laiu. Слова разбираются отдельно от связи
между ходами. Входом служат слова с уже выделенными границами, обращение
отделено паузой. Номер упражнения нигде не участвует в разборе. -/
namespace Laiu.Standard

open DialogueTrial (Contact Day Role Wish)
open QuestionContextReview (Pending Scene)
open WarmTurns (Words)

/-- Значение сновидения сохраняется при смене числа. Дата отсчитывается от
общего календарного дня. Само слово «день» не задаёт дату. -/
inductive Entry where
  | contact (verb : Contact)
  | tired | please | dream (plural : Bool) | tale | morning | day
  | relation (role : Role)
  | already | date (offset : Day)
  | personState | inPresence | danger | live | manner | change | keep | event
  | suppose | imagine
  deriving DecidableEq, Repr

def Entry.word : Entry → String
  | .contact v => v.word
  | .tired => DialogueTrial.trialAdjective
  | .please => "малэ"
  | .dream plural => "мэми" ++ if plural then Morphology.pluralSuffix else ""
  | .tale => "мэра"
  | .morning => "пур"
  | .day => "тум"
  | .relation r => r.word
  | .already => "мэс"
  | .date d => d.word
  | .personState => "тэсу"
  | .inPresence => "лэмэ"
  | .danger => "нэпо"
  | .live => ExpressionFrames.Activity.live.word
  | .manner => "тэпу"
  | .change => "рувэ"
  | .keep => "лэром"
  | .event => "тэвин"
  | .suppose => ExpressionFrames.Mode.suppose.word
  | .imagine => (ExpressionFrames.Mode.imagine .implicit).word

/-- «Куа» уже есть в основном словаре. Производные за пределами этого
списка не добавляются при подключении модуля. -/
def conversation : List Entry :=
  [.contact .waitFor, .contact .help, .contact .hug, .tired, .please,
   .dream false, .dream true, .tale, .morning, .relation .beside, .relation .behind,
   .relation .companion, .relation .until, .relation .topic, .already,
   .day, .date .yesterday, .date .today, .date .tomorrow]

def precise : List Entry :=
  [.personState, .inPresence, .danger, .live, .manner, .change, .keep, .event, .suppose, .imagine]

def entries := conversation ++ precise

def forms := entries.map Entry.word

def readWord (word : String) : Option Entry := entries.find? (·.word == word)

set_option maxHeartbeats 800000 in
theorem read_word_iff (w : String) (e : Entry) :
    readWord w = some e ↔ e ∈ entries ∧ e.word = w := by
  constructor
  · intro h
    have same := List.find?_some (p := fun a : Entry => a.word == w) h
    exact ⟨List.mem_of_find?_eq_some h, eq_of_beq same⟩
  · rintro ⟨mem, rfl⟩
    have all : entries.all (fun a => readWord a.word == some a) = true := by decide
    exact eq_of_beq (List.all_eq_true.mp all e mem)

theorem distinct_forms :
    conversation.length = 19 ∧ precise.length = 10 ∧ forms.Nodup ∧
    forms.all (fun s => Phonology.hasSyllableShape s && Phonology.fitsRepeatMarks s) = true ∧
    (forms.map Phonology.withoutSoundLength).Nodup := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem fresh : forms.filter Morphology.reservedForms.contains = [] := by decide +kernel

/-- Имена действуют только внутри согласованной сцены и не пополняют словарь. -/
def localNames := [ExpressionContext.Handover.Key.first.word,
                   ExpressionContext.Handover.Key.second.word]

/-- Указываем только потенциальные разрезы на слова, без предположения,
что получившиеся цепочки допустимы в одной и той же позиции. -/
def splits (stock candidates : List String) (loss : Bool) : List String :=
  let heard := if loss then Phonology.withoutSoundLength else id
  let set := Std.HashSet.ofList (stock.map heard)
  candidates.filter fun w => DialogueTrial.canSplit set (heard w) loss

section Boundaries
open Phonology (withoutSoundLength)

private def base := Morphology.reservedForms
private def enlarged := base ++ forms ++ localNames

#guard base.eraseDups.length == 830
#guard ((forms ++ localNames).map withoutSoundLength).eraseDups.length == 31
#guard ((forms ++ localNames).map withoutSoundLength).filter
    (base.map withoutSoundLength).contains == []
#guard splits base forms false == ["малэ"]
#guard splits base forms true == ["малэ","нэн","лэм","лэмэ","рувэ","тэвин"]
#guard splits enlarged forms false == ["малэ","мэмиам","тумло","тумлэ","тумлу","лэмэ"]
#guard splits enlarged forms true ==
    ["малэ","мэмиам","нэн","лэм","тумло","тумлэ","тумлу","лэмэ","рувэ","тэвин"]
#guard splits base localNames false == []
#guard splits base localNames true == localNames
#guard splits enlarged localNames false == ["лэмир"]
#guard splits enlarged localNames true == localNames

/-- Потенциальная граница между темой и именем человека совпадает
с первым местным именем. Указание на присутствие тоже требует границы. -/
example : Entry.inPresence.word = Role.topic.word ++ "э" ∧
    ExpressionContext.Handover.Key.first.word = Role.topic.word ++ "ир" ∧
    DialogueTrial.readRoles ["лэм","ир"] = some [(.topic,"ир")] ∧
    DialogueTrial.readRoles ["лэм","э"] = some [(.topic,"э")] ∧
    withoutSoundLength "лэриин" = ExpressionContext.Handover.Key.second.word := by decide
end Boundaries

/-- Совпадение написания после потери долготы не даёт разрешения
добавить новую форму в словарь. -/
example : readWord "вээн" = none ∧
    readWord (Phonology.withoutVowelLength "вээн") = some .tired ∧
    readWord "вэну" = none ∧ readWord "куа" = none := by decide

def date (anchor : Int) (w : String) : Option Int := do
  let .date offset ← readWord w | none
  return offset.atDate anchor

theorem calendar (d : Day) (anchor : Int) :
    date anchor d.word = some (d.atDate anchor) := by
  have parsed : readWord d.word = some (.date d) := by cases d <;> decide
  simp [date, parsed]

theorem calendar_at_one_anchor (a b : Day) (anchor : Int) :
    date anchor a.word = date anchor b.word ↔ a = b := by
  simp [calendar, DialogueTrial.date_distinct]

example : date 7 "тумлу" = date 9 "тумло" ∧ date 7 "тум" = none := by decide

/-- Для обычного именного вопроса сохраняется прежнее чтение. Вопрос об
усталости требует того же подлежащего, связки и конечного показателя. -/
def copular (ws : Words) : Option CopularQuestions.Reading := do
  if let some reading := CopularQuestions.parse ws then return reading
  let [subject,"ри",adjective,marker] := ws | none
  guard (Voice.isParticipant subject && readWord adjective == some .tired &&
    (YesNoQuestions.parseCandidates ws.dropLast).isEmpty)
  let reading : CopularQuestions.Reading :=
    ⟨subject,.quality adjective,← Particles.readQuestion marker⟩
  guard (reading.render == ws)
  return reading

theorem existing_question {xs : Words} {r : CopularQuestions.Reading}
    (parsed : CopularQuestions.parse xs = some r) : copular xs = some r := by
  simp [copular, parsed]

example : copular ["а","ри","вэн","эм"] = some ⟨"а",.quality "вэн",.neutral⟩ ∧
    copular ["а","ри","вэну","эм"] = none ∧ copular ["а","ри","вэн"] = none := by decide

theorem contact (v : Contact) (future : Bool) :
    DialogueTrial.parseAsk none
        (["а", (Entry.contact v).word] ++ (if future then ["лу"] else []) ++ ["и","эм"]) =
      some ⟨.listener,v,future,.speaker⟩ := by cases v <;> cases future <;> decide

example : ContactPermission.readPrompt ["и","тал","вэл","а","эм"] =
      some ⟨⟨false,false,.hug,false⟩,.neutral⟩ ∧
    ContactPermission.readPrompt ["и","вэл","а","эм"] = none ∧
    DialogueTrial.repeatRequest ["малэ","мо","ролу","мит","то"] = some .near ∧
    DialogueTrial.alreadyHere ["мэс","а","ри","тоу","эм"] = some (.listener,"тоу",.neutral) ∧
    DialogueTrial.readRoles ["лав","или","нэн","тив"] = some [(.beside,"или"),(.behind,"тив")] ∧
    MorningTrial.parse ["а","мо","ри","лан","и","рэв","пур"] = some .before := by decide

section Thoughts
open ExpressionFrames (Model interpret)
variable {W : Type}

theorem supposition (m : Model W) (w : W) :
    interpret m w ["и",Entry.suppose.word,"тэ",Entry.danger.word,"эт"] =
      some (m.attitude w .speaker .suppose .implicit none m.danger) := by rfl

theorem presence (m : Model W) (w : W) :
    interpret m w ["и",Entry.imagine.word,"эн","лу","тэ",
      Entry.personState.word,"и","ло",Entry.inPresence.word,"а","эт"] =
      some (m.attitude w .speaker (.imagine .future) .implicit none
        (fun u => m.profile u .speaker .past .listener)) := by rfl

theorem manner (m : Model W) (w : W) :
    interpret m w ["и",Entry.live.word,"нал",Entry.manner.word,"эн","тэ","а","вэри","ло","эт"] =
      some (m.action w .speaker .implicit .live ∧ m.action w .listener .past .live ∧
        m.feature w .speaker .implicit .live .manner =
          m.feature w .listener .past .live .manner) := by rfl

theorem change_memory (m : Model W) (w : W) :
    interpret m w ["и",Entry.change.word,"роум","си","то",Entry.event.word,
      "на","и",Entry.keep.word,"то",Entry.event.word] =
      some (let h := m.history w .speaker .implicit
            h.1.trace ≠ h.2.trace ∧ h.1.event = h.2.event) := by rfl

/-- «Тэпо» требует содержания мысли. «Тэпу» задаёт основание сравнения.
Близость места сама по себе не передаёт переживания рядом с человеком. -/
example : ExpressionFrames.read ["и","тэпу","тэ","нэпо","эт"] = none ∧
    ExpressionFrames.read ["и","вэри","нал","тэпо","эн","тэ","а","вэри","ло","эт"] = none ∧
    ExpressionFrames.read ["тэсу","и","ло","лав","а"] = none ∧
    DialogueTrial.readRoles ["лав","а"] = some [(.beside,"а")] ∧
    DialogueTrial.readRoles ["лэмэ","а"] = none := by decide
end Thoughts

/-- Пожелание читается полностью и в ответе. Граница обращения передана
отдельно. Другая основа или другое число меняет предмет пожелания. -/
structure Greeting where
  address : Option String
  content : Wish
  firstRecipient : Nat
  secondRecipient : Nat
  deriving DecidableEq, Repr

def wish (words : Words) : Option Wish := do
  let w ← DialogueTrial.readWish words
  guard (readWord w.theme == some (.dream false))
  guard (readWord (w.theme ++ Morphology.pluralSuffix) == some (.dream true))
  return w

private def greetings (before now : Scene) (address first reply : Words) : Option Greeting := do
  let name ← match address with
    | [] => some none
    | ws => some <$> Morphology.readAffectionateAddress ws
  let a ← wish first
  let b ← wish reply
  guard (a == b)
  return ⟨name,a,before.turn.listener,now.turn.listener⟩

/-- Ни группу, ни направление жеста нельзя получить из одного «во».
Пустые поля не дают автоматической привязки к ближайшему предмету. -/
structure Context where
  indication : Option SelectionTrial.Indication := none
  people : List Nat := []
  group : List Nat := []
  address : Words := []

inductive Reading where
  | choice (offer : SelectionTrial.Offer)
  | indicated (claim : SelectionTrial.Claim)
  | mutual (verb : Voice.Verb)
  | story (question : StoryQuestion.Query)
  | greeting (pair : Greeting)
  deriving DecidableEq, Repr

private def interpret (before now : Scene) (first reply : Words) (c : Context) :
    Option Reading := do
  if !c.address.isEmpty then
    return .greeting (← greetings before now c.address first reply)
  match first with
  | "мо" :: _ => return .choice (← SelectionTrial.offer first reply)
  | "эмас" :: _ =>
    return .indicated (← SelectionTrial.resolve (.one before first) now (← c.indication) reply)
  | "эмир" :: _ =>
    guard (PairReplyTrial.grounded before now c.people c.group)
    return .mutual (← PairReplyTrial.matchReply first reply)
  | _ :: "мо" :: _ => return .story (← StoryOfferTrial.check (.one before first) now reply)
  | _ => return .greeting (← greetings before now [] first reply)

/-- Единственный незакрытый ход и проверка смены ролей нужны для связи
двух реплик. Отдельная реплика может иметь смысл и без такой связи. -/
def parse (live : Pending) (now : Scene) (reply : Words) (c : Context := {}) :
    Option Reading := do
  let (before,first) ← SelectionTrial.current live now
  interpret before now first reply c

theorem anchored {live : Pending} {now : Scene} {reply : Words} {c : Context} {r : Reading}
    (ok : parse live now reply c = some r) :
    ∃ before first, live = .one before first ∧ before.topic = now.topic ∧
      before.turn.speaker ≠ before.turn.listener ∧ now.turn.speaker = before.turn.listener ∧
      now.turn.listener = before.turn.speaker ∧ now.turn.referenceTime = before.turn.referenceTime := by
  unfold parse at ok
  obtain ⟨⟨before,first⟩, ready, _⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨link, topic, roles⟩ := (SelectionTrial.current_iff ..).mp ready
  exact ⟨before,first,link,topic, EmotionalReplies.reversed_roles roles⟩

private def a : Scene := ⟨⟨7,8,2⟩,5⟩
private def b := a.reverse

/-- 013. Отсутствие третьего хода оставляет выбор открытым. -/
private def water := ["мо","му","ил","куа","и"]
private def temperature := ["эмас","эн","пар","эла","нар"]

theorem water_choice : parse (.one a water) b temperature =
    some (.choice ⟨.water,"пар","нар"⟩) := by decide

theorem water_answer (w : String) :
    SelectionTrial.answerOffer [(a,water)] (.one b temperature) a [w] = some (.water,w) ↔
      w = "пар" ∨ w = "нар" := by
  let offer : SelectionTrial.Offer := ⟨.water,"пар","нар"⟩
  change offer.pick [w] = some (.water,w) ↔ _
  rw [SelectionTrial.pick_iff offer (by decide)]
  simp [offer]

example : parse (.one a water) b ["эмас","эн","пар","эу","нар"] = none ∧
    parse (.one a water) b ["эмас","эн","пар","эла","пар"] = none ∧
    parse (.many a) b temperature = none := by decide

/-- 038. Номер звезды задаётся указанием. Местоимение относится к сцене вопроса. -/
private def stars := ["эмас","эн","ариам","а","пи"]
private def sky (targets : List Nat) : Context :=
  { indication := some ⟨b,"ари",[1,2,3],.far,targets⟩ }

example : parse (.one a stars) b ["во"] (sky [2]) =
      some (.indicated ⟨a,.listener,.see,2⟩) ∧
    parse (.one a stars) b ["во"] (sky [2,3]) = none ∧
    parse (.one a stars) b ["во"] (sky [4]) = none ∧
    parse (.one a stars) b ["то"] (sky [2]) = none ∧
    parse (.one a stars) b ["во"] = none := by decide

/-- 078. Обратная связь утверждается ответом. Сам вопрос задаёт две роли. -/
private def lovers := ["эмир","мил","эмир"]
private def reciprocal := ["ила","мил","наа"]
private def couple : Context := { people := [7,8,9], group := [7,8] }

example : parse (.one a lovers) b reciprocal couple = some (.mutual .love) ∧
    parse (.one a lovers) b ["ила","пи","наа"] couple = none ∧
    parse (.one a lovers) b reciprocal {couple with group := [7,9]} = none := by decide

theorem two_directions (facts : PairReplyTrial.Facts) :
    PairReplyTrial.check (.one a lovers) b couple.people couple.group reciprocal facts = some true ↔
      (8,7) ∈ DialogueTrial.orderedAnswers couple.people (facts .love) ∧
      (7,8) ∈ DialogueTrial.orderedAnswers couple.people (facts .love) :=
  (PairReplyTrial.meaning (before := a) (now := b) (people := couple.people)
    (group := couple.group) (question := lovers) (reply := reciprocal) (v := .love)
    (by decide) (by decide) facts).1

/-- 094. «Лэм» задаёт тему. Уточнение сохраняет рассказчика и получателя,
при этом желание слушателя пока неизвестно. -/
private def request := ["а","мо","мит","мэра","куа","и"]
private def moon := ["и","мит","мэра","куа","а","лэм","ну","эм"]

example : parse (.one a request) b moon = some (.story ⟨.current,.speaker,.listener,some "ну"⟩) ∧
    parse (.one a (request ++ ["лэм","ар"])) b moon = none ∧
    parse (.one a request) b ["а","мит","мэра","куа","и","лэм","ну","эм"] = none ∧
    parse (.one a request) b ["и","мит","мэра","лэм","ну","куа","а","эм"] = none := by decide

theorem story_stays_open (value : Bool) :
    ∃ world, StoryQuestion.hear world moon = some value :=
  StoryOfferTrial.open_answer (live := .one a request) (now := b)
    (q := ⟨.current,.speaker,.listener,some "ну"⟩) (by decide) value

/-- 100. Участники меняются ролями, даже когда все слова повторены. -/
private def dreams := ["ал","мэмиам","куа","а"]

example : parse (.one a dreams) b dreams {address := ["арун"]} =
      some (.greeting ⟨some "ар",⟨"ал","мэми"⟩,8,7⟩) ∧
    parse (.one a dreams) b dreams = some (.greeting ⟨none,⟨"ал","мэми"⟩,8,7⟩) ∧
    parse (.one a dreams) b dreams {address := ["ар"]} = none ∧
    parse (.one a dreams) b ["на","куа","а"] = none ∧
    parse (.one a dreams) b ["ал","мэмиам","куа","и"] = none ∧
    parse (.one a dreams) a dreams = none ∧
    parse (.one a dreams) {b with topic := 6} dreams = none ∧
    parse (.one a dreams) ⟨⟨8,7,3⟩,5⟩ dreams = none := by decide

/-- В исходном общем разборе возможно пожелание сказок. Оно не входит
в рамку пожелания снов. -/
example : DialogueTrial.readWish ["ал","мэраам","куа","а"] = some ⟨"ал","мэра"⟩ ∧
    wish ["ал","мэраам","куа","а"] = none := by decide

end Laiu.Standard
