import Laiu.WarmTurns
import Laiu.DialogueDetails
import Laiu.DialogueTrial

/-! Additional two-speaker readings. A boundary after an answer must already
    have been heard. The outer answer and the nested clause never share a
    negation. Atlas extensions, terms of endearment and sound screening live
    in the surface reader. Here the noun alphabet is Morphology's core. -/
namespace Laiu.ShortReply

open Syntax Particles
open WarmTurns (History Words)
open EmotionalReplies (Turn)

inductive Slot where
  | actor | patient | predicate | pace | time | complement
  deriving DecidableEq, Repr

/-- Fill a single slot in the respondent's frame. -/
structure Change where
  slot : Slot
  left : Words
  right : Words
  given : Words
  deriving DecidableEq, Repr

def Change.fill (c : Change) (ws : Words) := c.left ++ ws ++ c.right

theorem unique_filling (c : Change) (x y : Words) :
    c.fill x = c.fill y ↔ x = y := by
  simp [Change.fill]

/-- The extra statement is asserted in its own right. -/
structure Exchange where
  answer : Answer
  asked : Words
  change : Change
  deriving DecidableEq, Repr

def Exchange.statement (e : Exchange) := e.change.fill e.change.given

/-- Each evaluator interprets pronouns from its own speaker's position. -/
def Exchange.claim (e : Exchange) (before now : Words → Bool) : Bool :=
  e.answer.correct (before e.asked) && now e.statement

theorem scope (e : Exchange) (before now : Words → Bool) :
    e.claim before now = true ↔
      (before e.asked = (e.answer == .confirm)) ∧ now e.statement = true := by
  cases e with
  | mk ans asked c =>
    cases ans <;> cases h : before asked <;> simp [Exchange.claim, Answer.correct, h]

theorem addressed {a b : Person} (h : PolarityAnswers.replyPerson a = some b) :
    PolarityAnswers.replyPerson b = some a := TurnReplies.shift_twice h

def movement (v : String) := [Travel.go, .returnTo, .move].any (·.word == v)
def everyday (v : String) := ["но","ву","нум"].contains v
def sense (v : String) := ["пи","би","бис","ко"].contains v
def noun (w : String) := (Morphology.readNounForm w).isSome
def hour (w : String) := ["аруу","нуу"].contains w
def moment (w : String) := ["лоло","лэлэ","лулу"].contains w
def day (w : String) := (DialogueTrial.readDay w).isSome
def dated (w : String) := day w || hour w || moment w

def compatible (w : String) (t : Time) : Bool :=
  hour w || t == .implicit || t.words.any (w.endsWith ·)

def splitTime : Words → Time × Words
  | "лу" :: rest => (.future,rest)
  | "ло" :: rest => (.past,rest)
  | "лэ" :: rest => (.present,rest)
  | rest => (.implicit,rest)

def speaker (p : Person) := [Person.speaker,.listener].contains p

def timed (body : Words) (t : Time) (atStart : Bool) (date : String)
    (reply : Words) : Option Change := do
  let next :: more := reply | none
  if next == date || !(compatible next t && compatible date t) then none
  if day date && day next && atStart then
    match more with
    | [] => return ⟨.time,[],body,[next]⟩
    | [h] => if hour h then return ⟨.time,[],body ++ [h],[next]⟩ else none
    | _ => none
  if !more.isEmpty || !((hour date && hour next) || (moment date && moment next) ||
      (day date && day next)) then none
  return if atStart then ⟨.time,[],body,[next]⟩ else ⟨.time,body,[],[next]⟩

theorem calendar (old next : DialogueTrial.Day) (anchor : Int) (different : old ≠ next) :
    old.atDate anchor ≠ next.atDate anchor :=
  fun eq => different ((DialogueTrial.date_distinct old next anchor).mp eq)

def verdict (ans : Answer) (asked : Words) (reply : Words) (sharedPlace : Bool) :
    Option Change := do
  let x :: rest := reply | none
  if let [topic,"ри",value] := asked then
    let pointed := sharedPlace && ["то","во"].contains topic
    if ans == .deny && rest.isEmpty && x != value &&
        (((pointed || noun topic) && Morphology.adjectives.contains value &&
          Morphology.adjectives.contains x) || (pointed && noun value && noun x)) then
      return ⟨.complement,[topic,"ри"],[],reply⟩
    else none
  let first :: tail := asked | none
  let initial := dated first
  let words := if initial then tail else asked
  let a :: more := words | none
  let person := readClearPerson a
  let actor ← PolarityAnswers.replyPerson (person.getD .listener)
  let verb :: afterVerb := (if person.isSome then more else words) | none
  let (t,args) := splitTime afterVerb
  let action := verb :: t.words
  let body := actor.clearWord :: action
  if initial then
    if ans == .deny && movement verb && args.isEmpty && (!day first || person.isSome) then
      return ← timed body t true first reply
    else none
  if ans == .confirm then
    let [patient] := rest | none
    let target ← readPerson (← args.getLast?)
    let other ← PolarityAnswers.replyPerson target
    if sense verb && sense x && x != verb && speaker target && other != actor &&
        (args == [target.word] || args == ["ас",target.word]) && patient == other.word then
      return ⟨.predicate,[actor.clearWord],t.words ++ [patient],[x]⟩
    else none
  if args.isEmpty && rest.isEmpty && (movement verb || everyday verb) then
    let subject ← readClearPerson x
    let _ ← PolarityAnswers.replyPerson subject
    if subject != actor && actor != .inclusive && subject != .inclusive then
      return ⟨.actor,[],action,[x]⟩
    else none
  let [old] := args | none
  if movement verb then
    if hour old || moment old then return ← timed body t false old reply
    let prior ← DialogueDetails.readPace old
    let next ← DialogueDetails.readPace x
    if prior != next && rest.isEmpty then return ⟨.pace,body,[],[next.word]⟩ else none
  if noun old && noun x && old != x && (sense verb || ["нум","ву","ми"].contains verb) &&
      (rest.isEmpty || (sense verb && rest == ["бу"])) then
    return ⟨.patient,body,[],reply⟩
  none

def read (previous : History) (now : Turn) (spoken : Words) (sharedPlace : Bool) :
    Option Exchange := do
  let question ← WarmTurns.single previous now
  if question.getLast? != some "эм" then none
  let cue :: boundary :: rest := spoken | none
  if !(boundary == "," || boundary == ".") then none
  let answer ← PolarityAnswers.readAnswer [cue]
  let asked := question.dropLast
  return ⟨answer,asked,← verdict answer asked rest sharedPlace⟩

theorem one_question {history : History} {now : Turn} {w : Words}
    {shared : Bool} {e : Exchange} (ok : read history now w shared = some e) :
    ∃ earlier ws, history = [(earlier, ws)] ∧ earlier.speaker ≠ earlier.listener ∧
      now.speaker = earlier.listener ∧ now.listener = earlier.speaker ∧
      now.referenceTime = earlier.referenceTime := by
  obtain ⟨ws, single, _⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨earlier, h⟩ := WarmTurns.single_roles single
  exact ⟨earlier, ws, h⟩

end Laiu.ShortReply
