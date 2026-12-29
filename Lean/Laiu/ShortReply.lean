import Laiu.WarmTurns
import Laiu.DialogueDetails
import Laiu.DialogueTrial
import Laiu.ActionPair
import Laiu.PairReplyTrial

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

/-! A fragment may also supply a whole clause or an explicit complement.
    The frame retains the spoken punctuation of the first answer. -/
inductive Link where
  | owner | content | location | wish | path | repeat | follow
  | setting | take | request | soon | identify
  deriving DecidableEq, Repr

structure Continuation where
  link : Link
  cue : Words
  supplied : Words
  ending : Words
  deriving DecidableEq, Repr

def Continuation.render (c : Continuation) (payload : Words) : Words :=
  c.cue ++ c.supplied ++ payload ++ c.ending

/-- Neither a change of embedded polarity nor a change of owner can vanish
    when expanding a fragment in the same frame. -/
theorem continuation_injective (c : Continuation) (s t : Words) :
    c.render s = c.render t ↔ s = t := by simp [Continuation.render]

private def holder (w : String) : Bool :=
  (Possessives.parse [w]).any fun p => [Person.speaker,.listener,.inclusive].contains p

private def action (w : String) : Bool := movement w || everyday w

private def path (r p : String) : Bool :=
  ["ин","куа","эн"].contains r && (readPlace p).isSome

private def wishTail (v : String) : Words → Bool
  | [] => true
  | [r,p] => movement v && path r p
  | [r,p,w] => movement v && path r p && holder w
  | _ => false

private def inner (ws : Words) : Bool := Id.run do
  let "тэ" :: who :: rest := ws | return false
  if !((readClearPerson who).bind PolarityAnswers.replyPerson).isSome then return false
  let v :: tail := (if rest.head? == some "ли" then rest.tail else rest) | return false
  let (_,closing) := splitTime tail
  return action v && (closing.isEmpty || closing == ["эт"])

private def cueAndBody : Words → Words × Words
  | ["лулу",v] => (["лулу"],[v])
  | "луа" :: a :: "ри" :: t :: "ин" :: p :: "," :: ws => (["луа",a,"ри",t,"ин",p,","],ws)
  | a :: sep :: rest =>
    if (PolarityAnswers.readAnswer [a]).isSome && [",","."].contains sep
      then ([a,sep],rest) else ([],a :: sep :: rest)
  | ws => ([],ws)

def settingFrame (who v t item a time place : String) : Option Continuation := do
  let actor ← (readClearPerson who).bind PolarityAnswers.replyPerson
  if actor.clearWord == a && t == time && (splitTime [t]).2.isEmpty &&
      (readPlace place).isSome && ["пи","би","бис"].contains v && noun item then
    return ⟨.setting,["луа",a,"ри",time,"ин",place,","],[a,v,t],[]⟩
  else none

theorem time_clause_intact {who v t item a time place : String} {c : Continuation}
    (ok : settingFrame who v t item a time place = some c) :
    ∃ actor, (readClearPerson who).bind PolarityAnswers.replyPerson = some actor ∧
      actor.clearWord = a ∧ t = time ∧
      c.render [item] = ["луа",a,"ри",time,"ин",place,",",a,v,t,item] := by
  obtain ⟨actor, shifted, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i valid
    obtain rfl := Option.some.inj ok
    simp only [Bool.and_eq_true, beq_iff_eq] at valid
    exact ⟨actor, shifted, valid.1.1.1.1.1, valid.1.1.1.1.2, rfl⟩
  · contradiction

private def continuation (q spoken : Words) (shared : Bool) : Option Continuation := do
  let (cue,body) := cueAndBody spoken
  let confirmed := cue.head? == some "ла"
  let second := cue == ["ла","."]
  let subject := if q.head? == some "а" then q.tail else q
  match subject, body with
  | ["эмас",who,v,t], [item] =>
    let ["луа",a,"ри",time,"ин",p,","] := cue | none
    if q == subject then settingFrame who v t item a time p else none
  | ["сум",item,"эм"], ["мо","кэ"] =>
    if second && ["ил","вус"].contains item then return ⟨.take,cue,["а"],[item]⟩ else none
  | ["мо","ролу",v,"."], ["ролу",w,"лу"] =>
    if second && v == w && (movement v || v == "мит") then
      return ⟨.request,cue,["и"],[]⟩
    else none
  | "и" :: "мэу" :: "тэ" :: "а" :: v :: "лу" :: ending, [w] =>
    if q == subject && cue == ["лулу"] && movement v && v == w &&
       (ending == ["."] || ending == ["эт","."]) then return ⟨.soon,cue,["и"],[]⟩
    else none
  | [topic,"ри",a,n,"эм"], [b,m] =>
    if q == subject && shared && cue == ["ла",","] && ["то","во"].contains topic &&
        Morphology.adjectives.contains a && noun n && a == b && n == m then
      return ⟨.identify,cue,[topic,"ри"],[]⟩
    else none
  | [v,"лу","эм"], ["ми",w] =>
    if cue.isEmpty && movement v && v == w then return ⟨.wish,[],["и"],[]⟩ else none
  | ["ри",a,"эм"], ["ми",v,r,p,w] =>
    if second && (Morphology.adjectives.contains a || a == DialogueTrial.trialAdjective) &&
       movement v && path r p && holder w then return ⟨.wish,cue,["и"],[]⟩ else none
  | ["эмси",topic,"ри",item], [owner] =>
    if q == subject && cue.isEmpty && shared && ["во","то"].contains topic &&
        noun item && holder owner then
      return ⟨.owner,[],[topic,"ри",item],[]⟩
    else none
  | ["эмас",who,v], _ =>
    let p ← readClearPerson who
    let a ← PolarityAnswers.replyPerson p
    if q == subject && cue.isEmpty && ["нэм","ро"].contains v && inner body then
      return ⟨.content,[],[a.clearWord,v],[]⟩
    else none
  | ["та","тэ","эмбо",who,"ри","эт","эм"], ["ин",there] =>
    if cue.isEmpty && ["о","у","э"].contains who && (readPlace there).isSome then
      return ⟨.location,[],[who,"ри"],[]⟩
    else none
  | ["му",t,item,"куа","и","эм"], ["эмбо",w] =>
    if second && item == w && ["ил","вус"].contains item && (splitTime [t]).2.isEmpty then
      return ⟨.follow,cue,[],["ри"]⟩
    else none
  | ["ми",v,"эм"], "ми" :: w :: extra =>
    if (cue.isEmpty || second) && action v && action w && v != w && wishTail w extra then
      return ⟨.wish,cue,["и"],[]⟩
    else none
  | ["ми",v,"эм"], [r,p] =>
    if confirmed && movement v && path r p then return ⟨.path,cue,["и","ми",v],[]⟩ else none
  | "ри" :: "ин" :: item :: tail, [r,p] =>
    if q.head? == some "а" && cue.head? == some "ли" && ["ин","лав","бо"].contains r &&
        noun item && noun p && p != item &&
        (tail == ["эм"] || (tail.length == 2 && tail.getLast? == some "эм" &&
          tail.head?.any holder)) then
      return ⟨.location,cue,["и","ри"],[]⟩
    else none
  | ["ри",t,p,"эм"], ["ри",u,x] =>
    if q.head? == some "а" && second && shared && t == u && p == x &&
        (splitTime [t]).2.isEmpty && ["тоу","воу"].contains p then
      return ⟨.repeat,cue,["и"],[]⟩
    else none
  | ["и","тал",v,"куа","а","эм"], ["тал",w,"куа","и"] =>
    if q == subject && second && movement v && w == v then
      return ⟨.repeat,cue,["а"],[]⟩
    else none
  | _, _ => none

private def occupied : List String := Lexicon.entries.map (fun x => Phonology.withoutSoundLength x.1)

/-- Reject both repeated boundary sounds and an adjacent pair which becomes
    a core word after length loss. The browser also screens Atlas extensions. -/
def audible : Words → Bool
  | x :: y :: rest =>
      x.toList.getLast? != y.toList.head? &&
      !occupied.contains (Phonology.withoutSoundLength (x ++ y)) && audible (y :: rest)
  | _ => true

example : audible ["ли","ин"] = false ∧ audible ["а","ру"] = false := by decide

def extend (previous : History) (now : Turn) (spoken : Words) (shared : Bool) :
    Option Words := do
  let question ← WarmTurns.single previous now
  let c ← continuation question spoken shared
  let clear := if c.link == .setting then
      audible c.cue.dropLast && audible (cueAndBody spoken).2
    else audible (spoken.filter fun w => w != "," && w != ".")
  if !clear then none
  return c.render (cueAndBody spoken).2

theorem content_intact (who v : String) (payload : Words) :
    Continuation.render ⟨.content,[],[who,v],[]⟩ payload = [who,v] ++ payload := by
  simp [Continuation.render]

/-- The possessor answers the original speaker with a request about the
    same item. The request keeps the second person as its addressee. -/
theorem request_full {history : History} {now : Turn} {item : String}
    (h : WarmTurns.single history now = some ["сум",item,"эм"])
    (known : item ∈ ["ил","вус"]) :
    extend history now ["ла",".","мо","кэ"] false = some ["ла",".","а","мо","кэ",item] := by
  simp only [extend, h]
  simp at known
  rcases known with rfl | rfl <;> decide

theorem continuation_bound {history : History} {now : Turn} {w full : Words}
    {shared : Bool} (ok : extend history now w shared = some full) :
    ∃ earlier ws, history = [(earlier, ws)] ∧ earlier.speaker ≠ earlier.listener ∧
      now.speaker = earlier.listener ∧ now.listener = earlier.speaker ∧
      now.referenceTime = earlier.referenceTime := by
  obtain ⟨ws, single, _⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨earlier, h⟩ := WarmTurns.single_roles single
  exact ⟨earlier, ws, h⟩

/-! A qualified object and its owner. The owner is represented as a
    participant, so equal spellings in successive turns need not designate
    the same person. Only a speaker, listener or inclusive pair is stable. -/
structure Mention where
  verb : String
  time : Time
  property : Option String
  item : String
  owner : Option Person
  deriving DecidableEq, Repr

private def shortOwner (w : String) : Option Person := do
  let p ← Possessives.parse [w]
  if [Person.speaker,.listener,.inclusive].contains p && Possessives.renderShort p == [w] then
    some p
  else none

private def mention : Words → Option Mention
  | [] => none
  | v :: tail => do
    if !(sense v || ["ми","ву","нум","ро"].contains v) then none
    let (t,rest) := splitTime tail
    let prop := rest.head?.filter Morphology.adjectives.contains
    let item :: possessive := rest.drop prop.toList.length | none
    if !(noun item) then none
    match possessive with
    | [] => if prop.isSome then return ⟨v,t,prop,item,none⟩ else none
    | [w] => return ⟨v,t,prop,item,some (← shortOwner w)⟩
    | _ => none

def Mention.words (m : Mention) :=
  [m.verb] ++ m.time.words ++ m.property.toList ++ [m.item] ++
    m.owner.toList.flatMap Possessives.renderShort

def Mention.turn (m : Mention) : Option Mention := do
  match m.owner with
  | none => return m
  | some p => return { m with owner := some (← PolarityAnswers.replyPerson p) }

theorem turn_back {m n : Mention} (h : m.turn = some n) : n.turn = some m := by
  cases own : m.owner with
  | none => simp [Mention.turn, own] at h; subst n; simp [Mention.turn, own]
  | some p =>
    cases hp : PolarityAnswers.replyPerson p with
    | none => simp [Mention.turn, own, hp] at h
    | some q =>
      simp [Mention.turn, own, hp] at h
      subst n
      simp [Mention.turn, TurnReplies.shift_twice hp]
      rw [← own]

def Mention.correct (m : Mention) (word : String) : Option Mention := do
  if m.property.isSome && Morphology.adjectives.contains word && some word != m.property then
    return {m with property := some word}
  let p ← shortOwner word
  if m.owner.isSome && some p != m.owner then return {m with owner := some p}
  none

theorem single_detail {m n : Mention} {w : String} (ok : m.correct w = some n) :
    n.verb = m.verb ∧ n.time = m.time ∧ n.item = m.item ∧
      ((n.property ≠ m.property ∧ n.owner = m.owner) ∨
       (n.property = m.property ∧ n.owner ≠ m.owner)) := by
  unfold Mention.correct at ok
  split at ok
  · rename_i valid
    obtain rfl := Option.some.inj ok
    simp only [Bool.and_eq_true, bne_iff_ne] at valid
    exact ⟨rfl,rfl,rfl,Or.inl ⟨valid.2,rfl⟩⟩
  · obtain ⟨p, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · rename_i valid
      obtain rfl := Option.some.inj ok
      simp only [Bool.and_eq_true, bne_iff_ne] at valid
      exact ⟨rfl,rfl,rfl,Or.inr ⟨rfl,valid.2⟩⟩
    · contradiction

private def aboutItem (q spoken : Words) (shared : Bool) : Option Words := do
  let addressed := if q.head? == some "а" then q.tail else q
  match addressed, spoken with
  | ["мо","му",item,"куа","и","."], _ =>
    let ["ми",a,"эм"] := (if spoken.head? == some "а" then spoken.tail else spoken) | none
    if ["ил","вус"].contains item && Morphology.adjectives.contains a then
      return ["а","ми",a,item,"эм"]
    else none
  | [topic,"ри",item,w,"эм"], ["ли",",",x,"ри",place] =>
    let p ← shortOwner w
    let respondent ← PolarityAnswers.replyPerson p
    if shared && addressed == q && noun item && shortOwner x == some respondent &&
        ((topic == "то" && place == "воу") || (topic == "во" && place == "тоу")) then
      return ["ли",",",item,x,"ри",place]
    else none
  | _, ["на","и"] =>
    if q.head? != some "и" || q.getLast? != some "." then none
    let m ← mention q.tail.dropLast
    if m.owner.isNone then return ["на","и"] ++ m.words else none
  | _, _ =>
    if q.getLast? != some "эм" then none
    let m ← mention addressed.dropLast
    let n ← m.turn
    let (cue,body) := cueAndBody spoken
    match body with
    | ["на","эм"] =>
      if m.owner.isNone && cue.getLast? == some "." then return cue ++ ["а"] ++ n.words ++ ["эм"]
      else none
    | [x,"ри",quality] =>
      if cue == ["ла","."] && n.property.isNone && n.owner.isSome &&
          n.owner == shortOwner x && Morphology.adjectives.contains quality then
        return cue ++ [n.item] ++ body
      else none
    | [word] =>
      if cue.head? != some "ли" then none
      let updated ← n.correct word
      return cue ++ ["и"] ++ updated.words
    | _ => none

def reference (previous : History) (now : Turn) (spoken : Words) (shared : Bool) :
    Option Words := do
  let prior ← WarmTurns.single previous now
  let full ← aboutItem prior spoken shared
  if audible (spoken.filter fun w => w != "," && w != ".") then some full else none

/-! A direct question about perception supplies the respondent and the tense
    of the first verb. The second clause shares the subject, not the tense.
    Its own object, polarity and any time marker must be audible. -/
private def perception (v : String) := ["пи","би","бис"].contains v

def contactTime (q : Words) : Option Time := do
  let v :: rest := (if q.head? == some "а" then q.tail else q) | none
  let (t, tail) := splitTime rest
  if perception v && (tail == ["и","эм"] || tail == ["ас","и","эм"]) then some t else none

private def contrast : Words → Bool
  | [] => true
  | "эна" :: "ли" :: v :: more =>
    ["тим","рэл","нэм"].contains v && (splitTime more).2 == ["а"]
  | _ => false

def contact (previous : History) (now : Turn) (spoken : Words) : Option Words := do
  let q ← WarmTurns.single previous now
  let t ← contactTime q
  let v :: "а" :: rest := spoken | none
  if perception v && contrast rest && audible spoken then
    return ["и",v] ++ t.words ++ "а" :: rest
  else none

/-- In particular, no time or negation moves across эна. The actual first
    verb is supplied by the respondent, not copied from the question. -/
theorem contact_scope {previous : History} {now : Turn} {v : String} {rest full : Words}
    (got : contact previous now (v :: "а" :: rest) = some full) :
    ∃ q t, WarmTurns.single previous now = some q ∧ contactTime q = some t ∧
      full = ["и",v] ++ t.words ++ "а" :: rest := by
  obtain ⟨q, source, got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨t, time, got⟩ := Option.bind_eq_some_iff.mp got
  change (if perception v && contrast rest && audible (v :: "а" :: rest) then
    some (["и",v] ++ t.words ++ "а" :: rest) else none) = some full at got
  split at got
  · exact ⟨q,t,source,time,(Option.some.inj got).symm⟩
  · contradiction

/-! Immediate self-reports. The host supplies only the live, unquoted pair.
    No fact is filled by "I do not know". The next speaker's attitude has
    its own tense and polarity and is not an answer to a hidden question. -/
private def openFact : Words → Bool
  | [] => false
  | gap :: rest => Id.run do
    if gap == "эмбо" then
      match rest with
      | [thing] => if noun thing then return true
      | thing :: "ри" :: t => if noun thing && (splitTime t).2.isEmpty then return true
      | _ => pure ()
    let actor := rest.head?.bind readClearPerson
    let explicit := gap != "эмир" && (actor.bind PolarityAnswers.replyPerson).isSome
    let tail := if explicit then rest.tail else rest
    let together := gap == "эмлу" && actor == some .inclusive
    let again := together && tail.head? == some "ролу"
    let verb :: args := (if again then tail.tail else tail) | return false
    let (_,extra) := splitTime args
    if together && verb == "пи" then return extra == ["наа"]
    if again || !extra.isEmpty then return false
    if gap == "эмбо" && verb == "ри" then return true
    if gap == "эмас" then return sense verb || ["ро","ми","ву","нум"].contains verb
    return ["эмбо","эмкуа","эмэн","эмлу","эмир"].contains gap && movement verb

private def prediction (q : Words) : Bool := Id.run do
  let body := if q.head?.any (["и","а","ила"].contains ·) then q.tail else q
  let (v,words) ← match body with
    | "лип" :: "лу" :: verb :: rest => pure (verb,rest)
    | verb :: "лу" :: rest => pure (verb,rest)
    | _ => return false
  return (movement v && words == ["эм"]) || ((movement v || v == "ко") && words == ["ка","эм"])

private def directed (q : Words) : Bool := Id.run do
  let "и" :: outer := q | return false
  let v :: "тэ" :: "а" :: content := (if outer.head? == some "ли" then outer.tail else outer)
    | return false
  let event :: t := (if content.head? == some "ли" then content.tail else content) | return false
  let (_,closing) := splitTime t
  return ["ра","ро","мэу","нэм","тим"].contains v && action event &&
    (closing == ["."] || closing == ["эт","."])

private def ownReport (q spoken : Words) (shared : Bool) : Bool :=
  let addressed := if q.head? == some "а" then q.tail else q
  match spoken with
  | "ли" :: v :: time =>
    ["та","ро","тим"].contains v && (splitTime time).2.isEmpty && openFact q &&
      q.getLast? != some "эм"
  | [v] => ["мэу","нэм"].contains v && prediction q
  | [v,"а"] => ["тим","рэл"].contains v && directed q
  | "мэу" :: "тэ" :: "а" :: v :: "лу" :: ending =>
    action v && (ending.isEmpty || ending == ["эт"]) && q == "и" :: spoken ++ ["."]
  | ["ри","тоу"] =>
    shared && (addressed == ["мо","ри","тоу","."] || addressed == ["мо","ри","ри","тоу","."] ||
      q == ["а","мо","ри","лан","и","рэв","пур","."])
  | ["ла",",","ри","тоу"] =>
    shared && ((addressed.head? == some "бис" && (addressed.tail == ["эм"] ||
      addressed.tail == ["бис","эм"] || addressed.tail == ["и","эм"])) ||
      addressed == ["тун","и","эм"] || addressed == ["тун","лу","и","эм"])
  | _ => false

def personal (previous : History) (now : Turn) (spoken : Words) (shared : Bool) :
    Option Words := do
  let q ← WarmTurns.single previous now
  if ownReport q spoken shared && audible (spoken.filter (· != ",")) then
    match spoken with
    | "ла" :: "," :: details => return ["ла",",","и"] ++ details
    | _ => return "и" :: spoken
  else none

/-- Only the speaker is supplied. Every other word, including any negative
    marker and the explicit confirmation boundary, stays in its own clause. -/
theorem personal_keeps_payload {previous : History} {now : Turn} {spoken full : Words}
    {shared : Bool} (got : personal previous now spoken shared = some full) :
    full = "и" :: spoken ∨
      ∃ rest, spoken = ["ла",","] ++ rest ∧ full = ["ла",",","и"] ++ rest := by
  obtain ⟨q, _, got⟩ := Option.bind_eq_some_iff.mp got
  split at got
  · split at got
    · exact Or.inr ⟨_,rfl,(Option.some.inj got).symm⟩
    · exact Or.inl (Option.some.inj got).symm
  · contradiction

theorem personal_negation {previous : History} {now : Turn} {v : String} {time full : Words}
    {shared : Bool} (got : personal previous now ("ли" :: v :: time) shared = some full) :
    ∃ q, WarmTurns.single previous now = some q ∧ q.getLast? ≠ some "эм" ∧
      full = "и" :: "ли" :: v :: time := by
  obtain ⟨q, source, got⟩ := Option.bind_eq_some_iff.mp got
  split at got
  · rename_i ok
    simp only [ownReport, Bool.and_eq_true, bne_iff_ne] at ok
    exact ⟨q,source,ok.1.2,(Option.some.inj got).symm⟩
  · contradiction

/-- An echoed wish has the same words but the embedded listener is
    the previous speaker. This cannot license an unrelated new wish. -/
theorem reciprocal_hope {previous : History} {now : Turn} {v : String} {ending full : Words}
    {shared : Bool}
    (got : personal previous now ("мэу" :: "тэ" :: "а" :: v :: "лу" :: ending) shared = some full) :
    ∃ earlier, previous = [(earlier,full ++ ["."])] ∧
      now.speaker = earlier.listener ∧ now.listener = earlier.speaker ∧
      now.speaker ≠ now.listener := by
  obtain ⟨q, source, got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨earlier, prev, distinct, speaker, listener, _⟩ := WarmTurns.single_roles source
  split at got
  · rename_i ok
    simp only [ownReport, Bool.and_eq_true, beq_iff_eq] at ok
    refine ⟨earlier, ?_, speaker, listener, ?_⟩
    · rw [prev, ok.1.2, ← Option.some.inj got]
    · rw [speaker, listener]
      exact Ne.symm distinct
  · contradiction

theorem personal_here {previous : History} {now : Turn} {spoken full : Words}
    {shared : Bool} (got : personal previous now spoken shared = some full)
    (here : spoken = ["ри","тоу"] ∨ spoken = ["ла",",","ри","тоу"]) : shared = true := by
  obtain ⟨q, _, got⟩ := Option.bind_eq_some_iff.mp got
  split at got
  · rename_i ok
    rcases here with rfl | rfl <;> cases shared <;> simp [ownReport] at ok ⊢
  · contradiction

/-- The only new assertion is the respondent's presence now. A bare
    location does not promise to stay until the requested deadline. -/
theorem personal_presence {previous : History} {now : Turn} {spoken full : Words}
    {shared : Bool} (got : personal previous now spoken shared = some full)
    (here : spoken = ["ри","тоу"] ∨ spoken = ["ла",",","ри","тоу"]) :
    shared = true ∧ ∃ before q, previous = [(before,q)] ∧ before.speaker ≠ before.listener ∧
      now.speaker = before.listener ∧ now.listener = before.speaker ∧
      now.referenceTime = before.referenceTime ∧ full = spoken.dropLast.dropLast ++ ["и","ри","тоу"] := by
  refine ⟨personal_here got here,?_⟩
  obtain ⟨q, single, got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨before, history, ne, hs, hl, ht⟩ := WarmTurns.single_roles single
  refine ⟨before,q,history,ne,hs,hl,ht,?_⟩
  split at got
  · rcases here with rfl | rfl <;> exact (Option.some.inj got).symm
  · contradiction

/-! The shared pair distinguishes “each other” from a change of initiative.
    Keep the reciprocal marker or the correcting actor and verb audible.
    Test all two-word boundaries of these short cores for alternate cuts. -/
private def clearJoins : Words → Bool
  | x :: y :: rest => ActionPair.seam ShortJoin.occupied x y && clearJoins (y :: rest)
  | _ => true

private def directedVerb (v : String) : Option Voice.Verb := do
  let a ← Voice.readVerb v
  if a == .build then none else some a

def pairVerb : Words → Option Voice.Verb
  | ["и",v,"а","эм"] | ["и",v,"ас","а","эм"]
  | ["а",v,"и","эм"] | ["а",v,"ас","и","эм"]
  | [v,"и","эм"] | [v,"ас","и","эм"] => directedVerb v
  | ws => DialogueTrial.askPair ws

def both (previous : History) (now : Turn) (spoken : Words) : Option Words := do
  let q ← WarmTurns.single previous now
  let v ← pairVerb q
  if spoken == ["ила","наа"] && clearJoins spoken then
    some ["ила",v.word,"наа"]
  else none

/-- Parse the restored clause independently. Its truth on just this
    pair requires the two directed facts, including the converse. -/
theorem both_edges {history : History} {now : Turn} {w full : Words}
    (ok : both history now w = some full) (facts : Voice.Verb → Nat → Nat → Prop) :
    ∃ q v, WarmTurns.single history now = some q ∧ pairVerb q = some v ∧
      w = ["ила","наа"] ∧ Binding.parse full = some (PairReplyTrial.reciprocal v) ∧
      (Binding.relates (PairReplyTrial.reciprocal v).link
        (fun p => p = now.speaker ∨ p = now.listener) (facts v) ↔
        facts v now.speaker now.listener ∧ facts v now.listener now.speaker) := by
  obtain ⟨q, single, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v, action, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i h
    obtain ⟨_, _, ne, hs, hl, _⟩ := WarmTurns.single_roles single
    have distinct : now.speaker ≠ now.listener := by rw [hs, hl]; exact ne.symm
    refine ⟨q,v,single,action,?_,?_,Binding.reciprocal_pair distinct _⟩
    · exact eq_of_beq (Bool.and_eq_true_iff.mp h).1
    · rw [← Option.some.inj ok]
      cases v <;> decide
  · contradiction

private def offer (q : Words) : Option (Time × String) := do
  let "му" :: rest := (if q.head? == some "а" then q.tail else q) | none
  let (t, [item,"куа","и","эм"]) := splitTime rest | none
  if noun item then some (t,item) else none

private theorem offered_words {q : Words} {t : Time} {item : String}
    (seen : offer q = some (t,item)) :
    (if q.head? == some "а" then q.tail else q) =
      ["му"] ++ t.words ++ [item,"куа","и","эм"] ∧ noun item = true := by
  unfold offer at seen
  split at seen <;> try contradiction
  rename_i rest src
  split at seen <;> try contradiction
  rename_i time obj parsed
  split at seen <;> try contradiction
  rename_i allowed
  cases Option.some.inj seen
  have join : (splitTime rest).1.words ++ (splitTime rest).2 = rest := by
    unfold splitTime; split <;> rfl
  rw [parsed] at join
  exact ⟨by rw [src]; simpa using congrArg (List.cons "му") join.symm,allowed⟩

def taking (previous : History) (now : Turn) (spoken : Words) : Option Words := do
  let q ← WarmTurns.single previous now
  let info ← offer q
  let "ли" :: stop :: body := spoken | none
  if [",","."].contains stop && body == ["а","кэ"] ++ info.1.words && clearJoins body then
    some (spoken ++ [info.2,"эн","и"])
  else none

/-- The earlier speaker takes from the new one. The question's item,
    the time at which it was transferred and the denial all survive. -/
theorem taking_roles {history : History} {now : Turn} {spoken full : Words}
    (ok : taking history now spoken = some full) :
    ∃ before q, ∃ t : Time, ∃ item stop, history = [(before,q)] ∧
      ((if q.head? == some "а" then q.tail else q) =
        ["му"] ++ t.words ++ [item,"куа","и","эм"] ∧ noun item = true) ∧
      before.speaker = now.listener ∧ before.listener = now.speaker ∧
      before.referenceTime = now.referenceTime ∧
      spoken = ["ли",stop,"а","кэ"] ++ t.words ∧ full = spoken ++ [item,"эн","и"] := by
  obtain ⟨q, single, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨t,item⟩, seen, matched⟩ := Option.bind_eq_some_iff.mp rest
  clear ok rest
  obtain ⟨before, history, _, hs, hl, ht⟩ := WarmTurns.single_roles single
  split at matched
  · rename_i stop body
    split at matched
    · rename_i h
      have same := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
      refine ⟨before,q,t,item,stop,history,offered_words seen,hl.symm,hs.symm,ht.symm,
        ?_,(Option.some.inj matched).symm⟩
      rw [same]; rfl
    · contradiction
  · contradiction

#guard clearJoins ["а","кэ","ло"] && !clearJoins ["а","кэ","лу"] &&
    !clearJoins ["а","му","ло"]

/-! An immediate echo of an attitude differs from a reciprocal claim.
    Wishes keep their quality but bind the recipient in the new turn. -/
private def attitude (v : String) := ["мил","мэло","тим","рэл","ро"].contains v

def feeling (previous : History) (now : Turn) (spoken : Words) : Option Words := do
  let q ← WarmTurns.single previous now
  let [v] := spoken | none
  if attitude v && (q == [v,"и","эм"] || q == ["а",v,"и","эм"]) then
    some ["и",v,"а"]
  else none

/-- Only the questioner's addressee attests to the feeling. -/
theorem one_direction {history : History} {now : Turn} {spoken full : Words}
    (ok : feeling history now spoken = some full) :
    ∃ before q v, history = [(before,q)] ∧ before.speaker ≠ before.listener ∧
      now.speaker = before.listener ∧ now.listener = before.speaker ∧
      now.referenceTime = before.referenceTime ∧
      (q = [v,"и","эм"] ∨ q = ["а",v,"и","эм"]) ∧
      spoken = [v] ∧ full = ["и",v,"а"] := by
  obtain ⟨q, single, got⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨before, history, ne, hs, hl, ht⟩ := WarmTurns.single_roles single
  split at got
  · rename_i v
    split at got
    · rename_i h
      refine ⟨before,q,v,history,ne,hs,hl,ht,?_,rfl,(Option.some.inj got).symm⟩
      simpa using (Bool.and_eq_true_iff.mp h).2
    · contradiction
  · contradiction

def dreamWish (previous : History) (now : Turn) (spoken : Words) : Option Words := do
  let q ← WarmTurns.single previous now
  let wish ← DialogueTrial.readWish q.dropLast
  if (["ал","сим"].contains wish.quality && wish.theme == "мэми" && clearJoins spoken) &&
      q == wish.words ++ ["."] && spoken == ["на","мэмиам"] then
    some wish.words
  else none

theorem return_wish {history : History} {now : Turn} {spoken full : Words}
    (ok : dreamWish history now spoken = some full) :
    ∃ before wish, history = [(before,full ++ ["."])] ∧
      now.speaker = before.listener ∧ now.listener = before.speaker ∧
      now.referenceTime = before.referenceTime ∧
      DialogueTrial.readWish full = some wish ∧ full = wish.words ∧
      spoken = ["на","мэмиам"] := by
  obtain ⟨q, first, got⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨wish, parsed, got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨before, history, _, hs, hl, ht⟩ := WarmTurns.single_roles first
  split at got
  · rename_i h
    obtain ⟨sides, answer⟩ := Bool.and_eq_true_iff.mp h
    have same := eq_of_beq (Bool.and_eq_true_iff.mp sides).2
    have wording := (Option.some.inj got).symm
    rw [same, ← wording] at history parsed
    exact ⟨before,wish,history,hs,hl,ht,by simpa using parsed,wording,eq_of_beq answer⟩
  · contradiction

/-! Only the action is borrowed from a question about desire or permission.
    Both the answer and the invitation remain overt. -/
private def jointAction : Words → Option String
  | ["ми",v,"эм"] | ["а","ми",v,"эм"]
  | ["и","тал",v,"эм"] | ["и","тал",v,"лан","а","эм"] =>
    if action v then some v else none
  | _ => none

def invitation (previous : History) (now : Turn) (spoken : Words) : Option Words := do
  let q ← WarmTurns.single previous now
  let v ← jointAction q
  if spoken == ["ла",",","ила","мо"] || spoken == ["ла",".","ила","мо"] then
    some (spoken ++ [v])
  else none

theorem invitation_keeps_both {history : History} {now : Turn} {spoken full : Words}
    (ok : invitation history now spoken = some full) :
    ∃ before q v pause, history = [(before,q)] ∧ before.speaker ≠ before.listener ∧
      now.speaker = before.listener ∧ now.listener = before.speaker ∧
      now.referenceTime = before.referenceTime ∧ jointAction q = some v ∧
      spoken = ["ла",pause,"ила","мо"] ∧ full = ["ла",pause,"ила","мо",v] := by
  obtain ⟨q, single, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v, action, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨before, history, ne, hs, hl, ht⟩ := WarmTurns.single_roles single
  split at ok
  · rename_i h
    obtain h | h := Bool.or_eq_true_iff.mp h
    · obtain rfl := eq_of_beq h
      exact ⟨before,q,v,",",history,ne,hs,hl,ht,action,rfl,(Option.some.inj ok).symm⟩
    · obtain rfl := eq_of_beq h
      exact ⟨before,q,v,".",history,ne,hs,hl,ht,action,rfl,(Option.some.inj ok).symm⟩
  · contradiction

/-- A new story topic is possible only at the two clear joins of the spoken
    question. Keep the vocabulary explicit so the current Atlas can supply it. -/
structure Topics where
  nouns : Std.HashSet String
  occupied : Std.HashSet String

def Topics.ofWords (nouns words : Words) : Topics :=
  ⟨Std.HashSet.ofList nouns, Std.HashSet.ofList (words.map Phonology.withoutSoundLength)⟩

def Topics.clear (lex : Topics) (w : String) : Bool :=
  lex.nouns.contains w && ActionPair.seam lex.occupied "лэм" w &&
    ActionPair.seam lex.occupied w "эм" &&
    !lex.occupied.contains (Phonology.withoutSoundLength ("лэм" ++ w ++ "эм")) &&
    (Phonology.unwantedResemblance ["лэм",w,"эм"]).isNone

def storyFollowUp (lex : Topics) (previous : History) (now : Turn) (spoken : Words) :
    Option Words := do
  let q ← WarmTurns.single previous now
  let ["лэм",topic,"эм"] := spoken | none
  if (q == ["а","мо","мит","мэра","куа","и","."] ||
      q == ["мо","мит","мэра","куа","и","."]) && lex.clear topic then
    some ["и","мит","мэра","куа","а","лэм",topic,"эм"]
  else none

/-- "About the moon?" leaves the story pending. The requester is the
    recipient and the proposed storyteller is the new speaker. -/
theorem story_roles {lex : Topics} {history : History} {now : Turn} {spoken full : Words}
    (ok : storyFollowUp lex history now spoken = some full) :
    ∃ before q topic, history = [(before,q)] ∧ before.speaker ≠ before.listener ∧
      now.speaker = before.listener ∧ now.listener = before.speaker ∧
      now.referenceTime = before.referenceTime ∧
      (q = ["а","мо","мит","мэра","куа","и","."] ∨ q = ["мо","мит","мэра","куа","и","."]) ∧
      lex.clear topic = true ∧ spoken = ["лэм",topic,"эм"] ∧
      full = ["и","мит","мэра","куа","а","лэм",topic,"эм"] := by
  obtain ⟨q, single, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨before, history, ne, hs, hl, ht⟩ := WarmTurns.single_roles single
  split at ok
  · rename_i topic _
    split at ok
    · rename_i h
      obtain ⟨source, clear⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨before,q,topic,history,ne,hs,hl,ht,?_,clear,rfl,(Option.some.inj ok).symm⟩
      simpa using source
    · contradiction
  · contradiction

/-! A positive answer about what is in sight can add a separate fact.
    Keep the referent overt in both turns, even in the shortest form. -/
structure Sight where
  topics : Topics
  agents : Std.HashSet String
  qualities : Std.HashSet String

def Sight.ofWords (lex : Topics) (agents qualities : Words) : Sight :=
  ⟨lex, Std.HashSet.ofList agents, Std.HashSet.ofList qualities⟩

private def Sight.property (lex : Sight) (topic : String) : Words → Bool
  | [adj] => lex.qualities.contains adj && ActionPair.seam lex.topics.occupied topic adj
  | ["ин",place] =>
    lex.topics.nouns.contains place && ActionPair.seam lex.topics.occupied topic "ин" &&
      ActionPair.seam lex.topics.occupied "ин" place
  | _ => false

private def Sight.clear (lex : Sight) (topic : String) (suffix : Words) : Bool :=
  let pool := lex.topics.occupied
  let body := topic :: suffix
  (lex.topics.nouns.contains topic || lex.agents.contains topic) && lex.property topic suffix &&
    topic.toList.head? != some 'а' &&
    !pool.contains (Phonology.withoutSoundLength ("ла" ++ topic)) &&
    !pool.contains (Phonology.withoutSoundLength (String.join body)) &&
    !pool.contains (Phonology.withoutSoundLength ("ла" ++ String.join body)) &&
    (Phonology.unwantedResemblance ("ла" :: body)).isNone

def sightReport (lex : Sight) (previous : History) (now : Turn) (spoken : Words) :
    Option Words := do
  let q ← WarmTurns.single previous now
  let "ла" :: pause :: topic :: description := spoken | none
  if (q == ["а","пи",topic,"эм"] || q == ["пи",topic,"эм"]) &&
      (pause == "," || pause == ".") && lex.clear topic description then
    return "ла" :: pause :: topic :: "ри" :: description
  else none

/-- The answer still affirms the perception, and the added statement has
    the exact object of that perception as its subject. -/
theorem sight_report_scope {lex : Sight} {history : History} {now : Turn} {spoken full : Words}
    (ok : sightReport lex history now spoken = some full) :
    ∃ before q pause topic description, history = [(before,q)] ∧ before.speaker ≠ before.listener ∧
      now.speaker = before.listener ∧ now.listener = before.speaker ∧
      now.referenceTime = before.referenceTime ∧
      (q = ["а","пи",topic,"эм"] ∨ q = ["пи",topic,"эм"]) ∧
      (pause = "," ∨ pause = ".") ∧ lex.clear topic description = true ∧
      spoken = "ла" :: pause :: topic :: description ∧
      full = "ла" :: pause :: topic :: "ри" :: description := by
  obtain ⟨q, single, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨before, history, ne, hs, hl, ht⟩ := WarmTurns.single_roles single
  split at ok
  · rename_i pause topic description _
    split at ok
    · rename_i h
      obtain ⟨source, clear⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨before,q,pause,topic,description,history,ne,hs,hl,ht,?_,?_,clear,rfl,(Option.some.inj ok).symm⟩
      · simpa using (Bool.and_eq_true_iff.mp source).1
      · simpa using (Bool.and_eq_true_iff.mp source).2
    · contradiction
  · contradiction

/-- “How?” asks for the manner of the action. Neither time, frequency,
    nor the adjective underlying an adverb can fill this position. -/
def describesHow (v adverb : String) : Bool :=
  (movement v || v == "мит" || v == "вэл") &&
    (["мулому","ратэс","сиу","носу","лику"].contains adverb ||
     v == "мит" && ["тарону","тисэку"].contains adverb)

def mannerTarget (v person : String) : Words :=
  if v == "вэл" then [person] else []

def manner (previous : History) (now : Turn) (spoken : Words) : Option Words := do
  let q ← WarmTurns.single previous now
  let v ← q[2]?
  let [how] := spoken | none
  let t := (splitTime (q.drop 3)).1
  if describesHow v how && q == ["эмти","а",v] ++ t.words ++ mannerTarget v "и" then
    return ["и",v] ++ t.words ++ mannerTarget v "а" ++ [how]
  else none

/-- Both participants keep their roles through the speaker switch.
    The tense is exactly the same, including an unmarked tense. -/
theorem manner_roles {history : History} {now : Turn} {spoken full : Words}
    (ok : manner history now spoken = some full) :
    ∃ before v t how, history = [(before,["эмти","а",v] ++ Time.words t ++
      mannerTarget v "и")] ∧
      before.speaker ≠ before.listener ∧ now.speaker = before.listener ∧
      now.listener = before.speaker ∧ now.referenceTime = before.referenceTime ∧
      spoken = [how] ∧ describesHow v how = true ∧
      full = ["и",v] ++ t.words ++ mannerTarget v "а" ++ [how] := by
  obtain ⟨q, single, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨before, history, ne, hs, hl, ht⟩ := WarmTurns.single_roles single
  obtain ⟨v, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · dsimp only at ok
    split at ok
    · rename_i h
      obtain ⟨valid, source⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨before,v,(splitTime (q.drop 3)).1,_,?_,ne,hs,hl,ht,rfl,valid,(Option.some.inj ok).symm⟩
      exact history.trans (congrArg (fun ws => [(before,ws)]) (eq_of_beq source))
    · contradiction
  · contradiction

theorem frequency_not_manner (v : String) : describesHow v "нутану" = false := by
  simp [describesHow]

/-- “May I come to you?” — “Yes. You may.” The speaker granting
    permission stays the destination, never the mover. -/
def granting (lex : Topics) (previous : History) (now : Turn) (spoken : Words) :
    Option Words := do
  let q ← WarmTurns.single previous now
  let ["и","тал",v,"куа","а","эм"] := q | none
  let ["ла",pause,"тал"] := spoken | none
  if (pause == "." || pause == ",") && movement v &&
      ActionPair.seam lex.occupied "ла" "тал" &&
      (Phonology.unwantedResemblance ["ла","тал"]).isNone then
    return ["ла",pause,"а","тал",v,"куа","и"]
  else none

theorem granting_roles {lex : Topics} {history : History} {now : Turn} {spoken full : Words}
    (ok : granting lex history now spoken = some full) :
    ∃ before pause v, history = [(before,["и","тал",v,"куа","а","эм"])] ∧
      before.speaker ≠ before.listener ∧ now.speaker = before.listener ∧
      now.listener = before.speaker ∧ now.referenceTime = before.referenceTime ∧
      (pause = "." ∨ pause = ",") ∧ movement v = true ∧
      ActionPair.seam lex.occupied "ла" "тал" = true ∧
      spoken = ["ла",pause,"тал"] ∧ full = ["ла",pause,"а","тал",v,"куа","и"] := by
  obtain ⟨q, single, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨before, history, ne, hs, hl, ht⟩ := WarmTurns.single_roles single
  split at ok
  · rename_i v
    split at ok
    · rename_i pause _
      split at ok
      · rename_i h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨mark, travels⟩, audible⟩, _⟩ := h
        exact ⟨before,pause,v,history,ne,hs,hl,ht,mark,travels,audible,rfl,(Option.some.inj ok).symm⟩
      · contradiction
    · contradiction
  · contradiction

/-- A request to come to the first speaker. The respondent must say
    both "yes" and the very same motion verb, in a fresh exchange. -/
def approaching (lex : Topics) (previous : History) (now : Turn) (spoken : Words) :
    Option Words := do
  let q ← WarmTurns.single previous now
  let ["ла",pause,v] := spoken | none
  if (q == ["а","мо",v,"куа","и","."] || q == ["мо",v,"куа","и","."]) &&
      (pause == "." || pause == ",") && movement v &&
      ActionPair.seam lex.occupied "ла" v &&
      (Phonology.unwantedResemblance ["ла",v]).isNone then
    return ["ла",pause,"и",v,"куа","а"]
  else none

/-- «Куа и» and «куа а» denote the same destination after the roles
    switch. The time of the request and its verb are preserved as well. -/
theorem approaching_roles {lex : Topics} {history : History} {now : Turn} {spoken full : Words}
    (ok : approaching lex history now spoken = some full) :
    ∃ before q pause v, history = [(before,q)] ∧ before.speaker ≠ before.listener ∧
      now.speaker = before.listener ∧ now.listener = before.speaker ∧
      now.referenceTime = before.referenceTime ∧
      (q = ["а","мо",v,"куа","и","."] ∨ q = ["мо",v,"куа","и","."]) ∧
      (pause = "." ∨ pause = ",") ∧ movement v = true ∧
      ActionPair.seam lex.occupied "ла" v = true ∧
      spoken = ["ла",pause,v] ∧ full = ["ла",pause,"и",v,"куа","а"] := by
  obtain ⟨q, single, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨before, history, ne, hs, hl, ht⟩ := WarmTurns.single_roles single
  split at ok
  · rename_i pause v _
    split at ok
    · rename_i h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨request, mark⟩, travels⟩, audible⟩, _⟩ := h
      exact ⟨before,q,pause,v,history,ne,hs,hl,ht,request,mark,travels,audible,rfl,(Option.some.inj ok).symm⟩
    · contradiction
  · contradiction

end Laiu.ShortReply
