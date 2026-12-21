import Laiu.Restriction
import Laiu.EmotionalContent

/-! RESTR-01. Optional extension, isolated from the canonical analyzers.
    One focus per simple clause, independent choices across frames. -/
namespace Laiu.RestrictionReview
open Syntax (Person)
open EmotionalContent (Header ContentVerb Statement)
open Particles (Question Answer)
open Restriction (marker Only)

abbrev Words := List String

inductive Focus where
  | actor | verb | content
  deriving DecidableEq, Repr

inductive Body where
  | transfer (leaf : Restriction.Reading)
  | report (head : Header) (focus : Option Focus) (question : Option Question) (child : Body)
  deriving DecidableEq, Repr

structure Message where
  body : Body
  question : Option Question := none
  deriving DecidableEq, Repr

private def mark (slot : Option Focus) (role : Focus) :=
  if slot == some role then [marker] else []

private def Body.render : Body → Option Words
  | .transfer leaf => (Restriction.render leaf).map Pronouns.normalize
  | .report h focus q child => do
    return [h.subject.word] ++ mark focus .actor ++ h.render.tail ++ mark focus .verb ++
      ["тэ"] ++ (← child.render) ++ (q.map Question.word).toList ++ ["эт"] ++ mark focus .content

def Message.words (m : Message) : Option Words := do
  return (← m.body.render) ++ (m.question.map Question.word).toList

/-- The canonical parser below supplies the header, valency and question
    level. Read marks in their original positions. A trailing marker after
    эт belongs to the caller, never the child. -/
private def report (next : Words → Option Body) (h : Header) (q : Option Question)
    (ws : Words) : Option Body := do
  let n := ws.findIdx (· == "тэ")
  let _ :: pred := ws.take n | none
  let (actor, pred) := Syntax.takeFlag marker pred
  let verb := pred.getLast? == some marker
  let "тэ" :: rest := ws.drop n | none
  let content := rest.getLast? == some marker
  let frame := if content then rest.dropLast else rest
  guard (frame.getLast? == some "эт")
  let inner := frame.dropLast
  let focus ← match actor, verb, content with
    | false,false,false => some none
    | true,false,false => some (some Focus.actor)
    | false,true,false => some (some Focus.verb)
    | false,false,true => some (some Focus.content)
    | _,_,_ => none
  -- Only та currently governs indirect questions in EmotionalContent.
  -- No second licensed verb is available for the same indirect question.
  guard (!(verb && q.isSome))
  let child ← next (if q.isSome then inner.dropLast else inner)
  return .report h focus q child

private def attach : Statement → Words → Option Body
  | .simple _, ws => (Restriction.parse ws).map Body.transfer
  | .content h child, ws => report (attach child) h none ws
  | .contentQuestion h child q, ws => report (attach child) h (some q) ws
  | .modal _, _ => none

private def decode (xs : Words) : Option Message := do
  guard (xs.length ≤ 256)
  let bare := xs.filter (· != marker)
  match ← EmotionalContent.parseUtterance bare with
  | .assertion s => return ⟨← attach s xs,none⟩
  | .question s q => return ⟨← attach s xs.dropLast,some q⟩

/-- Require exact restoration after pronoun normalization. Merely deleting
    бу and parsing an otherwise valid sentence would admit misplaced marks. -/
def parse (xs : Words) : Option Message := do
  let m ← decode xs
  if m.words = some (Pronouns.normalize xs) then return m else none

theorem restored {xs : Words} {m : Message} (h : parse xs = some m) :
    m.words = some (Pronouns.normalize xs) := by
  unfold parse at h
  cases h₁ : decode xs <;> simp [h₁] at h
  exact h.2 ▸ h.1

/-- Only use at a known end of utterance. Restore missing final closers
    before deciding which question marker, if any, asks the listener. -/
def finished (xs : Words) : Option Message := do
  guard (xs.length ≤ 256)
  parse (← EmotionalContent.finish xs)

/-! Only applies to the signed proposition. Under a report the child is
    an intension, not an asserted fact in the conversational world. -/
structure Model (W : Type) where
  content : EmotionalContent.Model W
  relevant : W → Restriction.Event → Prop
  occurred : W → Restriction.Event → Prop
  actors : W → Header → Option Question → Person → Prop
  verbs : W → Header → ContentVerb → Prop
  topics : W → Header → Option Question → (W → Prop) → Prop

variable {W : Type}

def reported (m : Model W) (w : W) (h : Header) (slot : Option Focus) (q : Option Question)
    (child : W → Prop) : Prop :=
  match slot with
  | none => h.interpret m.content w q child
  | some .actor => Only (m.actors w h q)
      (fun p => ({h with subject := p} : Header).interpret m.content w q child) h.subject
  | some .verb => Only (m.verbs w h)
      (fun v => ({h with verb := v} : Header).interpret m.content w q child) h.verb
  | some .content => Only (m.topics w h q) (h.interpret m.content w q) child

def Body.meaning (m : Model W) : Body → W → Prop
  | .transfer leaf, w => Restriction.Meaning (m.relevant w) (m.occurred w) leaf
  | .report h slot q child, w => reported m w h slot q (child.meaning m)

def issue (m : Model W) (w : W) (xs : Words) : Option (Option Question × Prop) :=
  (parse xs).map fun u => (u.question,u.body.meaning m w)

/-- Return what the answer commits to, not a modified child statement.
    Only a live outer question licenses a reply. -/
def commitment (m : Model W) (w : W) (xs : Words) (answer : Answer) : Option Prop := do
  let (some _, p) ← issue m w xs | none
  return if answer == .confirm then p else ¬p

theorem confirms_whole (m : Model W) (w : W) {xs : Words} {b : Body} {q : Question}
    (h : parse xs = some ⟨b,some q⟩) :
    commitment m w xs .confirm = some (b.meaning m w) ∧
    commitment m w xs .deny = some (¬ b.meaning m w) := by
  simp [commitment,issue,h]

theorem indirect_only (m : Model W) (w : W) {xs : Words} {b : Body}
    (h : parse xs = some ⟨b,none⟩) (a : Answer) :
    commitment m w xs a = none := by simp [commitment,issue,h]

theorem entails_report {m : Model W} {w : W} {h : Header} {slot : Option Focus}
    {q : Option Question} {p : W → Prop} (claim : reported m w h slot q p) :
    h.interpret m.content w q p := by
  cases slot with
  | none => exact claim
  | some s => cases s <;> exact claim.1

theorem only_failure {m : Model W} {w : W} {h : Header} {q : Option Question}
    {child : W → Prop} {p : Person} (negative : h.negative)
    (claim : reported m w h (some .actor) q child)
    (relevant : m.actors w h q p) (other : p ≠ h.subject) :
    ¬ ({h with negative := false} : Header).interpret m.content w q child ∧
    ({h with negative := false, subject := p} : Header).interpret m.content w q child := by
  constructor
  · simpa [Header.interpret,negative] using claim.1
  · simpa [Header.interpret,negative] using claim.2 p relevant other

/-! A countermodel with two worlds. In the actual world (false) water and
    food are given. All speakers report a scene (true) with water alone,
    delivered to everyone. There is also a possible false topic. -/
private def witness : Model Bool where
  content := {
    localModel := fun _ => {
      noun := fun _ _ => False
      groupedAction := fun _ => False
      simplePredicate := fun _ _ _ => False
      aspect := fun _ _ => id
      modal := fun _ _ => id
      phase := fun _ => id
      time := fun _ => id
      result := id }
    reports := fun _ _ _ _ p => p true }
  relevant _ _ := True
  occurred w e := e.item = .water ∨ w = false
  actors _ _ _ p := p = .man
  verbs _ _ v := v = .believe
  topics _ _ _ p := p = fun _ => False

private def gift : Restriction.Event :=
  ⟨.listener,false,.neutral,.give,.future,false,.water,none,some .speaker⟩
private def said : Header := ⟨.woman,.say,false,.neutral,.implicit,false⟩

private def item := ["о","мит","тэ","а","му","лу","ил","бу","куа","и","эт"]
private def actor := ["о","бу","мит","тэ","а","му","лу","ил","куа","и","эт"]
private def recipient := ["о","мит","тэ","а","му","лу","ил","куа","и","бу","эт"]
private def topic := ["о","мит","тэ","а","му","лу","ил","куа","и","эт","бу"]
private def verb := ["о","мит","бу","тэ","а","му","лу","ил","куа","и","эт"]

private def asserted (xs : Words) : Prop :=
  match issue witness false xs with
  | some (none,p) => p
  | _ => False

private theorem restrictedWater (w : Bool) :
    Restriction.Meaning (witness.relevant w) (witness.occurred w) ⟨gift,some .item⟩ ↔
      w = true := by
  constructor
  · intro h
    let food := {gift with item := TransferAnswers.Item.food}
    cases w
    · exact False.elim (h.2.2 food ⟨True.intro,rfl⟩ (by decide) (Or.inr rfl))
    · rfl
  · rintro rfl
    refine ⟨rfl, Or.inl rfl, ?_⟩
    intro e candidate different given
    have same : e = {gift with item := e.item} := candidate.2
    have yes : e.negative = false := congrArg Restriction.Event.negative same
    have water : e.item = .water := by simpa [Restriction.holds,yes,witness] using given
    exact different (by simpa [gift,water] using same)

/-- An exclusive claim inside reported speech can be true as a report and
    false here. The other speakers and verbs are not thereby excluded. -/
theorem inside_is_local :
    asserted item ∧ ¬ asserted ["а","му","лу","ил","бу","куа","и"] ∧
    ¬ asserted actor ∧ ¬ asserted verb := by
  refine ⟨(restrictedWater true).2 rfl, ?_, ?_, ?_⟩
  · exact fun h => Bool.noConfusion ((restrictedWater false).1 h)
  · change ¬ reported witness false said (some .actor) none
      ((Body.transfer ⟨gift,none⟩).meaning witness)
    intro h
    exact h.2 .man rfl (by decide) (Or.inl rfl)
  · change ¬ reported witness false said (some .verb) none
      ((Body.transfer ⟨gift,none⟩).meaning witness)
    intro h
    exact h.2 .believe rfl (by decide) (Or.inl rfl)

/-- Moving бу across the closing frame changes truth in the same scene. -/
theorem boundary_matters : ¬ asserted recipient ∧ asserted topic := by
  constructor
  · change ¬ Restriction.Meaning (witness.relevant true) (witness.occurred true)
      ⟨gift,some .recipient⟩
    intro h
    let other := {gift with recipient := some Person.man}
    exact h.2.2 other ⟨True.intro,by decide,rfl⟩ (by decide) (Or.inl rfl)
  · change reported witness false said (some .content) none
      ((Body.transfer ⟨gift,none⟩).meaning witness)
    refine ⟨Or.inl rfl, ?_⟩
    intro x h _
    change x = fun _ => False at h
    rw [h]
    exact id

/-- In that same scene "Only she said ..." is false because another
    speaker said it too. Inserting a local ли instead also gives false. -/
theorem deny_not_insert :
    commitment witness false (actor ++ ["эм"]) .deny = some True ∧
    ¬ asserted ["о","бу","ли","мит","тэ","а","му","лу","ил","куа","и","эт"] := by
  constructor
  · change some (¬ asserted actor) = some True
    exact congrArg some (propext (iff_true_intro inside_is_local.2.2.1))
  · change ¬ reported witness false {said with negative := true} (some .actor) none
      ((Body.transfer ⟨gift,none⟩).meaning witness)
    intro h
    exact h.1 (Or.inl rfl)

private def ask := ["и","та","тэ","а","му","лу","ил","бу","куа","и"]
private def know : Header := ⟨.speaker,.know,false,.neutral,.implicit,false⟩

theorem question_positions (m : Model W) (w : W) :
    let water := (Body.transfer ⟨gift,some .item⟩).meaning m
    issue m w (ask ++ ["эм","эт"]) =
        some (none, know.interpret m.content w (some .neutral) water) ∧
    issue m w (ask ++ ["эт","эм"]) =
        some (some .neutral, know.interpret m.content w none water) ∧
    issue m w (ask ++ ["эм","эт","лим"]) =
        some (some (.biased .deny), know.interpret m.content w (some .neutral) water) := by
  exact ⟨rfl,rfl,rfl⟩

example : finished recipient.dropLast = parse recipient ∧
    finished (topic.eraseIdx 9) = parse recipient ∧ parse recipient ≠ parse topic ∧
    finished (ask ++ ["эм"]) = parse (ask ++ ["эм","эт"]) ∧
    parse (ask ++ ["эм"]) = none ∧ parse (ask ++ ["эм","эт"]) ≠ parse (ask ++ ["эт","эм"]) := by
  native_decide

private def nested := ["о","бу","мит","тэ","и","ра","ло","бу","тэ",
  "а","бу","ли","му","лу","ил","куа","и","эт","эт","эм"]

example : parse nested = some
    ⟨.report said (some .actor) none
      (.report ⟨.speaker,.believe,false,.neutral,.past,false⟩ (some .verb) none
        (.transfer ⟨{gift with negative := true},some .actor⟩)),some .neutral⟩ ∧
    (parse ["о","мит","ло","ка","бу","тэ","а","му","лу","ил","эт"]).isSome ∧
    [["о","бу","мит","бу","тэ","а","му","ил","эт"],
     ["о","бу","мит","тэ","а","му","ил","эт","бу"],
     ["о","мит","тэ","а","бу","му","ил","бу","эт"],
     ["о","ли","бу","мит","тэ","а","му","ил","эт"],
     ["о","мит","бу","ло","ка","тэ","а","му","ил","эт"],
     ["о","мит","тэ","бу","а","му","ил","эт"],
     ["о","мит","тэ","а","му","ил","куа","бу","и","эт"],
     ["о","мит","тэ","а","му","ил","эм","эт"],
     ["о","та","тэ","а","му","ил","эм","бу","эт"],
     ["о","та","тэ","а","му","ил","эт","эм","бу"],nested.dropLast.dropLast].all
      (fun xs => (parse xs).isNone) := by native_decide

private def questions : List (Option Question) :=
  [none,some .neutral,some (.biased .confirm),some (.biased .deny)]

/-- Exhaustive for two fixed headers, two polarities at each level, four
    outer and six inner slots, and all four question choices per level. -/
def matrix : Option (Nat × Nat) := do
  let mut valid := 0
  let mut rejected := 0
  for v in [ContentVerb.say,.know] do
    for negative in [true,false] do
      let h := {said with verb := v, negative, time := .past}
      for neg in [true,false] do
        let e := {gift with negative := neg, action := .take, source := some .man}
        for s in [none,some Focus.actor,some .verb,some .content] do
          for slot in [none,some Restriction.Scope.actor,some .action,some .item,
                       some .source,some .recipient] do
            for inside in questions do
              for outside in questions do
                let m : Message := ⟨.report h s inside (.transfer ⟨e,slot⟩),outside⟩
                let xs ← m.words
                if inside.isSome && (v != .know || s == some .verb) then
                  guard (parse xs).isNone
                  rejected := rejected + 1
                else
                  guard (parse xs == some m)
                  valid := valid + 1
  return (valid,rejected)

def people : Option Nat := do
  let mut n := 0
  for p in Person.all do
    for q in Person.all do
      let m : Message := ⟨.report {said with subject := p} (some .actor) none
        (.transfer ⟨{gift with actor := q},some .item⟩),some .neutral⟩
      let xs ← m.words
      guard (parse xs == some m && parse (Pronouns.clarify xs) == some m)
      n := n + 1
  return n

example : matrix = some (1632,1440) ∧ people = some 169 := by native_decide

end Laiu.RestrictionReview
