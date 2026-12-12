import Laiu.AdditionReplies
import Laiu.PolarityAnswers
import Laiu.YesNoQuestions

namespace Laiu.TurnReplies

open Syntax YesNoQuestions
open PolarityAnswers (replyPerson replyName)

/-- Literal turns in a conversation between two people. A continuation
    by the same person uses AdditionReplies directly. -/
private def shiftOptional : Option Person → Option (Option Person)
  | none => some none
  | some p => (replyPerson p).map some

def shiftTransfer (r : Restriction.Reading) : Option Restriction.Reading := do
  let actor ← replyPerson r.event.actor
  let source ← shiftOptional r.event.source
  let recipient ← shiftOptional r.event.recipient
  return { r with event := { r.event with actor, source, recipient } }

theorem shift_twice {p q : Person} (h : replyPerson p = some q) :
    replyPerson q = some p := by
  cases p <;> simp [replyPerson] at h <;> subst q <;> rfl

private theorem optional_twice {p q : Option Person} (h : shiftOptional p = some q) :
    shiftOptional q = some p := by
  cases p with
  | none => simp [shiftOptional] at h; subst q; rfl
  | some p =>
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [shiftOptional, shift_twice hx]

theorem shift_transfer_twice {r s : Restriction.Reading} (h : shiftTransfer r = some s) :
    shiftTransfer s = some r := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  simp [shiftTransfer, shift_twice ha, optional_twice hx, optional_twice hy]

private def newActor (p : Person) : Bool :=
  (replyPerson p).any (AdditionReplies.distinctParticipants .speaker)

/-- Do not guess whether a written "I" inside a complement should follow
    the new actor or continue to denote the previous speaker. -/
private def stable (word : String) : Bool :=
  match readPerson (Pronouns.normalizeWord word) with
  | none => true
  | some p => replyPerson p == some p && p != .inclusive

private def echoAction : Modality.ActionComplement → Modality.ActionComplement
  | .simple action => .simple { action with subject := .speaker }
  | .grouped group =>
    .grouped (if group.subjectWritten then group else { group with subject := .speaker })
  | .embedded child => .embedded child

private def echoComplement {op : Modality.Operator} :
    Modality.Complement op → Modality.Complement op
  | .noun phrase => .noun phrase
  | .action action => .action (echoAction action)

def echoModal (m : Modality.Clause) : Option Modality.Clause :=
  if newActor m.subject && m.complement.words.all stable then
    some { m with subject := .speaker, complement := echoComplement m.complement }
  else none

/-- A shared actor in a simple complement must change at both levels. -/
theorem shared_actor {m n : Modality.Clause} {a : Modality.SimpleAction}
    (shared : m.complement = .action (.simple a)) (accepted : echoModal m = some n) :
    n.subject = .speaker ∧ n.complement = .action (.simple { a with subject := .speaker }) := by
  unfold echoModal at accepted
  split at accepted
  · obtain rfl := Option.some.inj accepted
    simp [shared, echoComplement, echoAction]
  · contradiction

private def echoTransitive (q : Quantifiers.Clause) : Option Predicate := do
  if q.passive || q.jointly then none
  let .named old := q.agent | none
  let person ← readPerson old
  if !newActor person then none
  let .named original := q.patient | none
  if old == original then none
  let shifted ← q.renameArguments replyName
  let .named patient := shifted.patient | none
  if !Binding.independent "и" patient then none
  return .event (.quantified { shifted with agent := .named "и" })

private def separateRoles (r : Restriction.Reading) : Bool :=
  let event := r.event
  let roles := event.actor :: event.source.toList ++ event.recipient.toList
  roles.eraseDups.length == roles.length

private def add (statement : Predicate) (reply : List String) : Option Predicate := do
  match statement with
  | .event (.movement phrase) =>
    let person ← replyPerson phrase.person
    return .event (← AdditionReplies.recover [.movement { phrase with person }] reply)
  | .event (.transfer r) =>
    let shifted ← shiftTransfer r
    let some (.transfer result) := AdditionReplies.recover [.transfer shifted] reply | none
    if separateRoles shifted && separateRoles result then some (.event (.transfer result)) else none
  | _ =>
    if reply != AdditionReplies.short .actor .speaker then none
    match statement with
    | .modal m => return .modal (← echoModal m)
    | .possession p =>
      if newActor p.owner then some (.possession { p with owner := .speaker }) else none
    | .bound b =>
      if newActor b.subject && b.link == .self then some (.bound { b with subject := .speaker })
      else none
    | .event (.quantified q) => echoTransitive q
    | _ => none

/-- Supply confirmed statements only. Never discard unknown alternatives
    before checking uniqueness, and verify the full output through all parsers. -/
def recover (previous : List (List String)) (reply : List String) : Option Predicate := do
  let [words] := previous | none
  let source ← readPredicate words
  let target ← add source reply
  if parseCandidates target.render == [target] then some target else none

def expand (previous : List (List String)) (reply : List String) : Option (List String) :=
  (recover previous reply).map fun p => "на" :: p.render

def compact (previous : List (List String)) (target : Predicate) : Option (List String) :=
  let reply := AdditionReplies.short .actor .speaker
  if recover previous reply == some target && reply.length < 1 + target.render.length then
    some reply else none

theorem compact_recovers {previous : List (List String)} {target : Predicate}
    {reply : List String} (ok : compact previous target = some reply) :
    recover previous reply = some target ∧ reply.length < 1 + target.render.length := by
  simp only [compact] at ok
  split at ok
  · rename_i h
    obtain rfl := Option.some.inj ok
    simpa using h
  · contradiction

theorem recover_has_unique_expansion {previous : List (List String)} {reply : List String}
    {target : Predicate} (ok : recover previous reply = some target) :
    parseCandidates target.render = [target] := by
  obtain ⟨words, h⟩ : ∃ words, previous = [words] := by
    match previous with
    | [] | _ :: _ :: _ => simp [recover] at ok
    | [w] => exact ⟨w, rfl⟩
  subst previous
  simp only [recover, Option.bind_eq_bind] at ok
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i he
    obtain rfl := Option.some.inj h
    simpa using he
  · contradiction

/-- Each line is read in its own speaker's perspective. Only the direction
    "I ... you" qualifies. Both lines must already be confirmed. -/
def directed (line : List String) : Option Voice.Predicate := do
  let .event (.quantified q) ← readPredicate line | none
  if q.agent == .named "и" && q.patient == .named "а" && !q.jointly && !q.predicate.negative
    then some q.predicate else none

/-- A report about exactly these two people at the same reference time.
    It cannot be used to predict or replace the other person's response. -/
def summarize (first second : List String) : Option Binding.Clause := do
  let p ← directed first
  let q ← directed second
  if p = q then some ⟨.inclusive, p, .eachOther⟩ else none

theorem summary_preserves_both_directions {α : Type} {x y : α} (distinct : x ≠ y)
    (action : Voice.Predicate → α → α → Prop)
    {first second : List String} {summary : Binding.Clause}
    (accepted : summarize first second = some summary) :
    summary.subject = .inclusive ∧ summary.link = .eachOther ∧
    ∃ p q, directed first = some p ∧ directed second = some q ∧
      (Binding.relates summary.link (fun z => z = x ∨ z = y) (action summary.predicate) ↔
        action p x y ∧ action q y x) := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i same
    subst q
    obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl, p, p, hp, hq, Binding.reciprocal_pair distinct _⟩
  · contradiction

/-- The answer changes perspective, not the binding of the object.
    Denial takes scope over the entire relation. -/
def answerBound (c : Binding.Clause) (answer : Particles.Answer) : Option Binding.Clause := do
  let subject ← replyPerson c.subject
  let negative := if answer == .confirm then c.predicate.negative else !c.predicate.negative
  return { c with subject, predicate := { c.predicate with negative } }

def holds {α : Type} (group : Person → α → Prop) (action : Voice.Predicate → α → α → Prop)
    (c : Binding.Clause) : Prop :=
  let core := Binding.relates c.link (group c.subject) (action { c.predicate with negative := false })
  if c.predicate.negative then ¬ core else core

theorem bound_answer_scope {α : Type} (before after : Person → α → Prop)
    (action : Voice.Predicate → α → α → Prop)
    (same : ∀ p q, replyPerson p = some q → after q = before p)
    {c d : Binding.Clause} {answer : Particles.Answer} (ok : answerBound c answer = some d) :
    holds after action d ↔
      match answer with
      | .confirm => holds before action c
      | .deny => ¬ holds before action c := by
  obtain ⟨person, hp, result⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj result
  cases answer <;> simp [holds, same _ _ hp] <;> split <;> simp_all

/-- Short polarity answers for supported transitive and bound predicates.
    Keep the strict question parser and its address-restoration check upstream. -/
def relationAnswer (active : Option Directives.Addressee) (question reply : List String) :
    Option (List String) := do
  let u ← parseAddressed active question
  let answer ← PolarityAnswers.readAnswer reply
  let target ← match u.predicate with
    | .bound b => (answerBound b answer).map Predicate.bound
    | .event (.quantified q) => do
      let shifted ← q.renameArguments replyName
      pure (Predicate.event (.quantified (PolarityAnswers.quantifiedAnswer answer shifted)))
    | _ => none
  if parseCandidates target.render == [target] then some target.render else none

end Laiu.TurnReplies
