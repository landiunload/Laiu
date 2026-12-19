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

/-- Only people on the respondent's side. The ordinary plural says
    nothing about inclusion. The explicitly exclusive form says more. -/
def experiencers : List Person := [.speaker, .we, .exclusive]

def heardActor (p : Person) : String :=
  Phonology.withoutSoundLength (String.join (AdditionReplies.short .actor p))

/-- The same short subject forms as in movement and transfer replies. -/
def hearActor (surface : String) : Option Person :=
  match experiencers.filter (fun p => heardActor p == surface) with
  | [p] => some p
  | _ => none

theorem hear_actor_roundtrip (p : Person) (ok : p ∈ experiencers) :
    hearActor (heardActor p) = some p := by
  simp [experiencers] at ok
  rcases ok with rfl | rfl | rfl <;> decide

theorem number_survives (p q : Person) (hp : p ∈ experiencers) (hq : q ∈ experiencers)
    (same : heardActor p = heardActor q) : p = q :=
  Option.some.inj ((hear_actor_roundtrip p hp).symm.trans
    ((congrArg hearActor same).trans (hear_actor_roundtrip q hq)))

/-- Deleting a sound from a reduced form never produces a different valid
    echo. It need not be possible to reconstruct the missing sound. -/
def omissions (p : Person) : List String :=
  let cs := (heardActor p).toList
  (List.range cs.length).map fun i =>
    Phonology.withoutSoundLength (String.ofList (cs.eraseIdx i))

theorem reject_damaged_actor (p : Person) (ok : p ∈ experiencers) :
    (omissions p).all (fun s => (hearActor s).isNone) = true := by
  simp [experiencers] at ok
  rcases ok with rfl | rfl | rfl <;> decide

example : "наиэ" ∈ omissions .we ∧ "наиэ" ∈ omissions .exclusive ∧
    hearActor "наиэ" = none := by decide

/-- The length-only plural would break the spoken round trip. -/
example : Phonology.withoutSoundLength (String.join ["на", Person.we.word]) =
    heardActor .speaker := by decide

def sharedFeeling (a : Modality.SimpleAction) : Bool :=
  a.subject == .speaker && !a.negative && !a.again && !a.continuing &&
    !a.result && a.phase == .neutral &&
    match a.arguments with
    | [] => ["нэм","мэу"].contains a.verb.word
    | [.object (.nominal n) _] => n.adjectives.isEmpty
    | _ => false

def echoFeeling (a : Modality.SimpleAction) (reply : List String) : Option Modality.SimpleAction := do
  let person ← hearActor (Phonology.withoutSoundLength (String.join reply))
  if sharedFeeling a && reply == AdditionReplies.short .actor person &&
      AdditionReplies.clearInSpeech reply then some { a with subject := person }
  else none

/-- All operators, the verb and its arguments stay in the original order.
    A named referent must already be shared in the interpretation. -/
theorem echo_feeling_content {a b : Modality.SimpleAction} {reply : List String}
    (h : echoFeeling a reply = some b) :
    sharedFeeling a = true ∧ reply = AdditionReplies.short .actor b.subject ∧
    b = { a with subject := b.subject } ∧ b.render = a.render := by
  unfold echoFeeling at h
  obtain ⟨person, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨ok.1.1, ok.1.2, rfl, rfl⟩
  · contradiction

/-- Evaluate the second experience in the respondent's frame. All time,
    phase and aspect operators are those of the source assertion. -/
theorem echo_feeling_meaning {a b : Modality.SimpleAction} {reply : List String}
    (h : echoFeeling a reply = some b) (i : Modality.Interpretation) :
    b.denotation i ↔
      i.time a.time (i.phase a.phase (i.aspect a.again a.continuing
        (i.simplePredicate b.subject a.verb (a.arguments.map Modality.Argument.semantic)))) := by
  obtain ⟨ok, _, eq, _⟩ := echo_feeling_content h
  simp only [sharedFeeling, Bool.and_eq_true, Bool.not_eq_true'] at ok
  conv => lhs; rw [eq]
  simp [Modality.SimpleAction.denotation, ok.1.1.1.1.1.2, ok.1.1.2]

private def add (statement : Predicate) (reply : List String) : Option Predicate := do
  match statement with
  | .emotion action => return .emotion (← echoFeeling action reply)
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
  (recover previous reply).map fun p =>
    match p with
    | .emotion a => "на" :: a.subject.clearWord :: a.render
    | _ => "на" :: p.render

private def suggestedActor : Predicate → Person
  | .emotion a => a.subject
  | _ => .speaker

def compact (previous : List (List String)) (target : Predicate) : Option (List String) :=
  let reply := AdditionReplies.short .actor (suggestedActor target)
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

/-- Keep a contextually fixed noun. A pronoun shifts only when the
    participants identify the same referent from the other point of view. -/
def shiftReferent : OwnedAction.Referent → Option OwnedAction.Referent
  | .pronoun p => (replyPerson p).map .pronoun
  | .noun n => some (.noun n)

def answerOwned (r : OwnedAction.Reading) (a : Particles.Answer) : Option OwnedAction.Reading := do
  return ⟨← shiftReferent r.actor, {r.predicate with negative := a.correct r.predicate.negative},
    r.item, ← shiftReferent r.owner⟩

theorem shift_referent_twice {r s : OwnedAction.Referent} (h : shiftReferent r = some s) :
    shiftReferent s = some r := by
  cases r with
  | noun n => simp [shiftReferent] at h; subst s; rfl
  | pronoun p =>
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [shiftReferent,shift_twice hq]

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
    | .owned r => (answerOwned r answer).map Predicate.owned
    | .bound b => (answerBound b answer).map Predicate.bound
    | .event (.quantified q) => do
      let shifted ← q.renameArguments replyName
      pure (Predicate.event (.quantified (PolarityAnswers.quantifiedAnswer answer shifted)))
    | _ => none
  if parseCandidates target.render == [target] then some target.render else none

end Laiu.TurnReplies
