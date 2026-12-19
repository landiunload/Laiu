import Laiu.DialogueTrial
import Laiu.TemporalAdverbs
import Laiu.WarmTurns
import Laiu.SpatialAnswers

/-! Further readings of the existing singular addressee rule. The base
    question parsers retain priority over this partial conversation model. -/
namespace Laiu.Conversation

open Syntax Particles CompoundExperiment

abbrev Words := List String

inductive Reading where
  | copula (q : CopularQuestions.Reading)
  | activity (a : Modality.SimpleAction) (marker : Question)
  | relative (subject : Person) (verb : Voice.Verb) (actor : Actor) (marker : Question)
  | indirect (subject target : Person) (marker : Question)
  | moment (q : TemporalAdverbs.TimedUtterance)
  | day (d : DialogueTrial.Day) (clause : Phrase) (marker : Question)
  | tired (subject : Person) (marker : Question)
  deriving DecidableEq, Repr

def Reading.render : Reading → Words
  | .copula q => q.render
  | .activity a q => [a.subject.word] ++ a.render ++ [q.word]
  | .relative p v actor q => [p.word, v.word] ++ fullName actor ++ [q.word]
  | .indirect p other q => [p.word, "та", "тэ", "эмбо", other.word, "ри", "эт", q.word]
  | .moment q => TemporalAdverbs.render q .initial
  | .day d clause q => d.word :: Syntax.render clause ++ [q.word]
  | .tired p q => [p.word, "ри", DialogueTrial.trialAdjective, q.word]

def Reading.subject : Reading → String
  | .copula q => q.subject
  | .activity a _ => a.subject.word
  | .relative p .. | .indirect p .. | .tired p _ => p.word
  | .moment t => t.body.clause.person.word
  | .day _ clause _ => clause.person.word

def Reading.fronted : Reading → Bool
  | .moment _ | .day .. => true
  | _ => false

def Reading.short (r : Reading) : Words :=
  if r.fronted then r.render.take 1 ++ r.render.drop 2 else r.render.tail

/-- Standalone activities without an object. A successful auxiliary
    action parser alone does not license a missing mandatory argument. -/
private def activity (body : Words) (q : Question) : Option Reading := do
  let first :: rest := body | none
  let p ← readPerson first
  let .simple a ← Modality.readAction p rest | none
  if !["ву","нум","но","бис"].contains a.verb.word || !a.arguments.isEmpty then none
  return .activity a q

private def relative (body : Words) (q : Question) : Option Reading := do
  let first :: verb :: rest := body | none
  let actor ← readFullName rest
  if actor.number != .singular then none
  return .relative (← readPerson first) (← Voice.readVerb verb) actor q

private def timed (ws : Words) : Option Reading := do
  let q ← TemporalAdverbs.parse ws
  if (q.resolvedTime .present).isNone then none
  return .moment q

private def trials (body : Words) (q : Question) : List Reading := Id.run do
  if let [first, "ри", word] := body then
    if word == DialogueTrial.trialAdjective then
      return (readPerson first).toList.map (Reading.tired · q)
  let d :: rest := body | return []
  let some day := DialogueTrial.readDay d | return []
  let some motion := Syntax.parse rest | return []
  if motion.time != .implicit then return []
  return [.day day motion q]

/-- Inspect every candidate, including overlaps with already supported
    fragments. No marker, an independent reading or a missing frame blocks
    the proposed restoration. Trial words require an explicit opt-in. -/
private def readings (trial : Bool) (ws : Words) : List Reading := Id.run do
  let some q := ws.getLast?.bind readQuestion | return []
  let body := ws.dropLast
  let indirect := (DialogueTrial.placeQuestion ws).toList.map fun (p,t,m) =>
    Reading.indirect p t m
  let all := (CopularQuestions.parse ws).toList.map Reading.copula ++
    (activity body q).toList ++ (relative body q).toList ++ indirect ++
    (timed ws).toList ++ (if trial then trials body q else [])
  return all

def candidates (trial : Bool) (ws : Words) : List Reading :=
  (readings trial ws).filter (·.render == ws)

def unclaimed (ws : Words) : Bool :=
  YesNoQuestions.canRestore ws &&
  (DialogueDetails.parse ws).isNone &&
  (DialogueTrial.parseAsk none ws).isNone

def explicit (trial : Bool) (ws : Words) : Option Reading :=
  if !unclaimed ws then none
  else match candidates trial ws with
  | [r] => some r
  | _ => none

/-- Insert only the outer listener, either first or after a time word.
    Both paths must agree with the grammar of the actual reading. -/
def options (trial : Bool) (ws : Words) : List Reading :=
  let slots := ["а" :: ws, ws.take 1 ++ ["а"] ++ ws.drop 1]
  (slots.filterMap (explicit trial)).filter fun r =>
    r.subject == "а" && r.short == ws && r.render.length == ws.length + 1

def restore (trial : Bool) (active : Option Directives.Addressee) (ws : Words) : Option Reading :=
  if active != some .one || !unclaimed ws || !(candidates trial ws).isEmpty ||
      (YesNoQuestions.parseAddressed active ws).isSome ||
      (DialogueDetails.parseAddressed active ws).isSome ||
      (DialogueTrial.parseAsk active ws).isSome then none
  else match options trial ws with
  | [r] => some r
  | _ => none

def compact (trial : Bool) (active : Option Directives.Addressee) (ws : Words) : Option Words := do
  let r ← explicit trial ws
  if restore trial active r.short == some r &&
      (Phonology.sharedVowelBoundaries r.short).length ≤ (Phonology.sharedVowelBoundaries ws).length &&
      (Phonology.sharedConsonantBoundaries r.short).length ≤ (Phonology.sharedConsonantBoundaries ws).length &&
      (Phonology.unwantedResemblance r.short).isNone then some r.short else none

theorem restore_unique {trial : Bool} {active : Option Directives.Addressee}
    {ws : Words} {r : Reading} (ok : restore trial active ws = some r) :
    active = some .one ∧ unclaimed ws = true ∧ candidates trial ws = [] ∧
    options trial ws = [r] ∧ r.subject = "а" ∧ r.short = ws ∧
    r.render.length = ws.length + 1 := by
  unfold restore at ok
  split at ok
  · contradiction
  rename_i h
  simp at h
  split at ok
  · rename_i choice selected
    obtain rfl := Option.some.inj ok
    have mem : choice ∈ options trial ws := by simp [selected]
    have props := (List.mem_filter.mp mem).2
    simp at props
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, selected, props.1.1, props.1.2, props.2⟩
  · contradiction

theorem compact_restores {trial : Bool} {active : Option Directives.Addressee}
    {full short : Words} (ok : compact trial active full = some short) :
    ∃ r, explicit trial full = some r ∧ restore trial active short = some r ∧
      r.render = full ∧ full.length = short.length + 1 := by
  unfold compact at ok
  obtain ⟨r, first, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i h
    obtain rfl := Option.some.inj ok
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have back := h.1.1.1
    have length := (restore_unique back).2.2.2.2.2.2
    refine ⟨r, first, back, ?_⟩
    unfold explicit at first
    split at first
    · contradiction
    split at first
    · rename_i choice selected
      obtain rfl := Option.some.inj first
      have mem : choice ∈ candidates trial full := by simp [selected]
      have equal := eq_of_beq (List.mem_filter.mp mem).2
      exact ⟨equal, by rw [← equal]; exact length⟩
    · contradiction
  · contradiction

/-- One established path. A direction question cannot silently turn
    into a question about a recipient, or a request for a landmark. -/
structure Route where
  clause : Phrase
  relation : Relation
  place : String
  deriving DecidableEq, Repr

def Route.render (r : Route) : Words :=
  Syntax.render r.clause ++ [r.relation.word, r.place]

/-- Restrict this experiment to a known pair. "We including you" retains
    the shared group; unspecific and exclusive plurals need more context. -/
def traveller : Person → Option Person
  | .listener => some .speaker
  | .inclusive => some .inclusive
  | _ => none

def routeQuestion (words : Words) : Option (Phrase × Relation) := do
  let head :: body := OpenQuestions.restore (some .one) words | none
  let relation ← match head with
    | "эмкуа" => some Relation.direction
    | "эмэн" => some Relation.source
    | _ => none
  let clause ← Syntax.parse body
  if clause.negative || clause.spatial.isSome || Syntax.render clause != body then none
  let person ← traveller clause.person
  return ({ clause with person }, relation)

def landmark (w : String) : Bool :=
  (readPlace w).isSome || (["сок","или"].contains w && Morphology.nouns.contains w)

def route (past : WarmTurns.History) (now : EmotionalReplies.Turn) (reply : Words) :
    Option Route := do
  let ws ← WarmTurns.single past now
  let (clause, relation) ← routeQuestion ws
  let [place] := reply | none
  if landmark place then some ⟨clause, relation, place⟩ else none

theorem route_keeps_role {past : WarmTurns.History} {now : EmotionalReplies.Turn}
    {reply : Words} {r : Route} (h : route past now reply = some r) :
    ∃ words, WarmTurns.single past now = some words ∧
      routeQuestion words = some (r.clause, r.relation) ∧ reply = [r.place] := by
  unfold route at h
  obtain ⟨ws, source, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨clause, relation⟩, parsed, h⟩ := Option.bind_eq_some_iff.mp h
  cases reply with
  | nil => contradiction
  | cons w rest =>
    cases rest with
    | cons => contradiction
    | nil =>
      change (if landmark w then some (Route.mk clause relation w) else none) = some r at h
      split at h
      · obtain rfl := Option.some.inj h
        exact ⟨ws, source, parsed, rfl⟩
      · contradiction

/-- Turn identities, as opposed to relative first/second person words. -/
def members (t : EmotionalReplies.Turn) : Person → List Nat
  | .speaker => [t.speaker]
  | .listener => [t.listener]
  | .inclusive => [t.speaker,t.listener]
  | _ => []

theorem same_travellers {old now : EmotionalReplies.Turn} {p q : Person}
    (swap : now.reverses old = true) (h : traveller p = some q) (guest : Nat) :
    guest ∈ members now q ↔ guest ∈ members old p := by
  obtain ⟨_, s, l, _⟩ := EmotionalReplies.reversed_roles swap
  cases p <;> simp [traveller] at h <;> subst q <;> simp [members,s,l,or_comm]

/-- In a question asking for the actor, insert just the named actor.
    No unbound second gap or speaker-relative object can be carried across. -/
def fillActor (p : Person) (v : Voice.Verb) (noun : String) : Quantifiers.Clause :=
  ⟨false, .named p.word, .named noun, ⟨v,false,.neutral,.implicit,false,none⟩, false⟩

def who (past : WarmTurns.History) (now : EmotionalReplies.Turn) (reply : Words) :
    Option Quantifiers.Clause :=
  match WarmTurns.single past now, reply with
  | some ["эмир",verb,noun], [word] => do
    let p ← readClearPerson word
    let v ← Voice.readVerb verb
    let _ ← Morphology.readNounForm noun
    let c := fillActor p v noun
    if YesNoQuestions.parseCandidates [word,verb,noun] == [.event (.quantified c)] &&
       YesNoQuestions.parseCandidates c.render == [.event (.quantified c)] then some c else none
  | _, _ => none

theorem who_meaning {α : Type} (world : Quantifiers.Situation α)
    {past : WarmTurns.History} {now : EmotionalReplies.Turn} {reply : Words}
    {c : Quantifiers.Clause} (ok : who past now reply = some c) :
    ∃ word verb noun p v, WarmTurns.single past now = some ["эмир", verb, noun] ∧
      reply = [word] ∧ readClearPerson word = some p ∧ Voice.readVerb verb = some v ∧
      (c.holds world ↔ world.action ⟨v,false,.neutral,.implicit,false,none⟩
        (world.namedAgents p.word) (world.namedPatient noun)) := by
  unfold who at ok
  split at ok
  · rename_i verb noun word source
    obtain ⟨p, hp, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v, hv, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at ok
    split at ok
    · obtain rfl := Option.some.inj ok
      exact ⟨word,verb,noun,p,v,source,rfl,hp,hv,Iff.rfl⟩
    · contradiction
  · contradiction

theorem clear_reply_distinct (a b : Person)
    (same : Phonology.withoutSoundLength a.clearWord =
      Phonology.withoutSoundLength b.clearWord) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

end Laiu.Conversation
