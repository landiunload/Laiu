import Laiu.EmotionalReplies
import Laiu.TurnReplies
import Laiu.Possessives

/-! Conversation experiment. The caller supplies exactly the live turns, not a
    filtered list of convenient readings. A question and an assertion are
    distinct contexts. A vocative is outside the proposition. -/
namespace Laiu.WarmTurns

open EmotionalReplies YesNoQuestions Syntax

abbrev Words := List String
abbrev History := List (Turn × Words)

def single (pending : History) (now : Turn) : Option Words := do
  let [(earlier, ws)] := pending | none
  if now.reverses earlier then some ws else none

theorem single_roles {pending : History} {now : Turn} {ws : Words}
    (h : single pending now = some ws) :
    ∃ earlier, pending = [(earlier, ws)] ∧ earlier.speaker ≠ earlier.listener ∧
      now.speaker = earlier.listener ∧ now.listener = earlier.speaker ∧
      now.referenceTime = earlier.referenceTime := by
  match pending with
  | [(earlier, words)] =>
    simp [single] at h
    obtain ⟨ok, rfl⟩ := h
    exact ⟨earlier, rfl, reversed_roles ok⟩
  | [] | _ :: _ :: _ => simp [single] at h

/-- A conversation supplies a single live question. Bind both participants
    to this exchange before trying to answer a canonical possession question. -/
def answerOwnedTurn (past : History) (now : Turn) (reply : Words) : Option Words := do
  let ws ← single past now
  let some ⟨.owned _,_⟩ := YesNoQuestions.parseAddressed (some .one) ws | none
  TurnReplies.relationAnswer (some .one) ws reply

/-- Only simple positive predicates. An unchanged noun requires a shared
    referent supplied by the interlocutors. No silent choice of a third party. -/
inductive Focus where
  | bare
  | named (noun : String)
  | questioner
  deriving DecidableEq, Repr

private def emotionFocus (a : Modality.SimpleAction) : Option Focus := do
  if a.negative || a.again || a.continuing || a.result || a.phase != .neutral then none
  match a.arguments with
  | [] => if ["нэм","мэу"].contains a.verb.word then some .bare else none
  | [.object (.person .speaker) _] => some .questioner
  | [.object (.nominal n) _] =>
    if n.adjectives.isEmpty then some (.named n.noun.word) else none
  | _ => none

def focus : Predicate → Option Focus
  | .emotion a => if a.subject == .listener then emotionFocus a else none
  | .event (.quantified q) => do
    let .named "а" := q.agent | none
    let .named obj := q.patient | none
    let p := q.predicate
    if q.passive || q.jointly || p.negative || p.phase != .neutral || p.result ||
       p.spatial.isSome then none
    if obj == "и" then some .questioner
    else if (Morphology.readNounForm obj).isSome then some (.named obj) else none
  | _ => none

/-- The first part answers the preceding question. The second asks it in
    the opposite direction, even following a negative answer. -/
structure Exchange where
  answer : Words
  follow : Utterance
  deriving DecidableEq, Repr

def prompt : Words := ["на","эм"]

private def answerFor (pending : History) (now : Turn) (original reply : Words) :
    Predicate → Option Words
    | .emotion _ => answerTurn pending now reply
    | .event _ => TurnReplies.relationAnswer (some .one) original reply
    | _ => none

def askBack (pending : History) (now : Turn) (reply follow : Words) :
    Option Exchange := do
  let original ← single pending now
  let q ← parseAddressed (some .one) original
  let answer ← answerFor pending now original reply q.predicate
  if follow == prompt && q.question == .neutral && (focus q.predicate).isSome &&
      YesNoQuestions.parse q.render == some q then some ⟨answer, q⟩ else none

def beats (ws : Words) := (ws.map Phonology.vowelBeats).sum

/-- Both answer and question have to agree with the intended exchange.
    A cheaper string with no reading never wins. -/
def compact (pending : History) (now : Turn) (reply : Words) (target : Exchange) :
    Option Words :=
  if askBack pending now reply prompt == some target &&
      beats prompt < beats (renderAddressed (some .one) target.follow) then some prompt else none

theorem compact_preserves {pending : History} {now : Turn} {reply short : Words}
    {target : Exchange} (ok : compact pending now reply target = some short) :
    askBack pending now reply short = some target ∧
    beats short < beats (renderAddressed (some .one) target.follow) := by
  unfold compact at ok
  split at ok
  · rename_i valid
    obtain rfl := Option.some.inj ok
    simpa using valid
  · contradiction

/-- Interpret the repeated question in actual speaker/listener identities,
    keeping the same predicate, time and (where supplied) nominal object. -/
def roles (q : Utterance) (t : Turn) : Nat × Option Nat :=
  (t.listener, if focus q.predicate == some .questioner then some t.speaker else none)

theorem direction {old now : Turn} (q : Utterance) (ok : now.reverses old = true) :
    (roles q now).1 = old.speaker ∧ (roles q now).1 ≠ (roles q old).1 ∧
    (roles q now).2 = (if focus q.predicate == some .questioner then some old.listener else none) := by
  obtain ⟨distinct, speaker, listener, _⟩ := reversed_roles ok
  simp [roles, speaker, listener, distinct]

theorem askBack_preserves_question {past : History} {now : Turn} {r f : Words} {e : Exchange}
    (h : askBack past now r f = some e) :
    ∃ old original, past = [(old, original)] ∧ now.reverses old = true ∧
      parseAddressed (some .one) original = some e.follow ∧
      YesNoQuestions.parse e.follow.render = some e.follow ∧
      (roles e.follow now).1 = old.speaker ∧ now.referenceTime = old.referenceTime := by
  unfold askBack at h
  obtain ⟨words, source, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, parsed, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ans, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  case isFalse => contradiction
  rename_i checked
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain rfl := Option.some.inj h
  obtain ⟨old, rfl, _, _, _, time⟩ := single_roles source
  have rev : now.reverses old = true := by simpa [single] using source
  exact ⟨old, words, rfl, rev, parsed, checked.2, (direction q rev).1, time⟩

/-- Add the second speaker to a shared feeling. Never transfer "you" to
    a different person. The reply retains the additive operator. -/
def also (history : History) (now : Turn) (reply : Words) : Option Words := do
  let ws ← single history now
  let .emotion target ← TurnReplies.recover [ws] reply | none
  let explicit := target.subject.clearWord :: target.render
  if parseCandidates explicit == [.emotion target] then some ("на" :: explicit) else none

theorem also_unique {history : History} {now : Turn} {reply full : Words}
    (h : also history now reply = some full) :
    ∃ ws action, single history now = some ws ∧
      TurnReplies.recover [ws] reply = some (.emotion action) ∧
      parseCandidates full.tail = [.emotion action] := by
  unfold also at h
  obtain ⟨words, source, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨predicate, got, h⟩ := Option.bind_eq_some_iff.mp h
  cases predicate <;> try contradiction
  rename_i a
  change (if parseCandidates (a.subject.clearWord :: a.render) == [.emotion a] then
    some ("на" :: a.subject.clearWord :: a.render) else none) = some full at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    exact ⟨words, a, source, got, eq_of_beq ok⟩
  · contradiction

/-- What the respondent misses, fears, remembers, understands or trusts.
    The possessor is read from the answer, never copied from the question. -/
def acceptsObject (verb noun : String) (owner : Words) : Bool :=
  let personOK := owner.isEmpty || (Possessives.parse owner).any fun p =>
    [Person.speaker,.listener,.inclusive].contains p
  match readPredicate ["и",verb,noun] with
  | some (.emotion a) => personOK && (Morphology.readNounForm noun).isSome &&
      emotionFocus a == some (.named noun)
  | _ => false

def objectReply (history : History) (now : Turn) (reply : Words) : Option Words :=
  match single history now, reply with
  | some ["эмас","а",verb], noun :: owner =>
    if acceptsObject verb noun owner then some ("и" :: verb :: noun :: owner) else none
  | _, _ => none

theorem object_preserved {history : History} {now : Turn} {short full : Words}
    (h : objectReply history now short = some full) :
    ∃ verb noun owner, single history now = some ["эмас","а",verb] ∧
      short = noun :: owner ∧ full = "и" :: verb :: short ∧
      (owner = [] ∨ ∃ person, Possessives.parse owner = some person ∧
        person ∈ [Person.speaker,.listener,.inclusive]) := by
  unfold objectReply at h
  split at h
  · rename_i verb noun owner source
    split at h
    · rename_i valid
      refine ⟨verb, noun, owner, source, rfl, (Option.some.inj h).symm, ?_⟩
      unfold acceptsObject at valid
      split at valid
      · simp only [Bool.and_eq_true] at valid
        cases p : Possessives.parse owner <;> simpa [p, Option.any] using valid.1.1
      · contradiction
    · contradiction
  · contradiction

example : Phonology.withoutSoundLength (String.join ["ли","ил"]) =
    Phonology.withoutSoundLength "лиил" := by decide

/-! A missing possessor is a supported bare answer. A malformed possessor
    has no reading. Keep these cases separate in the sound experiment. -/
namespace OwnerSpeech

open Phonology

inductive Owner where
  | bare
  | named (p : Person)
  deriving DecidableEq, Repr

def owners : List Person := [.speaker, .listener, .inclusive]

def forms : List Words :=
  [[]] ++ owners.map Possessives.renderShort ++ owners.map Possessives.renderFull

def read (ws : Words) : Option Owner := do
  if ws.isEmpty then return .bare
  let p ← Possessives.parse ws
  if owners.contains p then some (.named p) else none

inductive Loss where
  | vowel | consonant | either
  deriving DecidableEq, Repr

def sound (noun : String) (form : Words) : String :=
  withoutSoundLength (String.join (noun :: form))

/-- Drop exactly one segment after removing length and boundaries.
    Collapse any newly adjacent identical sounds afterwards. -/
def drops (mode : Loss) (surface : String) : List String :=
  let cs := surface.toList
  (List.range cs.length).filterMap fun i => do
    let c ← cs[i]?
    if mode == .either || (mode == .vowel) == isVowel c then
      some (withoutSoundLength (String.ofList (cs.eraseIdx i)))
    else none

/-- Only consider rivals with the *same* noun. The receiving end hears
    an otherwise intact competing form. Never infer a unique correction. -/
def risks (noun : String) (form : Words) (mode : Loss) : Option (List Words) := do
  let _ ← Morphology.readNounForm noun
  let original ← read form
  let heard := drops mode (sound noun form)
  return forms.filter fun other =>
    (read other).any fun candidate =>
      original != candidate && heard.contains (sound noun other)

/-- Choose only among the two existing ways of saying the same thing. -/
def suggest (noun : String) (person : Person) (mode : Loss) : Option Words :=
  [Possessives.renderShort person, Possessives.renderFull person].find? fun form =>
    read form == some (.named person) && risks noun form mode == some []

theorem suggestion_keeps_owner {noun : String} {person : Person} {mode : Loss} {form : Words}
    (ok : suggest noun person mode = some form) :
    read form = some (.named person) ∧ risks noun form mode = some [] := by
  simpa using List.find?_some ok

example : risks "там" ["сулила"] .vowel = some [["сула"]] ∧
    risks "там" ["си","ила"] .consonant = some [["си","а"]] ∧
    suggest "там" .inclusive .either = none ∧
    risks "там" ["си"] .vowel = none := by decide

end OwnerSpeech

end Laiu.WarmTurns
