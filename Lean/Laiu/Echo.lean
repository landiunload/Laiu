import Laiu.WarmTurns
import Laiu.AddressSpeech

/-! Conversational experiment only. A speaker echoes a verb after a single
    confirmed, directly addressed statement. A question, quotation or
    unconfirmed transcript is not a statement in this history. -/
namespace Laiu.Echo

open WarmTurns EmotionalReplies YesNoQuestions Phonology

inductive Core where
  | love
  | feeling (verb : Modality.KnownVerb)
  deriving DecidableEq, Repr

structure Frame where
  core : Core
  time : Syntax.Time
  deriving DecidableEq, Repr

def Core.word : Core → String
  | .love => Voice.Verb.love.word
  | .feeling v => v.word

def Frame.full (f : Frame) : Words := ["и", f.core.word] ++ f.time.words ++ ["а"]

/-- Restrict both existing grammar branches to a single, positive, direct
    relation. Equality with this tree rules out extra arguments and operators. -/
def Frame.tree (f : Frame) : Predicate :=
  match f.core with
  | .love => .event (.quantified ⟨false,.named "и",.named "а",
      ⟨.love,false,.neutral,f.time,false,none⟩,false⟩)
  | .feeling v => .emotion ⟨.speaker,false,false,.neutral,v,f.time,false,false,
      [.object (.person .listener) false]⟩

private def project : Predicate → Option Frame
  | .event (.quantified q) =>
    if q.predicate.verb == .love then some ⟨.love,q.predicate.time⟩ else none
  | .emotion a => some ⟨.feeling a.verb,a.time⟩
  | _ => none

/-- Only confirmed boundaries count. The optional token is outside the
    assertion and belongs to the speaker of this particular turn. -/
structure Line where
  address : Option String
  body : Words
  deriving DecidableEq, Repr

def Line.valid (l : Line) : Bool :=
  match l.address with
  | none => true
  | some w => (Morphology.readAffectionateAddress [w]).isSome

abbrev History := List (Turn × Line)

def recover (past : History) (now : Turn) (reply : Line) : Option Frame := do
  let [(old,source)] := past | none
  let [p] := parseCandidates source.body | none
  let f ← project p
  if now.reverses old && source.valid && reply.valid &&
      p == f.tree && f.full == source.body && reply.body == ["на",f.core.word] &&
      AdditionReplies.clearInSpeech reply.body &&
      (TurnReplies.recover [source.body] reply.body).isNone &&
      (parseCandidates reply.body).isEmpty then some f else none

def expand (past : History) (now : Turn) (reply : Line) : Option Line :=
  (recover past now reply).map fun f => {reply with body := f.full}

/-- Only shorten a specific intended reply after reconstructing the whole
    statement, including the respondent's own choice of nickname. -/
def compact (past : History) (now : Turn) (target : Line) : Option Line := do
  let p ← readPredicate target.body
  let f ← project p
  let short := {target with body := ["на",f.core.word]}
  if expand past now short == some target then some short else none

theorem compact_restores {past : History} {now : Turn} {target short : Line}
    (ok : compact past now target = some short) : expand past now short = some target := by
  obtain ⟨p,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at h
  split at h
  · rename_i eq
    obtain rfl := Option.some.inj h
    exact eq_of_beq eq
  · contradiction

theorem recovered {past : History} {now : Turn} {reply : Line} {f : Frame}
    (ok : recover past now reply = some f) :
    ∃ old source, past = [(old,source)] ∧ now.reverses old = true ∧
      source.valid = true ∧ reply.valid = true ∧
      parseCandidates source.body = [f.tree] ∧ f.full = source.body ∧
      reply.body = ["на",f.core.word] ∧ parseCandidates reply.body = [] := by
  unfold recover at ok
  split at ok
  · rename_i old source
    split at ok
    · rename_i p parsed
      obtain ⟨q,_,h⟩ := Option.bind_eq_some_iff.mp ok
      split at h
      · rename_i same
        obtain rfl := Option.some.inj h
        simp [and_assoc] at same
        obtain ⟨turns,v1,v2,tree,full,body,_,_,empty⟩ := same
        exact ⟨old,source,rfl,turns,v1,v2,parsed.trans (by rw [tree]),full,body,empty⟩
      · contradiction
    · contradiction
  · contradiction

/-- The two grammar branches share a context-dependent relation. An
    interpretation may distinguish every verb, tense, time and ordered pair.
    No symmetry assumption or inference of the reply from the first line. -/
abbrev Relation := Core → Syntax.Time → Nat → Nat → Nat → Prop

def Frame.holds (f : Frame) (r : Relation) (t : Turn) : Prop :=
  r f.core f.time t.referenceTime t.speaker t.listener

theorem reverse_roles {past : History} {now : Turn} {reply : Line} {f : Frame}
    (ok : recover past now reply = some f) (r : Relation) :
    ∃ old source, past = [(old,source)] ∧ old.speaker ≠ old.listener ∧
      parseCandidates source.body = [f.tree] ∧ parseCandidates f.full = [f.tree] ∧
      (f.holds r now ↔ r f.core f.time old.referenceTime old.listener old.speaker) := by
  obtain ⟨old,source,eq,turns,_,_,parsed,full,_⟩ := recovered ok
  obtain ⟨ne,a,b,time⟩ := reversed_roles turns
  exact ⟨old,source,eq,ne,parsed,full.symm ▸ parsed,by simp [Frame.holds,a,b,time]⟩

/-- For exactly these two people, the established reciprocal semantics
    amounts to BOTH assertions. The first alone need not imply the second. -/
theorem both_directions {old now : Turn} {source reply : Line} {f : Frame}
    (ok : recover [(old,source)] now reply = some f) (r : Relation) :
    Binding.relates .eachOther (fun z => z = old.speaker ∨ z = old.listener)
      (r f.core f.time old.referenceTime) ↔ f.holds r old ∧ f.holds r now := by
  obtain ⟨o,s,eq,ne,_,_,rev⟩ := reverse_roles ok r
  cases eq
  exact (Binding.reciprocal_pair ne _).trans (and_congr_right fun _ => rev.symm)

theorem saving {past : History} {now : Turn} {reply : Line} {f : Frame}
    (ok : recover past now reply = some f) :
    (f.full.map vowelBeats).sum = (reply.body.map vowelBeats).sum + 1 + f.time.words.length ∧
    (f.full.map String.length).sum = (reply.body.map String.length).sum + 2*f.time.words.length ∧
    f.full.length = reply.body.length + 1 + f.time.words.length := by
  obtain ⟨_,_,_,_,_,_,_,_,body,_⟩ := recovered ok
  rw [body]
  unfold Frame.full
  cases f.time <;> simp [Syntax.Time.words, show vowelBeats "и" = 1 from rfl,
    show vowelBeats "а" = 1 from rfl, show vowelBeats "ло" = 1 from rfl,
    show vowelBeats "лэ" = 1 from rfl, show vowelBeats "лу" = 1 from rfl,
    show vowelBeats "на" = 1 from rfl, show "на".length = 2 from rfl,
    show "и".length = 1 from rfl, show "а".length = 1 from rfl,
    show "ло".length = 2 from rfl, show "лэ".length = 2 from rfl,
    show "лу".length = 2 from rfl] <;> omega

end Laiu.Echo
