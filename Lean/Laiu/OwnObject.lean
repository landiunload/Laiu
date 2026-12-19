import Laiu.Binding
import Laiu.WarmTurns
import Laiu.QuestionSpeech

/-! Trial local possessive. A bound possessor is a function of the subject
    of this clause. A free third person can instead refer to another group.
    No change to Morphology.reservedForms or to the canonical parsers. -/
namespace Laiu.OwnObject

open Syntax Morphology Particles WarmTurns EmotionalReplies

open OwnedAction

inductive Owner where
  | localSubject
  | explicit (who : Referent)
  deriving DecidableEq, Repr

def extended := possessivePrefix ++ Binding.Link.self.word

def readOwner (ws : Words) : Option Owner := do
  if ws == [possessivePrefix] || ws == [extended] then return .localSubject
  return .explicit (← readHolder ws)

structure Clause where
  actor : Referent
  predicate : Voice.Predicate
  item : NounForm
  owner : Owner
  question : Option Question
  deriving DecidableEq, Repr

private def explicitClause (ws : Words) (q : Option Question) : Option Clause := do
  let (actor,p,item,holder) ← splitAction ws
  return ⟨actor,p,item,← readOwner holder,q⟩

/-- Only one local active predicate. Never supply an absent subject in an
    assertion, in a noun fragment, or from the owner of the previous turn. -/
def parse (address : Option Directives.Addressee) (ws : Words) : Option Clause := do
  let q := ws.getLast?.bind readQuestion
  let body := if q.isSome then ws.dropLast else ws
  let direct := explicitClause body q
  if q.isSome && address == some .one then
    match direct, explicitClause ("а" :: body) q with
    | some c,none | none,some c => return c
    | _,_ => none
  else direct

/-- Each referent may denote an individual or a contextually fixed group.
    The two occurrences of a third-person pronoun have independent anchors. -/
structure Context (A : Type) where
  agent : Referent → A
  holder : Referent → A
  speaker : holder (.pronoun .speaker) = agent (.pronoun .speaker)
  listener : holder (.pronoun .listener) = agent (.pronoun .listener)

def resolve {A : Type} (ctx : Context A) (actor : Referent) : Owner → A
  | .localSubject => ctx.agent actor
  | .explicit who => ctx.holder who

/-- Objects are interpreted in a supplied context. The same choice of
    object and the same predicate interpretation are used on both sides. -/
structure Model (A O : Type) where
  objectOf : NounForm → A → O
  event : Voice.Verb → Phase → Time → Bool → A → O → Prop

def holds {A O : Type} (m : Model A O) (c : Clause) (ctx : Context A) : Prop :=
  let event := m.event c.predicate.verb c.predicate.phase c.predicate.time c.predicate.result
    (ctx.agent c.actor) (m.objectOf c.item (resolve ctx c.actor c.owner))
  if c.predicate.negative then ¬event else event

/-- The canonical branch has an overt owner. Perspective changes both
    positions independently, under the same anchors for each role. -/
def overt (r : OwnedAction.Reading) : Clause :=
  ⟨r.actor,r.predicate,r.item,.explicit r.owner,none⟩

theorem overt_answer {r s : OwnedAction.Reading} {a : Answer}
    (ok : TurnReplies.answerOwned r a = some s)
    {A O : Type} (m : Model A O) (before after : Context A)
    (actor : ∀ x y, TurnReplies.shiftReferent x = some y → after.agent y = before.agent x)
    (owner : ∀ x y, TurnReplies.shiftReferent x = some y → after.holder y = before.holder x) :
    holds m (overt s) after ↔
      (if a == .confirm then holds m (overt r) before else ¬holds m (overt r) before) := by
  obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  cases a <;> cases hn : r.predicate.negative <;>
    simp [holds,overt,resolve,Answer.correct,actor _ _ hx,owner _ _ hy,hn]

theorem same_owner {A O : Type} (m : Model A O) (ctx : Context A) (c : Clause)
    (same : resolve ctx c.actor c.owner = ctx.agent c.actor) :
    holds m c ctx ↔ holds m {c with owner := .localSubject} ctx := by
  unfold holds
  rw [same]
  rfl

theorem direct_person {A : Type} (ctx : Context A) (p : Person)
    (direct : p = .speaker ∨ p = .listener) :
    resolve ctx (.pronoun p) (.explicit (.pronoun p)) =
      resolve ctx (.pronoun p) .localSubject := by
  rcases direct with rfl|rfl
  · exact ctx.speaker
  · exact ctx.listener

/-- A concrete countermodel to automatically binding "their" to "they". -/
theorem two_groups :
    ∃ (m : Model Bool Bool) (ctx : Context Bool) (c : Clause),
      c.actor = .pronoun .neutralPlural ∧ c.owner = .explicit (.pronoun .neutralPlural) ∧
      holds m {c with owner := .localSubject} ctx ∧ ¬holds m c ctx := by
  let m : Model Bool Bool := ⟨fun _ owner => owner,fun _ _ _ _ a b => a = b⟩
  let ctx : Context Bool := ⟨fun _ => false,fun r => r == .pronoun .neutralPlural,rfl,rfl⟩
  let c : Clause := ⟨.pronoun .neutralPlural,⟨.love,false,.neutral,.implicit,false,none⟩,
    ⟨"са",.singular⟩,.explicit (.pronoun .neutralPlural),none⟩
  exact ⟨m,ctx,c,rfl,rfl,show false = false from rfl,show false ≠ true from by decide⟩

/-- For a question about the listener's own object, the local owner
    follows the new speaker. No independent third-person owner is bound. -/
def respond (past : History) (now : Turn) (a : Answer) : Option Clause := do
  let q ← parse (some .one) (← single past now)
  if q.actor != .pronoun .listener || q.question.isNone ||
     q.owner != .localSubject then none
  return ⟨.pronoun .speaker,{q.predicate with negative := a.correct q.predicate.negative},
    q.item,.localSubject,none⟩

theorem shift_truth {A O : Type} (m : Model A O) (before after : Context A)
    (same : after.agent (.pronoun .speaker) = before.agent (.pronoun .listener))
    (p : Voice.Predicate) (n : NounForm) (q : Question) (a : Answer) :
    holds m ⟨.pronoun .speaker,{p with negative := a.correct p.negative},n,.localSubject,none⟩ after ↔
      (if a == .confirm then holds m ⟨.pronoun .listener,p,n,.localSubject,some q⟩ before
       else ¬holds m ⟨.pronoun .listener,p,n,.localSubject,some q⟩ before) := by
  cases a <;> cases h : p.negative <;> simp [holds,resolve,Answer.correct,same,h]

theorem response_truth {past : History} {now : Turn} {a : Answer} {out : Clause}
    (ok : respond past now a = some out) :
    ∃ old ws q, past = [(old,ws)] ∧ now.reverses old = true ∧ parse (some .one) ws = some q ∧
      ∀ {A O : Type} (m : Model A O) (before after : Context A),
        after.agent (.pronoun .speaker) = before.agent (.pronoun .listener) →
        (holds m out after ↔ if a == .confirm then holds m q before else ¬holds m q before) := by
  obtain ⟨ws,s,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨actor,p,n,o,marker⟩,r,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨old,rfl,_,_,_,_⟩ := single_roles s
  have roles : now.reverses old = true := by simpa [single] using s
  cases marker with
  | none => simp at h
  | some q =>
    simp at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    exact ⟨old,ws,_,rfl,roles,r,fun m b d eq => shift_truth m b d eq p n q a⟩

/-- A boundary probe from the start of an object to the end of one
    following word. Connectives are probes, not complete clauses here. -/
def edges : List Words :=
  [[]] ++ ["эм","лам","лим","на","эу","эла","им","ним","риа","луа","оту","каи","эна","эни","эт",
    "ин","эн","куа","бу"].map (fun s => [s])

def personal : List String := (Person.all.map Person.word ++ Person.all.map Person.clearWord).eraseDups

def spellings : List Words :=
  [[],[possessivePrefix],[extended]] ++
  personal.flatMap (fun p => [[possessivePrefix ++ p],["си",p]]) ++
  nounForms.map (fun n => ["си",n.word])

structure Endpoint where
  item : NounForm
  owner : Option Owner
  next : Words
  deriving DecidableEq, Repr

def readTail (n : NounForm) (form edge : Words) : Option Endpoint := do
  let owner ← if form.isEmpty then some none else (readOwner form).map some
  return ⟨n,owner,edge⟩

abbrev heard := QuestionSpeech.sound

abbrev Index := Std.HashMap (String × String) (List Endpoint)

def clear (idx : Index) (key : String × String) (target : Endpoint) : Bool :=
  match idx[key]? with
  | some (e :: rest) => e == target && rest.all (· == target)
  | _ => false

theorem clear_iff (idx : Index) (key : String × String) (target : Endpoint) :
    clear idx key target = true ↔ ∃ es, idx[key]? = some es ∧
      target ∈ es ∧ ∀ e ∈ es, e = target := by
  cases h : idx[key]? with
  | none => simp [clear,h]
  | some es =>
    cases es with
    | nil => simp [clear,h]
    | cons e rest =>
      simp [clear,h,List.all_eq_true]
      grind

/-- Only replace the expanded local form. A repeated free pronoun is not
    evidence of coreference. The caller supplies the tested speech index. -/
def shorten (idx : Index) (addr : Option Directives.Addressee) (ws : Words) : Option Words := do
  let a ← parse addr ws
  let edge := a.question.toList.map Question.word
  let base := ws.take (ws.length - edge.length)
  if base.getLast? != some extended || a.owner != .localSubject then none
  let short := base.dropLast ++ [possessivePrefix] ++ edge
  let key := heard ([a.item.word,possessivePrefix] ++ edge) 0
  if parse addr short == some a && clear idx key ⟨a.item,some .localSubject,edge⟩ &&
      (Phonology.unwantedResemblance short).isNone then some short else none

theorem shorter_same {idx : Index} {addr : Option Directives.Addressee} {ws short : Words}
    (ok : shorten idx addr ws = some short) :
    ∃ c, parse addr ws = some c ∧ parse addr short = some c ∧ c.owner = .localSubject ∧
      clear idx (heard ([c.item.word,possessivePrefix] ++ c.question.toList.map Question.word) 0)
        ⟨c.item,some .localSubject,c.question.toList.map Question.word⟩ = true := by
  obtain ⟨c,read,h⟩ := Option.bind_eq_some_iff.mp ok
  simp only [Bool.or_eq_true, bne_iff_ne] at h
  split at h
  · contradiction
  rename_i own
  split at h
  · rename_i accepted
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true,beq_iff_eq] at accepted
    exact ⟨c,read,accepted.1.1,by simpa using (not_or.mp own).2,accepted.1.2⟩
  · contradiction

end Laiu.OwnObject
