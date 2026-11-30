import Laiu.Pronouns
import Laiu.TransferAnswers

namespace Laiu.Restriction

open Syntax TransferAnswers

def marker : String := "бэло"

inductive Scope where
  | actor | action | item | source | recipient
  deriving DecidableEq, Repr

def Scope.name : Scope → String
  | .actor => "исполнитель"
  | .action => "действие"
  | .item => "предмет"
  | .source => "источник"
  | .recipient => "получатель"

structure Event where
  actor : Person
  negative : Bool
  phase : Phase
  action : Action
  time : Time
  result : Bool
  item : Item
  source : Option Person
  recipient : Option Person
  deriving DecidableEq, Repr

structure Reading where
  event : Event
  scope : Option Scope
  deriving DecidableEq, Repr

def Scope.hasTarget (slot : Scope) (event : Event) : Bool :=
  match slot with
  | .source => event.source.isSome
  | .recipient => event.recipient.isSome
  | _ => true

private def mark (scope : Option Scope) (slot : Scope) : List String :=
  if scope == some slot then [marker] else []

private def roleWords (role : Role) (person : Option Person) (marked : List String) : List String :=
  match person with
  | none => []
  | some person => [role.marker, person.clearWord] ++ marked

private def writtenWords (reading : Reading) : List String :=
  let event := reading.event
  [event.actor.clearWord] ++ mark reading.scope .actor ++
    (if event.negative then ["ли"] else []) ++ event.phase.words ++
    [event.action.word] ++ event.time.words ++ (if event.result then ["ка"] else []) ++ mark reading.scope .action ++
    [event.item.word] ++ mark reading.scope .item ++
    roleWords .source event.source (mark reading.scope .source) ++
    roleWords .recipient event.recipient (mark reading.scope .recipient)

def render (reading : Reading) : Option (List String) :=
  if reading.scope.all (·.hasTarget reading.event) then some (writtenWords reading) else none

theorem render_adds_one_word (event : Event) (slot : Scope) (written : List String)
    (accepted : render ⟨event, some slot⟩ = some written) :
    written.length = (writtenWords ⟨event, none⟩).length + 1 := by
  obtain ⟨actor, negative, phase, action, time, result, item, source, recipient⟩ := event
  cases slot <;> cases source <;> cases recipient <;>
    simp [render, Scope.hasTarget, writtenWords, mark, roleWords] at accepted <;>
    subst written <;> simp [writtenWords, mark, roleWords] <;> omega

private def takeRole (role : Role) (words : List String) :
    Option ((Option Person × Bool) × List String) :=
  match words with
  | prep :: name :: rest =>
    if prep == role.marker then do
      let person ← readPerson (Pronouns.normalizeWord name)
      let (focused, rest) := takeFlag marker rest
      return ((some person, focused), rest)
    else some ((none, false), words)
  | _ => some ((none, false), words)

private def readScope (marks : List (Scope × Bool)) : Option (Option Scope) :=
  match (marks.filter Prod.snd).map Prod.fst with
  | [] => some none
  | [slot] => some (some slot)
  | _ => none

def parse : List String → Option Reading
  | subject :: words => do
    let actor ← readPerson (Pronouns.normalizeWord subject)
    let (actorFocus, words) := takeFlag marker words
    let (negative, words) := takeFlag "ли" words
    let (phase, words) := takePhase words
    let action ← words.head?.bind readAction
    let (time, words) := takeTime words.tail
    let (result, words) := takeFlag "ка" words
    let (actionFocus, words) := takeFlag marker words
    let item ← words.head?.bind readItem
    let (itemFocus, words) := takeFlag marker words.tail
    let ((source, sourceFocus), words) ← takeRole .source words
    let ((recipient, recipientFocus), []) ← takeRole .recipient words | none
    let scope ← readScope [(.actor, actorFocus), (.action, actionFocus), (.item, itemFocus),
      (.source, sourceFocus), (.recipient, recipientFocus)]
    return ⟨⟨actor, negative, phase, action, time, result, item, source, recipient⟩, scope⟩
  | [] => none

def Only {α : Type} (relevant holds : α → Prop) (chosen : α) : Prop :=
  holds chosen ∧ ∀ other, relevant other → other ≠ chosen → ¬ holds other

theorem chosen_holds {α : Type} {relevant holds : α → Prop} {chosen : α}
    (restriction : Only relevant holds chosen) : holds chosen := restriction.1

theorem alternative_excluded {α : Type} {relevant holds : α → Prop} {chosen other : α}
    (restriction : Only relevant holds chosen) (candidate : relevant other)
    (distinct : other ≠ chosen) : ¬ holds other := restriction.2 other candidate distinct

def keepsOtherRoles (slot : Scope) (base alternative : Event) : Prop :=
  match slot with
  | .actor => alternative = { base with actor := alternative.actor }
  | .action => alternative = { base with action := alternative.action }
  | .item => alternative = { base with item := alternative.item }
  | .source => alternative.source.isSome ∧ alternative = { base with source := alternative.source }
  | .recipient =>
    alternative.recipient.isSome ∧ alternative = { base with recipient := alternative.recipient }

def holds (occurred : Event → Prop) (event : Event) : Prop :=
  if event.negative then ¬ occurred { event with negative := false } else occurred event

def Meaning (relevant occurred : Event → Prop) (reading : Reading) : Prop :=
  match reading.scope with
  | none => holds occurred reading.event
  | some slot =>
    slot.hasTarget reading.event ∧
      Only (fun event => relevant event ∧ keepsOtherRoles slot reading.event event) (holds occurred)
        reading.event

theorem meaning_entails_base (relevant occurred : Event → Prop) (reading : Reading)
    (meaning : Meaning relevant occurred reading) : holds occurred reading.event := by
  cases reading with
  | mk event scope =>
    cases scope with
    | none => exact meaning
    | some _ => exact meaning.2.1

theorem limiting_a_negative_excludes_other_failures (relevant occurred : Event → Prop)
    (base other : Event) (slot : Scope) (negative : base.negative = true)
    (meaning : Meaning relevant occurred ⟨base, some slot⟩)
    (candidate : relevant other ∧ keepsOtherRoles slot base other) (distinct : other ≠ base) :
    ¬ occurred { base with negative := false } ∧ occurred { other with negative := false } := by
  have otherNegative : other.negative = true := by
    cases slot with
    | actor | action | item => exact (congrArg Event.negative candidate.2).trans negative
    | source | recipient => exact (congrArg Event.negative candidate.2.2).trans negative
  refine ⟨by simpa [holds, negative] using meaning.2.1, Classical.byContradiction ?_⟩
  simpa [holds, otherNegative] using meaning.2.2 other candidate distinct

private def gift : Event := ⟨.listener, false, .neutral, .give, .future, false, .water,
  none, some .speaker⟩

theorem marking_actor_and_item_changes_truth :
    let relevant := fun (_ : Event) => True
    let occurred := fun (event : Event) => event.actor = .listener
    Meaning relevant occurred ⟨gift, some .actor⟩ ∧
    ¬ Meaning relevant occurred ⟨gift, some .item⟩ := by
  constructor
  · refine ⟨rfl, rfl, ?_⟩
    intro other alternative distinct occurred
    have related : other = { gift with actor := other.actor } := alternative.2
    have affirmative : other.negative = false := congrArg Event.negative related
    have actor : other.actor = .listener := by simpa [holds, affirmative] using occurred
    exact distinct (by simpa [gift, actor] using related)
  · intro meaning
    let other := { gift with item := .food }
    have distinct : other ≠ gift := by decide
    exact meaning.2.2 other ⟨True.intro, rfl⟩ distinct rfl

#guard (parse ["а", marker, "му", "лу", "ил", "куа", "и"]).map Reading.scope == some (some .actor)
#guard (parse ["а", "му", "лу", marker, "ил", "куа", "и"]).map Reading.scope == some (some .action)
#guard (parse ["а", "му", "лу", "ил", marker, "куа", "и"]).map Reading.scope == some (some .item)
#guard (parse ["а", "му", "лу", "ил", "куа", "и", marker]).map Reading.scope == some (some .recipient)
#guard (parse ["а", marker, "му", "лу", "ил", marker]).isNone
#guard (parse ["а", "му", "лу", "ил", "куа", marker, "и"]).isNone
#guard (render ⟨gift, some .source⟩).isNone
#guard (parse ["эмэ", "тиа", "ку", "ло", "ка", marker, "ил", "эн", "у"]).map Reading.scope ==
  some (some .action)

end Laiu.Restriction
