import Laiu.Restriction

namespace Laiu.AdditionReplies

open Syntax Restriction

inductive Clause where
  | movement (phrase : Syntax.Phrase)
  | transfer (event : Restriction.Event)
  deriving DecidableEq, Repr

inductive Role where
  | actor | source | recipient
  deriving DecidableEq, Repr

def Clause.render : Clause → List String
  | .movement phrase => Syntax.render phrase
  | .transfer event => (Restriction.render ⟨event, none⟩).getD []

def Clause.parse (words : List String) : Option Clause :=
  ((Syntax.parse (Pronouns.normalize words)).map .movement).orElse fun _ => do
    let reading ← Restriction.parse words
    if reading.scope.isNone then some (.transfer reading.event) else none

def short (role : Role) (person : Person) : List String :=
  match role with
  | .actor => ["на", person.clearWord]
  | .source => ["на", "эн", person.clearWord]
  | .recipient => ["на", "куа", person.clearWord]

private def readShort : List String → Option (Role × Person)
  | ["на", word] => (readClearPerson word).map (fun person => (.actor, person))
  | ["на", "эн", word] => (readClearPerson word).map (fun person => (.source, person))
  | ["на", "куа", word] => (readClearPerson word).map (fun person => (.recipient, person))
  | _ => none

private def wordProfiles : Std.HashSet String :=
  .ofList (Morphology.reservedForms.map Phonology.withoutSoundLength)

def clearInSpeech (words : List String) : Bool :=
  let profile := Phonology.withoutSoundLength (String.join words)
  !wordProfiles.contains profile && (Phonology.sharedVowelBoundaries words).isEmpty &&
    (Phonology.sharedConsonantBoundaries words).isEmpty &&
    (Phonology.unwantedResemblance words).isNone

private def distinctParticipants (first second : Person) : Bool :=
  let shares (group : List Person) := group.contains first && group.contains second
  first != second &&
    !shares [.speaker, .we, .inclusive, .exclusive] &&
    !shares [.listener, .youPlural, .polite, .inclusive]

def addParticipant (clause : Clause) (role : Role) (person : Person) : Option Clause :=
  match clause, role with
  | .movement phrase, .actor =>
    if distinctParticipants person phrase.person then some (.movement { phrase with person }) else none
  | .transfer event, .actor =>
    if distinctParticipants person event.actor then some (.transfer { event with actor := person }) else none
  | .transfer event, .source => do
    let previous ← event.source
    if distinctParticipants person previous then some (.transfer { event with source := some person }) else none
  | .transfer event, .recipient => do
    let previous ← event.recipient
    if distinctParticipants person previous then some (.transfer { event with recipient := some person }) else none
  | _, _ => none

/-- The context contains confirmed clauses from the responding speaker's perspective. -/
def recover (context : List Clause) (words : List String) : Option Clause := do
  let [clause] := context | none
  let (role, person) ← readShort words
  if clearInSpeech words then addParticipant clause role person else none

private def choices : Clause → List (Role × Person)
  | .movement phrase => [(.actor, phrase.person)]
  | .transfer event => [(.actor, event.actor)] ++
    event.source.toList.map (fun person => (.source, person)) ++
    event.recipient.toList.map (fun person => (.recipient, person))

def full (clause : Clause) : List String := "на" :: clause.render

def compact (context : List Clause) (target : Clause) : Option (List String) :=
  ((choices target).map fun (role, person) => short role person).find? fun candidate =>
    recover context candidate == some target && candidate.length < (full target).length

theorem compact_recovers_and_shortens (context : List Clause) (target : Clause)
    {words : List String} (accepted : compact context target = some words) :
    recover context words = some target ∧ words.length < (full target).length := by
  unfold compact at accepted
  simpa using List.find?_some accepted

theorem needs_one_confirmed_clause (context : List Clause) (words : List String)
    (notUnique : context.length ≠ 1) : recover context words = none := by
  cases context with
  | nil => rfl
  | cons clause rest =>
    cases rest with
    | nil => contradiction
    | cons other rest => rfl

theorem short_recovers_changed_role (clause : Clause) (role : Role) (person : Person)
    (clear : clearInSpeech (short role person) = true) :
    recover [clause] (short role person) = addParticipant clause role person := by
  cases role <;> simp only [short] at clear ⊢ <;>
    simp [recover, readShort, read_clear_person_word, clear]

private def yesterday : Clause := .movement ⟨.man, true, .neutral, .go, .past, false, none⟩

#guard recover [yesterday] ["на", "и"] ==
  some (.movement ⟨.speaker, true, .neutral, .go, .past, false, none⟩)
#guard (recover [yesterday] ["на", "а"]).isNone
#guard (recover [yesterday] ["на", "ии"]).isNone
#guard !clearInSpeech ["на", "у"]
#guard (recover [yesterday] ["на", "куа", "и"]).isNone
#guard (compact [yesterday] (.movement ⟨.speaker, true, .neutral, .go, .future, false, none⟩)).isNone
#guard (recover [.movement ⟨.inclusive, false, .neutral, .go, .future, false, none⟩] ["на", "и"]).isNone
#guard (Clause.parse ["а", "бэло", "му", "ил"]).isNone

end Laiu.AdditionReplies
