import Laiu.Modality
import Laiu.Particles

namespace Laiu.EmotionalContent

open Syntax Modality

/-! Experimental independent-clause/content fragment. It deliberately does not
replace the established question or modal parsers. Each frame has its own subject
and clock. The emotional predicate is not a new modal operator. -/
inductive ContentVerb where
  | know | say | believe | understand | remember | fear | hope
  deriving DecidableEq, Repr

def ContentVerb.word : ContentVerb → String
  | .know => "та"
  | .say => "мит"
  | .believe => "ра"
  | .understand => "тим"
  | .remember => "ро"
  | .fear => "нэм"
  | .hope => "мэу"

def readContentVerb : String → Option ContentVerb
  | "та" => some .know
  | "мит" => some .say
  | "ра" => some .believe
  | "тим" => some .understand
  | "ро" => some .remember
  | "нэм" => some .fear
  | "мэу" => some .hope
  | _ => none

structure Header where
  subject : Person
  verb : ContentVerb
  negative : Bool
  phase : Phase
  time : Time
  result : Bool
  deriving DecidableEq, Repr

inductive Statement where
  | simple (action : SimpleAction)
  | modal (clause : Modality.Clause)
  | content (header : Header) (child : Statement)
  | contentQuestion (header : Header) (child : Statement) (question : Particles.Question)
  deriving DecidableEq, Repr

def Header.render (h : Header) : List String :=
  [h.subject.word] ++ (if h.negative then ["ли"] else []) ++ h.phase.words ++
    [h.verb.word] ++ h.time.words ++ (if h.result then ["ка"] else [])

def Statement.render : Statement → List String
  | .simple action => action.subject.word :: action.render
  | .modal clause => clause.render
  | .content header child => header.render ++ ["тэ"] ++ child.render ++ ["эт"]
  | .contentQuestion header child question =>
    header.render ++ ["тэ"] ++ child.render ++ [question.word, "эт"]

private def readHeader (subject : Person) (body : List String) :
    Option (Header × List String) := do
  let (negative, body) := takeNegation body
  let (phase, body) := takePhase body
  let word :: rest := body | none
  let verb ← readContentVerb word
  let (time, rest) := takeTime rest
  let (result, rest) := takeFlag "ка" rest
  let "тэ" :: inner := rest | none
  if inner.getLast? != some "эт" then none
  else some (⟨subject, verb, negative, phase, time, result⟩, inner.dropLast)

/-- No inference of an omitted object, no implicit reflexive reading.
    For the new verbs this first fragment accepts at most one ordinary object.
    Bare states carry no resolved contextual object. -/
private def validSimple (a : SimpleAction) : Bool :=
  if ["тим", "ро", "мэло", "рэл", "нэм", "мэу"].contains a.verb.word then
    match a.arguments with
    | [] => true
    | [.object (.person p) _] =>
      Binding.independent a.subject.word p.word && a.verb.word != "мэу"
    | [.object (.nominal _) _] => a.verb.word != "мэу"
    | _ => false
  else true

def candidatesFuel : Nat → List String → List Statement
  | 0, _ => []
  | fuel + 1, words =>
    match words with
    | [] => []
    | subject :: body =>
      match readPerson (Pronouns.normalizeWord subject) with
      | none => []
      | some person =>
        let simple := match Modality.readAction person body with
          | some (.simple action) =>
            if validSimple action then [Statement.simple action] else []
          | _ => []
        let modal := (Modality.parseCandidates words).map Statement.modal
        let content := match readHeader person body with
          | some (header, inner) =>
            let statements := (candidatesFuel fuel inner).map (Statement.content header)
            -- The established indirect-question example uses та. Other
            -- governing verbs are not yet covered by this fragment.
            let questions := if header.verb == .know then
                match inner.getLast?.bind Particles.readQuestion with
                | some q => (candidatesFuel fuel inner.dropLast).map
                    (fun child => Statement.contentQuestion header child q)
                | none => []
              else []
            statements ++ questions
          | none => []
        simple ++ modal ++ content

/-- Only one fully rendered tree is accepted; unsupported syntax stays unsupported. -/
def parse (words : List String) : Option Statement :=
  match candidatesFuel (words.length + 1) words with
  | [statement] => if statement.render == words then some statement else none
  | _ => none

def Statement.canonical? (statement : Statement) : Option (List String) :=
  if parse statement.render = some statement then some statement.render else none

theorem canonical_recovers {s : Statement} {words : List String}
    (h : s.canonical? = some words) : parse words = some s := by
  simp only [Statement.canonical?] at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    simpa using ok
  · contradiction

/-- A structural completion at an explicitly known utterance boundary.
    Underflow rejects an unmatched closing frame. -/
private def depth : Nat → List String → Option Nat
  | n, [] => some n
  | n, "тэ" :: rest => depth (n + 1) rest
  | 0, "эт" :: _ => none
  | n + 1, "эт" :: rest => depth n rest
  | n, _ :: rest => depth n rest

def finish (words : List String) : Option (List String) := do
  let n ← depth 0 words
  let full := words ++ List.replicate n "эт"
  if Frames.balances full then some full else none

def parseFinished (words : List String) : Option Statement :=
  (finish words).bind parse

def compact? (s : Statement) : Option (List String) :=
  let full := s.render
  let short := (full.reverse.dropWhile (· == "эт")).reverse
  if parseFinished short = some s then some short
  else if parseFinished full = some s then some full
  else none

theorem compact_recovers {s : Statement} {words : List String}
    (h : compact? s = some words) : parseFinished words = some s := by
  simp only [compact?] at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    simpa using ok
  · split at h
    · rename_i ok
      obtain rfl := Option.some.inj h
      simpa using ok
    · contradiction

/-! The marker at the utterance level is read only after terminal frames
    have been restored. An internal эм cannot be mistaken for an outer эм. -/
inductive Utterance where
  | assertion (statement : Statement)
  | question (statement : Statement) (marker : Particles.Question)
  deriving DecidableEq, Repr

def Utterance.render : Utterance → List String
  | .assertion statement => statement.render
  | .question statement marker => statement.render ++ [marker.word]

def parseUtterance (words : List String) : Option Utterance := do
  match words.getLast?.bind Particles.readQuestion with
  | some marker => (parse words.dropLast).map (fun s => .question s marker)
  | none => (parse words).map .assertion

def parseFinishedUtterance (words : List String) : Option Utterance :=
  (finish words).bind parseUtterance

private def terminalShort (words : List String) : List String :=
  (words.reverse.dropWhile (· == "эт")).reverse

def Utterance.compact? (u : Utterance) : Option (List String) :=
  if parseFinishedUtterance (terminalShort u.render) = some u then
    some (terminalShort u.render)
  else if parseFinishedUtterance u.render = some u then some u.render
  else none

theorem utterance_compact_recovers {u : Utterance} {words : List String}
    (h : u.compact? = some words) : parseFinishedUtterance words = some u := by
  unfold Utterance.compact? at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    exact ok
  · split at h
    · rename_i ok
      obtain rfl := Option.some.inj h
      exact ok
    · contradiction

/-! Restricted extension of the existing singular-addressee omission.
    Explicit subjects always win. Do not recover a subject of an assertion
    or a question buried in a content frame. -/
private def isShortEmotion (u : Utterance) : Bool :=
  match u with
  | .question (.simple action) _ =>
    action.subject == .listener &&
      ["тим", "ро", "мэло", "рэл", "нэм", "мэу"].contains action.verb.word
  | _ => false

def parseAddressed (active : Option Directives.Addressee) (words : List String) : Option Utterance :=
  match parseFinishedUtterance words with
  | some u => some u
  | none =>
    if active == some .one && !words.isEmpty &&
        !(words.head?.any (fun word => (readPerson (Pronouns.normalizeWord word)).isSome)) then
      match parseFinishedUtterance ("а" :: words) with
      | some u => if isShortEmotion u then some u else none
      | none => none
    else none

/-- Only return an actual shorter question after a complete tree comparison.
    The general utterance renderer remains the fallback for other cases. -/
def compactAddressed? (active : Option Directives.Addressee) (u : Utterance) : Option (List String) :=
  if active = some .one ∧ isShortEmotion u = true ∧
      parseAddressed active u.render.tail = some u then some u.render.tail
  else none

theorem addressed_compact_recovers {active : Option Directives.Addressee}
    {u : Utterance} {words : List String}
    (h : compactAddressed? active u = some words) :
    parseAddressed active words = some u := by
  unfold compactAddressed? at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    exact ok.2.2
  · contradiction

set_option maxRecDepth 4096
set_option maxHeartbeats 0

example : (parse ["и", "тим", "а"]).isSome = true := by decide
example : (parse ["и", "ро", "а"]).isSome = true := by decide
example : (parse ["и", "мэло", "а"]).isSome = true := by decide
example : (parse ["и", "рэл", "а"]).isSome = true := by decide
example : (parse ["и", "нэм"]).isSome = true := by decide
example : (parse ["и", "мэу"]).isSome = true := by decide
example : (parse ["и", "мэу", "тэ", "а", "роки", "лу", "эт"]).isSome = true := by decide
example : (parse ["и", "ро", "ло", "тэ", "а", "мил", "и", "эт"]).isSome = true := by decide
example : (parse ["и", "та", "тэ", "а", "ра", "тэ", "у", "ки", "лу", "эт", "эт"]).isSome = true := by decide
example : parse ["и", "мэу", "тэ", "а", "роки", "лу"] = none := by decide
example : parseFinished ["и", "мэу", "тэ", "а", "роки", "лу"] =
    parse ["и", "мэу", "тэ", "а", "роки", "лу", "эт"] := by decide
example : parseFinished ["и", "та", "тэ", "а", "ра", "тэ", "у", "ки", "лу"] =
    parse ["и", "та", "тэ", "а", "ра", "тэ", "у", "ки", "лу", "эт", "эт"] := by decide
example : parseFinished ["эт", "и", "ки"] = none := by decide
example : parse ["и", "мэу", "ил"] = none := by decide
example : parse ["и", "рэл", "и"] = none := by decide
example : parse ["и", "мэу", "тэ", "роки", "лу", "эт"] = none := by decide
example : (parse ["и", "ли", "мэу", "тэ", "а", "роки", "лу", "эт"]).isSome = true := by decide
example : (parse ["и", "мэу", "тэ", "а", "ли", "роки", "лу", "эт"]).isSome = true := by decide
example : (match parse ["и", "ро", "ло", "тэ", "а", "мил", "и", "эт"] with
  | some (.content h (.simple a)) =>
    h.subject == .speaker && h.time.resolved == .past &&
      a.subject == .listener && a.time.resolved == .present
  | _ => false) = true := by decide
example : (match parseFinished ["и", "мэу", "тэ", "а", "роки", "лу"] with
  | some statement => compact? statement == some ["и", "мэу", "тэ", "а", "роки", "лу"]
  | none => false) = true := by decide
example : parse ["и", "ли", "мэу", "тэ", "а", "роки", "лу", "эт"] ≠
    parse ["и", "мэу", "тэ", "а", "ли", "роки", "лу", "эт"] := by decide

-- Scope must be tested by inspecting the constructors, not just inequality
-- between two Options that could both fail.
example : (match parseFinishedUtterance ["и", "та", "тэ", "у", "ки", "эм"] with
  | some (.assertion (.contentQuestion _ _ .neutral)) => true
  | _ => false) = true := by decide
example : (match parseFinishedUtterance ["и", "та", "тэ", "у", "ки", "эт", "эм"] with
  | some (.question (.content _ _) .neutral) => true
  | _ => false) = true := by decide
example : (match parseFinishedUtterance ["и", "та", "тэ", "у", "ки", "эм", "эт", "эм"] with
  | some (.question (.contentQuestion _ _ .neutral) .neutral) => true
  | _ => false) = true := by decide
example : (match parseFinishedUtterance ["а", "тим", "и", "эм"] with
  | some (.question (.simple _) .neutral) => true
  | _ => false) = true := by decide
example : (match parseFinishedUtterance ["а", "рэл", "и", "лам"] with
  | some (.question (.simple _) (.biased .confirm)) => true
  | _ => false) = true := by decide
example : (match parseFinishedUtterance ["и", "та", "тэ", "у", "ки", "эм", "эт"] with
  | some u => u.compact? == some ["и", "та", "тэ", "у", "ки", "эм"]
  | none => false) = true := by decide
example : (match parseFinishedUtterance ["и", "та", "тэ", "у", "ки", "эт", "эм"] with
  | some u => u.compact? == some ["и", "та", "тэ", "у", "ки", "эт", "эм"]
  | none => false) = true := by decide
example : parseFinishedUtterance ["и", "та", "тэ", "эт", "эм"] = none := by decide

example : (parseAddressed (some .one) ["тим", "и", "эм"]).isSome = true := by decide
example : (parseAddressed (some .one) ["рэл", "и", "лам"]).isSome = true := by decide
example : (parseAddressed (some .one) ["ли", "нэм", "эм"]).isSome = true := by decide
example : parseAddressed (some .one) ["тим", "и", "эм"] =
    parseFinishedUtterance ["а", "тим", "и", "эм"] := by decide
example : (match parseFinishedUtterance ["а", "тим", "и", "эм"] with
  | some u => compactAddressed? (some .one) u == some ["тим", "и", "эм"]
  | none => false) = true := by decide
example : parseAddressed none ["тим", "и", "эм"] = none := by decide
example : parseAddressed (some .group) ["тим", "и", "эм"] = none := by decide
example : parseAddressed (some .polite) ["тим", "и", "эм"] = none := by decide
example : parseAddressed (some .one) ["тим", "и"] = none := by decide
example : parseAddressed (some .one) ["та", "тэ", "у", "ки", "эм"] = none := by decide
example : parseAddressed (some .one) ["и", "тим", "а", "эм"] =
    parseFinishedUtterance ["и", "тим", "а", "эм"] := by decide

end Laiu.EmotionalContent
