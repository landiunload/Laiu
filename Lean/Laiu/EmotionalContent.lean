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
  deriving DecidableEq, Repr

def Header.render (h : Header) : List String :=
  [h.subject.word] ++ (if h.negative then ["ли"] else []) ++ h.phase.words ++
    [h.verb.word] ++ h.time.words ++ (if h.result then ["ка"] else [])

def Statement.render : Statement → List String
  | .simple action => action.subject.word :: action.render
  | .modal clause => clause.render
  | .content header child => header.render ++ ["тэ"] ++ child.render ++ ["эт"]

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
            (candidatesFuel fuel inner).map (Statement.content header)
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

end Laiu.EmotionalContent
