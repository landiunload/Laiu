import Laiu.Modality
import Laiu.Particles

namespace Laiu.EmotionalContent

open Syntax Modality

/-! Independent-clause/content fragment. It deliberately does not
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

/-- Content is an intension. Two sentences true here may differ elsewhere.
    The model decides what an agent remembers or hopes for. The child is not
    asserted in the evaluation world. Indirect questions have a separate input. -/
structure Model (World : Type) where
  localModel : World → Modality.Interpretation
  reports : World → Person → ContentVerb → Option Particles.Question → (World → Prop) → Prop

def Header.interpret {W : Type} (h : Header) (m : Model W) (w : W)
    (q : Option Particles.Question) (child : W → Prop) : Prop :=
  let ops := m.localModel w
  let core := m.reports w h.subject h.verb q child
  let timed := ops.time h.time (ops.phase h.phase core)
  let result := if h.result then ops.result timed else timed
  if h.negative then ¬result else result

def Statement.meaning {W : Type} (m : Model W) : Statement → W → Prop
  | .simple a, w => a.formula.meaning (m.localModel w)
  | .modal c, w => c.meaning (m.localModel w)
  | .content h child, w => h.interpret m w none (child.meaning m)
  | .contentQuestion h child q, w => h.interpret m w (some q) (child.meaning m)

theorem outer_negation {W : Type} (m : Model W) (w : W) (h : Header) (child : Statement) :
    (Statement.content { h with negative := true } child).meaning m w ↔
      ¬ (Statement.content { h with negative := false } child).meaning m w := by
  simp [Statement.meaning, Header.interpret]

def Header.render (h : Header) : List String :=
  [h.subject.word] ++ (if h.negative then ["ли"] else []) ++ h.phase.words ++
    [h.verb.word] ++ h.time.words ++ (if h.result then ["ка"] else [])

def Statement.render : Statement → List String
  | .simple action => action.subject.word :: action.render
  | .modal clause => clause.render
  | .content header child => header.render ++ ["тэ"] ++ child.render ++ ["эт"]
  | .contentQuestion header child question =>
    header.render ++ ["тэ"] ++ child.render ++ [question.word, "эт"]

private def readPrefix (subject : Person) (body : List String) :
    Option (Header × List String) := do
  let (negative, body) := takeNegation body
  let (phase, body) := takePhase body
  let word :: rest := body | none
  let verb ← readContentVerb word
  let (time, rest) := takeTime rest
  let (result, rest) := takeFlag "ка" rest
  return (⟨subject, verb, negative, phase, time, result⟩, rest)

private def readHeader (subject : Person) (body : List String) :
    Option (Header × List String) := do
  let (header, rest) ← readPrefix subject body
  let "тэ" :: inner := rest | none
  if inner.getLast? != some "эт" then none
  else some (header, inner.dropLast)

/-- All levels use Modality.readArguments. In particular a missing object
    remains absent and an overt object cannot bypass valency inside a modal. -/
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
            [Statement.simple action]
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

/-- Normalize the established explicit-number and polite pronoun spellings
    before requiring one fully rendered tree. This does not relax the
    structural equality check or select an ambiguous reading. -/
def parse (words : List String) : Option Statement :=
  let normalized := Pronouns.normalize words
  match candidatesFuel (normalized.length + 1) normalized with
  | [statement] => if statement.render == normalized then some statement else none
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
def depth : Nat → List String → Option Nat
  | n, [] => some n
  | n, "тэ" :: rest => depth (n + 1) rest
  | 0, "эт" :: _ => none
  | n + 1, "эт" :: rest => depth n rest
  | n, _ :: rest => depth n rest

private theorem depth_append (xs ys : List String) (n : Nat) :
    depth n (xs ++ ys) = (depth n xs).bind (fun k => depth k ys) := by
  induction xs generalizing n with
  | nil => simp [depth]
  | cons x xs ih =>
    by_cases op : x = "тэ"
    · subst x; simp [depth, ih]
    by_cases cl : x = "эт"
    · subst x; cases n <;> simp [depth, ih]
    cases n <;> simp [depth, cl, ih]

private theorem close_depth (n k : Nat) :
    depth n (List.replicate k "эт") = some 0 ↔ k = n := by
  induction k generalizing n with
  | zero => simp [depth, eq_comm]
  | succ k ih => cases n <;> simp [List.replicate_succ, depth, ih]

/-- At most one number of final closers can produce a complete prefix.
    Independent of the grammar, lexicon, and any trial rendering. -/
theorem unique_closing_count (words : List String) (k : Nat) :
    depth 0 (words ++ List.replicate k "эт") = some 0 ↔ depth 0 words = some k := by
  rw [depth_append]
  cases depth 0 words with
  | none => simp
  | some n => simp [close_depth]; exact eq_comm

def finish (words : List String) : Option (List String) := do
  let n ← depth 0 words
  let full := words ++ List.replicate n "эт"
  if Frames.balances full then some full else none

def terminalShort (words : List String) : List String :=
  (words.reverse.dropWhile (· == "эт")).reverse

/-- Only one terminal simple event is eligible. A repeated мэу already
    marks continuation. A missing child time keeps its independent default. -/
private def shortStatement (s : Statement) : List String :=
  match s with
  | .content h (.simple a) =>
    if h.verb == .hope && h.subject == a.subject && a.verb.word != h.verb.word then
      h.render ++ a.render
    else terminalShort s.render
  | _ => terminalShort s.render

private def readHope (words : List String) : Option Statement := do
  let norm := Pronouns.normalize words
  let who :: body := norm | none
  let agent ← readPerson who
  let (h, rest) ← readPrefix agent body
  guard (h.verb == .hope)
  -- Reuse full valency and time parsing, with a separate clock for the child.
  let s ← parse (h.render ++ ["тэ",agent.word] ++ rest ++ ["эт"])
  let .content _ (.simple _) := s | none
  guard (shortStatement s == norm)
  return s

def parseFinished (words : List String) : Option Statement :=
  ((finish words).bind parse).orElse fun _ => readHope words

def compact? (s : Statement) : Option (List String) :=
  let full := s.render
  let short := shortStatement s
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

theorem compact_preserves_meaning {W : Type} (m : Model W) {s : Statement} {words : List String}
    (h : compact? s = some words) :
    (parseFinished words).map (Statement.meaning m) = some (s.meaning m) := by
  rw [compact_recovers h]
  rfl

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
  ((finish words).bind parseUtterance).orElse fun _ =>
    (readHope words).map .assertion

private def shortUtterance : Utterance → List String
  | .assertion s => shortStatement s
  | u => terminalShort u.render

def Utterance.compact? (u : Utterance) : Option (List String) :=
  if parseFinishedUtterance (shortUtterance u) = some u then
    some (shortUtterance u)
  else if parseFinishedUtterance u.render = some u then some u.render
  else none

/-- Optional clear speech rendering. The compact token count is retained;
    release the alternative only after recovering the complete utterance. -/
def Utterance.compactClear? (u : Utterance) : Option (List String) :=
  match u.compact? with
  | none => none
  | some words =>
    let clear := Pronouns.clarify words
    if parseFinishedUtterance clear == some u then some clear else none

theorem clear_compact_recovers {u : Utterance} {words : List String}
    (h : u.compactClear? = some words) : parseFinishedUtterance words = some u := by
  cases compact : u.compact? with
  | none => simp [Utterance.compactClear?, compact] at h
  | some original =>
    simp only [Utterance.compactClear?, compact] at h
    split at h
    · rename_i accepted
      have eq := Option.some.inj h
      rw [← eq]
      simpa using accepted
    · contradiction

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
      emotionalVerbs.contains action.verb.word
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

example : parse ["и", "ми", "мэу", "ил"] = none := by decide
example : parse ["и", "ми", "тэ", "а", "рэл", "а", "эт"] = none := by decide
example : parse ["и", "ро", "тэ", "а", "мэу", "ил", "эт"] = none := by decide
example : (parse ["и", "ми", "тэ", "а", "ри", "тоу", "эт"]).isSome = true := by decide
example : parse ["и", "ми", "тэ", "а", "тоу", "эт"] = none := by decide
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
example : (parseFinished ["и", "мэу", "тэ", "а", "роки", "лу"]).map Statement.render =
    some ["и", "мэу", "тэ", "а", "роки", "лу", "эт"] := by decide
example : (parseFinished ["и", "та", "тэ", "а", "ра", "тэ", "у", "ки", "лу"]).map Statement.render =
    some ["и", "та", "тэ", "а", "ра", "тэ", "у", "ки", "лу", "эт", "эт"] := by decide
example : parseFinished ["эт", "и", "ки"] = none := by decide
example : (parseFinished ["и","мэу","ло","ки","лу"]).map Statement.render =
    some ["и","мэу","ло","тэ","и","ки","лу","эт"] := by decide
example : (parseFinished ["и","ли","мэу","ки"]).map Statement.render =
    some ["и","ли","мэу","тэ","и","ки","эт"] := by decide
example : (parseFinished ["и","мэу","ли","ки"]).map Statement.render =
    some ["и","мэу","тэ","и","ли","ки","эт"] := by decide
example : (parseFinished ["и","мэу","ло","ки"]).map Statement.render =
    some ["и","мэу","ло","тэ","и","ки","эт"] := by decide
example : parseFinished ["и","мэу","а","ки"] = none ∧
    parseFinished ["и","мэу","ки","ил"] = none ∧
    parseFinished ["и","мэу","ки","эт"] = none ∧
    parseFinished ["и","мэу","ми","ки"] = none ∧
    parseFinishedUtterance ["и","мэу","ки","эм"] = none := by decide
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
example : (match parse ["и", "ли", "мэу", "тэ", "а", "роки", "лу", "эт"],
    parse ["и", "мэу", "тэ", "а", "ли", "роки", "лу", "эт"] with
  | some (.content outer (.simple a)), some (.content inner (.simple b)) =>
    outer.negative && !a.negative && !inner.negative && b.negative
  | _, _ => false) = true := by decide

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
example : (parseAddressed (some .one) ["тим", "и", "эм"]).map Utterance.render =
    some ["а", "тим", "и", "эм"] := by decide
example : (match parseFinishedUtterance ["а", "тим", "и", "эм"] with
  | some u => compactAddressed? (some .one) u == some ["тим", "и", "эм"]
  | none => false) = true := by decide
example : parseAddressed none ["тим", "и", "эм"] = none := by decide
example : parseAddressed (some .group) ["тим", "и", "эм"] = none := by decide
example : parseAddressed (some .polite) ["тим", "и", "эм"] = none := by decide
example : parseAddressed (some .one) ["тим", "и"] = none := by decide
example : parseAddressed (some .one) ["та", "тэ", "у", "ки", "эм"] = none := by decide
example : (parseAddressed (some .one) ["и", "тим", "а", "эм"]).map Utterance.render =
    some ["и", "тим", "а", "эм"] := by decide

-- Clear forms are canonical alternatives, not extra semantic participants.
-- Each comparison requires a successful parse to avoid a vacuous none = none.
private def clearAliases : List (String × String) :=
  [("имэ", "ии"), ("амэ", "аа"), ("авэ", "ааа"),
    ("умэ", "уу"), ("омэ", "оо"), ("эмэ", "ээ")]

private def sameAccepted (left right : List String) : Bool :=
  let original := parse left
  original.isSome && original == parse right

example : clearAliases.all (fun (clear, standard) =>
    sameAccepted [clear, "тим", "о"] [standard, "тим", "о"] &&
    sameAccepted ["и", "тим", clear] ["и", "тим", standard] &&
    sameAccepted [clear, "та", "тэ", "а", "ки", "эт"]
      [standard, "та", "тэ", "а", "ки", "эт"] &&
    sameAccepted ["и", "та", "тэ", clear, "ки", "эт"]
      ["и", "та", "тэ", standard, "ки", "эт"]) = true := by decide

example : (parseFinishedUtterance ["имэ", "та", "тэ", "омэ", "ки", "эм"]).isSome =
    true := by decide
example : parse ["и", "тим", "имэ", "амэ"] = none := by decide
example : parse ["имэ", "та", "эт", "а", "ки"] = none := by decide

example : (match parseFinishedUtterance ["ии", "та", "тэ", "оо", "ки", "эм"] with
  | some u => u.compactClear? == some ["имэ", "та", "тэ", "омэ", "ки", "эм"]
  | none => false) = true := by decide

end Laiu.EmotionalContent
