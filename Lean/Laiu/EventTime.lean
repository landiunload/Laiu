import Laiu.MorphemeSemantics
import Laiu.WhenClause

namespace Laiu.EventTime
open MorphemeSemantics

inductive Link where
  | during | after
  deriving DecidableEq, Repr

def Link.word : Link → String
  | .during => "луа"
  | .after => "оту"

def readLink : String → Option Link
  | "луа" => some .during
  | "оту" => some .after
  | _ => none

/-- Two nonempty half-open intervals on the same timeline. -/
structure Span where
  start : Nat
  stop : Nat
  nonempty : start < stop

def relates (link : Link) (anchor event : Span) : Prop :=
  match link with
  | .after => anchor.stop ≤ event.start
  | .during => event.start < anchor.stop ∧ anchor.start < event.stop

theorem distinct {a b : Span} (h : relates .after a b) :
    ¬ relates .during a b ∧ ¬ relates .after b a := by
  change a.stop ≤ b.start at h
  exact ⟨fun overlap => (Nat.not_lt.mpr h) overlap.1,
    Nat.not_le.mpr (Nat.lt_trans (Nat.lt_of_lt_of_le a.nonempty h) b.nonempty)⟩

/-- The anchor is an event, never a guessed actor or a finite clause. -/
def root? (noun : String) : Option String := do
  let some ⟨.noun, .stateProcess (.verbRoot v)⟩ := meaningOfLexeme noun | none
  guard (!Morphology.nouns.contains noun)
  guard (derive v .stateProcess == some (noun, ⟨.noun, .stateProcess (.verbRoot v)⟩))
  return v

structure Reading where
  link : Link
  root : String
  main : EmotionalContent.Statement
  deriving DecidableEq, Repr

def parse (ws : List String) : Option Reading := do
  let c :: noun :: "," :: tail := ws | none
  let rel ← readLink c
  let v ← root? noun
  let s ← EmotionalContent.parse tail
  return ⟨rel, v, s⟩

/-- The interpretation must supply a particular bounded event in context.
    No inference from the subject of the main statement. -/
def interpret (alg : Algebra) (resolve : alg.denotation .noun → Option Span)
    (event : EmotionalContent.Statement → Option Span) (r : Reading) : Option Prop := do
  let t ← resolve ((Meaning.stateProcess (.verbRoot r.root)).evaluate alg)
  let s ← event r.main
  return relates r.link t s

theorem compose (alg : Algebra) (resolve : alg.denotation .noun → Option Span)
    (event : EmotionalContent.Statement → Option Span)
    {noun v : String} {rest : List String} {s : EmotionalContent.Statement}
    {a b : Span} (link : Link) (root : root? noun = some v)
    (parsed : EmotionalContent.parse rest = some s)
    (known : resolve (alg.stateProcess (alg.verbRoot v)) = some a)
    (main : event s = some b) :
    (parse (link.word :: noun :: "," :: rest)).bind (interpret alg resolve event) =
      some (relates link a b) := by
  cases link <;> simp [parse, Link.word, readLink, root, parsed, interpret,
    Meaning.evaluate, known, main]

theorem unresolved (alg : Algebra) (resolve : alg.denotation .noun → Option Span)
    (event : EmotionalContent.Statement → Option Span) (r : Reading)
    (missing : resolve (alg.stateProcess (alg.verbRoot r.root)) = none) :
    interpret alg resolve event r = none := by
  simp [interpret, Meaning.evaluate, missing]

def nominalChecks : Bool := Id.run do
  let mut found := 0
  for v in Morphology.verbs do
    let n := Morphology.attach v Morphology.stateProcessSuffix
    if Morphology.nouns.contains n then
      if (root? n).isSome then return false
    else
      if root? n != some v then return false
      found := found + 1
      for k in [Link.during, Link.after] do
        for tail in [["и","ки"],["о","ли","роки","лу"],["э","ру","ло"]] do
          let some s := EmotionalContent.parse tail | return false
          if parse (k.word :: n :: "," :: tail) != some ⟨k,v,s⟩ then return false
          if (parse (k.word :: n :: "," :: tail.tail)).isSome then return false
  return found == 29

example : nominalChecks = true := by native_decide

example : root? "вури" = some "ву" ∧ root? "вус" = none ∧
    root? "вуриам" = none ∧ root? "мири" = none ∧
    (parse ["оту","вури",",","и","ки","лу"]).isSome ∧
    (parse ["луа","вури",",","о","мит","ло"]).isSome ∧
    parse ["оту","вури",",","ки","лу"] = none ∧
    parse ["оту","вури","и","ки"] = none ∧
    parse ["оту","и","ву",",","и","ки"] = none := by native_decide

end Laiu.EventTime
