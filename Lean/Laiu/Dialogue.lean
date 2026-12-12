import Laiu.Binding
import Laiu.Quantifiers
import Laiu.Restriction

namespace Laiu.Dialogue

open Syntax

inductive Clause where
  | movement (phrase : Syntax.Phrase)
  | transfer (reading : Restriction.Reading)
  | quantified (reading : Quantifiers.Clause)
  deriving DecidableEq, Repr

def Clause.render : Clause → List String
  | .movement phrase => Syntax.render phrase
  | .transfer reading => (Restriction.render reading).getD []
  | .quantified reading => reading.render reading.markPatientForSpeech

def Clause.parseCandidates (words : List String) (first : Quantifiers.ArgumentRead) : List Clause :=
  (Syntax.parse (Pronouns.normalize words)).toList.map .movement ++
    (Restriction.parse words).toList.map .transfer ++
    ((Quantifiers.parseAfterArgument first).toList.filter fun c =>
      match c.agent, c.patient with
      | .named a, .named b => Binding.independent a b
      | _, _ => true).map .quantified

def Clause.parse (words : List String) : Option Clause := do
  let first ← Quantifiers.readArgument words
  match Clause.parseCandidates words first with
  | [clause] => some clause
  | _ => none

theorem Clause.parse_reads_argument {words : List String} {clause : Clause}
    (accepted : Clause.parse words = some clause) : ∃ first, Quantifiers.readArgument words = some first := by
  cases read : Quantifiers.readArgument words with
  | none => simp [Clause.parse, read] at accepted
  | some first => exact ⟨first, rfl⟩

theorem Clause.parse_returns_one_candidate {words : List String} {clause : Clause}
    (accepted : Clause.parse words = some clause) :
    ∃ first, Quantifiers.readArgument words = some first ∧
      Clause.parseCandidates words first = [clause] := by
  obtain ⟨first, read⟩ := Clause.parse_reads_argument accepted
  refine ⟨first, read, ?_⟩
  cases candidates : Clause.parseCandidates words first with
  | nil => simp [Clause.parse, read, candidates] at accepted
  | cons candidate tail =>
    cases tail with
    | nil =>
      simp [Clause.parse, read, candidates] at accepted
      cases accepted
      rfl
    | cons next rest => simp [Clause.parse, read, candidates] at accepted

def Clause.time : Clause → Time
  | .movement phrase => phrase.time
  | .transfer reading => reading.event.time
  | .quantified reading => reading.predicate.time

def Clause.negative : Clause → Bool
  | .movement phrase => phrase.negative
  | .transfer reading => reading.event.negative
  | .quantified reading => reading.predicate.negative

def Clause.verb : Clause → String
  | .movement phrase => phrase.travel.word
  | .transfer reading => reading.event.action.word
  | .quantified reading => reading.predicate.verb.word

def Clause.withTimeAndPolarity (clause : Clause) (time : Time) (negative : Bool) : Clause :=
  match clause with
  | .movement phrase => .movement { phrase with time, negative }
  | .transfer reading => .transfer { reading with event := { reading.event with time, negative } }
  | .quantified reading => .quantified { reading with predicate := { reading.predicate with time, negative } }

end Laiu.Dialogue
