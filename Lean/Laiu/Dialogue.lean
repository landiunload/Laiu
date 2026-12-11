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

def Clause.parse (words : List String) : Option Clause := do
  let first ← Quantifiers.readArgument words
  (Syntax.parse (Pronouns.normalize words)).map .movement <|>
    (Restriction.parse words).map .transfer <|>
    (Quantifiers.parseAfterArgument first).map .quantified

theorem Clause.parse_reads_argument {words : List String} {clause : Clause}
    (accepted : Clause.parse words = some clause) : ∃ first, Quantifiers.readArgument words = some first := by
  obtain ⟨first, read, _⟩ := Option.bind_eq_some_iff.mp accepted
  exact ⟨first, read⟩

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
