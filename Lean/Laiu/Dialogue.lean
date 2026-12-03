import Laiu.Restriction

namespace Laiu.Dialogue

open Syntax

inductive Clause where
  | movement (phrase : Syntax.Phrase)
  | transfer (reading : Restriction.Reading)
  deriving DecidableEq, Repr

def Clause.render : Clause → List String
  | .movement phrase => Syntax.render phrase
  | .transfer reading => (Restriction.render reading).getD []

def Clause.parse (words : List String) : Option Clause :=
  ((Syntax.parse (Pronouns.normalize words)).map .movement).orElse fun _ =>
    (Restriction.parse words).map .transfer

def Clause.time : Clause → Time
  | .movement phrase => phrase.time
  | .transfer reading => reading.event.time

def Clause.negative : Clause → Bool
  | .movement phrase => phrase.negative
  | .transfer reading => reading.event.negative

def Clause.withTimeAndPolarity (clause : Clause) (time : Time) (negative : Bool) : Clause :=
  match clause with
  | .movement phrase => .movement { phrase with time, negative }
  | .transfer reading => .transfer { reading with event := { reading.event with time, negative } }

end Laiu.Dialogue
