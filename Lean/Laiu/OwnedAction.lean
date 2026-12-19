import Laiu.Binding

/-! Canonical active action with one overt possessor of a direct object.
    Both arguments may refer to a contextually fixed individual or group. -/
namespace Laiu.OwnedAction

open Syntax Morphology

inductive Referent where
  | pronoun (person : Person)
  | noun (name : NounForm)
  deriving DecidableEq, Repr

def subject (w : String) : Option Referent :=
  (readPerson (Pronouns.normalizeWord w)).map Referent.pronoun <|>
    (readNounForm w).map Referent.noun

def Referent.word : Referent → String
  | .pronoun p => p.clearWord
  | .noun n => n.word

def Referent.possessive : Referent → List String
  | .pronoun p => [clearPossessiveForm p]
  | .noun n => ["си", n.word]

def readHolder (ws : List String) : Option Referent := do
  if let some p := Possessives.parse ws then return .pronoun p
  let ["си",w] := ws | none
  return .noun (← readNounForm w)

structure Reading where
  actor : Referent
  predicate : Voice.Predicate
  item : NounForm
  owner : Referent
  deriving DecidableEq, Repr

def Reading.render (r : Reading) : List String :=
  r.actor.word :: Voice.predicateWords r.predicate false ++ [r.item.word] ++ r.owner.possessive

/-- Return the unconsumed owner segment. No passive, second object or
    free-standing possession group is a predicate in this fragment. -/
def splitAction (words : List String) :
    Option (Referent × Voice.Predicate × NounForm × List String) := do
  let who :: rest := words | none
  let actor ← subject who
  let (false,p,tail) ← Voice.readPredicate rest | none
  let (_,w :: holder) := takeFlag Voice.patientMarker tail | none
  return (actor,p,← readNounForm w,holder)

def parse (words : List String) : Option Reading := do
  if words.length < 4 then none
  let (actor,p,item,holder) ← splitAction words
  return ⟨actor,p,item,← readHolder holder⟩

theorem read_personal_holder (p : Person) :
    readHolder (Referent.pronoun p).possessive = some (.pronoun p) ∧
    readHolder (Possessives.renderFull p) = some (.pronoun p) ∧
    readHolder (Possessives.renderShort p) = some (.pronoun p) := by
  cases p <;> decide

end Laiu.OwnedAction
