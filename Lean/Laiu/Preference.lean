import Laiu.Directives
import Laiu.Pronouns

namespace Laiu.Preference

open Directives

/-- A complete action already analysed in the speaker's frame of reference. -/
structure Action where
  first : String
  rest : List String
  deriving DecidableEq, Repr

def Action.words (action : Action) : List String := action.first :: action.rest

def short (address : Addressee) : List String := ["им", address.person.clearWord, "ми"]

def full (address : Addressee) (action : Action) : List String :=
  short address ++ ["тэ"] ++ action.words ++ ["эт"]

def parse (reference : Option Action) : List String → Option (Addressee × Action)
  | ["им", listener, "ми"] => do
    let address ← readAddressee (Pronouns.normalizeWord listener)
    let action ← reference
    return (address, action)
  | "им" :: listener :: "ми" :: "тэ" :: first :: rest => do
    let address ← readAddressee (Pronouns.normalizeWord listener)
    if rest.getLast? == some "эт" then
      return (address, ⟨first, rest.dropLast⟩)
    else none
  | _ => none

def compact (reference : Option Action) (address : Addressee) (wanted : Action) : List String :=
  if reference = some wanted then short address else full address wanted

private theorem read_clear_addressee (address : Addressee) :
    readAddressee (Pronouns.normalizeWord address.person.clearWord) = some address := by
  cases address <;> decide

theorem parse_short (reference : Option Action) (address : Addressee) :
    parse reference (short address) = reference.map fun action => (address, action) := by
  cases reference <;> simp [short, parse, read_clear_addressee]

theorem parse_full (reference : Option Action) (address : Addressee) (action : Action) :
    parse reference (full address action) = some (address, action) := by
  simp [full, short, Action.words, parse, read_clear_addressee]

theorem compact_preserves_preference (reference : Option Action) (address : Addressee)
    (wanted : Action) : parse reference (compact reference address wanted) = some (address, wanted) := by
  by_cases same : reference = some wanted
  · simp [compact, same, parse_short]
  · simp [compact, same, parse_full]

theorem cannot_shorten_to_a_different_action (reference : Option Action) (address : Addressee)
    (wanted : Action) (different : reference ≠ some wanted) :
    parse reference (short address) ≠ some (address, wanted) := by
  cases reference <;> simp_all [parse_short]

theorem words_saved (address : Addressee) (action : Action) :
    (short address).length + action.words.length + 2 = (full address action).length := by
  simp [full, short]
  omega

example : parse (some ⟨"ила", ["ки", "лу"]⟩) ["им", "авэ", "ми"] =
    some (.polite, ⟨"ила", ["ки", "лу"]⟩) := by decide

end Laiu.Preference
