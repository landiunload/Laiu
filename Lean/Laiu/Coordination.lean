import Laiu.PredicateContext
import Laiu.Pronouns

namespace Laiu.Coordination

open Logic (Connector)
open Syntax

/-- At least two movement clauses linked at one level by the same connector. -/
structure Chain where
  first : Phrase
  second : Phrase
  rest : List Phrase
  deriving DecidableEq, Repr

def Chain.phrases (chain : Chain) : List Phrase :=
  chain.first :: chain.second :: chain.rest

theorem Chain.phrases_length_at_least_two (chain : Chain) :
    2 ≤ chain.phrases.length := by
  simp [Chain.phrases]

def renderFull (connector : Connector) (chain : Chain) : List String :=
  [connector.word].intercalate (chain.phrases.map Syntax.render)

private def parseFull (connector : Connector) (words : List String) : Option Chain := do
  let first :: second :: rest := words.splitOn connector.word | none
  return ⟨← Syntax.parse first, ← Syntax.parse second, ← rest.mapM Syntax.parse⟩

private def parseRest (previous : Phrase) : List (List String) → Option (List Phrase)
  | [] => some []
  | words :: rest => do
    let clause ← PredicateContext.parseBare previous words
    return clause :: (← parseRest clause rest)

private def parseShared (connector : Connector) : List String → Option Chain
  | subject :: "тэ" :: words => do
    if words.getLast? != some "эт" then none else
      let first :: next :: rest := words.dropLast.splitOn connector.word | none
      let clause ← Syntax.parse (subject :: first)
      let clauses ← parseRest clause (next :: rest)
      let second :: rest := clauses | none
      return ⟨clause, second, rest⟩
  | _ => none

private def readIndependent (previous : Person) : List (List String) → Option (List Phrase)
  | [] => some []
  | words :: rest => do
    let clause ← Syntax.parse (← Pronouns.restoreSubject previous words)
    return clause :: (← readIndependent clause.person rest)

private def parseIndependent (connector : Connector) (words : List String) : Option Chain := do
  let first :: second :: rest := words.splitOn connector.word | none
  let initial ← Syntax.parse (Pronouns.normalize first)
  let next :: more ← readIndependent initial.person (second :: rest) | none
  return ⟨initial, next, more⟩

def parse (connector : Connector) (words : List String) : Option Chain :=
  parseFull connector words <|> parseShared connector words <|> parseIndependent connector words

private def independentRest (previous : Person) : List Phrase → List (List String)
  | [] => []
  | clause :: rest =>
    Pronouns.shareSubject previous clause.person (Syntax.render clause) ::
      independentRest clause.person rest

def renderIndependent (connector : Connector) (chain : Chain) : List String :=
  [connector.word].intercalate (Syntax.render chain.first ::
    independentRest chain.first.person (chain.second :: chain.rest))

private def renderRest (connector : Connector) (previous : Phrase) : List Phrase → List (List String)
  | [] => []
  | clause :: rest =>
    PredicateContext.choose (PredicateContext.parseBare previous) [connector.word] previous clause ::
      renderRest connector clause rest

def renderShared (connector : Connector) (chain : Chain) : List String :=
  let actions := (Syntax.render chain.first).tail ::
    renderRest connector chain.first (chain.second :: chain.rest)
  [chain.first.person.word, "тэ"] ++ [connector.word].intercalate actions ++ ["эт"]

private theorem separator_absent (connector : Connector) (clause : Phrase) :
    connector.word ∉ Syntax.render clause := by
  have person : connector.word ≠ clause.person.word := by cases connector <;> cases clause.person <;> decide
  have travel : connector.word ≠ clause.travel.word := by cases connector <;> cases clause.travel <;> decide
  have time : connector.word ∉ clause.time.words := by cases connector <;> cases clause.time <;> decide
  have phase : connector.word ∉ clause.phase.words := by cases connector <;> cases clause.phase <;> decide
  have spatial : connector.word ∉ Syntax.spatialWords clause.spatial := by
    cases clause.spatial with
    | none => simp [Syntax.spatialWords]
    | some pair =>
      rcases pair with ⟨relation, place⟩
      cases connector <;> cases relation <;> cases place <;> decide
  have notNegative : connector.word ≠ "ли" := by cases connector <;> decide
  have notResult : connector.word ≠ "ка" := by cases connector <;> decide
  cases clause.negative <;> cases clause.result <;> simp [Syntax.render, *]

private theorem parse_full_round_trip (connector : Connector) (chain : Chain) :
    parseFull connector (renderFull connector chain) = some chain := by
  rcases chain with ⟨first, second, rest⟩
  have noSeparator : ∀ segment ∈ (first :: second :: rest).map Syntax.render, connector.word ∉ segment := by
    intro segment membership
    obtain ⟨clause, _, rfl⟩ := List.mem_map.mp membership
    exact separator_absent connector clause
  have readFullRest (clauses : List Phrase) :
      (clauses.map Syntax.render).mapM Syntax.parse = some clauses := by
    induction clauses with
    | nil => rfl
    | cons clause rest ih => simp [Syntax.parse_render, ih]
  unfold parseFull renderFull Chain.phrases
  rw [List.splitOn_intercalate connector.word noSeparator (by simp)]
  simp [Syntax.parse_render, readFullRest]

theorem parse_renderFull (connector : Connector) (chain : Chain) :
    parse connector (renderFull connector chain) = some chain := by
  simp [parse, parse_full_round_trip]

def syllables (words : List String) : Nat := (words.map Phonology.syllableCount).sum

/-- Only use a shorter surface after decoding the same tree. Count identical
    vowel and consonant boundaries separately, including the connector. -/
private def improves (connector : Connector) (chain : Chain) (before after : List String) : Prop :=
  let v := fun ws => (Phonology.sharedVowelBoundaries ws).length
  let k := fun ws => (Phonology.sharedConsonantBoundaries ws).length
  parse connector after = some chain ∧ after.length ≤ before.length ∧
    syllables after ≤ syllables before ∧ v after ≤ v before ∧ k after ≤ k before ∧
    (after.length < before.length ∨ syllables after < syllables before ∨
      v after < v before ∨ k after < k before)

private instance (op : Connector) (c : Chain) (a b : List String) : Decidable (improves op c a b) := by
  unfold improves
  infer_instance

private def choose (op : Connector) (c : Chain) (a b : List String) :=
  if improves op c a b then b else a

private def safe (op : Connector) (c : Chain) (ws : List String) : Prop :=
  parse op ws = some c ∧ ws.length ≤ (renderFull op c).length ∧
    syllables ws ≤ syllables (renderFull op c)

private theorem choose_safe (op : Connector) (c : Chain) (a b : List String)
    (h : safe op c a) : safe op c (choose op c a b) := by
  unfold choose
  split
  · have hb : improves op c a b := by assumption
    exact ⟨hb.1, Nat.le_trans hb.2.1 h.2.1, Nat.le_trans hb.2.2.1 h.2.2⟩
  · exact h

def compact (connector : Connector) (chain : Chain) : List String :=
  let grouped := choose connector chain (renderFull connector chain) (renderShared connector chain)
  choose connector chain grouped (renderIndependent connector chain)

private theorem compact_safe (op : Connector) (c : Chain) : safe op c (compact op c) :=
  choose_safe _ _ _ _ (choose_safe _ _ _ _ ⟨parse_renderFull op c, Nat.le_refl _, Nat.le_refl _⟩)

theorem parse_compact (connector : Connector) (chain : Chain) :
    parse connector (compact connector chain) = some chain :=
  (compact_safe connector chain).1

theorem compact_no_longer (connector : Connector) (chain : Chain) :
    (compact connector chain).length ≤ (renderFull connector chain).length :=
  (compact_safe connector chain).2.1

theorem compact_no_more_syllables (op : Connector) (c : Chain) :
    syllables (compact op c) ≤ syllables (renderFull op c) :=
  (compact_safe op c).2.2

theorem compact_preserves_truth (connector : Connector) (truth : Phrase → Bool) (chain : Chain) :
    (parse connector (compact connector chain)).map
      (fun decoded => connector.eval (decoded.phrases.map truth)) =
    some (connector.eval (chain.phrases.map truth)) := by
  rw [parse_compact]
  rfl

example : parse .all ["а", "тэ", "ки", "лу", "на", "роки", "эт"] = some ⟨
    ⟨.listener, false, .neutral, .go, .future, false, none⟩,
    ⟨.listener, false, .neutral, .returnTo, .future, false, none⟩,
    []⟩ ∧
    parse .all ["а", "ки", "лу", "на", "а", "роки", "лу"] = some ⟨
    ⟨.listener, false, .neutral, .go, .future, false, none⟩,
    ⟨.listener, false, .neutral, .returnTo, .future, false, none⟩,
    []⟩ := by decide
example : parse .all ["и", "тэ", "ки", "ло", "на", "роки", "лу", "на", "ру", "эт"] = some ⟨
    ⟨.speaker, false, .neutral, .go, .past, false, none⟩,
    ⟨.speaker, false, .neutral, .returnTo, .future, false, none⟩,
    [⟨.speaker, false, .neutral, .move, .future, false, none⟩]⟩ ∧
    parse .all ["и", "ки", "ло", "на", "и", "роки", "лу", "на", "и", "ру", "лу"] = some ⟨
    ⟨.speaker, false, .neutral, .go, .past, false, none⟩,
    ⟨.speaker, false, .neutral, .returnTo, .future, false, none⟩,
    [⟨.speaker, false, .neutral, .move, .future, false, none⟩]⟩ := by decide
example : parse .all ["а", "ки"] = none := by decide
example : parse .any ["а", "тэ", "ки", "лу", "эу", "о", "роки", "эт"] = none := by decide
example : parse .one ["а", "тэ", "ки", "лу", "эла", "роки", "на", "ру", "эт"] = none := by decide
example : parse .all ["а", "тэ", "ки", "лу", "на", "роки"] = none := by decide
-- A missing frame never licenses inherited time.
example : parseShared .all ["а", "ки", "лу", "на", "роки"] = none := by decide
example : (parse .all ["а", "ки", "лу", "на", "роки"]).map (·.second.time.resolved) =
    some .present := by decide
example : parse .all ["а", "тэ", "ки", "лу", "эт"] = none := by decide
example : Phonology.withoutSoundLength "акилунаароки" = Phonology.withoutSoundLength "акилунароки" := by decide

end Laiu.Coordination
