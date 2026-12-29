import Laiu.ActionPair
import Laiu.Binding

/-! Two affirmative predicates share a single reciprocal marker. Neither
    the subject nor the time of the second predicate is inferred from a
    neighbouring turn. A full stop or exclamation is checked at the surface. -/
namespace Laiu.MutualActions

open Syntax
abbrev Words := List String

structure Pair where
  first : Voice.Predicate
  second : Voice.Predicate
  deriving DecidableEq, Repr

def Pair.short (p : Pair) : Words :=
  ["ила"] ++ Voice.predicateWords p.first false ++ Voice.predicateWords p.second false ++ ["наа"]

def Pair.full (p : Pair) : Words :=
  ["ила"] ++ Voice.predicateWords p.first false ++ ["наа","на"] ++
  Voice.predicateWords p.second false ++ ["наа"]

def beats (words : Words) := (words.map Phonology.vowelBeats).sum

theorem savings (p : Pair) :
    beats p.short + 3 = beats p.full ∧
    Coordination.syllables p.short + 2 = Coordination.syllables p.full := by
  have a : Phonology.vowelBeats "наа" = 2 := by decide
  have b : Phonology.vowelBeats "на" = 1 := by decide
  have c : Phonology.syllableCount "наа" = 1 := by decide
  have d : Phonology.syllableCount "на" = 1 := by decide
  simp [Pair.short, Pair.full, beats, Coordination.syllables, a,b,c,d]
  <;> omega

private def plain (p : Voice.Predicate) : Bool :=
  [.see, .hear, .listen, .love].contains p.verb && !p.negative &&
    p.phase == .neutral && !p.result && p.spatial.isNone

private def parseShort (words : Words) : Option Pair := do
  let "ила" :: tail := words | none
  let (false, a, rest) ← Voice.readPredicate tail | none
  let (false, b, ["наа"]) ← Voice.readPredicate rest | none
  guard (plain a && plain b && a.verb != b.verb)
  return ⟨a,b⟩

/-- Independently parse both full clauses. Only the second subject has
    already been factored out. Two separate inclusive pronouns by themselves
    do not establish that the groups have identical membership. -/
def parseFull (words : Words) : Option Pair := do
  let [left,right] := words.splitOn "на" | none
  let ⟨.inclusive,a,.eachOther⟩ ← Binding.parse left | none
  let ⟨.inclusive,b,.eachOther⟩ ← Binding.parse ("ила" :: right) | none
  return ⟨a,b⟩

-- «лэ мил» can sound like «лэм ил» even in a reader with only the core vocabulary.
private def joins : Words → Bool
  | x :: y :: rest => ActionPair.seam (ShortJoin.occupied.insert "лэм") x y && joins (y :: rest)
  | _ => true

def read (words : Words) : Option Pair :=
  match parseShort words with
  | none => none
  | some p =>
    if p.short = words ∧ joins words = true ∧ Phonology.unwantedResemblance words = none ∧
       ActionPair.read words = none ∧ parseFull p.full = some p then some p
    else none

theorem restored {words : Words} {p : Pair} (h : read words = some p) :
    p.short = words ∧ ActionPair.read words = none ∧ parseFull p.full = some p ∧
    beats words + 3 = beats p.full := by
  unfold read at h
  split at h
  · contradiction
  · split at h
    · rename_i ok
      cases h
      obtain ⟨original,_,_,motion,back⟩ := ok
      exact ⟨original,motion,back,by rw [← original]; exact (savings _).1⟩
    · contradiction

/-- For a known pair the interpretation has all four directed statements.
    The predicates include their individual tenses, even if only one is marked. -/
theorem mutual_pair {α : Type} {x y : α} (distinct : x ≠ y)
    (facts : Voice.Predicate → α → α → Prop) {words : Words} {p : Pair}
    (h : read words = some p) :
    (∃ q, parseFull p.full = some q ∧
      Binding.relates .eachOther (fun z => z = x ∨ z = y) (facts q.first) ∧
      Binding.relates .eachOther (fun z => z = x ∨ z = y) (facts q.second)) ↔
    (facts p.first x y ∧ facts p.first y x) ∧ (facts p.second x y ∧ facts p.second y x) := by
  rw [(restored h).2.2.1]
  simp [Binding.reciprocal_pair distinct]

end Laiu.MutualActions
