import Laiu.ActionPair
import Laiu.MorphemeSemantics

namespace Laiu.FinalManner
open MorphemeSemantics
abbrev Words := List String

structure Reading where
  motion : Syntax.Phrase
  base : String
  deriving DecidableEq, Repr

/-- Only simple, affirmative travel clauses with a clear subject. -/
def motion (words : Words) : Option Syntax.Phrase := do
  let p :: tail := words | none
  let who ← Syntax.readClearPerson p
  let a ← Syntax.parse (who.word :: tail)
  guard (!a.negative && a.phase == .neutral && !a.result && a.spatial.isNone &&
    (Syntax.render a).tail == tail)
  return a

def form (a : String) := Morphology.attach a Morphology.mannerSuffix

/-- A preposition can lose its first vowel against the preceding
    vowel and its last consonant against a noun (ки нар / ки ин ар). -/
def hiddenPlace (stock : Std.HashSet String) (left a : String) : Bool := Id.run do
  let heard := Phonology.withoutSoundLength (left ++ a)
  for prep in ["куа","ин","эн"] do
    let start := Phonology.withoutSoundLength (left ++ prep)
    if heard.startsWith start then
      let tail := (heard.drop start.length).toString
      if stock.contains tail then return true
      let overlap := (heard.drop (start.length - 1)).toString
      if overlap != a && stock.contains overlap then return true
  return false

/-- The suffix can surface as zero only in a closed manner position.
    Check competing roots and adverbs even when the lexicon grows. -/
def clear (stock : Std.HashSet String) (adjs : Words) (left a : String) : Bool :=
  adjs.contains a && !adjs.any (fun b => form b == a) &&
  !Morphology.verbs.contains a && (Morphology.nounAnalyses a).isEmpty &&
  Phonology.syllableCount (form a) == Phonology.syllableCount a + 1 &&
  ActionPair.seam stock left a && !hiddenPlace stock left a &&
  (Phonology.unwantedResemblance [left,a]).isNone

def parse (closed : Bool) (ws : Words) : Option Reading := do
  let w ← ws.getLast?
  let v ← motion ws.dropLast
  let left ← ws.dropLast.getLast?
  let [base] := Morphology.adjectives.filter fun a =>
    form a == w || (closed && w == a && clear ShortJoin.occupied Morphology.adjectives left a)
    | none
  return ⟨v,base⟩

def expand (ws : Words) : Words := ws.dropLast ++ [form (ws.getLast?.getD "")]

def compact (closed : Bool) (ws : Words) : Words := Id.run do
  let some r := parse false ws | return ws
  let short := ws.dropLast ++ [r.base]
  if closed && expand short == ws && parse true short == some r then return short
  return ws

def manner (r : Reading) : Option (Meaning .adverb) := do
  let some (_,⟨.adverb,adv⟩) := deriveFromRoot r.base .manner | none
  return adv

theorem restore {closed : Bool} {ws : Words} (ok : compact closed ws ≠ ws) :
    closed = true ∧ expand (compact closed ws) = ws ∧
    ∃ r, parse false ws = some r ∧ parse true (compact closed ws) = some r := by
  cases h : parse false ws with
  | none => simp [compact,h] at ok
  | some r =>
    let short := ws.dropLast ++ [r.base]
    by_cases valid : closed = true ∧ expand short = ws ∧ parse true short = some r
    · have eq : compact closed ws = short := by
        unfold short at *
        simp [compact,h,valid.1,valid.2.1,valid.2.2]
      rw [eq]
      exact ⟨valid.1,valid.2.1,r,rfl,valid.2.2⟩
    · unfold short at valid
      simp [compact,h,and_assoc,valid] at ok

/-- This covers an arbitrary interpretation of the action and its manner.
    The latter is obtained through the adjective's productive operator. -/
def denotes (alg : Algebra) (act : Syntax.Phrase → alg.denotation .adverb → Prop)
    (r : Reading) : Option Prop :=
  (manner r).map fun adv => act r.motion (adv.evaluate alg)

theorem meaning {closed : Bool} {ws : Words} (ok : compact closed ws ≠ ws)
    (alg : Algebra) (act : Syntax.Phrase → alg.denotation .adverb → Prop)
    {p : Prop} (known : (parse false ws).bind (denotes alg act) = some p) :
    (parse true (compact closed ws)).bind (denotes alg act) = some p := by
  obtain ⟨_,_,r,long,short⟩ := restore ok
  rwa [short,← long]

example : compact true ["и","ки","лику"] = ["и","ки","лик"] ∧
    (parse true ["и","ки","лик"]).bind manner =
      some (.mannerFromAdjective (.adjectiveRoot "лик")) ∧
    compact false ["и","ки","лику"] = ["и","ки","лику"] ∧
    compact true ["и","ки","виу"] = ["и","ки","виу"] ∧
    compact true ["и","ки","нару"] = ["и","ки","нару"] ∧
    Phonology.withoutSoundLength "киинар" = Phonology.withoutSoundLength "кинар" ∧
    parse true ["и","ки","лик","ир"] = none ∧ parse true ["и","ри","лик"] = none ∧
    parse true ["и","ли","ки","лик"] = none ∧ parse true ["и","ки","тив"] = none ∧
    parse true ["и","ки","лик","эм"] = none := by native_decide
end Laiu.FinalManner
