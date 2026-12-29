import Laiu.ShortReply

/-! A fresh answer affirms one property and applies it to a second noun.
    Each noun keeps its own copy of the adjective. This prevents a bare
    noun pair from being heard as an omitted possessive link. -/
namespace Laiu.PairedQuality

open WarmTurns (Words History)
open EmotionalReplies (Turn)

structure Pair where
  first : String
  second : String
  quality : String
  deriving DecidableEq, Repr

def Pair.question (p : Pair) : Words := [p.first,"ри",p.quality,"эм"]

def Pair.short (p : Pair) : Words :=
  ["ла",".",p.first,p.quality,p.second,p.quality]

def Pair.full (p : Pair) : Words :=
  ["ла",".",p.first,"ри",p.quality,"на",p.second,"ри",p.quality]

theorem saving (p : Pair) :
    WarmTurns.beats p.short + 3 = WarmTurns.beats p.full := by
  have a : Phonology.vowelBeats "ри" = 1 := by decide
  have b : Phonology.vowelBeats "на" = 1 := by decide
  simp [Pair.short, Pair.full, WarmTurns.beats, a,b]
  <;> omega

/-- Independently read the two affirmative clauses of the full reply. -/
def parseFull : Words → Option Pair
  | ["ла",".",x,"ри",p,"на",y,"ри",q] =>
    if x ≠ y ∧ p = q then some ⟨x,y,p⟩ else none
  | _ => none

def parseShort : Words → Option Pair
  | ["ла",".",x,p,y,q] =>
    if x ≠ y ∧ p = q then some ⟨x,y,p⟩ else none
  | _ => none

/-- Use the active noun, plural and adjective inventories. The opening
    pause is obligatory and is not an implicit sound between nouns. -/
def clear (lex : ShortReply.Sight) (plurals : Std.HashSet String) (p : Pair) : Bool :=
  let noun := fun x => lex.topics.nouns.contains x || plurals.contains x
  let pool := lex.topics.occupied
  let words := "ла" :: p.short.drop 2
  noun p.first && noun p.second && lex.qualities.contains p.quality &&
    p.first.toList.head? != some 'а' &&
    !pool.contains (Phonology.withoutSoundLength ("ла" ++ p.first)) &&
    ActionPair.seam pool p.first p.quality &&
    ActionPair.seam pool p.quality p.second &&
    ActionPair.seam pool p.second p.quality &&
    !pool.contains (Phonology.withoutSoundLength (String.join words)) &&
    (Phonology.unwantedResemblance words).isNone

def read (lex : ShortReply.Sight) (plurals : Std.HashSet String)
    (previous : History) (now : Turn) (spoken : Words) : Option Pair := do
  let question ← WarmTurns.single previous now
  let p ← parseShort spoken
  if question = p.question ∧ clear lex plurals p = true then some p else none

theorem restored {lex plurals previous now spoken p}
    (h : read lex plurals previous now spoken = some p) :
    WarmTurns.single previous now = some p.question ∧ clear lex plurals p = true ∧
    spoken = p.short ∧ p.first ≠ p.second ∧ parseFull p.full = some p ∧
    WarmTurns.beats spoken + 3 = WarmTurns.beats p.full := by
  obtain ⟨q, hq, ok⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pair, hp, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i valid
    cases ok
    refine ⟨valid.1 ▸ hq, valid.2, ?_⟩
    have saved := saving p
    unfold parseShort at hp
    split at hp
    · split at hp
      · rename_i good
        obtain ⟨ne,rfl⟩ := good
        cases hp
        exact ⟨rfl,ne,by simp [Pair.full, parseFull, ne],saved⟩
      · contradiction
    · contradiction
  · contradiction

/-- The asserted property holds separately for each subject. The answer
    does not force the two subjects to form one collective referent. -/
theorem meaning {lex plurals previous now spoken p}
    (h : read lex plurals previous now spoken = some p)
    (holds : String → String → Prop) :
    (∃ q, parseFull p.full = some q ∧ holds q.quality q.first ∧ holds q.quality q.second) ↔
      holds p.quality p.first ∧ holds p.quality p.second := by
  rw [(restored h).2.2.2.2.1]
  simp

end Laiu.PairedQuality
