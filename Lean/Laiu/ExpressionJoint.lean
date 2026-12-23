import Laiu.Expression

/-! EXPR-01 · time belongs to the assertion, including when heard in isolation. -/
namespace Laiu.Expression
open EmotionalContent
open EventTime (Span)

abbrev Timing := Statement → Option Span

/-- The extra vowel pair is an alternative under test, never a zero marker. -/
def readTogether : Words → Option Joint
  | "лэлэ" :: rest => if Frames.balances rest then readPair rest else none
  | p :: "лэлэ" :: rest => readShort (p :: "лэ" :: rest)
  | xs => readShort xs

def during (t : Nat) (a : Span) := a.start ≤ t ∧ t < a.stop

theorem common_instant (a b : Span) :
    EventTime.relates .during a b ↔ ∃ t, during t a ∧ during t b := by
  have ha := a.nonempty
  have hb := b.nonempty
  simp only [EventTime.relates, during]
  constructor
  · intro h
    exact ⟨max a.start b.start, by omega⟩
  · rintro ⟨_, _, _⟩
    omega

/-- The sentence claims overlap of the two attitudes. The shared target
    is evaluated intensionally. Its event need not occur at either time. -/
def Joint.meaning {W : Type} (j : Joint) (m : Model W) (w : W) (span : Timing) :
    Option Prop := do
  let a ← span j.expand.1
  let b ← span j.expand.2
  return both m w j.expand ∧ EventTime.relates .during a b

def interpretTogether {W : Type} (m : Model W) (w : W) (span : Timing) (xs : Words) :=
  (readTogether xs).bind fun j => j.meaning m w span

theorem heard {W : Type} (m : Model W) (w : W) {span : Timing} {xs : Words}
    {j : Joint} {a b : Span} (read : readTogether xs = some j)
    (first : span j.expand.1 = some a) (second : span j.expand.2 = some b) :
    interpretTogether m w span xs =
      some (j.expand.1.meaning m w ∧ j.expand.2.meaning m w ∧
        ∃ t, during t a ∧ during t b) := by
  simp [interpretTogether, read, Joint.meaning, first, second, both, common_instant, and_assoc]

theorem unknown_time {W : Type} (m : Model W) (w : W) (xs : Words) :
    interpretTogether m w (fun _ => none) xs = none := by
  unfold interpretTogether
  cases readTogether xs <;> simp [Joint.meaning]

theorem disjoint {W : Type} (m : Model W) (w : W) {span : Timing} {xs : Words}
    {j : Joint} {a b : Span} (read : readTogether xs = some j)
    (first : span j.expand.1 = some a) (second : span j.expand.2 = some b)
    (separate : a.stop ≤ b.start ∨ b.stop ≤ a.start) :
    interpretTogether m w span xs = some False := by
  have h : ¬EventTime.relates .during a b := by
    unfold EventTime.relates
    omega
  simp [interpretTogether, read, Joint.meaning, first, second, h]

theorem same_claim {W : Type} (m : Model W) (w : W) (span : Timing)
    {full : Words} {j : Joint} (balanced : Frames.balances full) (read : readPair full = some j)
    (ok : eligible j.first j.second) (child : parse j.child.render = some j.child) :
    interpretTogether m w span ("лэлэ" :: full) = interpretTogether m w span j.short := by
  have short : readTogether j.short = some j := by
    rw [← roundtrip j ok child]
    have h : j.who.word ≠ "лэлэ" := by cases j.who <;> decide
    simp [readTogether, Joint.short, h]
  unfold interpretTogether
  rw [short]
  simp [readTogether, balanced, read]

private def spoken := ["и","лэ","мэу","на","нэм","тэ","а","роки","лу","эт"]
private def explicitPair := ["лэлэ","и","мэу","лэ","тэ","а","роки","лу","эт","на",
  "и","нэм","лэ","тэ","а","роки","лу","эт"]

/-- In both attitudes the entire intension is the listener's future return. -/
theorem return_reading {W : Type} (m : Model W) (w : W) (span : Timing) :
    interpretTogether m w span spoken =
      (parse ["а","роки","лу"]).bind (fun target => do
        let hope := Statement.content (head .speaker .hope) target
        let fear := Statement.content (head .speaker .fear) target
        let a ← span hope
        let b ← span fear
        return (hope.meaning m w ∧ fear.meaning m w) ∧ EventTime.relates .during a b) := by
  rfl

theorem return_requires_overlap {W : Type} (m : Model W) (w : W) :
    interpretTogether m w
      (fun s => if s.render == ["и","мэу","лэ","тэ","а","роки","лу","эт"]
        then some ⟨0,2,by decide⟩ else some ⟨2,3,by decide⟩) spoken = some False := by
  rw [return_reading]
  have eq : ∀ p : Prop, (p ∧ (2 < 2 ∧ 0 < 3)) = False := by simp
  change some (_ ∧ (2 < 2 ∧ 0 < 3)) = some False
  rw [eq]

example : (readTogether spoken).isSome ∧ readTogether explicitPair = readTogether spoken ∧
    readTogether (spoken.set 1 "лэлэ") = readTogether spoken ∧
    readTogether (spoken.eraseIdx 1) = none ∧ readTogether explicitPair.tail = none ∧
    readTogether explicitPair.dropLast = none ∧
    readTogether (spoken.set 4 "мэу") = none := by native_decide

end Laiu.Expression
