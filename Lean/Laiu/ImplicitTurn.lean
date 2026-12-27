import Laiu.TopicReturn

/-! Recovering an earlier unanswered question from a marked spatial role,
    a time expression or a repetition count.
    The input is one chronological scene with normalized speaker labels.
    The parser supplies each role occurrence, including repetitions, and
    the one-based number of any earlier question answered by a turn.
    History offsets inside the proofs are zero-based. -/
namespace Laiu.ImplicitTurn

structure Turn where
  speaker : String
  listener : String
  ok : Bool
  slots : List String
  answerTo : Nat

abbrev Scene := List Turn

def supported (slot : String) : Bool :=
  ["place", "goal", "source", "when", "times"].contains slot

def answers (s l : String) (i : Nat) (reply : Turn) : Bool :=
  reply.ok && reply.speaker == s && reply.listener == l && reply.answerTo == i + 1

/-- An answer addresses the entire turn. Nothing before that turn, from a
    different partner or with an unsuccessful reading can close it. -/
def closed (h : Scene) (s l : String) (i : Nat) : Bool :=
  (h.drop (i + 1)).any (answers s l i)

variable {h : Scene} {s l slot : String} {i j : Nat} {t u : Turn}

theorem exact_closed : closed h s l i = true ↔
    ∃ j reply, i < j ∧ h[j]? = some reply ∧ reply.ok = true ∧
      reply.speaker = s ∧ reply.listener = l ∧ reply.answerTo = i + 1 := by
  simp only [closed, answers, List.any_eq_true, List.mem_iff_getElem?, List.getElem?_drop,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨r, ⟨k, found⟩, ⟨⟨ok, origin⟩, dest⟩, target⟩
    exact ⟨i + 1 + k, r, by omega, found, ok, origin, dest, target⟩
  · rintro ⟨k, r, later, found, ok, origin, dest, target⟩
    exact ⟨r, ⟨k - (i + 1), by rwa [Nat.add_sub_of_le later]⟩, ⟨⟨ok, origin⟩, dest⟩, target⟩

/-- Appending an unrelated or failed attempt leaves the previous status
    intact. An already closed turn cannot be reopened by another reply. -/
theorem append_status (earlier : i < h.length) :
    closed (h ++ [u]) s l i = (closed h s l i || answers s l i u) := by
  simp [closed, List.drop_append_of_le_length (show i + 1 ≤ h.length from earlier)]

/-- Keep turn numbers intact. Remove closed turns from contention, but
    retain a failed or repeated role as a competing, unusable candidate.
    This permits reusing the proved single-turn selection rule. -/
private def project (h : Scene) (s l slot : String) (i : Nat) (t : Turn) : TopicReturn.Turn :=
  { speaker := t.speaker, listener := t.listener
    topics := if closed h s l i then [] else t.slots
    ok := t.ok && t.slots.count slot == 1 }

def resolve (h : Scene) (s l slot : String) : Nat :=
  if supported slot then
    TopicReturn.resolve (h.mapIdx (project h s l slot)) s l (.topic slot)
  else 0

/-- Count a matching question even when it cannot supply a valid answer. -/
def Pending (h : Scene) (s l slot : String) (i : Nat) (t : Turn) : Prop :=
  h[i]? = some t ∧ s ≠ "" ∧ l ≠ "" ∧ s ≠ l ∧ t.speaker = l ∧ t.listener = s ∧
    slot ∈ t.slots ∧ closed h s l i = false

private theorem matching (valid : supported slot = true) (atTurn : h[i]? = some t) :
    TopicReturn.matchesAt s l (.topic slot) i (project h s l slot i t) = true ↔
      Pending h s l slot i t := by
  have word : slot ≠ "" := by
    rintro rfl
    simp [supported] at valid
  cases done : closed h s l i <;>
    simp [Pending, TopicReturn.matchesAt, project, atTurn, done, word, and_assoc]

private theorem at_index (atTurn : h[i]? = some t) :
    (h.mapIdx (project h s l slot))[i]? = some (project h s l slot i t) := by
  simp [List.getElem?_mapIdx, atTurn]

/-- Exactly one unclosed occurrence, in the reverse direction, with a
    successful reading. The last condition ranges over failed turns too. -/
theorem exact_choice : resolve h s l slot = i + 1 ↔
    supported slot = true ∧
    (∃ t, Pending h s l slot i t ∧ t.ok = true ∧ t.slots.count slot = 1) ∧
    ∀ j u, Pending h s l slot j u → j = i := by
  by_cases valid : supported slot = true
  · rw [resolve, ite_eq_left valid, TopicReturn.exact_recall]
    constructor
    · rintro ⟨⟨r, found, fits, ok⟩, unique⟩
      rw [List.getElem?_mapIdx] at found
      obtain ⟨v, atTurn, rfl⟩ := Option.map_eq_some_iff.mp found
      refine ⟨valid, ⟨v, (matching valid atTurn).mp fits, by simpa [project] using ok⟩, ?_⟩
      intro k w pending
      exact unique k _ (at_index pending.1) ((matching valid pending.1).mpr pending)
    · rintro ⟨_, ⟨v, pending, ok, count⟩, unique⟩
      refine ⟨⟨_, at_index pending.1, (matching valid pending.1).mpr pending,
        by simp [project, ok, count]⟩, ?_⟩
      intro k w found fits
      rw [List.getElem?_mapIdx] at found
      obtain ⟨u, atTurn, rfl⟩ := Option.map_eq_some_iff.mp found
      exact unique k u ((matching valid atTurn).mp fits)
  · simp [resolve, valid]

theorem unsupported (missing : supported slot = false) : resolve h s l slot = 0 := by
  simp [resolve, missing]

theorem ambiguous (first : Pending h s l slot i t) (second : Pending h s l slot j u)
    (different : i ≠ j) : resolve h s l slot = 0 := by
  cases chosen : resolve h s l slot with
  | zero => rfl
  | succ n =>
    have unique := (exact_choice.mp chosen).2.2
    exact False.elim (different ((unique i t first).trans (unique j u second).symm))

theorem blocked (pending : Pending h s l slot i t)
    (bad : t.ok = false ∨ 1 < t.slots.count slot) : resolve h s l slot = 0 := by
  cases chosen : resolve h s l slot with
  | zero => rfl
  | succ n =>
    obtain ⟨_, ⟨v, found, ok, count⟩, unique⟩ := exact_choice.mp chosen
    have same := unique i t pending
    subst n
    have eq := Option.some.inj (pending.1.symm.trans found.1)
    subst v
    simp [ok, count] at bad

theorem no_reuse (done : closed h s l i = true) : resolve h s l slot ≠ i + 1 := by
  intro chosen
  obtain ⟨_, ⟨v, pending, _⟩, _⟩ := exact_choice.mp chosen
  simp [Pending, done] at pending

end Laiu.ImplicitTurn
