/-! Addressed conversation. Names are the explicit, distinct labels of the
    participants. Routing is separate from the grammar of a question or answer.
    The parser supplies the success bit only after trying the indicated source. -/
namespace Laiu.ConversationRoute

inductive Turn where
  | addressed (speaker listener : String) (understood : Bool)
  | broadcast (speaker : String)
  deriving DecidableEq, Repr

/-- Most recent first. Every turn counts, including failed readings. -/
abbrev History := List Turn

def touches (a b : String) : Turn → Bool
  | .addressed x y _ => x == a || x == b || y == a || y == b
  | .broadcast x => x == a || x == b

/-- Scan only up to the nearest turn involving either participant. A failed
    reading blocks both participants, even when the previous pair was valid. -/
def source (a b : String) : History → Option Nat
  | [] => none
  | t :: earlier =>
    if touches a b t then
      if a ≠ b ∧ t = .addressed b a true then some (earlier.length + 1) else none
    else source a b earlier

/-- An independent description of every legal dependency. -/
inductive Licensed (a b : String) : History → Nat → Prop where
  | reverse {past : History} (different : a ≠ b) :
      Licensed a b (.addressed b a true :: past) (past.length + 1)
  | skip {t past n} (unrelated : touches a b t = false) (prior : Licensed a b past n) :
      Licensed a b (t :: past) n

theorem exact_source {a b : String} {past : History} {n : Nat} :
    source a b past = some n ↔ Licensed a b past n := by
  constructor
  · intro h
    induction past with
    | nil => simp [source] at h
    | cons t earlier ih =>
      cases hit : touches a b t with
      | false => exact .skip hit (ih (by simpa [source, hit] using h))
      | true =>
        by_cases ok : a ≠ b ∧ t = .addressed b a true
        · obtain ⟨different, rfl⟩ := ok
          have size : earlier.length + 1 = n := by simpa [source, hit, different] using h
          subst n
          exact .reverse different
        · simp [source, hit, ok] at h
  · intro h
    induction h with
    | reverse different => simp [source, touches, different]
    | skip unrelated _ ih => simp [source, unrelated, ih]

theorem unique_source {a b : String} {past : History} {i j : Nat}
    (hi : Licensed a b past i) (hj : Licensed a b past j) : i = j :=
  Option.some.inj ((exact_source.mpr hi).symm.trans (exact_source.mpr hj))

theorem prior_turn {a b : String} {past : History} {n : Nat}
    (chosen : source a b past = some n) : 0 < n ∧ n ≤ past.length := by
  have allowed := exact_source.mp chosen
  clear chosen
  induction allowed with
  | reverse _ => exact ⟨Nat.zero_lt_succ _, Nat.le_refl _⟩
  | skip _ _ ih => exact ⟨ih.1, Nat.le_succ_of_le ih.2⟩

theorem independent {a b : String} (past extra : History)
    (separate : ∀ t ∈ extra, touches a b t = false) :
    source a b (extra ++ past) = source a b past := by
  induction extra with
  | nil => rfl
  | cons t more ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at separate
    simp [source, separate.1, ih separate.2]

theorem interrupted {a b : String} {t : Turn} (past : History)
    (affected : touches a b t = true) (other : t ≠ .addressed b a true) :
    source a b (t :: past) = none := by
  simp [source, affected, other]

theorem no_self (a : String) (past : History) : source a a past = none := by
  induction past with
  | nil => rfl
  | cons _ _ ih => simp [source, ih]

theorem broadcast (a b : String) (past : History) :
    source a b (.broadcast a :: past) = none ∧
    source a b (.broadcast b :: past) = none := by
  simp [source, touches]

/-- Repeating one's turn replaces the pending source without answering oneself. -/
theorem replace {a b : String} (different : a ≠ b) (past : History) :
    source a b (.addressed a b true :: past) = none ∧
    source b a (.addressed a b true :: past) = some (past.length + 1) := by
  simp [source, touches, different, Ne.symm different]

theorem failure (a b : String) (past : History) :
    source a b (.addressed b a false :: past) = none := by
  simp [source, touches]

def Turn.previous (past : History) : Turn → Option Nat
  | .addressed a b _ => source a b past
  | .broadcast _ => none

/-- A line can have multiple sentences but contributes just one turn.
    A quotation is read separately from its enclosing line. -/
inductive Text where
  | empty
  | line (t : Turn)
  | paragraph
  | quote (body : Text)
  | seq (first rest : Text)

/-- Return the final history and source numbers in reading order. An enclosing
    line precedes the turns inside its quotations in this traversal. -/
def read : Text → History → History × List (Option Nat)
  | .empty, past => (past, [])
  | .line t, past => (t :: past, [t.previous past])
  | .paragraph, _ => ([], [])
  | .quote body, past => (past, (read body []).2)
  | .seq first rest, past =>
    let (here, before) := read first past
    let (next, after) := read rest here
    (next, before ++ after)

theorem scene_reset (past : History) (rest : Text) :
    read (.seq .paragraph rest) past = read rest [] := by
  simp [read]

/-- Neither a preceding question nor a quoted one can cross the boundary.
    The entire continuation (including any nested quotes) has the same
    history and source numbers as if the quote body had been absent. -/
theorem quote_isolated (past : History) (body rest : Text) :
    read (.seq (.quote body) rest) past =
      ((read rest past).1, (read body []).2 ++ (read rest past).2) := by
  simp [read]

end Laiu.ConversationRoute
