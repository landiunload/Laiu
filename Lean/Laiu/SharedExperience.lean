import Laiu.TopicReturn
import Laiu.PolarityAnswers

/-! A shared episode belongs to its two participants. The caller supplies
    the records they have in common, normalized names and exact topic words.
    A failed record still competes. The order of the records only supplies
    their numbers, never a preference for a more recent episode. -/
namespace Laiu.SharedExperience

open Syntax

abbrev Episode := TopicReturn.Turn
abbrev History := List Episode

def candidate (s l topic : String) (e : Episode) : Bool :=
  s != "" && l != "" && s != l &&
    ((e.speaker == s && e.listener == l) || (e.speaker == l && e.listener == s)) &&
    (topic == "" || e.topics.contains topic)

/-- Every offset occurs at most once, even if a word occurs twice. -/
def positions (h : History) (s l topic : String) : List Nat :=
  (List.range h.length).filter fun i => h[i]?.any (candidate s l topic)

def signed (i : Nat) (e : Episode) (s : String) : Int :=
  if e.speaker = s then Int.ofNat (i + 1) else -Int.ofNat (i + 1)

/-- Zero requires clarification. A negative number indicates a change
    of perspective, not negation of the episode. -/
def resolve (h : History) (s l topic : String) : Int :=
  match positions h s l topic with
  | [i] => match h[i]? with
    | some e => if e.ok then signed i e s else 0
    | none => 0
  | _ => 0

variable {h : History} {s l topic : String} {i j : Nat} {e u : Episode} {k : Int}

theorem eligible : candidate s l topic e = true ↔
    s ≠ "" ∧ l ≠ "" ∧ s ≠ l ∧
    ((e.speaker = s ∧ e.listener = l) ∨ (e.speaker = l ∧ e.listener = s)) ∧
    (topic = "" ∨ topic ∈ e.topics) := by
  simp [candidate, and_assoc]

theorem mem_positions : i ∈ positions h s l topic ↔
    ∃ e, h[i]? = some e ∧ candidate s l topic e = true := by
  simp only [positions, List.mem_filter, List.mem_range, Option.any_eq_true]
  exact ⟨And.right, fun hit => ⟨by
    obtain ⟨_, found, _⟩ := hit
    exact (List.getElem?_eq_some_iff.mp found).choose, hit⟩⟩

/-- Uniqueness concerns records, regardless of whether they were understood. -/
def Sole (h : History) (s l topic : String) (i : Nat) (e : Episode) : Prop :=
  h[i]? = some e ∧ candidate s l topic e = true ∧ e.ok = true ∧
    ∀ j u, h[j]? = some u → candidate s l topic u = true → j = i

theorem choose (sole : Sole h s l topic i e) : resolve h s l topic = signed i e s := by
  obtain ⟨found, fits, ok, unique⟩ := sole
  have hit := mem_positions.mpr ⟨e, found, fits⟩
  have only (n) (hn : n ∈ positions h s l topic) : n = i := by
    obtain ⟨v, atN, matchN⟩ := mem_positions.mp hn
    exact unique n v atN matchN
  have distinct : (positions h s l topic).Nodup := List.nodup_range.sublist List.filter_sublist
  cases eq : positions h s l topic with
  | nil => simp [eq] at hit
  | cons n rest =>
    have same := only n (by simp [eq])
    subst n
    rw [eq] at distinct
    have empty : rest = [] := List.eq_nil_iff_forall_not_mem.mpr fun m hm => by
      have same := only m (by simp [eq, hm])
      subst m
      exact (List.nodup_cons.mp distinct).1 hm
    simp [resolve, eq, empty, found, ok]

/-- Necessary and sufficient conditions for any nonzero signed result. -/
theorem exact_source (nz : k ≠ 0) : resolve h s l topic = k ↔
    ∃ i e, Sole h s l topic i e ∧ k = signed i e s := by
  constructor
  · intro chosen
    unfold resolve at chosen
    split at chosen
    · rename_i i eq
      obtain ⟨v, found, fits⟩ := mem_positions.mp (show i ∈ positions h s l topic by simp [eq])
      simp [found] at chosen
      split at chosen
      · rename_i ok
        refine ⟨i, v, ⟨found, fits, ok, ?_⟩, chosen.symm⟩
        intro j u atJ matchJ
        simpa [eq] using mem_positions.mpr ⟨u, atJ, matchJ⟩
      · exact False.elim (nz chosen.symm)
    · exact False.elim (nz chosen.symm)
  · rintro ⟨i, e, sole, rfl⟩
    exact choose sole

theorem clarification : resolve h s l topic = 0 ↔ ¬ ∃ i e, Sole h s l topic i e := by
  constructor
  · rintro zero ⟨i, e, sole⟩
    rw [choose sole, signed] at zero
    split at zero <;> simp at zero <;> omega
  · intro missing
    by_cases zero : resolve h s l topic = 0
    · exact zero
    obtain ⟨i, e, sole, _⟩ := (exact_source zero).mp rfl
    exact False.elim (missing ⟨i, e, sole⟩)

theorem blocked (found : h[i]? = some e) (fits : candidate s l topic e = true)
    (failed : e.ok = false) : resolve h s l topic = 0 := by
  apply clarification.mpr
  rintro ⟨j, v, other, _, ok, unique⟩
  have same := unique i e found fits
  subst j
  cases Option.some.inj (found.symm.trans other)
  simp [failed] at ok

theorem ambiguous (first : h[i]? = some e) (second : h[j]? = some u)
    (left : candidate s l topic e = true) (right : candidate s l topic u = true)
    (different : i ≠ j) : resolve h s l topic = 0 := by
  apply clarification.mpr
  rintro ⟨_, _, _, _, _, unique⟩
  exact different ((unique i e first left).trans (unique j u second right).symm)

theorem invalid_pair (bad : s = "" ∨ l = "" ∨ s = l) : resolve h s l topic = 0 := by
  apply clarification.mpr
  rintro ⟨_, _, _, fits, _, _⟩
  obtain ⟨a, b, ne, _⟩ := eligible.mp fits
  exact bad.elim a (fun rest => rest.elim b ne)

/-- Even a failed record of another pair or topic leaves the result intact. -/
theorem unrelated (miss : candidate s l topic e = false) :
    resolve (h ++ [e]) s l topic = resolve h s l topic := by
  have same : positions (h ++ [e]) s l topic = positions h s l topic := by
    simp [positions, List.range_succ, List.filter_append, miss]
    apply List.filter_congr
    intro n hn
    rw [List.getElem?_append_left (List.mem_range.mp hn)]
  unfold resolve
  rw [same]
  split
  · rename_i i eq
    obtain ⟨_, found, _⟩ := mem_positions.mp (show i ∈ positions h s l topic by simp [eq])
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose]
  · rfl

theorem exchange_candidates : positions h s l topic = positions h l s topic := by
  apply List.filter_congr
  intro i _
  cases h[i]? with
  | none => rfl
  | some v =>
    rw [Option.any_some, Option.any_some, Bool.eq_iff_iff, eligible, eligible]
    constructor <;> rintro ⟨a, b, ne, pair, word⟩ <;> exact ⟨b, a, ne.symm, pair.symm, word⟩

/-- Reversing the pair preserves all refusals and the chosen topic.
    Only the sign, used to bind pronouns, changes. -/
theorem exchange : resolve h l s topic = -resolve h s l topic := by
  unfold resolve
  rw [exchange_candidates (s := l)]
  split
  · rename_i i eq
    obtain ⟨v, found, fits⟩ := mem_positions.mp (show i ∈ positions h s l topic by simp [eq])
    obtain ⟨_, _, ne, pair, _⟩ := eligible.mp fits
    rcases pair with ⟨origin, _⟩ | ⟨origin, _⟩ <;>
      cases ok : v.ok <;> simp [found, ok, signed, origin, ne, ne.symm]
  · simp

/-- Reuse the dialogue perspective rule on the three participant words.
    No other referent is supplied by the mere fact of shared experience. -/
def retell (k : Int) (word : String) : Option String := do
  if k = 0 then none else
    let p ← readPerson word
    match p with
    | .speaker | .listener | .inclusive =>
      let person ← if k < 0 then PolarityAnswers.replyPerson p else some p
      return person.word
    | _ => none

/-- Bind the pronouns to the people in the actual record selected by the
    absolute index. Inclusive «ила» keeps both people in either direction. -/
theorem binding (nz : k ≠ 0) (chosen : resolve h s l topic = k) :
    ∃ e, h[k.natAbs - 1]? = some e ∧ e.ok = true ∧ (topic = "" ∨ topic ∈ e.topics) ∧
      retell k "ила" = some "ила" ∧
      ((e.speaker = s ∧ e.listener = l ∧ 0 < k ∧
        retell k "и" = some "и" ∧ retell k "а" = some "а") ∨
       (e.speaker = l ∧ e.listener = s ∧ k < 0 ∧
        retell k "и" = some "а" ∧ retell k "а" = some "и")) := by
  obtain ⟨i, v, ⟨found, fits, ok, _⟩, rfl⟩ := (exact_source nz).mp chosen
  obtain ⟨_, _, ne, pair, word⟩ := eligible.mp fits
  refine ⟨v, ?_, ok, word, ?_⟩
  · unfold signed
    split <;> exact found
  · rcases pair with ⟨origin, dest⟩ | ⟨origin, dest⟩ <;>
      simp [signed, origin, dest, ne, ne.symm, retell, readPerson, PolarityAnswers.replyPerson,
        Person.word] <;> omega

theorem no_binding (missing : resolve h s l topic = 0) (word : String) :
    retell (resolve h s l topic) word = none := by simp [missing, retell]

example :
    let walk : Episode := ⟨"Мия", "Лия", true, ["тив", "тив"]⟩
    let other : Episode := ⟨"Лия", "Мия", true, ["там"]⟩
    let failed := {other with ok := false}
    resolve [walk, other] "Мия" "Лия" "" = 0 ∧
    resolve [walk, other] "Мия" "Лия" "тив" = 1 ∧
    resolve [walk, other] "Мия" "Лия" "там" = -2 ∧
    resolve [walk, failed, other] "Лия" "Мия" "там" = 0 ∧
    resolve [walk, failed, other] "Лия" "Мия" "тив" = -1 := by decide

end Laiu.SharedExperience
