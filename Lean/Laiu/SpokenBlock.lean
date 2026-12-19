import Laiu.NumberWords
import Laiu.Phonology

/-! A speech experiment, separate from the canonical numeral parser.
    A single decimal block is spoken with no pauses between its fields.
    The input has no duration or word boundaries, but keeps sound quality. -/
namespace Laiu.SpokenBlock

open NumberWords Phonology

def endings := ["", "м", "н", "р", "рэ", "л", "лэ"]
def digit (d : Nat) := Morphology.digits[d]?.getD ""
def suffixOf (rank : Nat) := endings[rank]?.getD ""
def token (f : Field) := digit f.2 ++ suffixOf f.1

def words (n : Nat) :=
  if n < Numbers.radix then
    if n == 0 then ["нэ"] else (blockFields n).map token
  else []

def heard (n : Nat) := withoutSoundLength (String.join (words n))

/-- The nonzero digit words begin with one of these five sounds. -/
def start (c : Char) := ['к','а','и','о','у'].contains c

def valid (ds : List Field) : Prop :=
  (∀ f ∈ ds, f.1 < width ∧ f.2 < 9) ∧ ds.Pairwise (fun a b => b.1 < a.1)

theorem encoded (n : Nat) : valid (blockFields n) :=
  ⟨fun _ h => block_bounds h, block_decreases n⟩

private theorem next {f : Field} {fs : List Field} (h : valid (f :: fs)) : valid fs :=
  ⟨fun x hx => h.1 x (by simp [hx]), (List.pairwise_cons.mp h.2).2⟩

def raw (fs : List Field) := String.join (fs.map token)

private theorem raw_cons (f : Field) (fs : List Field) :
    raw (f :: fs) = token f ++ raw fs := by simp [raw]

private def fieldOK (f : Field) : Bool :=
  let s := token f
  s.toList.head?.any start &&
    (f.1 == 0 || !s.toList.getLast?.any start) &&
    withoutSoundLength s == s &&
    vowelBeats s ≤ vowelBeats (canonicalField f) &&
    s.length ≤ (canonicalField f).length

set_option maxHeartbeats 1500000 in
private theorem fields_ok : (List.range width).all (fun r =>
    (List.range 9).all (fun d => fieldOK (r,d))) = true := by decide

private theorem field_ok {f : Field} (h : f.1 < width ∧ f.2 < 9) : fieldOK f = true :=
  List.all_eq_true.mp (List.all_eq_true.mp fields_ok _ (List.mem_range.mpr h.1))
    _ (List.mem_range.mpr h.2)

theorem token_cost {f : Field} (h : f.1 < width ∧ f.2 < 9) :
    vowelBeats (token f) ≤ vowelBeats (canonicalField f) ∧
    (token f).length ≤ (canonicalField f).length := by
  have ok := field_ok h
  simp [fieldOK] at ok
  exact ⟨ok.1.2,ok.2⟩

private theorem begins {f : Field} {fs : List Field} (h : valid (f :: fs)) :
    (raw (f :: fs)).toList.head?.any start = true := by
  have ok := field_ok (h.1 f (by simp))
  simp only [fieldOK, Bool.and_eq_true] at ok
  have starts := ok.1.1.1.1
  rw [raw_cons, String.toList_append, List.head?_append]
  cases e : (token f).toList.head? <;> simp [e] at starts ⊢
  exact starts

theorem no_mergers (fs : List Field) (h : valid fs) :
    withoutSoundLength (raw fs) = raw fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have ok := field_ok (h.1 f (by simp))
    simp only [fieldOK, Bool.and_eq_true, beq_iff_eq] at ok
    have alone := ok.1.1.2
    rw [raw_cons]
    cases fs with
    | nil => simpa [raw] using alone
    | cons g gs =>
      apply join_unchanged alone (ih (next h))
      have smaller : g.1 < f.1 := (List.pairwise_cons.mp h.2).1 g (by simp)
      have positive : f.1 ≠ 0 := by omega
      have ends := ok.1.1.1.2
      intro same
      rw [same, begins (next h)] at ends
      simp [positive] at ends

private def wordLength (cs : List Char) := if cs.head? == some 'к' then 4 else 3

private def takeDigit (cs : List Char) : Nat × List Char :=
  let n := wordLength cs
  (Morphology.digits.idxOf (String.ofList (cs.take n)), cs.drop n)

private def takeRank : List Char → Nat × List Char
  | 'м' :: rest => (1,rest)
  | 'н' :: rest => (2,rest)
  | 'р' :: 'э' :: rest => (4,rest)
  | 'р' :: rest => (3,rest)
  | 'л' :: 'э' :: rest => (6,rest)
  | 'л' :: rest => (5,rest)
  | rest => (0,rest)

private def takeField (cs : List Char) : Field × List Char :=
  let (d, afterDigit) := takeDigit cs
  let (r, rest) := takeRank afterDigit
  ((r,d),rest)

private theorem take_digit (d : Nat) (h : d < 9) (rest : List Char) :
    takeDigit ((digit d).toList ++ rest) = (d,rest) := by
  have each : (List.range 9).all (fun i =>
      (digit i).toList.head?.isSome && wordLength (digit i).toList == (digit i).toList.length &&
      Morphology.digits.idxOf (digit i) == i) = true := by decide
  have ok := List.all_eq_true.mp each d (List.mem_range.mpr h)
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  have len : wordLength ((digit d).toList ++ rest) = (digit d).toList.length := by
    rw [← ok.1.2]
    have first := ok.1.1
    unfold wordLength
    rw [List.head?_append]
    cases e : (digit d).toList.head? <;> simp [e] at first ⊢
  simp [takeDigit, len, ok.2]

private theorem take_rank (r : Nat) (h : r < width) (rest : List Char)
    (startOK : rest = [] ∨ rest.head?.any start = true) :
    takeRank ((suffixOf r).toList ++ rest) = (r,rest) := by
  have casesRank : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by
    unfold width at h
    omega
  cases rest with
  | nil => rcases casesRank with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | cons c tail =>
    simp [start] at startOK
    rcases startOK with rfl | rfl | rfl | rfl | rfl <;>
      rcases casesRank with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem take_field {f : Field} {fs : List Field} (h : valid (f :: fs)) :
    takeField (raw (f :: fs)).toList = (f,(raw fs).toList) := by
  have limits := h.1 f (by simp)
  have tail : (raw fs).toList = [] ∨ (raw fs).toList.head?.any start = true := by
    cases fs with
    | nil => exact .inl rfl
    | cons => exact .inr (begins (next h))
  rw [raw_cons, token, String.toList_append, String.toList_append, List.append_assoc]
  simp only [takeField, take_digit f.2 limits.2, take_rank f.1 limits.1 _ tail]

/-- Each recursive step consumes a digit and the following suffix.
    The input length bounds the loop even for malformed input. -/
private def recover : Nat → List Char → List Field
  | 0, _ => []
  | _+1, [] => []
  | k+1, c :: cs =>
    let (f, tail) := takeField (c :: cs)
    f :: recover k tail

private theorem recover_raw (fs : List Field) (h : valid fs) (fuel : Nat)
    (bound : (raw fs).toList.length ≤ fuel) : recover fuel (raw fs).toList = fs := by
  induction fs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons f fs ih =>
    have step := take_field h
    have starts := begins h
    have emptyImpossible : (token f).toList ≠ [] := by
      have ok := field_ok (h.1 f (by simp))
      intro zero
      simp [fieldOK, zero] at ok
    rw [raw_cons, String.toList_append, List.length_append] at bound
    have positive : 0 < (token f).toList.length := List.length_pos_iff.mpr emptyImpossible
    cases fuel with
    | zero => omega
    | succ k =>
      cases eq : (raw (f :: fs)).toList with
      | nil => simp [eq] at starts
      | cons c cs =>
        rw [eq] at step
        simp only [recover, step, ih (next h) k (by omega)]

def read (s : String) : Option Nat := do
  let n := if s == "нэ" then 0 else blockValue (recover s.toList.length s.toList)
  if n < Numbers.radix && heard n == s then some n else none

/-- Zero has its own token. The rank order is validated by re-encoding,
    not by assuming every sequence of decoded fields is legitimate. -/
theorem read_heard (n : Nat) (bound : n < Numbers.radix) : read (heard n) = some n := by
  by_cases zero : n = 0
  · subst n
    decide
  · have audible : heard n = raw (blockFields n) := by
      simpa [heard, words, bound, zero, raw] using no_mergers (blockFields n) (encoded n)
    have nonzero : raw (blockFields n) ≠ "нэ" := by
      cases fs : blockFields n with
      | nil => decide
      | cons f tail =>
        have h := encoded n
        rw [fs] at h
        have first := begins h
        intro eq
        rw [eq] at first
        exact (by decide : ¬ ("нэ".toList.head?.any start = true)) first
    unfold read
    rw [audible, recover_raw _ (encoded n) _ (Nat.le_refl _), block_value n bound]
    simp [bound, audible, nonzero]

theorem heard_injective {m n : Nat} (hm : m < Numbers.radix) (hn : n < Numbers.radix)
    (eq : heard m = heard n) : m = n :=
  Option.some.inj ((read_heard m hm).symm.trans ((congrArg read eq).trans (read_heard n hn)))

theorem read_valid {s : String} {n : Nat} (h : read s = some n) :
    n < Numbers.radix ∧ heard n = s := by
  unfold read at h
  dsimp only at h
  generalize (if s == "нэ" then 0 else blockValue (recover s.toList.length s.toList)) = k at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    simpa using ok
  · contradiction

private theorem cost_map (fs : List Field) (h : valid fs) (cost : String → Nat)
    (le : ∀ f : Field, f.1 < width ∧ f.2 < 9 → cost (token f) ≤ cost (canonicalField f)) :
    ((fs.map token).map cost).sum ≤ ((fs.map canonicalField).map cost).sum := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le f (h.1 f (by simp))) (ih (next h))

theorem cost_bound (n : Nat) (h : n < Numbers.radix) :
    ((words n).map vowelBeats).sum ≤ ((spell n).map vowelBeats).sum ∧
    ((words n).map String.length).sum ≤ ((spell n).map String.length).sum ∧
    (words n).length = (spell n).length := by
  rw [canonical_block n h]
  by_cases zero : n = 0
  · subst n
    decide
  · simp only [words, h, ite_true, beq_iff_eq, zero, ite_false, List.length_map]
    exact ⟨cost_map _ (encoded n) _ (fun _ b => (token_cost b).1),
      cost_map _ (encoded n) _ (fun _ b => (token_cost b).2), trivial⟩

example : withoutSoundLength (String.join (spell 17)) =
    withoutSoundLength (String.join (spell 107)) := by
  rw [canonical_block 17 (by decide), canonical_block 107 (by decide)]
  decide
example : withoutSoundLength (String.join (spell 1001)) =
    withoutSoundLength (String.join (spell 1009)) := by
  rw [canonical_block 1001 (by decide), canonical_block 1009 (by decide)]
  decide
example : words 10000000 = [] ∧ read "" = none := by decide
example : read "катимики" = some 17 ∧ read "катиники" = some 107 ∧
    read "катикам" = none ∧ read "катимкатим" = none := by decide

end Laiu.SpokenBlock
