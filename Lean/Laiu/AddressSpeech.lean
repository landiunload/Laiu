import Laiu.Phonology

namespace Laiu.AddressSpeech

open Morphology Phonology

/-- Only the address is varied. No pause, stress or word boundary survives. -/
def address (short : Bool) (noun : String) : String :=
  if short then affectionateForm noun else "мэли" ++ noun

def profile (short : Bool) (noun tail : String) : String :=
  withoutSoundLength (address short noun ++ tail)

private def signature (noun : String) := (withoutSoundLength (affectionateForm noun)).toList

set_option maxHeartbeats 2000000 in
private theorem prefix_check :
    (nouns.all fun a => nouns.all fun b =>
      !(signature a).isPrefixOf (signature b) || a == b) = true := by decide

private theorem prefix_unique {a b : String} (ha : a ∈ nouns) (hb : b ∈ nouns)
    (h : signature a <+: signature b) : a = b := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp prefix_check a ha) b hb
  simpa [List.isPrefixOf_iff_prefix.mpr h] using check

private theorem shorter_prefix {x y z : List Char} (hx : x <+: z) (hy : y <+: z)
    (le : x.length ≤ y.length) : x <+: y := by
  apply List.prefix_iff_eq_take.mpr
  conv => rhs; rw [List.prefix_iff_eq_take.mp hy, List.take_take, Nat.min_eq_left le]
  exact List.prefix_iff_eq_take.mp hx

/-- The continuations need not be the same, or even grammatical. The utterance
    must start at the nickname. Nothing is proved about recovering the tail. -/
theorem nickname_identifiable {a b : String} (ha : a ∈ nouns) (hb : b ∈ nouns)
    (left right : String) (same : profile true a left = profile true b right) : a = b := by
  have x : signature a <+: (profile true a left).toList := sound_prefix _ _
  have y : signature b <+: (profile true b right).toList := sound_prefix _ _
  rw [same] at x
  rcases Nat.le_total (signature a).length (signature b).length with le | le
  · exact prefix_unique ha hb (shorter_prefix x y le)
  · exact (prefix_unique hb ha (shorter_prefix y x le)).symm

/-- Exhaustive search over unordered pairs. -/
def pairs : List (String × String) :=
  nouns.zipIdx.flatMap fun (noun, i) => (nouns.drop (i + 1)).map (noun, ·)

def collisions (tail : String) : List (String × String) :=
  pairs.filter fun (a, b) => profile false a tail == profile false b tail

theorem collisions_depend_on_onset (c : Char) (rest : String) :
    collisions (String.singleton c ++ rest) = collisions (String.singleton c) := by
  unfold collisions
  apply congrArg (fun test => pairs.filter test)
  funext pair
  apply Bool.eq_iff_iff.mpr
  simp only [profile, ← String.append_assoc, beq_iff_eq, same_continuation_iff]

example (tail : String) : profile false "ар" ("и" ++ tail) = profile false "ари" ("и" ++ tail) := by
  change profile false "ар" (String.singleton 'и' ++ tail) = profile false "ари" (String.singleton 'и' ++ tail)
  unfold profile
  rw [← String.append_assoc, ← String.append_assoc, same_continuation_iff]
  decide

/-- Stress test. Collapse each run, optionally erase one remaining segment,
    then collapse any new runs created by the erasure. -/
def heard (sound : String) : List String :=
  let xs := sound.toList
  sound :: (List.range xs.length).map fun i =>
    withoutSoundLength (String.ofList (xs.eraseIdx i))

def samples (short : Bool) (tail : String) : List (String × List String) :=
  nouns.map fun n => (n, heard (profile short n tail))

def overlaps (xs ys : List String) : Bool := xs.any ys.contains

def conflicts (short : Bool) (tail : String) : List (String × String) :=
  let rows := samples short tail
  rows.zipIdx.flatMap fun ((a, xs), i) =>
    (rows.drop (i + 1)).filterMap fun (b, ys) =>
      if overlaps xs ys then some (a, b) else none

/-- Return every compatible root, including rivals of an exact match. -/
def candidates (short : Bool) (tail observation : String) : List String :=
  (samples short tail).filterMap fun (root, xs) =>
    if xs.contains observation then some root else none

theorem candidates_complete (short : Bool) (tail observation root : String) :
    root ∈ candidates short tail observation ↔
      root ∈ nouns ∧ observation ∈ heard (profile short root tail) := by
  simp only [candidates, samples, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, h⟩
    split at h
    · simp_all
    · contradiction
  · rintro ⟨hn, h⟩
    exact ⟨_, ⟨root, hn, rfl⟩, by simp [h]⟩

end Laiu.AddressSpeech
