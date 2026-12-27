import Laiu.TopicReturn

/-! A query identifies one unanswered clause, even if a turn contains
    several questions. Participant labels are normalized by the caller.
    Use the original chronological scene, with an empty slot for every
    non-question. Internally list offsets start at zero. Public references
    start at one in both coordinates, and (0,0) requires clarification. -/
namespace Laiu.ImplicitClause

abbrev Reference := Nat × Nat

structure Turn where
  speaker : String
  listener : String
  ok : Bool
  slots : List String
  answers : List Reference

abbrev Scene := List Turn

def closes (s l : String) (i j : Nat) (reply : Turn) : Bool :=
  reply.ok && reply.speaker == s && reply.listener == l &&
    reply.answers.contains (i + 1, j + 1)

def closed (h : Scene) (s l : String) (i j : Nat) : Bool :=
  (h.drop (i + 1)).any (closes s l i j)

variable {h : Scene} {s l slot : String} {i j k m : Nat} {t u : Turn}

theorem exact_closed : closed h s l i j = true ↔
    ∃ k reply, i < k ∧ h[k]? = some reply ∧ reply.ok = true ∧
      reply.speaker = s ∧ reply.listener = l ∧ (i + 1, j + 1) ∈ reply.answers := by
  simp only [closed, closes, List.any_eq_true, List.mem_iff_getElem?, List.getElem?_drop,
    Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨r, ⟨n, found⟩, ⟨⟨ok, origin⟩, dest⟩, answer⟩
    exact ⟨i + 1 + n, r, by omega, found, ok, origin, dest, answer⟩
  · rintro ⟨n, r, later, found, ok, origin, dest, answer⟩
    exact ⟨r, ⟨n - (i + 1), by rwa [Nat.add_sub_of_le later]⟩, ⟨⟨ok, origin⟩, dest⟩, answer⟩

/-- Answering any number of other clauses leaves this one unchanged. -/
theorem independent (earlier : i < h.length) (other : (i + 1, j + 1) ∉ u.answers) :
    closed (h ++ [u]) s l i j = closed h s l i j := by
  simp [closed, List.drop_append_of_le_length (show i + 1 ≤ h.length from earlier), closes, other]

private def parts (h : Scene) (s l slot : String) (i : Nat) : List Nat :=
  let slots := (h[i]?.map (·.slots)).getD []
  (List.range slots.length).filter fun j =>
    slots[j]? == some slot && !closed h s l i j

/-- Retain unsuccessful queries until explicitly answered. TopicReturn
    establishes uniqueness across turns. We still have to check that the
    selected turn itself has just one open occurrence. -/
private def project (h : Scene) (s l slot : String) (i : Nat) (t : Turn) : TopicReturn.Turn :=
  ⟨t.speaker, t.listener, t.ok, (parts h s l slot i).map (fun _ => slot)⟩

private def source (h : Scene) (s l slot : String) :=
  TopicReturn.resolve (h.mapIdx (project h s l slot)) s l (.topic slot)

def resolve (h : Scene) (s l slot : String) : Reference :=
  match source h s l slot with
  | 0 => (0, 0)
  | i + 1 =>
    match parts h s l slot i with
    | [j] => (i + 1, j + 1)
    | _ => (0, 0)

/-- Eligibility independent of reading success at the question itself. -/
def Pending (h : Scene) (s l slot : String) (i j : Nat) (t : Turn) : Prop :=
  h[i]? = some t ∧ s ≠ "" ∧ l ≠ "" ∧ s ≠ l ∧ t.speaker = l ∧ t.listener = s ∧
    slot ≠ "" ∧ t.slots[j]? = some slot ∧ closed h s l i j = false

private theorem mem_parts (found : h[i]? = some t) : j ∈ parts h s l slot i ↔
    t.slots[j]? = some slot ∧ closed h s l i j = false := by
  simp [parts, found]
  exact fun hit _ => (List.getElem?_eq_some_iff.mp hit).choose

private theorem matching (found : h[i]? = some t) :
    TopicReturn.matchesAt s l (.topic slot) i (project h s l slot i t) = true ↔
      ∃ j, Pending h s l slot i j t := by
  simp [TopicReturn.matchesAt, project, Pending, found, List.mem_map, mem_parts found,
    and_assoc, exists_and_left]

private theorem at_index (found : h[i]? = some t) :
    (h.mapIdx (project h s l slot))[i]? = some (project h s l slot i t) := by
  simp [List.getElem?_mapIdx, found]

private theorem exact_source : source h s l slot = i + 1 ↔
    (∃ j t, Pending h s l slot i j t ∧ t.ok = true) ∧
    ∀ k m u, Pending h s l slot k m u → k = i := by
  rw [source, TopicReturn.exact_recall]
  constructor
  · rintro ⟨⟨_, found, fits, ok⟩, unique⟩
    rw [List.getElem?_mapIdx] at found
    obtain ⟨v, atTurn, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨j, pending⟩ := (matching atTurn).mp fits
    refine ⟨⟨j, v, pending, ok⟩, ?_⟩
    intro k m u hit
    exact unique k _ (at_index hit.1) ((matching hit.1).mpr ⟨m, hit⟩)
  · rintro ⟨⟨j, v, pending, ok⟩, unique⟩
    refine ⟨⟨_, at_index pending.1, (matching pending.1).mpr ⟨j, pending⟩, ok⟩, ?_⟩
    intro k w found fits
    rw [List.getElem?_mapIdx] at found
    obtain ⟨u, atTurn, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨m, hit⟩ := (matching atTurn).mp fits
    exact unique k m u hit

private theorem selection : resolve h s l slot = (i + 1, j + 1) ↔
    source h s l slot = i + 1 ∧ parts h s l slot i = [j] := by
  cases line : source h s l slot with
  | zero => simp [resolve, line]
  | succ k =>
    match ps : parts h s l slot k with
    | [] => simp [resolve, line, ps]; rintro rfl; simp [ps]
    | [m] => simp [resolve, line, ps]; by_cases same : k = i <;> simp_all
    | _ :: _ :: _ => simp [resolve, line, ps]; rintro rfl; simp [ps]

private theorem single_part (pending : Pending h s l slot i j t)
    (only : ∀ m, Pending h s l slot i m t → m = j) :
    parts h s l slot i = [j] := by
  obtain ⟨found, hs, hl, ne, origin, dest, word, hit⟩ := pending
  have present := (mem_parts found).mpr hit
  have unique : ∀ m ∈ parts h s l slot i, m = j := by
    intro m inside
    exact only m ⟨found, hs, hl, ne, origin, dest, word, (mem_parts found).mp inside⟩
  have distinct : (parts h s l slot i).Nodup := List.nodup_range.sublist List.filter_sublist
  cases ps : parts h s l slot i with
  | nil => simp [ps] at present
  | cons first rest =>
    rw [ps] at unique distinct
    have same := unique first (by simp)
    subst first
    have empty : rest = [] := List.eq_nil_iff_forall_not_mem.mpr fun m member => by
      have eq := unique m (by simp [member])
      subst m
      exact (List.nodup_cons.mp distinct).1 member
    rw [empty]

/-- Selection is equivalent to one successful pending clause, with no
    competitor anywhere in the scene, including inside the same turn. -/
theorem exact_choice : resolve h s l slot = (i + 1, j + 1) ↔
    (∃ t, Pending h s l slot i j t ∧ t.ok = true) ∧
    ∀ k m u, Pending h s l slot k m u → k = i ∧ m = j := by
  rw [selection, exact_source]
  constructor
  · rintro ⟨⟨⟨n, v, pending, ok⟩, line⟩, ps⟩
    have only : ∀ m u, Pending h s l slot i m u → m = j := by
      rintro m u ⟨found, _, _, _, _, _, _, hit⟩
      have inside := (mem_parts found).mpr hit
      simpa [ps] using inside
    have same := only n v pending
    subst n
    refine ⟨⟨v, pending, ok⟩, ?_⟩
    intro k m u question
    have eq := line k m u question
    subst k
    exact ⟨rfl, only m u question⟩
  · rintro ⟨⟨v, pending, ok⟩, unique⟩
    exact ⟨⟨⟨j, v, pending, ok⟩, fun k m u p => (unique k m u p).1⟩,
      single_part pending fun m p => (unique i m v p).2⟩

private theorem result : resolve h s l slot = (0, 0) ∨
    ∃ i j, resolve h s l slot = (i + 1, j + 1) := by
  cases line : source h s l slot with
  | zero => exact Or.inl (by simp [resolve, line])
  | succ k =>
    match ps : parts h s l slot k with
    | [] => exact Or.inl (by simp [resolve, line, ps])
    | [m] => exact Or.inr ⟨k, m, selection.mpr ⟨line, ps⟩⟩
    | _ :: _ :: _ => exact Or.inl (by simp [resolve, line, ps])

theorem ambiguous (first : Pending h s l slot i j t) (second : Pending h s l slot k m u)
    (different : (i, j) ≠ (k, m)) : resolve h s l slot = (0, 0) := by
  rcases result (h := h) (s := s) (l := l) (slot := slot) with none | ⟨_, _, chosen⟩
  · exact none
  · have unique := (exact_choice.mp chosen).2
    have a := unique i j t first
    have b := unique k m u second
    exact False.elim (different (Prod.ext (a.1.trans b.1.symm) (a.2.trans b.2.symm)))

theorem blocked (pending : Pending h s l slot i j t) (failed : t.ok = false) :
    resolve h s l slot = (0, 0) := by
  rcases result (h := h) (s := s) (l := l) (slot := slot) with none | ⟨a, _, chosen⟩
  · exact none
  · obtain ⟨⟨v, found, ok⟩, unique⟩ := exact_choice.mp chosen
    have eq := (unique i j t pending).1
    subst a
    have same := Option.some.inj (pending.1.symm.trans found.1)
    subst v
    simp [ok] at failed

/-- Two questions about a quantity are distinct from an ownership question.
    Answering the first and fourth leaves the third open, with its original
    number even though the second clause is a statement. -/
example :
    let ask : Turn := ⟨"A", "B", true, ["count:ти", "", "count:ти", "owner:пулэ"], []⟩
    let reply : Turn := ⟨"B", "A", true, [""], [(1, 4), (1, 1)]⟩
    resolve [ask] "B" "A" "count:ти" = (0, 0) ∧
    resolve [ask, reply] "B" "A" "count:ти" = (1, 3) ∧
    resolve [ask, reply] "B" "A" "owner:пулэ" = (0, 0) := by decide

end Laiu.ImplicitClause
