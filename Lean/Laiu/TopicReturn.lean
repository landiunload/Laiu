/-! Explicit references in one conversation scene. The caller normalizes
    participant names and provides only the topics of the outer utterance.
    No inference about the grammar of the utterance is made here. -/
namespace Laiu.TopicReturn

structure Turn where
  speaker : String
  listener : String
  ok : Bool
  topics : List String

inductive Cue where
  | topic (word : String)
  | number (line : Nat)

abbrev Scene := List Turn

/-- History is chronological. Internal indices start at zero, user numbers
    at one. Multiple mentions in a single turn count as one occurrence.
    A failed reading must participate in the ambiguity check. -/
def matchesAt (speaker listener : String) (cue : Cue) (i : Nat) (t : Turn) : Bool :=
  speaker != "" && listener != "" && speaker != listener &&
    t.speaker == listener && t.listener == speaker &&
    match cue with
    | .topic word => word != "" && t.topics.contains word
    | .number n => n == i + 1

def positions (h : Scene) (s l : String) (c : Cue) : List Nat :=
  (List.range h.length).filter fun i => h[i]?.any (matchesAt s l c i)

def resolve (h : Scene) (s l : String) (c : Cue) : Nat :=
  match positions h s l c with
  | [i] => if h[i]?.any (·.ok) then i + 1 else 0
  | _ => 0

variable {h : Scene} {s l : String} {c : Cue} {i j : Nat} {t : Turn}

theorem mem_positions : i ∈ positions h s l c ↔
    ∃ t, h[i]? = some t ∧ matchesAt s l c i t = true := by
  simp only [positions, List.mem_filter, List.mem_range, Option.any_eq_true]
  exact ⟨And.right, fun hit => ⟨by
    obtain ⟨_, found, _⟩ := hit
    exact (List.getElem?_eq_some_iff.mp found).choose, hit⟩⟩

private theorem singleton {xs : List Nat} (distinct : xs.Nodup) :
    xs = [i] ↔ i ∈ xs ∧ ∀ j ∈ xs, j = i := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨present, unique⟩
    cases xs with
    | nil => simp at present
    | cons first rest =>
      have firstEq := unique first (by simp)
      subst first
      have empty : rest = [] := List.eq_nil_iff_forall_not_mem.mpr fun j member => by
        have eq := unique j (by simp [member])
        subst j
        exact (List.nodup_cons.mp distinct).1 member
      rw [empty]

private theorem selected : resolve h s l c = i + 1 ↔
    positions h s l c = [i] ∧ h[i]?.any (·.ok) = true := by
  unfold resolve
  match positions h s l c with
  | [] => simp
  | [k] =>
    by_cases same : k = i
    · subst k
      simp
    · cases ok : h[k]?.any (·.ok) <;> simp [same, ok]
  | _ :: _ :: _ => simp

/-- Necessary and sufficient conditions for a successful return. Only the
    selected turn must be understood. All competing turns are considered. -/
theorem exact_recall : resolve h s l c = i + 1 ↔
    (∃ t, h[i]? = some t ∧ matchesAt s l c i t = true ∧ t.ok = true) ∧
    ∀ j u, h[j]? = some u → matchesAt s l c j u = true → j = i := by
  have distinct : (positions h s l c).Nodup := List.nodup_range.sublist List.filter_sublist
  rw [selected, singleton distinct, mem_positions]
  constructor
  · rintro ⟨⟨⟨u, found, fits⟩, unique⟩, ok⟩
    exact ⟨⟨u, found, fits, by simpa [found] using ok⟩,
      fun k v atK matchK => unique k (mem_positions.mpr ⟨v, atK, matchK⟩)⟩
  · rintro ⟨⟨u, found, fits, ok⟩, unique⟩
    refine ⟨⟨⟨u, found, fits⟩, ?_⟩, by simp [found, ok]⟩
    intro k hit
    obtain ⟨v, atK, matchK⟩ := mem_positions.mp hit
    exact unique k v atK matchK

theorem reverse_only (chosen : resolve h s l c = i + 1) :
    s ≠ "" ∧ l ≠ "" ∧ s ≠ l ∧ i < h.length ∧
    ∃ t, h[i]? = some t ∧ t.speaker = l ∧ t.listener = s ∧ t.ok = true := by
  obtain ⟨⟨u, found, fits, ok⟩, _⟩ := exact_recall.mp chosen
  simp [matchesAt] at fits
  obtain ⟨⟨⟨⟨⟨hs, hl⟩, ne⟩, origin⟩, dest⟩, _⟩ := fits
  exact ⟨hs, hl, ne, (List.getElem?_eq_some_iff.mp found).choose, u, found, origin, dest, ok⟩

/-- A missing or unreadable turn can never fall back to another line. -/
theorem no_fallback {n : Nat} (chosen : resolve h s l (.number n) = i + 1) :
    n = i + 1 := by
  obtain ⟨⟨_, _, fits, _⟩, _⟩ := exact_recall.mp chosen
  simp [matchesAt] at fits
  exact fits.2

/-- A number identifies one position without consulting that turn's topics. -/
theorem numbered : resolve h s l (.number (i + 1)) = i + 1 ↔
    s ≠ "" ∧ l ≠ "" ∧ s ≠ l ∧
    ∃ t, h[i]? = some t ∧ t.speaker = l ∧ t.listener = s ∧ t.ok = true := by
  constructor
  · intro chosen
    obtain ⟨hs, hl, ne, _, ok⟩ := reverse_only chosen
    exact ⟨hs, hl, ne, ok⟩
  · rintro ⟨hs, hl, ne, u, found, origin, dest, ok⟩
    refine exact_recall.mpr ⟨⟨u, found, ?_, ok⟩, ?_⟩
    · simp [matchesAt, hs, hl, ne, origin, dest]
    · intro k v _ fits
      simp [matchesAt] at fits
      exact fits.2.symm

theorem ambiguous {u : Turn} (left : h[i]? = some t) (right : h[j]? = some u)
    (first : matchesAt s l c i t = true) (second : matchesAt s l c j u = true)
    (different : i ≠ j) : resolve h s l c = 0 := by
  cases chosen : resolve h s l c with
  | zero => rfl
  | succ n =>
    have unique := (exact_recall.mp chosen).2
    exact False.elim (different ((unique i t left first).trans (unique j u right second).symm))

/-- Adding turns that do not match the cue preserves the original number,
    including zero for an ambiguous or absent topic. -/
theorem unchanged (later : Scene)
    (apart : ∀ j t, later[j]? = some t → matchesAt s l c (h.length + j) t = false) :
    resolve (h ++ later) s l c = resolve h s l c := by
  let test := fun i => (h ++ later)[i]?.any (matchesAt s l c i)
  have old : (List.range h.length).filter test = positions h s l c := by
    apply List.filter_congr
    intro k hit
    simp [test, List.getElem?_append_left (List.mem_range.mp hit)]
  have extra : ((List.range later.length).map (h.length + ·)).filter test = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hit yes
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hit
    obtain ⟨u, found, fits⟩ := (Option.any_eq_true _ _).mp yes
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at found
    simp [apart j u found] at fits
  have stable : positions (h ++ later) s l c = positions h s l c := by
    unfold positions
    rw [List.length_append, List.range_add, List.filter_append, old, extra, List.append_nil]
    rfl
  unfold resolve
  rw [stable]
  cases found : positions h s l c with
  | nil => rfl
  | cons k ks =>
    have inside : k ∈ positions h s l c := by simp [found]
    have bound := List.mem_range.mp (List.mem_filter.mp inside).1
    cases ks with
    | nil => simp [List.getElem?_append_left bound]
    | cons => rfl

/-- Changing partners does not revoke an explicit return. -/
theorem unrelated (later : Scene)
    (apart : ∀ t ∈ later, t.speaker ≠ l ∨ t.listener ≠ s) :
    resolve (h ++ later) s l c = resolve h s l c := by
  apply unchanged
  intro j u found
  have away := apart u (List.mem_iff_getElem?.mpr ⟨j, found⟩)
  rcases away with wrong | wrong <;> simp [matchesAt, wrong]

/-- The same pair can discuss any other topic in the meantime. -/
theorem other_topic (later : Scene) {word : String}
    (apart : ∀ t ∈ later, word ∉ t.topics) :
    resolve (h ++ later) s l (.topic word) = resolve h s l (.topic word) := by
  apply unchanged
  intro j u found
  have absent := apart u (List.mem_iff_getElem?.mpr ⟨j, found⟩)
  simp [matchesAt, absent]

/-- A scene break starts a new numbering domain. Quoted histories are
    checked separately and never added to the surrounding scene. -/
inductive Entry where
  | line (turn : Turn)
  | quoted (inner : Scene)
  | newScene

def appendEntry (scene : Scene) : Entry → Scene
  | .line turn => scene ++ [turn]
  | .quoted _ => scene
  | .newScene => []

theorem scene_reset (past future : List Entry) :
    (past ++ .newScene :: future).foldl appendEntry h = future.foldl appendEntry [] := by
  simp [List.foldl_append, appendEntry]

theorem quote_isolated (inside : Scene) (future : List Entry) :
    (.quoted inside :: future).foldl appendEntry h = future.foldl appendEntry h := rfl

end Laiu.TopicReturn
