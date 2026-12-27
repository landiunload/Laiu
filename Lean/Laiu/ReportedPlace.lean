/-! A direct report can supply a place for the speaker's «тоу».
    This records what one person told another, without assuming that both
    are at that site. The caller supplies normalized names and a single
    chronological scene, with movement and stale time marked as resets. -/
namespace Laiu.ReportedPlace

structure Turn where
  speaker : String
  listener : String
  ok : Bool
  site : String
  reset : Bool

abbrev Scene := List Turn

/-- Process the scene forwards. The retained number is one-based. Zero
    denotes no usable report for this ordered pair. -/
private def advance (s l : String) (known : Nat) (entry : Turn × Nat) : Nat :=
  let (t, i) := entry
  if t.speaker != s then known
  else if t.reset || !t.ok then 0
  else if t.site == "" then known
  else if s != "" && l != "" && s != l && t.listener == l then i + 1
  else 0

def resolve (h : Scene) (s l : String) : Nat :=
  h.zipIdx.foldl (advance s l) 0

/-- Only the speaker's own explicit, successful, still current report to
    this particular listener can be used. -/
def Direct (s l : String) (t : Turn) : Prop :=
  s ≠ "" ∧ l ≠ "" ∧ s ≠ l ∧ t.speaker = s ∧ t.listener = l ∧
  t.ok = true ∧ t.reset = false ∧ t.site ≠ ""

/-- Statements from other people have no effect. Any later statement of
    this speaker must be successful, neutral and free of a reset. -/
def Neutral (s : String) (t : Turn) : Prop :=
  t.speaker = s → t.ok = true ∧ t.reset = false ∧ t.site = ""

/-- A declarative characterization of the source at zero-based offset i.
    It quantifies over the whole suffix, independently of the fold. -/
def Current (h : Scene) (s l : String) (i : Nat) : Prop :=
  ∃ before t later, h = before ++ t :: later ∧ before.length = i ∧
    Direct s l t ∧ ∀ u ∈ later, Neutral s u

variable {h : Scene} {s l other : String} {i j : Nat} {t : Turn}

private theorem step :
    resolve (h ++ [t]) s l = advance s l (resolve h s l) (t, h.length) := by
  simp [resolve, List.zipIdx_append]

theorem direct_report (prior : Scene) (report : Direct s l t) :
    resolve (prior ++ [t]) s l = prior.length + 1 := by
  obtain ⟨speaker, listener, distinct, origin, dest, ok, fresh, site⟩ := report
  simp [step, advance, speaker, listener, distinct, origin, dest, ok, fresh, site]

theorem unchanged (prior : Scene) (quiet : Neutral s t) :
    resolve (prior ++ [t]) s l = resolve prior s l := by
  by_cases same : t.speaker = s
  · obtain ⟨ok, fresh, silent⟩ := quiet same
    simp [step, advance, same, ok, fresh, silent]
  · simp [step, advance, same]

theorem stable_suffix (prior later : Scene) (quiet : ∀ u ∈ later, Neutral s u) :
    resolve (prior ++ later) s l = resolve prior s l := by
  induction later generalizing prior with
  | nil => simp
  | cons u rest ih =>
    rw [List.append_cons, ih _ (fun x mem => quiet x (by simp [mem])),
      unchanged prior (quiet u (by simp))]

/-- A reset or failure by this speaker removes every earlier report,
    regardless of whom they address and even when this turn lists a site. -/
theorem invalidated (prior : Scene) (origin : t.speaker = s)
    (invalid : t.reset = true ∨ t.ok = false) : resolve (prior ++ [t]) s l = 0 := by
  rcases invalid with bad | bad <;> simp [step, advance, origin, bad]

/-- A newer report to anyone else, including a broadcast, prevents fallback
    to an older report. Equality of place names is irrelevant. -/
theorem superseded (prior : Scene) (origin : t.speaker = s) (site : t.site ≠ "")
    (another : t.listener ≠ l) : resolve (prior ++ [t]) s l = 0 := by
  simp [step, advance, origin, site, another]

private theorem last_step (chosen : resolve (h ++ [t]) s l = i + 1) :
    (Neutral s t ∧ resolve h s l = i + 1) ∨ (Direct s l t ∧ h.length = i) := by
  by_cases same : t.speaker = s
  · cases fresh : t.reset with
    | true => simp [step, advance, same, fresh] at chosen
    | false =>
      cases ok : t.ok with
      | false => simp [step, advance, same, fresh, ok] at chosen
      | true =>
        by_cases silent : t.site = ""
        · exact Or.inl ⟨fun _ => ⟨ok, fresh, silent⟩,
            by simpa [step, advance, same, fresh, ok, silent] using chosen⟩
        · simp [step, advance, same, fresh, ok, silent] at chosen
          split at chosen
          · rename_i valid
            obtain ⟨⟨⟨speaker, listener⟩, distinct⟩, dest⟩ := valid
            exact Or.inr ⟨⟨speaker, listener, distinct, same, dest, ok, fresh, silent⟩,
              Nat.succ.inj chosen⟩
          · simp at chosen
  · exact Or.inl ⟨fun eq => False.elim (same eq), by simpa [step, advance, same] using chosen⟩

/-- Necessary and sufficient conditions for returning a positive source. -/
theorem exact_source : resolve h s l = i + 1 ↔ Current h s l i := by
  constructor
  · suffices ∀ rev : Scene, resolve rev.reverse s l = i + 1 → Current rev.reverse s l i by
      simpa using this h.reverse
    intro rev
    induction rev with
    | nil => simp [resolve]
    | cons u rest ih =>
      rw [List.reverse_cons]
      intro chosen
      rcases last_step chosen with ⟨quiet, earlier⟩ | ⟨report, size⟩
      · obtain ⟨before, v, after, eq, len, valid, stable⟩ := ih earlier
        refine ⟨before, v, after ++ [u], by simp [eq], len, valid, ?_⟩
        intro w mem
        rcases List.mem_append.mp mem with old | new
        · exact stable w old
        · rwa [List.mem_singleton.mp new]
      · exact ⟨rest.reverse, u, [], rfl, size, report, by simp⟩
  · rintro ⟨before, v, after, rfl, rfl, report, quiet⟩
    rw [List.append_cons, stable_suffix _ _ quiet, direct_report before report]

theorem unique_source (first : Current h s l i) (second : Current h s l j) : i = j :=
  Nat.succ.inj ((exact_source.mpr first).symm.trans (exact_source.mpr second))

/-- Knowledge is addressed. A valid report to one listener cannot license
    any other listener, even if an earlier report to them named the same site. -/
theorem only_listener (chosen : resolve h s l = i + 1) (distinct : l ≠ other) :
    resolve h s other = 0 := by
  obtain ⟨prior, v, after, rfl, _, report, quiet⟩ := exact_source.mp chosen
  obtain ⟨_, _, _, origin, dest, _, _, site⟩ := report
  rw [List.append_cons, stable_suffix _ _ quiet,
    superseded prior origin site (by rwa [dest])]

theorem invalid_pair (invalid : s = "" ∨ l = "" ∨ s = l) : resolve h s l = 0 := by
  cases chosen : resolve h s l with
  | zero => rfl
  | succ n =>
    obtain ⟨_, _, _, _, _, ⟨speaker, listener, distinct, _⟩, _⟩ := exact_source.mp chosen
    exact False.elim (invalid.elim speaker (fun rest => rest.elim listener distinct))

/-- The anchor for «тоу» is the reported site of the original speaker.
    The listener's own site is never substituted for it. -/
def here (h : Scene) (s l : String) : Option String :=
  match resolve h s l with
  | 0 => none
  | n + 1 => h[n]?.map (·.site)

theorem binding (chosen : resolve h s l = i + 1) :
    ∃ t, h[i]? = some t ∧ Direct s l t ∧ here h s l = some t.site := by
  obtain ⟨prior, v, after, eq, len, report, _⟩ := exact_source.mp chosen
  have found : h[i]? = some v := by
    rw [eq, ← len, List.getElem?_append_right (Nat.le_refl _)]
    simp
  exact ⟨v, found, report, by simp [here, chosen, found]⟩

theorem no_binding (missing : resolve h s l = 0) : here h s l = none := by
  simp [here, missing]

/-- A and B have given different answers to «эмбо а ри?». A later report
    to C changes who may rely on A's «тоу», even with the same wording. -/
example :
    let a : Turn := ⟨"A", "B", true, "ин тив", false⟩
    let b : Turn := ⟨"B", "A", true, "ин там", false⟩
    let c := {a with listener := "C"}
    here [a,b] "A" "B" = some "ин тив" ∧ here [a,b] "B" "A" = some "ин там" ∧
    here [a,b,c] "A" "B" = none ∧ resolve [a,b,c] "A" "C" = 3 ∧
    here [a,b,c] "B" "A" = some "ин там" ∧ here [a,{c with reset := true}] "A" "B" = none := by
  decide

end Laiu.ReportedPlace
