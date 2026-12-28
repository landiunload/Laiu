import Laiu.SharedExperience

/-! A question and its response can establish a shared past event.
The conversation parser supplies addressees, links and the checked
proposition (in the original speaker's perspective). Repetition of an
explicitly linked answer is idempotent. An objection is terminal within
this exchange. A later question can open a different exchange. -/
namespace Laiu.EpisodeAnswer

inductive State where
  | pending | shared | revoked
  deriving DecidableEq, Repr

structure Evidence where
  addressed : Bool
  denied : Bool
  linked : Bool
  same : Bool
  complete : Bool
  deriving Repr

inductive Action where
  | skip | withdraw | keep | confirm
  deriving DecidableEq, Repr

def decide (s : State) (e : Evidence) : Action :=
  if !e.addressed || s == .revoked then .skip
  else if e.denied then .withdraw
  else if s == .shared then
    if !e.linked then .skip else if e.same then .keep else .withdraw
  else if e.complete then .confirm else .skip

def step (s : State) (e : Evidence) : State :=
  match decide s e with
  | .confirm => .shared
  | .withdraw => .revoked
  | _ => s

theorem confirm_iff (s : State) (e : Evidence) :
    decide s e = .confirm ↔
      s = .pending ∧ e.addressed = true ∧ e.denied = false ∧ e.complete = true := by
  cases s <;> simp [decide]
  · cases h : e.addressed <;> cases n : e.denied <;> cases c : e.complete <;> simp
  · repeat' first | split | simp

theorem other_pair (s : State) (e : Evidence) (h : e.addressed = false) :
    step s e = s := by simp [step, decide, h]

theorem exact_replay (e : Evidence) (h : e.addressed = true)
    (n : e.denied = false) (l : e.linked = true) (m : e.same = true) :
    decide .shared e = .keep := by simp [decide, h, n, l, m]

theorem challenge (e : Evidence) (h : e.addressed = true)
    (d : e.denied = true ∨ e.linked = true ∧ e.same = false) :
    step .shared e = .revoked := by
  rcases d with d | ⟨l,m⟩
  · simp [step, decide, h, d]
  · simp [step, decide, h, l, m]

theorem no_revival (xs : List Evidence) :
    xs.foldl step .revoked = .revoked := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simpa [step, decide] using ih

theorem after_denial (s : State) (e : Evidence) (h : e.addressed = true)
    (d : e.denied = true) (xs : List Evidence) :
    (e :: xs).foldl step s = .revoked := by
  have eq : step s e = .revoked := by cases s <;> simp [step, decide, h, d]
  simpa [eq] using no_revival xs

end Laiu.EpisodeAnswer
