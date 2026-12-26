import Laiu.DurationGap
import Laiu.DialogueTrial

/-! TALK · опыт 098. Конец запрошенной части и фактический уход различны.
    «пур» без даты получает точку отсчёта только из общего контекста. -/
namespace Laiu.MorningTrial

open DurationGap (Window fits)
open DialogueTrial (Role)

inductive Limit where
  | openEnd | before | through
  deriving DecidableEq, Repr

def invitation := ["а", "мо", "ри", Role.companion.word, "и"]

def render (l : Limit) := invitation ++ match l with
  | .openEnd => []
  | .before => [Role.until.word, "пур"]
  | .through => ["лурос", "пур"]

def parse (words : List String) : Option Limit := do
  let "а" :: "мо" :: "ри" :: companion :: "и" :: tail := words | none
  guard (companion == Role.companion.word)
  match tail with
  | [] => some .openEnd
  | [marker, "пур"] =>
    if marker == Role.until.word then some .before
    else if marker == "лурос" then some .through else none
  | _ => none

theorem parse_render (l : Limit) : parse (render l) = some l := by
  cases l <;> decide

/-- Test only the requested interval [left,right) within the observed episode.
The listener may be present before or afterwards. Gaps need a separate check. -/
def bound (w : Window) (dawn : Option Nat) : Limit → Option Bool
  | .openEnd => some (w.start ≤ w.left && w.left < w.right && w.right ≤ w.finish)
  | .before => dawn.map fun d =>
    w.left < w.right && fits .durationBefore (w.right - w.left) w d
  | .through => dawn.map fun d =>
    w.left < w.right && fits .durationUntil (w.right - w.left) w d

def check (words : List String) (w : Window) (dawn : Option Nat) : Option Bool :=
  (parse words).bind (bound w dawn)

theorem no_date (l : Limit) (named : l ≠ .openEnd) (w : Window) :
    check (render l) w none = none := by
  cases l <;> simp_all [check,parse_render,bound]

def visit (start minutes extra : Nat) : Window :=
  ⟨start, start + minutes + extra, start, start + minutes⟩

theorem no_later (s n extra gap : Nat) (positive : 0 < n) :
    check (render .before) (visit s n extra) (some (s+n+gap)) = some true := by
  simp [check, parse_render, bound, visit, fits, positive]
  omega

theorem to_boundary (s n extra gap : Nat) (positive : 0 < n) :
    check (render .through) (visit s n extra) (some (s+n+gap)) = some true ↔ gap = 0 := by
  simp [check, parse_render, bound, visit, fits, positive]
  omega

/-- At the time of replying, B stands at the agreed spot. This report
makes no commitment about the future and gives no end to the visit. -/
structure Scene where
  here : Bool
  promised : Bool
  together : Nat → Bool

def readReply (s : Scene) : List String → Option Bool
  | ["и", "ри", "тоу"] => some s.here
  | _ => none

def continuous (s : Scene) (w : Window) : Prop :=
  ∀ t, w.left ≤ t → t < w.right → s.together t = true

/-- Two minutes are requested, including the moment after the reply.
A gap is compatible with the same boundary check and the same reply. -/
theorem independent (promise stayed : Bool) :
    ∃ s : Scene, s.promised = promise ∧
      readReply s ["и","ри","тоу"] = some true ∧
      check ["а","мо","ри","лан","и","лурос","пур"] (visit 0 2 0) (some 2) = some true ∧
      (continuous s (visit 0 2 0) ↔ stayed = true) := by
  refine ⟨⟨true, promise, fun t => t == 0 || stayed⟩, rfl, rfl, by decide, ?_⟩
  constructor
  · intro h
    exact h 1 (by decide) (by decide)
  · intro h t _ _
    simp [h]

def toLine (words : List String) (w : Window) (dawn : Option Nat) : String :=
  match parse words with
  | none => "-"
  | some l =>
    let name := match l with
      | .openEnd => "open"
      | .before => "before"
      | .through => "through"
    name ++ " " ++ ((check words w dawn).map toString).getD "?"

example : parse ["а","мо","ри","лан","и","рэв"] = none := by decide
example : parse ["а","мо","ри","лан","и","пур"] = none := by decide
example : parse ["и","ри","тоу"] = none := by decide
example : check (render .before) (visit 0 2 0) (some 1) = some false := by decide
example : check (render .through) (visit 0 0 1) (some 0) = some false := by decide

end Laiu.MorningTrial
