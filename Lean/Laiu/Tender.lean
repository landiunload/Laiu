import Laiu.Morphology

namespace Laiu.Tender
open Morphology

/-- Try both cuts of the surface word. Only a licensed stem with the correct
    allomorph survives. A lexical collision requires clarification. -/
def stems (form : String) : List String :=
  match form.toList.reverse with
  | 'н' :: 'у' :: tail =>
    let direct := String.ofList tail.reverse
    match tail with
    | 'л' :: rest => [direct, String.ofList rest.reverse]
    | _ => [direct]
  | _ => []

def read (singular : String → Bool) (form : String) : Option String :=
  match (stems form).filter (fun w => singular w && affectionateForm w == form) with
  | [stem] => some stem
  | _ => none

theorem faithful (singular : String → Bool) {form stem : String}
    (h : read singular form = some stem) : singular stem ∧ affectionateForm stem = form := by
  unfold read at h
  split at h
  · rename_i candidate eq
    have mem : stem ∈ (stems form).filter (fun w => singular w && affectionateForm w == form) := by
      rw [eq]
      simp_all
    simpa using (List.mem_filter.mp mem).2
  · contradiction

example : read (· == "пува") "пувалун" = some "пува" := by decide
example : read (· == "ар") "арлун" = none := by decide
example : read (fun s => s == "ну" || s == "нул") "нулун" = none := by decide

end Laiu.Tender
