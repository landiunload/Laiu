import Laiu.EmotionalContent

/-! A semantic separation witness, not a lexical or world model of real speakers.
    Use the actual parser and formula meaning. The model's predicate table is
    explicitly arbitrary and serves only to test what the structures distinguish. -/
namespace Laiu.PreferenceMeaningCheck
open Syntax Modality EmotionalContent

private def readSimple (words : List String) : Option SimpleAction :=
  match EmotionalContent.parseFinishedUtterance words with
  | some (.assertion (.simple action)) => some action
  | _ => none

private def readFormula (words : List String) : Option Formula :=
  (readSimple words).map SimpleAction.formula

private def readMeaning {W : Type} (model : EmotionalContent.Model W) (world : W)
    (words : List String) : Option Prop :=
  (readSimple words).map fun action => (Statement.simple action).meaning model world

private theorem meaning_via_formula {W : Type} (model : EmotionalContent.Model W) (world : W)
    (words : List String) :
    readMeaning model world words =
      (readFormula words).map (fun formula => formula.meaning (model.localModel world)) := by
  cases h : readSimple words <;> simp [readMeaning, readFormula, h, Statement.meaning]

private abbrev Key := Person × String × List Argument

private def actionKey (action : SimpleAction) : Key :=
  (action.subject, action.verb.word, action.arguments.map Argument.semantic)

private def readKey (words : List String) : Option (Key × Bool) :=
  (readSimple words).map fun action => (actionKey action, action.negative)

private def key1 : Key := (.speaker, "бис", [.object (.person .listener) false])
private def key2 : Key := (.speaker, "би", [.object (.nominal ⟨[], ⟨"са", .singular⟩⟩) false])
private def key3 : Key := (.speaker, "нэм", [.object (.nominal ⟨[], ⟨"ил", .singular⟩⟩) false])
private def key4 : Key := (.exclusive, "мил", [])

private def words1 := ["и", "бис", "а"]
private def words2 := ["и", "би", "са"]
private def words3 := ["и", "нэм", "ил"]
private def words4 := ["инэ", "мил"]
private def marked1 := ["и", "бис", "ас", "а"]
private def marked2 := ["и", "би", "ас", "са"]
private def marked3 := ["и", "нэм", "ас", "ил"]

private theorem exact_key1 : readKey words1 = some (key1, false) := by decide
private theorem exact_key2 : readKey words2 = some (key2, false) := by decide
private theorem exact_key3 : readKey words3 = some (key3, false) := by decide
private theorem exact_key4 : readKey words4 = some (key4, false) := by decide

private def interpretation (truth : Key → Prop) : Interpretation where
  noun := fun _ _ => False
  groupedAction := fun _ => False
  simplePredicate := fun subject verb arguments => truth (subject, verb.word, arguments)
  aspect := fun _ _ proposition => proposition
  modal := fun _ _ proposition => proposition
  phase := fun _ proposition => proposition
  time := fun _ proposition => proposition
  result := fun proposition => proposition

private def tableModel (truth : Key → Prop) : EmotionalContent.Model Unit where
  localModel := fun _ => interpretation truth
  reports := fun _ _ _ _ _ => False

private theorem simple_in_table (truth : Key → Prop) (action : SimpleAction) :
    (Statement.simple action).meaning (tableModel truth) () =
      (if action.negative then ¬truth (actionKey action) else truth (actionKey action)) := by
  cases hR : action.result <;> cases hN : action.negative <;>
    simp [Statement.meaning, SimpleAction.formula, SimpleAction.coreFormula,
      tableModel, interpretation, actionKey, hR, hN]

private theorem meaning_via_key (truth : Key → Prop) (words : List String) :
    readMeaning (tableModel truth) () words =
      (readKey words).map (fun (key, negative) => if negative then ¬truth key else truth key) := by
  cases h : readSimple words <;>
    simp [readMeaning, readKey, h, simple_in_table]

private def fourTable (p q r s : Prop) (key : Key) : Prop :=
  if key = key1 then p else if key = key2 then q else if key = key3 then r
  else if key = key4 then s else False

private theorem four_table_at_keys (p q r s : Prop) :
    fourTable p q r s key1 = p ∧ fourTable p q r s key2 = q ∧
    fourTable p q r s key3 = r ∧ fourTable p q r s key4 = s := by
  have n21 : key2 ≠ key1 := by decide
  have n31 : key3 ≠ key1 := by decide
  have n32 : key3 ≠ key2 := by decide
  have n41 : key4 ≠ key1 := by decide
  have n42 : key4 ≠ key2 := by decide
  have n43 : key4 ≠ key3 := by decide
  simp [fourTable, n21, n31, n32, n41, n42, n43]

/-- Every assignment is possible in the deliberately unconstrained predicate
    model. The two distinct lexical cut pairs can differ or coincide; neither
    is guaranteed equivalent for every interpretation. No everyday truth is asserted. -/
theorem arbitrary_four_predicate_meanings (p q r s : Prop) :
    ∃ model : EmotionalContent.Model Unit,
      readMeaning model () words1 = some p ∧
      readMeaning model () words2 = some q ∧
      readMeaning model () words3 = some r ∧
      readMeaning model () words4 = some s := by
  refine ⟨tableModel (fourTable p q r s), ?_⟩
  have keys := four_table_at_keys p q r s
  simp [meaning_via_key, exact_key1, exact_key2, exact_key3, exact_key4,
    keys.1, keys.2.1, keys.2.2.1, keys.2.2.2]

/-- A single admissible synthetic model separates both pairs, and another
    makes all four propositions coincide. The general theorem covers both. -/
theorem both_pairs_can_differ :
    ∃ model : EmotionalContent.Model Unit,
      readMeaning model () words1 = some True ∧
      readMeaning model () words2 = some False ∧
      readMeaning model () words3 = some True ∧
      readMeaning model () words4 = some False :=
  arbitrary_four_predicate_meanings True False True False

theorem all_four_can_coincide :
    ∃ model : EmotionalContent.Model Unit,
      readMeaning model () words1 = some True ∧
      readMeaning model () words2 = some True ∧
      readMeaning model () words3 = some True ∧
      readMeaning model () words4 = some True :=
  arbitrary_four_predicate_meanings True True True True

private theorem marked_formula1 : readFormula marked1 = readFormula words1 := by decide
private theorem marked_formula2 : readFormula marked2 = readFormula words2 := by decide
private theorem marked_formula3 : readFormula marked3 = readFormula words3 := by decide

-- Acceptance is checked separately, so formula equality cannot be a pair
-- of absent parses. Use actual non-equal statement structures above.
private theorem original_formulas_present :
    (readFormula words1).isSome = true ∧ (readFormula words2).isSome = true ∧
    (readFormula words3).isSome = true := by decide

theorem marked_formulas_present :
    (readFormula marked1).isSome = true ∧ (readFormula marked2).isSome = true ∧
    (readFormula marked3).isSome = true := by
  rw [marked_formula1, marked_formula2, marked_formula3]
  exact original_formulas_present

/-- Existing optional object marking has identical full interpreted formulas
    in these three concrete accepted clauses, for every model, not just the
    synthetic table. It may still affect sound, focus, and understanding. -/
theorem marked_meanings_preserved {W : Type} (model : EmotionalContent.Model W) (world : W) :
    readMeaning model world marked1 = readMeaning model world words1 ∧
    readMeaning model world marked2 = readMeaning model world words2 ∧
    readMeaning model world marked3 = readMeaning model world words3 := by
  simp [meaning_via_formula, marked_formula1, marked_formula2, marked_formula3]

#print axioms arbitrary_four_predicate_meanings
#print axioms both_pairs_can_differ
#print axioms all_four_can_coincide
#print axioms marked_formulas_present
#print axioms marked_meanings_preserved
end Laiu.PreferenceMeaningCheck
