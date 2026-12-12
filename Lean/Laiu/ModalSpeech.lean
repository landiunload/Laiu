import Laiu.Modality
import Laiu.MorphemeSemantics

namespace Laiu.ModalSpeech

open Modality MorphemeSemantics

/-- Finite comparison set: one noun, including productive stems and plurals.
    A modified noun phrase and two different verb phrases need separate tests. -/
def nouns : List String :=
  (Morphology.nouns ++ ((generatedMeaningForms ++ twoSuffixMeaningForms).filterMap
    fun (word, meaning) => if meaning.1 == .noun then some word else none)).eraseDups

def profile (words : List String) : String :=
  Phonology.withoutSoundLength (String.join words)

def nounProfiles : List String := nouns.map Phonology.withoutSoundLength

private def distinct (body : List String) : Bool :=
  !nounProfiles.contains (profile body)

/-- Explore an optional object boundary and the existing shared-subject frame.
    The input is an action after ми, not an arbitrary isolated utterance. -/
private def proposals (a : SimpleAction) : List (List String) :=
  match a.arguments with
  | [.object value _] =>
    let bare := ({ a with arguments := [.object value false] } : SimpleAction).render
    let marked := ({ a with arguments := [.object value true] } : SimpleAction).render
    [bare, marked, ["тэ"] ++ bare ++ ["эт"]]
  | _ => [a.render]

def suggest (a : SimpleAction) : Option (List String) :=
  (proposals a).find? fun body =>
    distinct body && match readAction a.subject body with
      | some recovered => decide (recovered.formula = a.formula)
      | none => false

theorem suggestion_preserves_scope {a : SimpleAction} {body : List String}
    (chosen : suggest a = some body) :
    profile body ∉ nounProfiles ∧
      ∃ recovered, readAction a.subject body = some recovered ∧ recovered.formula = a.formula := by
  unfold suggest at chosen
  have ok := List.find?_some chosen
  cases h : readAction a.subject body with
  | none => simp [h] at ok
  | some recovered =>
    simp [distinct, h] at ok
    exact ⟨ok.1, recovered, rfl, ok.2⟩

theorem suggestion_preserves_meaning (model : Interpretation)
    {a : SimpleAction} {body : List String} (chosen : suggest a = some body) :
    ∃ recovered, readAction a.subject body = some recovered ∧
      recovered.formula.meaning model = a.meaning model := by
  obtain ⟨_, recovered, parsed, same⟩ := suggestion_preserves_scope chosen
  exact ⟨recovered, parsed, by rw [same]; rfl⟩

end Laiu.ModalSpeech
