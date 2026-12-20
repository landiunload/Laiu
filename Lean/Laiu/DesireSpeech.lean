import Laiu.ModalSpeech
import Laiu.QuestionSpeech

/-! A single addressee, neutral question and desire. The listener compares
    whole questions, including other actions and alternative places to pause. -/
namespace Laiu.DesireSpeech

open Modality QuestionSpeech

def question (body : Words) := ["ми"] ++ body ++ ["эм"]

/-- No guessed subject when the addressed parser cannot recover one. -/
def readDesire (ws : Words) : Option Clause := do
  let some ⟨.modal c, .neutral⟩ := YesNoQuestions.parseAddressed (some .one) ws | none
  guard (c.subject == .listener && c.operator == .desire)
  return c

structure Delivery where
  words : Words
  suffix : Nat
  deriving DecidableEq, Repr

/-- Ignoring a retained break must still give the same unbroken profile. -/
def competes (d : Delivery) (ws : Words) : Bool :=
  ModalSpeech.profile d.words == ModalSpeech.profile ws &&
    (List.range ws.length).any fun cut => sound d.words d.suffix == sound ws cut

/-- Even an unsupported rival blocks a recommendation. No unique parse,
    no evidence for equivalence. -/
def safe (rivals : List Words) (original : Clause) (d : Delivery) : Bool :=
  d.suffix < d.words.length && rivals.contains d.words &&
  (Phonology.unwantedResemblance d.words).isNone &&
  rivals.all fun ws => !competes d ws ||
    (readDesire ws).any (fun c => c.formula == original.formula)

theorem agrees {rivals : List Words} {c : Clause} {d : Delivery} (ok : safe rivals c d = true)
    {ws : Words} (member : ws ∈ rivals) (heard : competes d ws = true) :
    ∃ r, readDesire ws = some r ∧ r.formula = c.formula := by
  simp only [safe, Bool.and_eq_true, List.all_eq_true] at ok
  have good := ok.2 ws member
  cases h : readDesire ws with
  | none => simp [heard, h] at good
  | some r => exact ⟨r, rfl, by simpa [heard, h] using good⟩

theorem preserves_meaning (i : Interpretation) {rivals : List Words} {c : Clause} {d : Delivery}
    (ok : safe rivals c d = true) :
    ∃ r, readDesire d.words = some r ∧ r.meaning i = c.meaning i := by
  have parts := ok
  simp only [safe, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at parts
  have hears : competes d d.words = true := by
    simp only [competes, beq_self_eq_true, Bool.true_and, List.any_eq_true]
    exact ⟨d.suffix, List.mem_range.mpr parts.1.1.1, by simp⟩
  obtain ⟨r, parsed, same⟩ := agrees ok parts.1.1.2 hears
  exact ⟨r, parsed, by rw [Clause.meaning, Clause.meaning, same]⟩

/-- The order matters. Only retain a break if a fluent reading fails.
    Do not put an internal break into a single noun. -/
def options (body : Words) (allowBreak : Bool) : List Delivery :=
  let plain : Delivery := ⟨question body, 0⟩
  match body with
  | verb :: obj :: rest =>
    let pauses := if allowBreak then [⟨plain.words, rest.length + 2⟩] else []
    plain :: pauses ++ [⟨question (verb :: Voice.patientMarker :: obj :: rest), 0⟩,
      ⟨question (["тэ"] ++ body ++ ["эт"]), 0⟩]
  | _ => [plain]

def recommend (rivals : List Words) (body : Words) (allowBreak : Bool) : Option Delivery := do
  let c ← readDesire (question body)
  (options body allowBreak).find? (safe rivals c)

theorem recommended (i : Interpretation) {rivals : List Words} {body : Words}
    {allow : Bool} {d : Delivery} (h : recommend rivals body allow = some d) :
    ∃ c r, readDesire (question body) = some c ∧ readDesire d.words = some r ∧
      r.meaning i = c.meaning i ∧ safe rivals c d = true := by
  obtain ⟨c, parsed, found⟩ := Option.bind_eq_some_iff.mp h
  have ok := List.find?_some found
  obtain ⟨r, target, same⟩ := preserves_meaning i ok
  exact ⟨c, r, parsed, target, same, ok⟩

/-- No extra particle, frame or pause can be selected when the plain
    delivery is already recoverable in the given comparison set. -/
theorem plain_first {rivals : List Words} {body : Words} {c : Clause}
    (parsed : readDesire (question body) = some c)
    (ok : safe rivals c ⟨question body, 0⟩ = true) (allow : Bool) :
    recommend rivals body allow = some ⟨question body, 0⟩ := by
  match body with
  | [] | [_] | _ :: _ :: _ =>
    simp [recommend, parsed, options, List.find?_cons, ok]

/-- Replacing a stem cannot fix the suffix/word boundary. This identity
    is about sound strings, not transitivity or the existence of two parses. -/
theorem agent_boundary (verb : String) (num : Morphology.NounNumber) (pre post : Words) :
    String.join (pre ++ [Morphology.NounForm.word ⟨verb ++ Morphology.agentSuffix, num⟩] ++ post) =
    String.join (pre ++ [verb, Morphology.NounForm.word ⟨"ур", num⟩] ++ post) := by
  cases num <;> simp [String.join_append, Morphology.NounForm.word, Morphology.agentSuffix,
    String.append_assoc]

end Laiu.DesireSpeech
