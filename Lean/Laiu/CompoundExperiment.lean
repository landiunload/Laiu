import Laiu.Voice
import Laiu.References

/-! A closed experiment. None of these spellings enter Morphology.reservedForms. -/
namespace Laiu.CompoundExperiment

open Morphology

structure Actor where
  patient : String
  verb : Voice.Verb
  number : NounNumber
  deriving DecidableEq, Repr

def actions : List Voice.Verb := [.see, .hear, .listen, .build, .love, .know]

def candidates : List Actor :=
  nouns.flatMap fun n => actions.flatMap fun v =>
    [⟨n, v, .singular⟩, ⟨n, v, .plural⟩]

/-- Ordinary, fully bracketed relative clause with one subject reference.
    Only the agent is pluralized. The object stays a bare singular noun. -/
def fullName (a : Actor) : List String :=
  [(NounForm.mk "ир" a.number).word, "тэ"] ++ References.spell 0 ++
    [a.verb.word, a.patient, "эт"]

def readFullName : List String → Option Actor
  | [head, "тэ", ref, v, n, "эт"] => do
    let some agentName := readNounForm head | none
    if agentName.stem != "ир" || References.parse [ref] != some 0 ||
        !nouns.contains n then none
    let action ← Voice.readVerb v
    return ⟨n, action, agentName.number⟩
  | _ => none

theorem full_name_roundtrip (a : Actor) (h : a.patient ∈ nouns) :
    readFullName (fullName a) = some a := by
  rcases a with ⟨n, v, k⟩
  change n ∈ nouns at h
  have verb : Voice.readVerb v.word = some v := by cases v <;> decide
  have person : readNounForm (NounForm.mk "ир" k).word = some ⟨"ир", k⟩ := by cases k <;> decide
  have nearest : References.parse ["тэр"] = some 0 := by decide
  simp [fullName, show References.spell 0 = ["тэр"] by rfl, readFullName, h, verb, person, nearest]

example : readFullName ["ир", "тэ", "тэр", "мил", "ну"] = none ∧
    readFullName ["ир", "тэ", "мил", "тэр", "ну", "эт"] = none ∧
    readFullName ["ир", "тэ", "тэр", "мил", "нулун", "эт"] = none := by decide

inductive Order where
  | patientFirst | verbFirst | agentFirst | linked (vowel : Char)
  deriving DecidableEq, Repr

def encode (order : Order) (a : Actor) : String :=
  let v := a.verb.word
  let stem := match order with
    | .patientFirst => a.patient ++ v ++ agentSuffix
    | .verbFirst => v ++ a.patient ++ agentSuffix
    | .agentFirst => v ++ agentSuffix ++ a.patient
    | .linked c => a.patient ++ String.singleton c ++ v ++ agentSuffix
  (NounForm.mk stem a.number).word

/-- Only one analysis in the tested vocabulary, and no existing word. -/
def decode (order : Order) (surface : String) : Option Actor :=
  if reservedForms.contains surface then none else
    match candidates.filter (fun a => encode order a == surface) with
    | [a] => some a
    | _ => none

theorem decoded_unique {order : Order} {surface : String} {a : Actor}
    (h : decode order surface = some a) :
    surface ∉ reservedForms ∧ a ∈ candidates ∧ encode order a = surface ∧
    ∀ b ∈ candidates, encode order b = surface → b = a := by
  unfold decode at h
  split at h
  · contradiction
  · rename_i fresh
    split at h
    · rename_i b one
      obtain rfl := Option.some.inj h
      have mem : b ∈ candidates.filter (fun x => encode order x == surface) := by
        rw [one]
        simp
      obtain ⟨inside, same⟩ := List.mem_filter.mp mem
      refine ⟨by simpa using fresh, inside, by simpa using same, ?_⟩
      intro c hc eq
      have found : c ∈ candidates.filter (fun x => encode order x == surface) :=
        List.mem_filter.mpr ⟨hc, by simp [eq]⟩
      simpa [one] using found
    · contradiction

/-- Singular episodic reading only. A relation need not be symmetric or functional.
    This does not assign a profession or a habitual reading to the suffix. -/
structure Model (α : Type) where
  noun : String → α → Prop
  relation : Voice.Verb → α → α → Prop

variable {α : Type}

def restrictObject (r : α → α → Prop) (n : α → Prop) (x : α) : Prop :=
  ∃ y, n y ∧ r x y

def agent (m : Model α) (activity : α → Prop) (x : α) : Prop :=
  m.noun "ир" x ∧ activity x

def meaning (m : Model α) (n : String) (v : Voice.Verb) : α → Prop :=
  agent m (restrictObject (m.relation v) (m.noun n))

/-- The independent relative-clause reading binds the actor to the head noun.
    The object is existential, not a particular previously identified object. -/
def relative (m : Model α) (v : Voice.Verb) (n : String) (x : α) : Prop :=
  ∃ y, m.relation v x y ∧ m.noun "ир" x ∧ m.noun n y

theorem singular_reading (m : Model α) (n : String) (v : Voice.Verb) (x : α) :
    meaning m n v x ↔ relative m v n x := by
  constructor
  · rintro ⟨person, y, obj, action⟩
    exact ⟨y, action, person, obj⟩
  · rintro ⟨y, action, person, obj⟩
    exact ⟨person, y, obj, action⟩

/-- Every licensed singular derivation of a successfully decoded spelling
    has the same truth conditions, for any interpretation of the roots. -/
theorem singular_decode {order : Order} {surface n : String} {v : Voice.Verb}
    (h : decode order surface = some ⟨n, v, .singular⟩)
    {other : Actor} (inside : other ∈ candidates) (w : encode order other = surface)
    (m : Model α) (x : α) :
    other.number = .singular ∧ (meaning m other.patient other.verb x ↔ relative m v n x) := by
  have eq := (decoded_unique h).2.2.2 other inside w
  subst other
  exact ⟨rfl, singular_reading m n v x⟩

private theorem beats_append (x y : String) :
    Phonology.vowelBeats (x ++ y) = Phonology.vowelBeats x + Phonology.vowelBeats y := by
  simp [Phonology.vowelBeats]

/-- In the fully closed relative phrase the head, opener, reference and
    closer cost four beats. The linker and agent suffix cost two. -/
theorem linked_saves_two (a : Actor) :
    ((fullName a).map Phonology.vowelBeats).sum =
      Phonology.vowelBeats (encode (.linked 'э') a) + 2 := by
  have head : Phonology.vowelBeats "ир" = 1 := by decide
  have opener : Phonology.vowelBeats "тэ" = 1 := by decide
  have ref : Phonology.vowelBeats "тэр" = 1 := by decide
  have closer : Phonology.vowelBeats "эт" = 1 := by decide
  have linker : Phonology.vowelBeats (String.singleton 'э') = 1 := by decide
  have suffix : Phonology.vowelBeats agentSuffix = 1 := by decide
  simp only [fullName, show References.spell 0 = ["тэр"] by rfl, encode, NounForm.word,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    beats_append, head, opener, ref, closer, linker, suffix]
  omega

theorem water_boundary :
    Phonology.withoutSoundLength (String.join ["ми", "ил"]) =
      Phonology.withoutSoundLength "мил" := by decide

/-- The same spelling without boundaries always has a noun + agent decomposition. -/
theorem boundary_loss (a : Actor) :
    encode .patientFirst a =
      a.patient ++ (NounForm.mk (a.verb.word ++ agentSuffix) a.number).word := by
  simp [encode, NounForm.word, String.append_assoc]

theorem sound_length_collision :
    let stone : Actor := ⟨"со", .build, .singular⟩
    let mountain : Actor := ⟨"сок", .build, .singular⟩
    encode .patientFirst stone ≠ encode .patientFirst mountain ∧
    Phonology.withoutSoundLength (encode .patientFirst stone) =
      Phonology.withoutSoundLength (encode .patientFirst mountain) := by decide

/-- An actual competing transitive clause. The child changes roles. -/
theorem child_collision :
    encode .patientFirst ⟨"иру", .love, .singular⟩ = String.join ["иру", "мил", "ур"] ∧
    Voice.parse ["иру", "мил", "ур"] =
      some (.active "иру" "ур" ⟨.love, false, .neutral, .implicit, false, none⟩) := by
  decide

/-- A possible situation in which the child loves the man but nobody
    loves the child. Even existence of the proposed agent need not follow. -/
theorem readings_diverge :
    ∃ m : Model Bool, m.noun "иру" false ∧ m.noun "ур" true ∧
      m.relation .love false true ∧ ¬ ∃ x, meaning m "иру" .love x := by
  let m : Model Bool :=
    ⟨fun n x => n = "ир" ∨ (n = "иру" ∧ x = false) ∨ (n = "ур" ∧ x = true),
     fun v x y => v = .love ∧ x = false ∧ y = true⟩
  refine ⟨m, Or.inr (.inl ⟨rfl, rfl⟩), Or.inr (.inr ⟨rfl, rfl⟩), ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, y, noun, _, _, hy⟩
  simp [m, hy] at noun

/-- Explore an ordinary verb root plus all productive nominal suffixes
    and their plurals. The affectionate vocative does not attach to verbs. -/
def verbFamily (root : String) : List String :=
  root :: verbNounSuffixes.flatMap fun s =>
    [root ++ s, root ++ s ++ pluralSuffix]

end Laiu.CompoundExperiment
