import Laiu.YesNoQuestions

/-! Speech choices for a direct, singular addressee. The ordinary parser
    still accepts both spellings. A bare and a marked question compete
    against every admitted reading, even those the selector never emits. -/
namespace Laiu.QuestionSpeech

open YesNoQuestions Phonology

abbrev Words := List String

def normalize : Predicate → Predicate
  | .emotion a => .emotion {a with arguments := a.arguments.map Modality.Argument.semantic}
  | p => p

def content (u : Utterance) : Utterance := {u with predicate := normalize u.predicate}

def read (ws : Words) := (parseAddressed (some .one) ws).map content

/-- Interpret the emotion branch through its existing scope semantics.
    Other predicates remain structurally identical for any interpretation. -/
def holds (i : Modality.Interpretation) (other : Predicate → Prop) : Predicate → Prop
  | .emotion a => a.denotation i
  | p => other p

private theorem normalize_holds (i : Modality.Interpretation) (other : Predicate → Prop)
    (p : Predicate) : holds i other (normalize p) ↔ holds i other p := by
  cases p <;> try exact Iff.rfl
  have stable : Modality.Argument.semantic ∘ Modality.Argument.semantic =
      Modality.Argument.semantic := by
    funext a
    cases a <;> rfl
  simp [normalize, holds, Modality.SimpleAction.denotation, List.map_map, stable]

theorem same_question {a b : Utterance} (eq : content a = content b)
    (i : Modality.Interpretation) (other : Predicate → Prop) :
    a.question = b.question ∧ (holds i other a.predicate ↔ holds i other b.predicate) := by
  have same : normalize a.predicate = normalize b.predicate := congrArg Utterance.predicate eq
  have marker := congrArg Utterance.question eq
  refine ⟨marker, ?_⟩
  rw [← normalize_holds i other a.predicate, ← normalize_holds i other b.predicate, same]

structure Form where
  verb : String
  negative : Bool
  time : Syntax.Time
  object : Option String
  question : Particles.Question
  deriving DecidableEq, Repr

def Form.words (f : Form) (marked : Bool) : Words :=
  (if f.negative then ["ли"] else []) ++ [f.verb] ++ f.time.words ++
  (if marked && f.object.isSome then [Voice.patientMarker] else []) ++
  f.object.toList ++ [f.question.word]

/-- The suffix length is zero for joined speech. A nonzero value is one
    audible break before that many words. It adds no written punctuation. -/
abbrev Sound := String × String

def sound (ws : Words) (suffix : Nat) : Sound :=
  let n := ws.length - suffix
  (withoutSoundLength (String.join (ws.take n)), withoutSoundLength (String.join (ws.drop n)))

abbrev Index := Std.HashMap Sound (List Utterance)

private def addReading (ws : Words) (u : Utterance) (acc : Index) (cut : Nat) : Index :=
  acc.alter (sound ws cut) (fun prev => some (u :: prev.getD []))

/-- Include competing breaks at ALL internal word boundaries. A listener
    does not know which break, if any, the speaker intended to protect. -/
def includeForm (idx : Index) (ws : Words) : Index :=
  match read ws with
  | none => idx
  | some u => (List.range ws.length).foldl (addReading ws u) idx

/-- Require at least one successful parse and agreement across the bucket. -/
def decode (idx : Index) (s : Sound) : Option Utterance := do
  let some (u :: rest) := idx[s]? | none
  if rest.all (· == u) then some u else none

theorem unanimous {idx : Index} {s : Sound} {u : Utterance} (ok : decode idx s = some u) :
    ∃ readings, idx[s]? = some readings ∧ u ∈ readings ∧ ∀ v ∈ readings, v = u := by
  unfold decode at ok
  split at ok
  · rename_i head rest found
    split at ok
    · rename_i agree
      obtain rfl := Option.some.inj ok
      refine ⟨_,found,by simp,?_⟩
      simpa [List.all_eq_true] using agree
    · contradiction
  · contradiction

structure Choice where
  marked : Bool
  suffix : Nat
  deriving DecidableEq, Repr

def choices (f : Form) (brief : Bool) : List Choice :=
  let bare : Choice := ⟨false,0⟩
  let marked : Choice := ⟨true,0⟩
  if f.object.isNone then
    if f.time == .implicit then [bare,⟨false,1⟩] else [bare,⟨false,1⟩,⟨false,2⟩]
  else
  let cuts : List Choice := [⟨false,1⟩,⟨false,2⟩]
  let start := if brief then bare :: cuts ++ [marked] else bare :: marked :: cuts
  start ++ [⟨true,1⟩,⟨true,2⟩]

def clear (idx : Index) (f : Form) (u : Utterance) (c : Choice) : Bool :=
  let ws := f.words c.marked
  read ws == some u && decode idx (sound ws c.suffix) == some u &&
    (unwantedResemblance ws).isNone

def select (idx : Index) (f : Form) (brief : Bool) : Option Choice := do
  let u ← read (f.words false)
  (choices f brief).find? (clear idx f u)

theorem selection {idx : Index} {f : Form} {brief : Bool} {c : Choice}
    (ok : select idx f brief = some c) :
    ∃ u, read (f.words false) = some u ∧ read (f.words c.marked) = some u ∧
      decode idx (sound (f.words c.marked) c.suffix) = some u ∧ c ∈ choices f brief := by
  obtain ⟨u,parse,h⟩ := Option.bind_eq_some_iff.mp ok
  have good := List.find?_some h
  simp [clear] at good
  exact ⟨u,parse,good.1.1,good.1.2,List.mem_of_find?_eq_some h⟩

theorem marked_only_if_needed {idx : Index} {f : Form} {c : Choice}
    (ok : select idx f true = some c) (marked : c.marked = true) :
    ∃ u, read (f.words false) = some u ∧
      ∀ alt ∈ choices f true, alt.marked = false → clear idx f u alt = false := by
  obtain ⟨u,parse,h⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨u,parse,?_⟩
  by_cases empty : f.object.isNone = true
  · have member := List.mem_of_find?_eq_some h
    by_cases active : f.time = .implicit
    · simp [choices,empty,active] at member
      rcases member with rfl|rfl <;> contradiction
    · simp [choices,empty,active] at member
      rcases member with rfl|rfl|rfl <;> contradiction
  · simp [choices,empty,List.find?_cons] at h
    split at h
    · cases h; contradiction
    rename_i h0
    split at h
    · cases h; contradiction
    rename_i h1
    split at h
    · cases h; contradiction
    rename_i h2
    simpa [choices,empty] using And.intro h0 (And.intro h1 h2)

def verbs := [Voice.Verb.see,.hear,.listen,.build,.love,.know].map Voice.Verb.word ++
  Modality.emotionalVerbs

def objects : List (Option String) :=
  none :: (Syntax.Person.all.map (some ∘ Syntax.Person.clearWord)) ++
    Morphology.nounForms.map (some ∘ Morphology.NounForm.word)

def forms := verbs.flatMap fun verb =>
  [false,true].flatMap fun neg =>
    [Syntax.Time.implicit,.past,.present,.future].flatMap fun time =>
      objects.flatMap fun obj =>
        [Particles.Question.neutral,.biased .confirm,.biased .deny].map fun q =>
          Form.mk verb neg time obj q

private def has (idx : Index) (key : Sound) (u : Utterance) : Prop :=
  u ∈ (idx[key]?).getD []

private theorem keeps {idx : Index} {s : Sound} {u : Utterance}
    (h : has idx s u) (ws : Words) (v : Utterance) (cuts : List Nat) :
    has (cuts.foldl (addReading ws v) idx) s u := by
  refine List.foldlRecOn (motive := fun m => has m s u) _ _ h ?_
  intro m prev i _
  unfold has addReading
  rw [Std.HashMap.getElem?_alter]
  split
  · rename_i eq
    rw [eq_of_beq eq]
    exact List.mem_cons_of_mem _ prev
  · exact prev

private theorem keeps_form {idx : Index} {s : Sound} {u : Utterance}
    (h : has idx s u) (ws : Words) : has (includeForm idx ws) s u := by
  unfold includeForm
  split
  · exact h
  · exact keeps h _ _ _

private theorem inserts (idx : Index) {ws : Words} {u : Utterance}
    (ok : read ws = some u) (cut : Nat) (lt : cut < ws.length) :
    has (includeForm idx ws) (sound ws cut) u := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp (List.mem_range.mpr lt)
  unfold includeForm
  rw [ok]
  change has ((List.range ws.length).foldl (addReading ws u) idx) _ _
  rw [eq,List.foldl_append,List.foldl_cons]
  apply keeps
  simp [has,addReading]

private def addRow (idx : Index) (f : Form) :=
  let next := includeForm idx (f.words false)
  if f.object.isSome then includeForm next (f.words true) else next

def buildIndex (rows : List Form) : Index := rows.foldl addRow {}

private theorem indexed {rows : List Form} {f : Form} (member : f ∈ rows) (mark : Bool)
    {u : Utterance} (ok : read (f.words mark) = some u) (cut : Nat)
    (lt : cut < (f.words mark).length) :
    has (buildIndex rows) (sound (f.words mark) cut) u := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp member
  unfold buildIndex
  rw [List.foldl_append,List.foldl_cons]
  refine List.foldlRecOn (motive := fun m => has m (sound (f.words mark) cut) u) _ _ ?_ ?_
  · unfold addRow
    split
    · cases mark
      · exact keeps_form (inserts _ ok cut lt) _
      · exact inserts _ ok cut lt
    · rename_i empty
      have eq : f.words mark = f.words false := by simp [Form.words,empty]
      rw [eq] at ok lt ⊢
      exact inserts _ ok cut lt
  · intro m prev row _
    unfold addRow
    split
    · exact keeps_form (keeps_form prev _) _
    · exact keeps_form prev _

/-- Even a rival spelling that would never be recommended is counted.
    The rival may put a break at any word boundary, or pronounce all words
    together. No assumption that the competing speakers use the same policy. -/
theorem no_rival {rows : List Form} {f rival : Form} {brief : Bool} {c : Choice}
    (ok : select (buildIndex rows) f brief = some c) (member : rival ∈ rows)
    (mark : Bool) (cut : Nat) (lt : cut < (rival.words mark).length)
    {a b : Utterance} (source : parseAddressed (some .one) (f.words false) = some a)
    (other : parseAddressed (some .one) (rival.words mark) = some b)
    (same : sound (f.words c.marked) c.suffix = sound (rival.words mark) cut) :
    content a = content b := by
  obtain ⟨u,reading,_,dec,_⟩ := selection ok
  simp [read,source] at reading
  subst u
  rw [same] at dec
  obtain ⟨rs,found,_,all⟩ := unanimous dec
  have seen := indexed member mark (u := content b) (by simp [read,other]) cut lt
  unfold has at seen
  rw [found] at seen
  exact (all _ seen).symm

/-- Keep the onset of a time word distinct when its entire contribution
    would disappear between the verb and the question particle. -/
def timeBreak (f : Form) : Nat :=
  if f.time != .implicit &&
    sound (f.words false) 0 == sound ({f with time := .implicit}.words false) 0
  then 2 else 0

/-- Only for an agreed reading exercise. Leave the slot empty when there
    is no object. Require overt objects to survive uncoordinated speech.
    In free speech use select, which can explicitly decline a reading. -/
def rehearse (idx : Index) (f : Form) (brief : Bool) : Option Choice :=
  if f.object.isNone then
    (read (f.words false)).map (fun _ => ⟨false,timeBreak f⟩)
  else select idx f brief

theorem selected_meaning {idx : Index} {f : Form} {brief : Bool} {c : Choice}
    (ok : rehearse idx f brief = some c) (i : Modality.Interpretation)
    (other : Predicate → Prop) :
    ∃ a b, parseAddressed (some .one) (f.words false) = some a ∧
      parseAddressed (some .one) (f.words c.marked) = some b ∧
      a.question = b.question ∧ (holds i other a.predicate ↔ holds i other b.predicate) := by
  suffices ∃ u, read (f.words false) = some u ∧ read (f.words c.marked) = some u by
    obtain ⟨u,h,k⟩ := this
    obtain ⟨a,ha,ea⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨b,hb,eb⟩ := Option.map_eq_some_iff.mp k
    exact ⟨a,b,ha,hb,same_question (ea.trans eb.symm) i other⟩
  unfold rehearse at ok
  split at ok
  · obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨u,h,h⟩
  · obtain ⟨u,h,k,_⟩ := selection ok
    exact ⟨u,h,k⟩

end Laiu.QuestionSpeech
