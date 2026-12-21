import Laiu.Compared

/-! DEG-02 and LAB24-01. Isolated experiments. Neither changes DEG-01. -/
namespace Laiu.DegreeReview
open Syntax Modality Morphology

abbrev Words := List String

/-- Use the same typed predicate parser for both experiments. Extra roles,
    including an unattached spatial source, are not part of one property. -/
private def property? (p : Person) (t : Time) (ws : Words) : Option PropertyPhrase := do
  let [.property prop] ← readArguments p "ри" t ws | none
  guard prop.meaning.isSome
  return prop

namespace Attribute

inductive Scope where
  | word | group
  deriving DecidableEq, Repr

structure Reading where
  property : PropertyPhrase
  clear : Bool
  target : NounPhrase
  deriving DecidableEq, Repr

def Reading.phrase (r : Reading) : NounPhrase :=
  let ref := match r.property.reference with
    | some (.person p) => [if r.clear then p.clearWord else p.word]
    | some (.nominal np) => np.words
    | none => []
  let modifier := AdjectiveModifier.mk r.property.adjective r.property.degree ref
  { r.target with adjectives := modifier :: r.target.adjectives }

/-- The extension is limited to the first, explicitly anchored modifier.
    The reference and all remaining modifiers use the existing NP grammar.
    Try every boundary. No longest-match preference. -/
def candidates (scope : Scope) (xs : Words) : List Reading :=
  (List.range' 1 (xs.length - 1)).filterMap fun n => do
    let left := xs.take n
    let prop ← property? .speaker .implicit left
    let ref ← prop.reference
    guard (prop.degree.isSome && (scope == .group || ref.words.length == 1))
    let target ← readNounPhrase (xs.drop n)
    let clear := match ref with
      | .person p => left.getLast? != some p.word
      | _ => false
    return ⟨prop, clear, target⟩

def parse (scope : Scope) (xs : Words) : Option Reading :=
  match candidates scope xs with
  | [r] => if r.phrase.words = xs then some r else none
  | _ => none

theorem single_boundary {scope xs r} (h : parse scope xs = some r) :
    candidates scope xs = [r] ∧ r.phrase.words = xs := by
  unfold parse at h
  split at h
  · split at h <;> simp_all
  · contradiction

example :
    (parse .word ["ув","лик","эн","там","ир"]).map Reading.phrase =
      readNounPhrase ["ув","лик","эн","там","ир"] ∧
    readNounPhrase ["ув","лик","эн","сим","ир","ир"] = none ∧
    parse .word ["ув","лик","эн","сим","ир","ир"] = none ∧
    parse .group ["ув","лик","эн","сим","ир","ир"] = some
      ⟨⟨"лик", some .more, some (.nominal ⟨[⟨"сим",none,[]⟩],⟨"ир",.singular⟩⟩)⟩,
       false, ⟨[],⟨"ир",.singular⟩⟩⟩ := by native_decide

example : (parse .group ["ув","лик","эн","ир","сим","ир"]).map (·.target.words) =
    some ["сим","ир"] ∧
    (parse .group ["нал","ва","ов","ол","эн","там","тив","тамам"]).map
      (·.property.reference.map Participant.words) = some (some ["ов","ол","эн","там","тив"]) ∧
    [["ув","лик","эн","сим","ир"], ["ув","лик","эн","там","ир","ир"],
     ["ув","лик","эн","эн","там","ир"], ["нал","лик","ир"],
     ["лиик","ин","ир"], ["ов","ва","ин","там","ир"]].all
      (fun xs => (parse .group xs).isNone) := by native_decide

/-- Even two unique written parses can merge without timing and spaces. -/
example :
    let a := ["ув","нар","эн","сим","ил","или"]
    let b := ["ув","нар","эн","сим","или","или"]
    (parse .group a).isSome ∧ (parse .group b).isSome ∧
    parse .group a ≠ parse .group b ∧
    Phonology.withoutSoundLength (String.join a) =
      Phonology.withoutSoundLength (String.join b) := by native_decide

private def degrees := [AdjectiveDegree.more, .less, .equative, .superlative]

/-- Independently generate outer heads and inner referents. Check surface,
    semantic attachment, old parser, and rejection of the missing outer head. -/
def matrix : Option (Nat × Nat) := do
  let plain := ((Person.all.map Person.word ++ Person.all.map Person.clearWord).eraseDups ++
                nounForms.map NounForm.word).map (fun w => [w])
  let qualified := adjectives.flatMap fun a => [[a,"ир"],[a,"тамам"]]
  let mut old := 0
  let mut extended := 0
  for d in degrees do
    for adj in adjectives do
      for ref in plain ++ qualified do
        let lhs := d.words adj (some ref)
        guard (parse .group lhs).isNone
        for head in ["ир","тивам"] do
          let ws := lhs ++ [head]
          let r ← parse .group ws
          let single := parse .word ws
          let legacy := readNounPhrase ws
          guard (r.target.words == [head] && r.phrase.words == ws &&
                 r.phrase.adjectives == [⟨adj, some d, ref⟩] &&
                 r.property.reference.map Participant.words == some (Pronouns.normalize ref) &&
                 (MorphemeSemantics.NounPhrase.adjectiveMeanings r.phrase).isSome)
          if ref.length == 1 then
            guard (single == some r && legacy == some r.phrase)
            old := old + 1
          else
            guard (single.isNone && legacy.isNone)
            extended := extended + 1
  return (old, extended)

example : matrix = some (8160, 2304) := by native_decide

end Attribute

namespace Shared

/-- Only more and less take the common «эн». An omitted reference denotes
    a contextual value, never automatically the last explicit reference. -/
structure Axis where
  more : Bool
  adjective : String
  reference : Option Participant
  deriving DecidableEq, Repr

def Axis.words (a : Axis) (hideRef : Bool) : Words :=
  let d : AdjectiveDegree := if a.more then .more else .less
  d.words a.adjective (if hideRef then none else a.reference.map Participant.words)

private def readAxis (p : Person) (t : Time) (ws : Words) : Option Axis := do
  let prop ← property? p t ws
  let some d := prop.degree | none
  guard (d == .more || d == .less)
  return ⟨d == .more, prop.adjective, prop.reference⟩

structure Chain where
  subject : Person
  time : Time
  connector : Logic.Connector
  axes : List Axis
  deriving DecidableEq, Repr

def Chain.start (c : Chain) := [c.subject.word,"ри"] ++ c.time.words

private def Chain.body (c : Chain) (hideRef : Bool) :=
  [c.connector.word].intercalate (c.axes.map (·.words hideRef))

/-- A competing economical baseline: one copula, independent references. -/
def Chain.repeated (c : Chain) : Words := c.start ++ c.body false

def Chain.framed (c : Chain) : Option Words := do
  let a :: _ :: _ := c.axes | none
  let ref ← a.reference
  guard (c.axes.all (·.reference == some ref))
  return c.start ++ ["тэ"] ++ c.body true ++ ["эт","эн"] ++ ref.words

/-- Two distinct input grammars. The framed reader passes the actual tail
    to DEG-01 for each member. No preselected connector, member count or key. -/
def parse (framed : Bool) (xs : Words) : Option Chain := do
  let subj :: "ри" :: rest := xs | none
  let p ← readPerson (Pronouns.normalizeWord subj)
  let (t, rest) := takeTime rest
  let (body, tail) ← if framed then do
      let "тэ" :: rest := rest | none
      let [body, "эн" :: ref] := rest.splitOn "эт" | none
      guard (!ref.isEmpty && !body.contains "эн")
      pure (body, "эн" :: ref)
    else pure (rest, [])
  let op ← body.findSome? Logic.readConnector
  let parts := body.splitOn op.word
  guard (parts.length ≥ 2)
  let axes ← parts.mapM fun ws => readAxis p t (ws ++ tail)
  return ⟨p,t,op,axes⟩

structure Scale (D : Type) where
  denote : Participant → D
  context : String → D
  level : Logic.Tense → String → D → Int

def truth {D : Type} (m : Scale D) (c : Chain) : Bool :=
  c.connector.eval (c.axes.map fun a =>
    let level := m.level c.time.resolved a.adjective
    let x := level (m.denote (.person c.subject))
    let y := level ((a.reference.map m.denote).getD (m.context a.adjective))
    if a.more then decide (x > y) else decide (x < y))

def beats (ws : Words) : Nat := (ws.map Phonology.vowelBeats).sum

private def improves (xs ys : Words) : Prop :=
  beats ys < beats xs ∧ ys.length ≤ xs.length ∧
  (Phonology.sharedVowelBoundaries ys).length ≤ (Phonology.sharedVowelBoundaries xs).length ∧
  (Phonology.sharedConsonantBoundaries ys).length ≤ (Phonology.sharedConsonantBoundaries xs).length ∧
  (Phonology.unwantedResemblance ys).isNone

private instance (xs ys : Words) : Decidable (improves xs ys) := by
  unfold improves
  infer_instance

/-- Resolving every occurrence is a requirement on the shared scene, separate
    from literal equality of the descriptions. Unknown identity blocks merging. -/
abbrev Identify := Nat → Participant → Option Nat

def Chain.agreed (c : Chain) (identify : Identify) : Bool :=
  match c.axes.mapIdxM (fun i a => a.reference.bind (identify i)) with
  | some (first :: rest) => rest.all (· == first)
  | _ => false

/-- Only compare two experimental readings of a closed statement. Keep
    original spelling on a tie, a changed spelling of a pronoun, or doubt. -/
def compact (identify : Identify) (xs : Words) : Words :=
  match parse false xs with
  | none => xs
  | some c =>
    match c.framed with
    | none => xs
    | some ys =>
      if c.repeated = xs ∧ c.agreed identify ∧ parse true ys = some c ∧ improves xs ys then ys else xs

theorem preserved {identify : Identify} {xs : Words} (cut : compact identify xs ≠ xs) {D : Type} (m : Scale D) :
    ∃ c, parse false xs = some c ∧ parse true (compact identify xs) = some c ∧
      (parse false xs).map (truth m) = some (truth m c) ∧
      (parse true (compact identify xs)).map (truth m) = some (truth m c) ∧
      beats (compact identify xs) < beats xs ∧ c.agreed identify := by
  unfold compact at *
  split <;> rename_i h
  · simp_all
  split
  · simp_all
  split
  · rename_i ok
    rw [h,ok.2.2.1]
    exact ⟨_,rfl,rfl,rfl,rfl,ok.2.2.2.1,ok.2.1⟩
  · simp_all

private def exampleScale : Scale Nat where
  denote
    | .person .speaker => 0
    | _ => 1
  context _ := 2
  level _ adj x := if adj == "лик" then (if x == 0 then 3 else if x == 1 then 2 else 9)
                   else if x == 0 then 3 else 5

/-- Deleting the brackets produces a grammatical contextual first axis in
    the competing parser. The two truth values really differ. -/
example :
    (parse true ["и","ри","тэ","ув","лик","на","ов","сим","эт","эн","а"]).map
      (truth exampleScale) = some true ∧
    (parse false ["и","ри","ув","лик","на","ов","сим","эн","а"]).map
      (truth exampleScale) = some false ∧
    parse true ["и","ри","ув","лик","на","ов","сим","эн","а"] = none := by native_decide

example : [["и","ри","тэ","ув","лик","на","ов","сим","эн","а"],
    ["и","ри","тэ","ув","лик","эн","у","на","ов","сим","эт","эн","а"],
    ["и","ри","тэ","ув","лик","на","ли","ов","сим","эт","эн","а"],
    ["и","ри","тэ","ув","лик","на","ов","сим","эу","ув","ви","эт","эн","а"],
    ["и","ри","тэ","ув","лик","эт","эн","а"],
    ["и","ри","тэ","ув","лик","на","ов","сим","эт"],
    ["и","ли","ри","тэ","ув","лик","на","ов","сим","эт","эн","а"],
    ["и","ри","тэ","нал","лик","на","ов","сим","эт","эн","а"],
    ["и","ри","тэ","ув","лик","на","ов","сим","эт","эн","сим"],
    ["и","ри","тэ","ув","лик","на","ов","сим","эт","эн","а","ир"]].all
      (fun xs => (parse true xs).isNone) := by native_decide

/-- The earlier comparison omitted final «эт». The second baseline only
    elides the repeated subject, so each independent verb states its time. -/
def Chain.pass24 (c : Chain) : Words :=
  [c.subject.word,"тэ","ри"] ++ c.time.words ++
    [c.connector.word,"ри"].intercalate (c.axes.map (·.words false))

def Chain.ordinary (c : Chain) : Words :=
  c.subject.word :: [c.connector.word].intercalate
    (c.axes.map fun a => ["ри"] ++ c.time.words ++ a.words false)

private def oneReferent : Identify := fun _ _ => some 1

private def rows (ref : Participant) (triples : Bool) : List (List Axis) :=
  let axes := adjectives.flatMap fun a =>
    [Axis.mk true a (some ref), Axis.mk false a (some ref)]
  if triples then
    let subset := (axes.zipIdx.filter (·.2 % 4 == 0)).map Prod.fst
    subset.flatMap fun x => subset.flatMap fun y => subset.map fun z => [x,y,z]
  else axes.flatMap fun x => axes.map fun y => [x,y]

/-- Words are reparsed on both paths. The original JS test covers five
    subjects and five simple references. Here we vary reference complexity. -/
def matrix (triples : Bool) (ref : Participant) : Option (Nat × Nat × Nat) := do
  let mut total := 0
  let mut shorter := 0
  let mut selected := 0
  for axes in rows ref triples do
    for op in [Logic.Connector.all, .any, .one] do
      for t in [Time.implicit, .past, .future] do
        let c : Chain := ⟨.speaker,t,op,axes⟩
        let xs := c.repeated
        let ys ← c.framed
        guard (parse false xs == some c && parse true ys == some c)
        let saved := (axes.length - 1) * (1 + beats ref.words)
        guard (beats ys + saved == beats xs + 2 &&
          beats c.pass24 == beats xs + axes.length &&
          beats c.ordinary == beats xs + (axes.length - 1) * (1 + beats t.words))
        total := total + 1
        if beats ys < beats xs then shorter := shorter + 1
        if compact oneReferent xs == ys then selected := selected + 1
  return (total,shorter,selected)

private def qualified : Participant :=
  .nominal ⟨[⟨"сим",none,[]⟩],⟨"ир",.singular⟩⟩

private def counts :=
  [false,true].flatMap fun triples =>
    [Participant.person .listener, qualified].map (matrix triples)

example : counts =
    [some (5184,0,0), some (5184,5184,5184),
     some (1944,1944,1944), some (1944,1944,1944)] := by native_decide

example :
    let xs := ["и","ри","ув","лик","эн","сим","ир","на","ов","ол","эн","сим","ир"]
    compact (fun _ _ => none) xs = xs ∧
    compact (fun i _ => some i) xs = xs ∧
    compact oneReferent ["и","ри","ув","лик","эн","сим","ир","на","ов","ол","эн","сим","ир"] =
    ["и","ри","тэ","ув","лик","на","ов","ол","эт","эн","сим","ир"] ∧
    [["и","ри","ув","лик","эн","сим","ир","на","ов","ол","эн","сим","ур"],
     ["и","ри","ув","лик","на","ов","ол","эн","сим","ир"],
     ["и","ри","ув","лик","эн","а","на","ов","ол","эн","а"]].all
      (fun xs => compact oneReferent xs == xs) := by native_decide

end Shared

end Laiu.DegreeReview
