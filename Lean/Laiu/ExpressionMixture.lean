import Laiu.ExpressionJoint
import Laiu.Phonology

/-! EXPR-01/04 · experiment. Two observations, each with its own roles.
    A bare feeling leaves its object unmentioned. No inference of objectlessness. -/
namespace Laiu.ExpressionMixture
open Syntax (Person Time readPerson takeTime takeFlag)
open EmotionalContent (Statement ContentVerb)
open Expression (Words Strength readStrength)
open EventTime (Span)

inductive Target where
  | unspecified
  | person (p : Person)
  | thought (s : Statement)
  deriving DecidableEq, Repr

structure Feeling where
  who : Person
  verb : ContentVerb
  time : Time
  negative : Bool
  strength : Option Strength
  target : Target
  deriving DecidableEq, Repr

inductive Link where
  | both | contrast | together | after
  deriving DecidableEq, Repr

structure Pair where
  link : Link
  left : Feeling
  right : Feeling
  deriving DecidableEq, Repr

private def degree (s : Option Strength) := (s.map Strength.word).toList

def Feeling.words (f : Feeling) (mark : Bool := false) : Words :=
  [f.who.word] ++ (if f.negative then ["ли"] else []) ++ [f.verb.word] ++ f.time.words ++
  match f.target with
  | .unspecified => degree f.strength
  | .person p => (if mark then [Voice.patientMarker] else []) ++ [p.word] ++ degree f.strength
  | .thought s => degree f.strength ++ ["тэ"] ++ s.render ++ ["эт"]

def Pair.full (p : Pair) : Words :=
  match p.link with
  | .together => ["лэлэ"] ++ p.left.words ++ ["на"] ++ p.right.words
  | .after => ["оту","тэ"] ++ p.left.words ++ ["эт",","] ++ p.right.words
  | .both => p.left.words ++ ["на"] ++ p.right.words
  | .contrast => p.left.words ++ ["эна"] ++ p.right.words

private def feelingVerb (v : ContentVerb) := v == .hope || v == .fear

/-- Only simple, explicitly timed propositions in this cross-check. -/
private def supported : Statement → Bool
  | .simple a => ["ки","роки","ру","но"].contains a.verb.word &&
    a.time != .implicit && !a.again && a.phase == .neutral && !a.continuing &&
    !a.result && a.arguments.isEmpty
  | _ => false

private def graded (xs : Words) : Option Strength × Words :=
  match xs.head?.bind readStrength with
  | some s => (some s, xs.tail)
  | none => (none, xs)

/-- For a personal object, ordinary valency and binding still apply.
    Degree follows this object but precedes an entire content frame. -/
def readFeeling (xs : Words) : Option Feeling := do
  let p :: rest := xs | none
  let who ← readPerson p
  let (negative, v :: rest) := takeFlag "ли" rest | none
  let verb ← EmotionalContent.readContentVerb v
  let (time, rest) := takeTime rest
  guard (feelingVerb verb && time != .implicit)
  let (strength, target) ← if rest.contains "тэ" then do
    let (level, "тэ" :: tail) := graded rest | none
    guard (tail.getLast? == some "эт")
    let child ← EmotionalContent.parse tail.dropLast
    guard (supported child)
    pure (level, Target.thought child)
  else do
    let (level, core) := graded rest.reverse
    match ← Modality.readArguments who v time core.reverse with
    | [] => pure (level, Target.unspecified)
    | [.object (.person q) _] => pure (level, Target.person q)
    | _ => none
  return ⟨who,verb,time,negative,strength,target⟩

private def ordered : Time → Time → Bool
  | .past, _ | _, .future | .present, .present => true
  | _, _ => false

/-- A complete report is read without filling in any slot from its neighbour. -/
def readFull (xs : Words) : Option Pair := do
  let (link, left, right) ← match xs with
    | "оту" :: "тэ" :: rest => do
      let [anchor, main] := rest.splitOn "," | none
      guard (anchor.getLast? == some "эт")
      pure (Link.after, anchor.dropLast, main)
    | "лэлэ" :: rest => do
      let [a,b] := rest.splitOn "на" | none
      pure (Link.together,a,b)
    | _ => do
      let contrast := xs.contains "эна"
      let [a,b] := xs.splitOn (if contrast then "эна" else "на") | none
      pure (if contrast then Link.contrast else Link.both,a,b)
  let a ← readFeeling left
  let b ← readFeeling right
  match link with
  | .together => guard (a.time == .present && b.time == .present)
  | .after => guard (ordered a.time b.time)
  | _ => pure ()
  return ⟨link,a,b⟩

/-- Keep the early overt marker. Remove only the two local intensities before
    invoking EXPR-01. The verbs, subject and content must pass its parser. -/
private def joint (xs : Words) : Option Pair := do
  let p :: marker :: x :: tail := xs | none
  guard (marker == "лэ" || marker == "лэлэ")
  let (first, "на" :: y :: rest) := graded tail | none
  let (second, child) := graded rest
  let j ← Expression.readTogether ([p,marker,x,"на",y] ++ child)
  guard (feelingVerb j.first && feelingVerb j.second && supported j.child)
  return ⟨.together, ⟨j.who,j.first,.present,false,first,.thought j.child⟩,
    ⟨j.who,j.second,.present,false,second,.thought j.child⟩⟩

private def change (xs : Words) : Option Pair := do
  let c ← Expression.readChange xs
  guard (supported c.child)
  let sample := fun (pt : Expression.Point) =>
    Feeling.mk c.who c.verb pt.time false (some pt.level) (.thought c.child)
  return ⟨.both,sample c.first,sample c.second⟩

def parse (xs : Words) : Option Pair := do
  guard (xs.length ≤ 26)
  let ws := Pronouns.normalize xs
  readFull ws <|> joint ws <|> change ws

private def deictic (p : Person) := p == .speaker || p == .listener

/-- No silent identity assumption for two third-person tokens. Speakers
    can still utter all 13 pronouns. Automatic shortening here only covers
    unambiguous singular 'I' and 'you' in one face-to-face turn. -/
private def candidate (p : Pair) : Option Words := do
  let .thought (.simple child) := p.left.target | none
  guard (deictic p.left.who && deictic child.subject)
  let a := p.left
  let b := p.right
  let tail := ["тэ"] ++ (Statement.simple child).render ++ ["эт"]
  match p.link with
  | .together => return [a.who.word,"лэ",a.verb.word] ++ degree a.strength ++
      ["на",b.verb.word] ++ degree b.strength ++ tail
  | .both => return [a.who.word,a.verb.word] ++ a.time.words ++ degree a.strength ++
      ["на"] ++ b.time.words ++ degree b.strength ++ tail
  | _ => none

/-- Re-read both surface forms. A shortened sentence never acquires
    simultaneity by guessing it from the two tense labels. -/
def compact? (p : Pair) : Option Words := do
  let ws ← candidate p
  if readFull p.full = some p ∧ parse ws = some p ∧ parse p.full = some p then some ws else none

theorem recovers {p : Pair} {ws : Words} (ok : compact? p = some ws) :
    readFull p.full = some p ∧ parse ws = some p ∧ parse p.full = some p := by
  unfold compact? at ok
  cases h : candidate p with
  | none => simp [h] at ok
  | some xs =>
    simp [h] at ok
    obtain ⟨⟨a,b⟩,rfl⟩ := ok
    exact ⟨a,b⟩

/-- A thought is supplied as its intension. The event is not asserted here. -/
inductive Aim (W : Type) where
  | unspecified
  | person (p : Person)
  | thought (proposition : W → Prop)

structure Model (W : Type) where
  embedded : EmotionalContent.Model W
  inPeriod : W → Time → Span → Prop
  feel : W → Span → Person → ContentVerb → Option Strength → Aim W → Prop
  contrast : W → (W → Prop) → (W → Prop) → Prop

variable {W : Type}

def Target.aim (m : Model W) : Target → Aim W
  | .unspecified => .unspecified
  | .person p => .person p
  | .thought s => .thought (s.meaning m.embedded)

/-- Negation has scope over the feeling at a given interval.
    An omitted degree is not 'weak'. A negated child stays in the aim. -/
def Feeling.holds (f : Feeling) (m : Model W) (s : Span) (w : W) : Prop :=
  let core := m.feel w s f.who f.verb f.strength (f.target.aim m)
  m.inPeriod w f.time s ∧ (if f.negative then ¬core else core)

/-- Evidence is indexed by occurrence. The same words can denote two
    separate observations, even in one tense and with one speaker. -/
def Pair.meaning (p : Pair) (m : Model W) (w : W) (a b : Span) : Prop :=
  let x := p.left.holds m a
  let y := p.right.holds m b
  x w ∧ y w ∧ match p.link with
    | .both => True
    | .contrast => m.contrast w x y
    | .together => EventTime.relates .during a b
    | .after => EventTime.relates .after a b

def interpret (m : Model W) (w : W) (a b : Option Span) (xs : Words) : Option Prop := do
  let p ← parse xs
  return p.meaning m w (← a) (← b)

theorem meaning_preserved {p : Pair} {ws : Words} (ok : compact? p = some ws)
    (m : Model W) (w : W) (a b : Option Span) :
    interpret m w a b ws = interpret m w a b p.full := by
  have full : parse p.full = some p := by
    -- The complete shape and the time/role comparison have both succeeded.
    exact (recovers ok).2.2
  simp [interpret, (recovers ok).2.1, full]

theorem unknown (m : Model W) (w : W) (a b : Option Span) (xs : Words)
    (missing : a = none ∨ b = none) : interpret m w a b xs = none := by
  rcases missing with rfl | rfl
  · cases h : parse xs <;> simp [interpret, h]
  · cases h : parse xs <;> cases a <;> simp [interpret, h]

theorem separate (p : Pair) (m : Model W) (w : W) (a b : Span)
    (seq : ({p with link := .after} : Pair).meaning m w a b) :
    ¬ ({p with link := .together} : Pair).meaning m w a b ∧
    ¬ (Pair.mk .after p.right p.left).meaning m w b a := by
  have disjoint := EventTime.distinct (a := a) (b := b) seq.2.2
  exact ⟨fun h => disjoint.1 h.2.2, fun h => disjoint.2 h.2.2⟩

private def mixed := ["и","лэ","мэу","ааму","на","нэм","ооу","тэ","а","роки","лу","эт"]
private def returnOf (q : Person) (neg : Bool := false) : Statement :=
  .simple ⟨q,neg,false,.neutral,⟨"роки",by decide⟩,.future,false,false,[]⟩

private def hope : Feeling :=
  ⟨.speaker,.hope,.present,false,some .strong,.thought (returnOf .listener)⟩
private def fear : Feeling := {hope with verb := .fear, strength := some .weak}
private def original := Pair.mk .together hope fear

private theorem mixed_read : parse mixed = some original := by native_decide

theorem mixed_meaning (m : Model W) (w : W) (a b : Span) :
    interpret m w (some a) (some b) mixed =
      some ((m.inPeriod w .present a ∧ m.feel w a .speaker .hope (some .strong)
              (.thought ((returnOf .listener).meaning m.embedded))) ∧
            (m.inPeriod w .present b ∧ m.feel w b .speaker .fear (some .weak)
              (.thought ((returnOf .listener).meaning m.embedded))) ∧
            ∃ t, Expression.during t a ∧ Expression.during t b) := by
  rw [← Expression.common_instant]
  unfold interpret
  rw [mixed_read]
  rfl

private def later := ["оту","тэ","и","нэм","ло","эт",",","и","нэм","ло"]

theorem repeated_words (m : Model W) (w : W) (a b : Span) :
    interpret m w (some a) (some b) later =
      some ((m.inPeriod w .past a ∧ m.feel w a .speaker .fear none .unspecified) ∧
            (m.inPeriod w .past b ∧ m.feel w b .speaker .fear none .unspecified) ∧
            a.stop ≤ b.start) := by rfl

private def directed := ["лэлэ","и","нэм","лэ","а","ааму","на","о","нэм","лэ","у","ооу"]

theorem two_targets (m : Model W) (w : W) (a b : Span) :
    interpret m w (some a) (some b) directed =
      some ((m.inPeriod w .present a ∧ m.feel w a .speaker .fear (some .strong) (.person .listener)) ∧
            (m.inPeriod w .present b ∧ m.feel w b .woman .fear (some .weak) (.person .man)) ∧
            EventTime.relates .during a b) := by rfl

/-- A one-branch correction is checked against the former reading.
    Re-reading the entire correction enforces valency and the two clocks. -/
def replaceRight (spoken : Words) (expected value : Feeling) : Option Pair := do
  let pair ← parse spoken
  let updated := {pair with right := value}
  if pair.right = expected ∧ parse updated.full = some updated then some updated else none

theorem untouched {xs : Words} {a b : Feeling} {p : Pair}
    (ok : replaceRight xs a b = some p) :
    parse xs = some {p with right := a} ∧ p.right = b := by
  unfold replaceRight at ok
  cases h : parse xs with
  | none => simp [h] at ok
  | some q =>
    simp [h] at ok
    obtain ⟨⟨rfl,_⟩,rfl⟩ := ok
    exact ⟨rfl,rfl⟩

private def profile (xs : Words) := Phonology.withoutSoundLength (String.join xs)

/-- For a fixed 'I fear ... now' try clear pronouns first, then mark the
    personal object only if it would otherwise sound like an omitted one. -/
private def directCounts : Option (List Nat × Nat) := do
  let mut profiles : List (List String) := [[],[],[],[],[]]
  let mut extra := 0
  for s in [none, some Strength.strong, some .weak] do
    let bare := Feeling.mk .speaker .fear .present false s .unspecified
    for target in Target.unspecified :: (Person.all.erase .speaker).map Target.person do
      let f := {bare with target}
      let clear := Pronouns.clarify f.words
      let mark := Pronouns.clarify (f.words true)
      let risk := target != .unspecified && profile clear == profile bare.words
      if risk then extra := extra + 1
      let forms := [f.words, f.words true, clear, mark, if risk then mark else clear]
      for form in forms do
        guard (readFeeling (Pronouns.normalize form) == some f)
      profiles := List.zipWith (fun acc form => profile form :: acc) profiles forms
  return (profiles.map (·.eraseDups.length), extra)

/-- Cross the two holder positions independently and check the values of
    both strengths. The embedded agent is neither inherited nor exchanged. -/
private def cross : Option Nat := do
  let mut count := 0
  for owner in Person.all do
    for other in Person.all do
      for x in [none, some Strength.strong, some .weak] do
        for y in [none, some Strength.strong, some .weak] do
          for neg in [false,true] do
            let a := {hope with who := owner, strength := x}
            let b := {fear with who := other, strength := y, target := .thought (returnOf .listener neg)}
            let p := Pair.mk .together a b
            guard (parse p.full == some p && parse (Pronouns.clarify p.full) == some p)
            let short := [owner.word,"лэ","мэу"] ++ degree x ++ ["на","нэм"] ++
              degree y ++ ["тэ","а","роки","лу","эт"]
            if owner == other && !neg then guard (parse short == some p)
            let safe := owner == other && !neg && deictic owner
            guard (compact? p == if safe then some short else none)
            count := count + 1
  return count

example : directCounts = some ([19,24,34,39,39],5) ∧ cross = some 3042 := by native_decide

private def indirect := ["и","нэм","лэ","тэ","а","ли","роки","лу","эт"]
private def mood := ["и","нэм","лэ","ааму"]
private def changeWords := ["и","нэм","ло","ааму","на","лэ","ооу","тэ","а","роки","лу","эт"]

example : profile mood = profile ["и","нэм","лэ","а","ааму"] ∧
    profile mood ≠ profile ["и","нэм","лэ","ас","а","ааму"] ∧
    readFeeling mood = some ⟨.speaker,.fear,.present,false,some .strong,.unspecified⟩ ∧
    readFeeling ["и","нэм","лэ","а","ааму"] =
      some ⟨.speaker,.fear,.present,false,some .strong,.person .listener⟩ ∧
    readFeeling ["и","нэм","лэ","и"] = none ∧
    readFeeling ["и","мэу","лэ","а"] = none ∧
    readFeeling ["и","нэм","лэ","ас","ааму"] = none := by native_decide

example : compact? original = some mixed ∧
    (parse changeWords).bind compact? = some changeWords ∧
    (parse changeWords).map (·.link) = some .both ∧
    (parse directed).bind compact? = none ∧
    parse (mixed.eraseIdx 1) = none ∧ parse (mixed.set 4 "эна") = none ∧
    parse (mixed.set 3 "аму") = none ∧ parse mixed.dropLast = none ∧
    parse (later.eraseIdx 6) = none ∧ parse (later.set 4 "лу") = none ∧
    parse (directed.set 3 "ло") = none := by native_decide

private def replacements := [
  {fear with who := .woman}, {fear with negative := true},
  {fear with target := .thought (returnOf .listener true)},
  {fear with target := .thought (returnOf .man)},
  {fear with target := .person .listener}, {fear with target := .unspecified}]

example : replacements.all (fun new =>
    replaceRight mixed fear new == some {original with right := new} &&
    compact? {original with right := new} == none) ∧
    replaceRight mixed hope fear = none ∧
    replaceRight mixed fear {fear with time := .past} = none ∧
    replaceRight mixed fear {fear with target := .person .speaker} = none ∧
    (replaceRight mixed fear {fear with strength := none}).bind compact? =
      some (mixed.eraseIdx 6) := by native_decide

example : parse (mood ++ ["эна"] ++ indirect) =
    some ⟨.contrast,⟨.speaker,.fear,.present,false,some .strong,.unspecified⟩,
      ⟨.speaker,.fear,.present,false,none,.thought (returnOf .listener true)⟩⟩ ∧
    parse (mood ++ ["на"] ++ indirect) =
    some ⟨.both,⟨.speaker,.fear,.present,false,some .strong,.unspecified⟩,
      ⟨.speaker,.fear,.present,false,none,.thought (returnOf .listener true)⟩⟩ := by native_decide
end Laiu.ExpressionMixture
