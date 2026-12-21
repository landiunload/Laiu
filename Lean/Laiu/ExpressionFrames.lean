import Laiu.Expression

/-! EXPR-02 · experimental. Explicit content frames, no change to ordinary valency. -/
namespace Laiu.ExpressionFrames

open Syntax (Person Time readPerson takeFlag takeTime)
open EmotionalContent (ContentVerb readContentVerb Statement)
open Expression (Strength readStrength Words)

/-- The observer's time belongs only to the imagination operator. -/
inductive Mode where
  | report (verb : ContentVerb)
  | miss | sense | want | suppose
  | imagine (observer : Time)
  deriving DecidableEq, Repr

def Mode.word : Mode → String
  | .report v => v.word
  | .miss => "мэло"
  | .sense => "рис"
  | .want => "ми"
  | .suppose => "тэпо"
  | .imagine _ => "мэти"

def Mode.view : Mode → Words
  | .imagine .implicit => []
  | .imagine t => "эн" :: t.words
  | _ => []

structure Actor where
  who : Person
  time : Time := .implicit
  negative : Bool := false
  deriving DecidableEq, Repr

def Actor.head (a : Actor) (verb : String) : Words :=
  a.who.word :: ((if a.negative then ["ли"] else []) ++ [verb] ++ a.time.words)

structure Attitude where
  actor : Actor
  mode : Mode
  continuing : Bool := false
  level : Option Strength := none
  deriving DecidableEq, Repr

def Attitude.words (a : Attitude) : Words :=
  a.actor.head a.mode.word ++ (if a.continuing then [a.mode.word] else []) ++
    (a.level.map Strength.word).toList ++ a.mode.view

inductive Activity where
  | live | go | returnTo | move | sleep
  deriving DecidableEq, Repr

def Activity.word : Activity → String
  | .live => "вэри"
  | .go => "ки"
  | .returnTo => "роки"
  | .move => "ру"
  | .sleep => "но"

inductive Feature where
  | manner | speed
  deriving DecidableEq, Repr

inductive Target where
  | trace | event
  deriving DecidableEq, Repr

inductive Effect where
  | change | keep
  deriving DecidableEq, Repr

inductive Thought where
  | ordinary (s : Statement)
  | lasting (event : Time)
  | profile (owner : Person) (time : Time) (near : Person)
  | danger (negative : Bool)
  | action (agent : Actor) (verb : Activity)
  | alike (agent : Actor) (verb : Activity) (feature : Feature) (base : Actor) (action : Activity)
  | edit (agent : Actor) (op : Effect) (target : Target)
  | stance (head : Attitude) (child : Thought)
  | source (who : Person) (child : Thought)
  | pair (contrast : Bool) (left right : Thought)
  deriving DecidableEq, Repr

private def frame (ws : Words) := "тэ" :: (ws ++ ["эт"])

def Thought.render : Thought → Words
  | .ordinary s => s.render
  | .lasting t => ["то","лури","ри"] ++ t.words ++ ["ри"]
  | .profile p t q => ["тэсу",p.word] ++ t.words ++ ["лэмэ",q.word]
  | .danger neg => if neg then ["ли","нэпо"] else ["нэпо"]
  | .action a v => a.head v.word
  | .alike a v f b u =>
    a.head v.word ++ ["нал",if f == .manner then "тэпу" else "сиу","эн"] ++ frame (b.head u.word)
  | .edit a op target =>
    a.head (if op == .change then "рувэ" else "лэром") ++
      (if target == .trace then ["роум","си"] else []) ++ ["то","тэвин"]
  | .stance a child => a.words ++ frame child.render
  | .source p child => ["мэн",p.word] ++ frame child.render
  | .pair contrast x y => x.render ++ [if contrast then "эна" else "на"] ++ y.render

private def readActivity : String → Option Activity
  | "вэри" => some .live
  | "ки" => some .go
  | "ру" => some .move
  | "роки" => some .returnTo
  | "но" => some .sleep
  | _ => none

private def readMode (v : String) (xs : Words) : Option (Mode × Words) := do
  match v, xs with
  | "мэти", "эн" :: tail =>
    let (time, rest) := takeTime tail
    guard (time != .implicit)
    return (.imagine time, rest)
  | "мэти", _ => return (.imagine .implicit, xs)
  | "мэло", _ => return (.miss, xs)
  | "рис", _ => return (.sense, xs)
  | "ми", _ => return (.want, xs)
  | "тэпо", _ => return (.suppose, xs)
  | _, _ => return (.report (← readContentVerb v), xs)

private def inside (next : Words → Option Thought) (xs : Words) : Option Thought := do
  let "тэ" :: body := xs | none
  guard (body.getLast? == some "эт")
  next body.dropLast

private def clause (next : Words → Option Thought) (xs : Words) : Option Thought := do
  let p :: body := xs | none
  let who ← readPerson p
  let (neg, body) := takeFlag "ли" body
  let v :: tail := body | none
  let (time, args) := takeTime tail
  let a : Actor := ⟨who, time, neg⟩
  if let some verb := readActivity v then
    if args.isEmpty then return .action a verb
    let "нал" :: f :: "эн" :: rest := args | none
    guard (f == "тэпу" || f == "сиу")
    let .action b u ← inside next rest | none
    return .alike a verb (if f == "тэпу" then .manner else .speed) b u
  if v == "рувэ" || v == "лэром" then
    let op := if v == "рувэ" then Effect.change else .keep
    match args with
    | ["то","тэвин"] => return .edit a op .event
    | ["роум","си","то","тэвин"] => return .edit a op .trace
    | _ => none
  let (still, args) := takeFlag v args
  let level := args.head?.bind readStrength
  let (mode, rest) ← readMode v (if level.isSome then args.tail else args)
  return .stance ⟨a, mode, still, level⟩ (← inside next rest)

/-- Only a whole complement may be a thought. A nominal complement
    (including an omitted object) always runs through the old parser. -/
private def unit (next : Words → Option Thought) (xs : Words) : Option Thought := do
  match xs with
  | ["то","лури","ри",t,"ри"] =>
    let (time, []) := takeTime [t] | none
    return .lasting time
  | ["тэсу",p,t,"лэмэ",q] =>
    let (time, []) := takeTime [t] | none
    return .profile (← readPerson p) time (← readPerson q)
  | ["нэпо"] => return .danger false
  | ["ли","нэпо"] => return .danger true
  | "мэн" :: p :: rest => return .source (← readPerson p) (← inside next rest)
  | _ =>
    if xs.contains "тэ" || xs.any (["вэри","рувэ","лэром"].contains ·) then
      clause next xs
    else
      -- A short intransitive action can also serve as the base of an analogy.
      if let some (.action a v) := clause next xs then return .action a v
      return .ordinary (← EmotionalContent.parse xs)

/-- Split only at the current depth. A conjunction inside a desire
    stays in its scope. Mixed or repeated top-level connectors fail. -/
private def readFuel : Nat → Words → Option Thought
  | 0, _ => none
  | fuel + 1, ws => do
    let chunks := Frames.chunks (← Frames.parse ws)
    let next := unit (readFuel fuel)
    let links := chunks.filter fun x => x == ["на"] || x == ["эна"]
    match links with
    | [] => next ws
    | [link] =>
      let [x,y] := chunks.splitOn link | none
      return .pair (link == ["эна"]) (← next x.flatten) (← next y.flatten)
    | _ => none

def parse (xs : Words) : Option Thought := do
  guard (xs.length ≤ 256)
  readFuel 17 (Pronouns.normalize xs)

theorem clear_preserves (xs : Words) :
    parse (Pronouns.clarify xs) = parse xs := by
  simp [parse, Pronouns.normalize_clarify, Pronouns.clarify_length]

private def moment := ["и","мэло","тэ","то","лури","ри","лэ","ри","эт"]
private def selfThen := ["и","мэло","тэ","тэсу","и","ло","лэмэ","а","эт"]
private def conflict := ["и","тим","тэ","ли","нэпо","эт","эна","и","рис","рис","тэ","нэпо","эт"]
private def desire := ["и","ми","тэ","и","ми","тэ","и","вэри","нал","тэпу","эн","тэ",
  "и","вэри","ло","эт","эт","эт"]
private def memory := ["и","ми","тэ","и","рувэ","роум","си","то","тэвин","на",
  "и","лэром","то","тэвин","эт"]
private def future := ["и","мэти","эн","лу","тэ","и","мэло","лэ","тэ","то","лури",
  "ри","лэ","ри","эт","эт"]

private def me : Actor := { who := .speaker }
private def want : Attitude := { actor := me, mode := .want }

/-- A canonical reading wins before considering any extension. This
    keeps the ordinary argument and binding checks, including empty objects. -/
def read (xs : Words) : Option Thought :=
  match EmotionalContent.parse xs with
  | some s => some (.ordinary s)
  | none => parse xs

theorem nominal_preserved (xs : Words) (s : Statement)
    (accepted : EmotionalContent.parse xs = some s) : read xs = some (.ordinary s) := by
  simp [read, accepted]

/-- One contextually pointed episode and its memory trace, before and after.
    Identifiers are compared only within one component of the same history. -/
abbrev Record := Expression.Recall Nat Nat

structure Model (W : Type) where
  ordinary : Statement → W → Prop
  clock : Time → Nat
  span : W → EventTime.Span
  profile : W → Person → Time → Person → Prop
  danger : W → Prop
  previous : W → W
  attitude : W → Person → Mode → Time → Option Strength → (W → Prop) → Prop
  source : W → Person → (W → Prop) → Prop
  contrast : W → (W → Prop) → (W → Prop) → Prop
  action : W → Person → Time → Activity → Prop
  feature : W → Person → Time → Activity → Feature → Nat
  history : W → Person → Time → Record × Record

variable {W : Type}

def polarity (negative : Bool) (p : Prop) := if negative then ¬p else p

def Actor.meaning (a : Actor) (m : Model W) (w : W) (v : Activity) :=
  polarity a.negative (m.action w a.who a.time v)

def Target.get (goal : Target) (r : Record) :=
  match goal with
  | .trace => r.trace
  | .event => r.event

def editMeaning (op : Effect) (goal : Target) (history : Record × Record) : Prop :=
  match op with
  | .keep => goal.get history.1 = goal.get history.2
  | .change => goal.get history.1 ≠ goal.get history.2

/-- Continuation tests two slices. No interpolation between them.
    Negating a report is different from reporting a negated proposition. -/
def Attitude.meaning (a : Attitude) (m : Model W) (w : W) (child : W → Prop) :=
  let now := fun u => m.attitude u a.actor.who a.mode a.actor.time a.level child
  polarity a.actor.negative (if a.continuing then now w ∧ now (m.previous w) else now w)

def Thought.meaning (m : Model W) : Thought → W → Prop
  | .ordinary s, w => m.ordinary s w
  | .lasting time, w =>
    (m.span w).start < m.clock time ∧ m.clock time < (m.span w).stop
  | .profile p time q, w => m.profile w p time q
  | .danger neg, w => polarity neg (m.danger w)
  | .action a v, w => a.meaning m w v
  | .alike a v f b u, w =>
    a.meaning m w v ∧ b.meaning m w u ∧
      m.feature w a.who a.time v f = m.feature w b.who b.time u f
  | .edit a op target, w => polarity a.negative (editMeaning op target (m.history w a.who a.time))
  | .stance a child, w => a.meaning m w (child.meaning m)
  | .source p child, w => m.source w p (child.meaning m)
  | .pair contrast x y, w =>
    let px := x.meaning m
    let py := y.meaning m
    if contrast then px w ∧ py w ∧ m.contrast w px py else px w ∧ py w

def interpret (m : Model W) (w : W) (xs : Words) : Option Prop :=
  (read xs).map fun t => t.meaning m w

/-- Each theorem starts with the spoken words, not an externally supplied tree. -/
theorem moment_reading (m : Model W) (w : W) :
    interpret m w moment =
      some (m.attitude w .speaker .miss .implicit none (fun u =>
        (m.span u).start < m.clock .present ∧ m.clock .present < (m.span u).stop)) := by rfl

theorem profile_reading (m : Model W) (w : W) :
    interpret m w selfThen =
      some (m.attitude w .speaker .miss .implicit none
        (fun u => m.profile u .speaker .past .listener)) := by rfl

theorem conflict_reading (m : Model W) (w : W) :
    let understand := fun u => m.attitude u .speaker (.report .understand) .implicit none
      (fun z => ¬m.danger z)
    let sense := fun u => m.attitude u .speaker .sense .implicit none m.danger
    let continuing := fun u => sense u ∧ sense (m.previous u)
    interpret m w conflict =
      some (understand w ∧ continuing w ∧ m.contrast w understand continuing) := by rfl

theorem desire_reading (m : Model W) (w : W) :
    interpret m w desire =
      some (m.attitude w .speaker .want .implicit none (fun u =>
        m.attitude u .speaker .want .implicit none (fun z =>
          m.action z .speaker .implicit .live ∧ m.action z .speaker .past .live ∧
          m.feature z .speaker .implicit .live .manner =
            m.feature z .speaker .past .live .manner))) := by rfl

theorem memory_reading (m : Model W) (w : W) :
    interpret m w memory =
      some (m.attitude w .speaker .want .implicit none (fun u =>
        let h := m.history u .speaker .implicit
        h.1.trace ≠ h.2.trace ∧ h.1.event = h.2.event)) := by rfl

theorem future_reading (m : Model W) (w : W) :
    interpret m w future =
      some (m.attitude w .speaker (.imagine .future) .implicit none (fun u =>
        m.attitude u .speaker .miss .present none (fun z =>
          (m.span z).start < m.clock .present ∧ m.clock .present < (m.span z).stop))) := by rfl

/-- Read the observer, feeling and event clocks independently. None is
    resolved relative to another. Omission of the observer marker has
    different syntax and is tested separately below. -/
def perspective (event observer feeling : Time) : Words :=
  ["и","мэти","эн"] ++ observer.words ++ ["тэ","и","мэло"] ++ feeling.words ++
    ["тэ","то","лури","ри"] ++ event.words ++ ["ри","эт","эт"]

theorem perspective_reading (m : Model W) (w : W) (e o f : Time)
    (event : e ≠ .implicit) (observer : o ≠ .implicit) (feeling : f ≠ .implicit) :
    interpret m w (perspective e o f) =
      some (m.attitude w .speaker (.imagine o) .implicit none (fun u =>
        m.attitude u .speaker .miss f none (fun z =>
          (m.span z).start < m.clock e ∧ m.clock e < (m.span z).stop))) := by
  cases e <;> cases o <;> cases f <;> first | contradiction | rfl

/-- A witness separating senses, not a normative psychological model.
    The two worlds disagree on danger, action and the changed memory.
    Desire selects the other world, while sensation can persist in both. -/
private def witness : Model Bool where
  ordinary := fun _ _ => False
  clock := fun t => match t with | .past => 0 | .future => 2 | _ => 1
  span := fun _ => ⟨0,2,by decide⟩
  profile := fun _ p _ q => p = .speaker ∧ q = .listener
  danger := fun w => w = true
  previous := (!·)
  attitude := fun w _ mode _ _ p => match mode with
    | .want => p (!w)
    | .sense => p true
    | .imagine t => t = .future ∧ p w
    | .report .understand => w = false ∧ p w
    | _ => p w
  source := fun w _ p => p w
  contrast := fun _ _ _ => True
  action := fun w _ _ _ => w = false
  feature := fun _ _ _ _ _ => 0
  history := fun w _ _ => (⟨1,2⟩, ⟨1,if w then 3 else 2⟩)

example : interpret witness false moment = some True ∧
    interpret witness false (moment.set 6 "ло") = some False := by
  rw [moment_reading]
  change _ ∧ some (witness.attitude false .speaker .miss .implicit none
    (fun u => (witness.span u).start < witness.clock .past ∧
      witness.clock .past < (witness.span u).stop)) = some False
  simp [witness]

example : interpret witness false selfThen = some True ∧
    interpret witness false ((selfThen.set 4 "а").set 7 "и") = some False := by
  rw [profile_reading]
  change _ ∧ some (witness.profile false .listener .past .speaker) = some False
  simp [witness]

example : interpret witness false conflict = some True ∧ ¬witness.danger false ∧
    interpret witness true ["и","ли","тим","тэ","нэпо","эт"] = some True ∧
    interpret witness true ["и","тим","тэ","ли","нэпо","эт"] = some False := by
  rw [conflict_reading]
  change _ ∧ _ ∧ some (¬witness.attitude true .speaker (.report .understand)
    .implicit none witness.danger) = some True ∧
    some (witness.attitude true .speaker (.report .understand)
      .implicit none (fun u => ¬witness.danger u)) = some False
  simp [witness]

example : interpret witness false desire = some True ∧
    interpret witness false ["и","ми","ми","тэ","и","вэри","нал","тэпу","эн","тэ",
      "и","вэри","ло","эт","эт"] = some False := by
  rw [desire_reading]
  let live := Thought.alike me .live .manner {me with time := .past} .live
  change _ ∧ some (({want with continuing := true} : Attitude).meaning
    witness false (live.meaning witness)) = some False
  simp [witness, live, Thought.meaning, Actor.meaning, Attitude.meaning, want, me, polarity]

example : interpret witness false memory = some True ∧
    (witness.history false .speaker .implicit).1.trace =
      (witness.history false .speaker .implicit).2.trace ∧
    interpret witness false ["и","ми","тэ","и","рувэ","то","тэвин","на",
      "и","лэром","роум","си","то","тэвин","эт"] = some False := by
  rw [memory_reading]
  change _ ∧ _ ∧ some (witness.attitude false .speaker .want .implicit none (fun u =>
    let h := witness.history u .speaker .implicit
    h.1.event ≠ h.2.event ∧ h.1.trace = h.2.trace)) = some False
  simp [witness]

example : interpret witness false future = some True ∧
    interpret witness false (perspective .present .present .future) = some False := by
  rw [future_reading, perspective_reading _ _ _ _ _ (by decide) (by decide) (by decide)]
  simp [witness]

private def valencyMatrix : Option Nat := do
  let mut count := 0
  for p in Person.all do
    for q in Person.all do
      for mode in [Mode.miss, .sense] do
        let child := Thought.action {who := q, time := .future} .go
        let expected := Thought.stance {actor := {who := p}, mode} child
        let ordinary := [p.word,mode.word,q.word]
        let words := [p.word,mode.word,"тэ",q.word,"ки","лу","эт"]
        guard ((EmotionalContent.parse words).isNone && expected.render == words)
        for xs in [words, Pronouns.clarify words] do
          guard (read xs == some expected)
        for xs in [ordinary, Pronouns.clarify ordinary] do
          guard (read xs == (EmotionalContent.parse xs).map Thought.ordinary)
        count := count + 1
  return count

example : valencyMatrix = some 338 := by native_decide

/-- Preserve even the old disagreement on same-person direct objects.
    Whether to restrict рис like мэло is a separate review question. -/
example : read ["и","мэло","и"] = none ∧ (read ["и","рис","и"]).isSome ∧
    (read ["и","мэло","там"]).isSome ∧ (read ["и","рис","ас","а"]).isSome ∧
    (read ["и","мэло"]).isSome ∧ (read ["и","рис"]).isSome ∧
    (read ["и","мэло","тэ","о","пи","а","эт"]).isSome ∧
    read ["и","мэло","а","тэ","о","ки","эт"] = none ∧
    read ["и","рис","ас","тэ","о","ки","эт"] = none ∧
    read ["и","рис","тэ","эт"] = none ∧
    read ["и","рис","тэ","о","ки","эт","а"] = none ∧
    read ["и","мэло","тэ","о","ки"] = none ∧
    read ["и","мэти","эн","тэ","о","ки","эт"] = none := by native_decide

private def restores (ws : Words) : Bool :=
  match read ws with
  | none => false
  | some t => t.render == ws && read (Pronouns.clarify ws) == some t

example : [moment,selfThen,conflict,desire,memory,future,
    ["мэн","о","тэ","у","тэпо","ааму","тэ","а","но","ло","эт","эт"],
    ["у","ру","лу","нал","сиу","эн","тэ","о","ки","ло","эт"]].all restores := by native_decide

/-- Removing эн shifts the act of imagining, never the observer's time. -/
example : read (future.eraseIdx 2) = some (.stance
    {actor := {me with time := .future}, mode := .imagine .implicit}
    (.stance {actor := {me with time := .present}, mode := .miss} (.lasting .present))) := by rfl

end Laiu.ExpressionFrames
