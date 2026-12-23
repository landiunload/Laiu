import Laiu.ExpressionFrames
import Laiu.ExpressionContext

/-! 2ж. An optional, stricter reading of analogies. Does not replace the
    ordinary parser, EXPR-02, or the adjective grammar. -/
namespace Laiu.ExpressionAnalogy
open Syntax (Person Travel Time Relation Place)
open ExpressionFrames (Actor Activity)

abbrev Words := List String
abbrev Path := Relation × Place

inductive Action where
  | motion (verb : Travel) (path : Option Path)
  | live | sleep
  deriving DecidableEq, Repr

def Action.activity : Action → Activity
  | .motion .go _ => .go
  | .motion .move _ => .move
  | .motion .returnTo _ => .returnTo
  | .live => .live
  | .sleep => .sleep

def Action.path : Action → Option Path
  | .motion _ edge => edge
  | _ => none

structure Event where
  who : Person
  time : Time
  act : Action
  deriving DecidableEq, Repr

def Event.actor (e : Event) : Actor := ⟨e.who,e.time,false⟩

def Event.words (e : Event) : Words :=
  e.actor.head e.act.activity.word ++ Syntax.spatialWords e.act.path

/-- Only simple positive actions. A stopped, hypothetical or negated motion
    does not supply a measured speed merely by being syntactically present. -/
def readEvent (xs : Words) : Option Event := do
  let ws := Pronouns.normalize xs
  if let some p := Syntax.parse ws then
    guard (!p.negative && p.phase == .neutral && !p.result)
    return ⟨p.person,p.time,.motion p.travel p.spatial⟩
  let who :: v :: rest := ws | none
  let (t, []) := Syntax.takeTime rest | none
  let act ← match v with
    | "вэри" => some Action.live
    | "но" => some .sleep
    | _ => none
  return ⟨← Syntax.readPerson who,t,act⟩

/-- A manner is a category. Only a speed is ordered. -/
inductive Ground where
  | manner
  | speed (order : Ordering)
  deriving DecidableEq, Repr

def Ground.words : Ground → Words
  | .manner => ["нал","тэпу"]
  | .speed .eq => ["нал","сиу"]
  | .speed .lt => ["ов","сиу"]
  | .speed .gt => ["ув","сиу"]

inductive Basis where
  | single (g : Ground)
  | both (speed : Ordering)
  deriving DecidableEq, Repr

structure Claim where
  target : Event
  basis : Basis
  source : Event
  deriving DecidableEq, Repr

/-- A speed comparison is restricted to motions. The two other activities
    allow only a comparison of manner, within the same activity. -/
def Claim.supported (c : Claim) : Bool :=
  match c.target.act, c.source.act with
  | .motion .., .motion .. => true
  | .live, .live | .sleep, .sleep => c.basis == .single .manner
  | _, _ => false

private def atom (t : Event) (g : Ground) (s : Event) : Words :=
  t.words ++ g.words ++ ["эн","тэ"] ++ s.words ++ ["эт"]

def Claim.full (c : Claim) : Words :=
  match c.basis with
  | .single g => atom c.target g c.source
  | .both order =>
    atom c.target .manner c.source ++ ["на"] ++ atom c.target (.speed order) c.source

def Claim.short (c : Claim) : Words :=
  match c.basis with
  | .single _ => c.full
  | .both order =>
    c.target.words ++ ["тэ","нал","тэпу","на"] ++ (Ground.speed order).words ++
      ["эт","эн","тэ"] ++ c.source.words ++ ["эт"]

private def readSpeed : String → Option Ordering
  | "нал" => some .eq
  | "ов" => some .lt
  | "ув" => some .gt
  | _ => none

private def readGround : Words → Option Ground
  | ["нал","тэпу","эн"] => some .manner
  | [marker,"сиу","эн"] => (readSpeed marker).map Ground.speed
  | _ => none

private def readSource (ws : Words) : Option Event := do
  guard (ws.getLast? == some "эт")
  readEvent ws.dropLast

/-- Split at the opening frame, not at «эн», which may also mark a
    departure point on either side. Each clause must consume its input. -/
def readOne (xs : Words) : Option Claim := do
  let [head, body] := xs.splitOn "тэ" | none
  let n := head.length - 3
  let t ← readEvent (head.take n)
  let g ← readGround (head.drop n)
  let c : Claim := ⟨t,.single g,← readSource body⟩
  guard c.supported
  return c

/-- Parse two complete assertions independently before matching their
    directed endpoints. Reversing just one assertion is not a valid fold. -/
def readFull (xs : Words) : Option Claim := do
  guard (xs.length ≤ 256)
  match xs.splitOn "на" with
  | [one] => readOne one
  | [a,b] =>
    let some ⟨t, .single .manner, s⟩ := readOne a | none
    let some ⟨u, .single (.speed order), v⟩ := readOne b | none
    guard (t == u && s == v)
    return ⟨t,.both order,s⟩
  | _ => none

/-- The shared form has its own parser and never expands to words to call
    readFull. Both the comparison boundary and the feature order are fixed. -/
def readShort (xs : Words) : Option Claim := do
  guard (xs.length ≤ 256)
  let [target, ["нал","тэпу","на",marker,"сиу","эт","эн"], source] := xs.splitOn "тэ" | none
  let c : Claim := ⟨← readEvent target, .both (← readSpeed marker), ← readSource source⟩
  guard c.supported
  return c

def parse (xs : Words) : Option Claim := readFull xs <|> readShort xs

/-! Structural transfer preserves the directed role of a location. Replacing
    a landmark is explicit. Never infer a new destination from a source. -/
structure Mapping where
  who : Person
  time : Time
  verb : Travel
  landmark : Option Place
  deriving DecidableEq, Repr

def transfer (base : Event) (m : Mapping) (basis : Basis) : Option Claim := do
  let .motion _ path := base.act | none
  let moved ← match path, m.landmark with
    | some (r,_), some p => some (some (r,p))
    | none, none => some none
    | _, _ => none
  return ⟨⟨m.who,m.time,.motion m.verb moved⟩,basis,base⟩

theorem keeps_role {base m basis c} (ok : transfer base m basis = some c) :
    c.source = base ∧ c.basis = basis ∧
    c.target.act.path.map Prod.fst = base.act.path.map Prod.fst ∧
    c.target.act.path.map Prod.snd = m.landmark := by
  rcases base with ⟨p,t,a⟩
  cases a with
  | motion _ path =>
    cases path <;> cases h : m.landmark <;> simp [transfer,h] at ok <;>
      subst c <;> simp [Action.path]
  | _ => simp [transfer] at ok

/-- Refuse a structural analogy when one link is absent or reversed.
    Explicitly comparing a single measured feature remains possible. -/
def mapping (c : Claim) : Option Mapping := do
  let .motion v edge := c.target.act | none
  let m := Mapping.mk c.target.who c.target.time v (edge.map Prod.snd)
  guard (transfer c.source m c.basis == some c)
  return m

/-! Facts come from a supplied scene. Missing facts and missing properties
    are unknown. Two absent values can never establish an analogy. -/
structure Facts where
  occurs : Bool
  manner : Option String
  speed : Option Nat

abbrev Scene := Event → Option Facts

private def jointly : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def evaluate (scene : Scene) (c : Claim) : Option Bool := do
  guard c.supported
  let x := scene c.target
  let y := scene c.source
  if x.any (fun f => !f.occurs) || y.any (fun f => !f.occurs) then return false
  let t ← x
  let s ← y
  let manner : Option Bool := do return (← t.manner) == (← s.manner)
  let speed : Option Ordering := do return compare (← t.speed) (← s.speed)
  match c.basis with
  | .single .manner => manner
  | .single (.speed ord) => return (← speed) == ord
  | .both ord => jointly manner (speed.map (· == ord))

def interpret (scene : Scene) (ws : Words) : Option Bool :=
  (parse ws).bind (evaluate scene)

/-- Both grounds must be verified, even if they are pronounced only once. -/
theorem both_true (scene : Scene) (t s : Event) (ord : Ordering)
    (ok : (Claim.mk t (.both ord) s).supported = true) :
    evaluate scene ⟨t,.both ord,s⟩ = some true ↔
      evaluate scene ⟨t,.single .manner,s⟩ = some true ∧
      evaluate scene ⟨t,.single (.speed ord),s⟩ = some true := by
  have hm : (Claim.mk t (.single .manner) s).supported = true := by
    unfold Claim.supported at *
    cases h₁ : t.act <;> cases h₂ : s.act <;> simp_all
  have hs : (Claim.mk t (.single (.speed ord)) s).supported = true := by
    unfold Claim.supported at *
    cases h₁ : t.act <;> cases h₂ : s.act <;> simp_all
  cases ht : scene t <;> cases hb : scene s <;>
    simp [evaluate, ok,hm,hs,ht,hb,guard]
  rename_i a b
  cases a.manner <;> cases b.manner <;> cases a.speed <;> cases b.speed <;>
    simp_all [jointly] <;> grind [jointly]

def beats (xs : Words) := (xs.map Phonology.vowelBeats).sum

abbrev Scope := Option ExpressionContext.Scene

private def safe (first second : Scope) (xs : Words) (c : Claim) : Prop :=
  first.isSome ∧ first = second ∧ c.full = xs ∧
    readShort c.short = some c ∧ readFull c.short = none ∧
    beats c.short < beats xs ∧
    (Phonology.sharedVowelBoundaries c.short).length ≤ (Phonology.sharedVowelBoundaries xs).length ∧
    (Phonology.sharedConsonantBoundaries c.short).length ≤
      (Phonology.sharedConsonantBoundaries xs).length ∧
    (Phonology.unwantedResemblance c.short).isNone

private instance (first second : Scope) (xs : Words) (c : Claim) :
    Decidable (safe first second xs c) := by
  unfold safe
  infer_instance

/-- No automatic fold across an unconfirmed scene or an explicit clear
    spelling that would be lost in normalized rendering. -/
def compact (first second : Scope) (xs : Words) : Words :=
  match readFull xs with
  | none => xs
  | some c => if safe first second xs c then c.short else xs

theorem preserved {first second xs} (cut : compact first second xs ≠ xs) (scene : Scene) :
    ∃ c, readFull xs = some c ∧ readShort (compact first second xs) = some c ∧
      interpret scene xs = interpret scene (compact first second xs) ∧
      beats (compact first second xs) < beats xs ∧ first.isSome ∧ first = second := by
  unfold compact at *
  split <;> rename_i h
  · simp_all
  split
  · rename_i c ok
    obtain ⟨known,same,_,short,exclude,len,_⟩ := ok
    exact ⟨c,h,short,by simp [interpret,parse,h,exclude,short],len,known,same⟩
  · simp_all

private def left : Event := ⟨.listener,.future,.motion .move (some (.direction,.house))⟩
private def right : Event := ⟨.speaker,.past,.motion .returnTo (some (.direction,.garden))⟩
private def exampleMap : Mapping := ⟨.listener,.future,.move,some .house⟩

private def slow := ["а","ру","лу","куа","там","тэ","нал","тэпу","на","ов","сиу","эт",
  "эн","тэ","и","роки","ло","куа","тив","эт"]
private def full := ["а","ру","лу","куа","там","нал","тэпу","эн","тэ","и","роки","ло",
  "куа","тив","эт","на","а","ру","лу","куа","там","ов","сиу","эн","тэ","и","роки","ло",
  "куа","тив","эт"]
private def speed := ["а","ру","лу","куа","там","нал","сиу","эн","тэ","и","роки","ло",
  "куа","тив","эт"]
private def manner := speed.set 6 "тэпу"
private def scope : ExpressionContext.Scene := ⟨1,2,3,4⟩

example : readShort slow = some ⟨left,.both .lt,right⟩ ∧ readFull full = readShort slow ∧
    (parse slow).bind mapping = some exampleMap ∧
    transfer right exampleMap (.both .lt) = parse slow ∧
    compact (some scope) (some scope) full = slow ∧
    compact none none full = full ∧
    compact (some scope) (some scope.reverse) full = full ∧
    compact (some scope) (some {scope with instant := 5}) full = full ∧
    compact (some scope) (some {scope with place := 6}) full = full := by native_decide

/-- «From» versus «to»: speed can still be compared, but the edge cannot
    be silently carried over. Two explicit comparisons with changed endpoints
    likewise cannot be read as a single shared pair. -/
example : (parse (speed.set 3 "эн")).isSome ∧
    (parse (speed.set 3 "эн")).bind mapping = none ∧
    transfer right {exampleMap with landmark := none} (.both .lt) = none ∧
    (readFull (full.set 18 "эн")).isNone ∧
    (readFull (full.set 15 "и")).isNone ∧
    (readFull (full.set 26 "лэ")).isNone ∧
    (readFull (full.set 28 "ти")).isNone := by native_decide

private def scene (t s : Facts) : Scene := fun e =>
  if e == left then some t else if e == right then some s else none

private def walking : Facts := ⟨true,some "пешком",some 5⟩
private def onFoot := scene { walking with speed := some 3 } walking
private def byBoat := scene { walking with manner := some "на лодке" } walking

/-- Equality of one coordinate does not imply equality of the other.
    No fact about speed follows from the analogy when the field is missing. -/
example : interpret onFoot manner = some true ∧ interpret onFoot speed = some false ∧
    interpret byBoat manner = some false ∧ interpret byBoat speed = some true ∧
    interpret onFoot slow = some true ∧ interpret onFoot full = some true ∧
    interpret onFoot (slow.set 9 "ув") = some false ∧
    interpret byBoat slow = some false ∧
    interpret (scene {walking with speed := none} {walking with speed := none}) speed = none ∧
    interpret (scene {walking with occurs := false} walking) speed = some false ∧
    interpret (fun e => if e == left then some {walking with occurs := false} else none)
      slow = some false ∧
    interpret (fun _ => none) slow = none := by native_decide

/-- «нал» without a feature, missing brackets, crossing activity domains,
    and comparison of negated events are all refused in this stricter layer. -/
example : [speed.eraseIdx 6, speed.eraseIdx 7, slow.eraseIdx 5, slow.eraseIdx 11,
    slow.dropLast, slow.set 7 "сиу", slow.set 6 "ов", slow.set 8 "эу",
    ["а","но","нал","сиу","эн","тэ","и","но","ло","эт"],
    ["а","ки","нал","тэпу","эн","тэ","и","но","ло","эт"],
    ["а","ли","ки","нал","сиу","эн","тэ","и","ли","ки","ло","эт"]].all
      (fun xs => (parse xs).isNone) := by native_decide

private def motions : List Action := [.motion .go none, .motion .move none, .motion .returnTo none]

/-- Independently compare both single grounds with the EXPR-02 parser. -/
def original : Option Nat := do
  let mut count := 0
  for p in Person.all do
    for q in Person.all do
      for a in motions ++ [.live,.sleep] do
        for b in motions ++ [.live,.sleep] do
          for g in [Ground.manner,.speed .eq] do
            let t : Event := ⟨p,.future,a⟩
            let s : Event := ⟨q,.past,b⟩
            let c : Claim := ⟨t,.single g,s⟩
            if !c.supported then
              guard (parse c.full).isNone
              continue
            let f := if g == .manner then ExpressionFrames.Feature.manner else .speed
            let old := ExpressionFrames.Thought.alike t.actor a.activity f s.actor b.activity
            guard (parse c.full == some c && ExpressionFrames.read c.full == some old &&
                   old.render == c.full)
            count := count + 1
  return count

def pairs : Option Nat := do
  let mut count := 0
  for p in Person.all do
    for q in Person.all do
      for path in [none, some Relation.direction, some .source, some .location] do
        let s : Event := ⟨q,.past,.motion .returnTo (path.map (·, .garden))⟩
        let m : Mapping := ⟨p,.future,.move,path.map (fun _ => .house)⟩
        for order in [Ordering.lt,.eq,.gt] do
          let c ← transfer s m (.both order)
          guard (mapping c == some m && readShort c.short == some c &&
                 readFull c.full == some c && readShort c.full == none &&
                 readFull c.short == none && readShort (Pronouns.clarify c.short) == some c &&
                 readFull (Pronouns.clarify c.full) == some c &&
                 compact (some scope) (some scope) c.full == c.short)
          count := count + 1
  return count

example : original = some 3380 ∧ pairs = some 2028 := by native_decide

/-- A known counterexample dominates even if the other event is unknown.
    The disjunction intentionally covers both lookup orders. -/
theorem absent {scene : Scene} {c : Claim} {f : Facts}
    (admissible : c.supported) (no : f.occurs = false)
    (missing : scene c.target = some f ∨ scene c.source = some f) :
    evaluate scene c = some false := by
  rcases missing with h | h <;> simp [evaluate,admissible,guard,h,no]

private def states : List (Option Facts) :=
  [none,some ⟨false,none,none⟩,some ⟨true,none,none⟩,some {walking with speed := some 3},
   some walking,some ⟨true,some "на лодке",some 3⟩,some ⟨true,none,some 3⟩,
   some {walking with speed := none}]

private def bases : List Basis :=
  [.single .manner, .single (.speed .lt), .single (.speed .eq), .single (.speed .gt),
   .both .lt, .both .eq, .both .gt]

private def reversed : Basis → Basis
  | .single .manner => .single .manner
  | .single (.speed ord) => .single (.speed ord.swap)
  | .both ord => .both ord.swap

/-- For each ground count true / false / unknown. Reversing the direction
    of comparison swaps strict inequalities, even under partial evidence. -/
def outcomes : Option (List (Nat × Nat × Nat × Nat)) :=
  bases.mapM fun basis => do
    let mut yes := 0
    let mut no := 0
    let mut unknown := 0
    -- Exactly 64 ternary digits, one per ordered pair. Cross-check all cells, not only totals.
    let mut signature := 0
    let c : Claim := ⟨left,basis,right⟩
    for t in states do
      for s in states do
        let observations : Scene := fun e => if e == left then t else if e == right then s else none
        let result := evaluate observations c
        guard (interpret observations c.full == result && interpret observations c.short == result &&
               evaluate observations ⟨right,reversed basis,left⟩ == result)
        signature := signature * 3 + match result with
          | some true => 2
          | some false => 1
          | none => 0
        match result with
        | some true => yes := yes + 1
        | some false => no := no + 1
        | none => unknown := unknown + 1
    return (yes,no,unknown,signature)

example : outcomes = some [
    (10, 21, 33, 381782067274947850453534831751),
    (3, 28, 33, 381782067274799578619328179664),
    (10, 21, 33, 381782067274921885580231402769),
    (3, 28, 33, 381782067274749573339013634076),
    (1, 31, 32, 381782067274799578618208610633),
    (3, 25, 36, 381782067274894090273695386811),
    (1, 31, 32, 381782067274749569102613633591)] := by native_decide

end Laiu.ExpressionAnalogy
