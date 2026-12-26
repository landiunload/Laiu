import Laiu.NumberWords

/- PUD-02 · experiment. A short *echo* of one rate in a shared comparison.
   A group cue is a single word, not a numerical identifier. The scene, metric
   and observation interval have to be established outside the echo. -/
namespace Laiu.PercentReadback

open NumberWords

inductive Bound where
  | exact | above | justAbove
  deriving DecidableEq, Repr

structure Claim where
  group : String
  bound : Bound
  rate : Nat
  deriving DecidableEq, Repr

def Claim.valid (c : Claim) : Bool :=
  !c.group.isEmpty && (if c.bound == .exact then c.rate ≤ 100 else c.rate < 100)

/-- The repeated *noun* belongs to the prompt, not to the hidden scene. -/
def render (c : Claim) : List String :=
  let quantity := spellQuantity (.fraction c.rate 99)
  let phrase := match c.bound with
    | .exact => quantity
    | .above => "бо" :: quantity
    | .justAbove => "бо" :: (quantity ++ ["виу"])
  "викомам" :: "си" :: c.group :: (phrase ++ ["эм"])

private def parseBody (group : String) (body : List String) : Option Claim := do
  let (bound, words) := match body with
    | "бо" :: rest =>
      match rest.reverse with
      | "виу" :: rev => (Bound.justAbove, rev.reverse)
      | _ => (.above, rest)
    | _ => (Bound.exact, body)
  let some (.fraction n 99) := parseQuantity words | none
  return ⟨group, bound, n⟩

def parse (words : List String) : Option Claim := do
  let "викомам" :: "си" :: group :: tail := words | none
  let "эм" :: body := tail.reverse | none
  let c ← parseBody group body.reverse
  if c.valid && decide (render c = words) then some c else none

theorem restore {words : List String} {c : Claim} (h : parse words = some c) :
    c.valid = true ∧ render c = words := by
  unfold parse at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i test
    cases h
    simpa using test
  · contradiction

structure Scene where
  exchange : Nat
  speaker : String
  listener : String
  measure : String
  day : Nat
  deriving DecidableEq, Repr

structure Topic where
  scene : Scene
  left : Claim
  right : Claim
  deriving DecidableEq, Repr

/-- Two claims about the same named group would leave the echo ambiguous.
    A correction contains the full replacement question to ask again. -/
inductive Result where
  | confirm | repeat (words : List String)
  deriving DecidableEq, Repr

def check (topic : Topic) (current : Scene) (words : List String) : Option Result := do
  guard (current = topic.scene)
  guard (topic.left.valid && topic.right.valid)
  guard (topic.left.group ≠ topic.right.group)
  let c ← parse words
  let original ←
    if c.group = topic.left.group then some topic.left
    else if c.group = topic.right.group then some topic.right
    else none
  return if c = original then .confirm else .repeat (render original)

theorem confirmed {topic : Topic} {current : Scene} {words : List String}
    (h : check topic current words = some .confirm) :
    current = topic.scene ∧ (words = render topic.left ∨ words = render topic.right) := by
  by_cases scene : current = topic.scene
  · refine ⟨scene, ?_⟩
    unfold check at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, parsed, h⟩ := Option.bind_eq_some_iff.mp h
    have eq := (restore parsed).2
    split at h <;> try split at h
    all_goals simp at h
    all_goals first | exact Or.inl (h ▸ eq.symm) | exact Or.inr (h ▸ eq.symm)
  · unfold check at h
    obtain ⟨_, accepted, _⟩ := Option.bind_eq_some_iff.mp h
    simp [guard, scene] at accepted

/-- In a dialogue the listener must not choose one of two active topics by
    guessing which number is plausible. Distinct slots require fresh context. -/
def hear (active : List Topic) (current : Scene) (words : List String) : Option Result := do
  let [topic] := active | none
  guard (!current.measure.isEmpty && !current.speaker.isEmpty && !current.listener.isEmpty)
  guard (current.speaker ≠ current.listener)
  check topic current words

theorem heard_once {active : List Topic} {current : Scene} {words : List String}
    (h : hear active current words = some .confirm) :
    ∃ topic, active = [topic] ∧ current = topic.scene ∧
      (words = render topic.left ∨ words = render topic.right) := by
  unfold hear at h
  split at h <;> try contradiction
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨_, rfl, confirmed h⟩

-- A choice of units for the counterexample, not a definition of "виу".
-- Given a positive tolerance in tenths of a percentage point, two records
-- can even agree on order and closeness but yield different differences.
def fits (margin earth space : Nat) : Prop :=
  700 < earth ∧ earth ≤ 700 + margin ∧ 660 < space ∧ space ≤ 660 + margin ∧
  space < earth ∧ earth - space ≤ 40

theorem no_exact_gap (margin : Nat) (h : 2 ≤ margin) :
    ∃ a b c d, fits margin a b ∧ fits margin c d ∧ a - b ≠ c - d := by
  exact ⟨701,661,701,662, by unfold fits; omega⟩

private def scene : Scene := ⟨1, "A", "B", "вэри", 17⟩
private def exampleTopic : Topic :=
  ⟨scene, ⟨"‹Earth›", .justAbove, 70⟩, ⟨"батус", .justAbove, 66⟩⟩

#guard check exampleTopic scene ("викомам си ‹Earth› бо иким тэл катими виу эм".splitOn " ") == some .confirm

#guard check exampleTopic scene ("викомам си ‹Earth› бо иким ики тэл катими виу эм".splitOn " ") ==
  some (.repeat ("викомам си ‹Earth› бо иким тэл катими виу эм".splitOn " "))
#guard check exampleTopic scene ("викомам си батус бо иким тэл катими виу эм".splitOn " ") ==
  some (.repeat ("викомам си батус бо уким уки тэл катими виу эм".splitOn " "))
#guard check exampleTopic scene ("викомам си батус бо уким уки тэл катими виу эм".splitOn " ") ==
  some .confirm
#guard check exampleTopic scene ("викомам си батус уким уки тэл катими эм".splitOn " ") ==
  some (.repeat (render exampleTopic.right))
#guard parse ("викомам си батус бо иким тэл катими виу эм эт".splitOn " ") == none
#guard parse ("викомам си батус бо иким тэл кити виу эм".splitOn " ") == none
#guard parse ("бо иким тэл катими виу эм".splitOn " ") == none
#guard parse ("викомам си батус бо ики иким тэл катими виу эм".splitOn " ") == none
#guard parse ("викомам си батус бо катими тэл катими виу эм".splitOn " ") == none

private def matrix : Bool := Id.run do
  for rate in [0:101] do
    for bound in [Bound.exact, .above, .justAbove] do
      for group in ["батус", "‹Earth›", "‹Mars›"] do
        let c : Claim := ⟨group, bound, rate⟩
        let xs := render c
        let allowed := rate < 100 || bound == .exact
        if parse xs != (if allowed then some c else none) then return false
        let reply := check exampleTopic scene xs
        if !allowed || group == "‹Mars›" then
          if reply.isSome then return false
        else
          let goal := if group == "батус" then exampleTopic.right else exampleTopic.left
          if reply != some (if goal == c then .confirm else .repeat (render goal)) then
            return false
  let echo := render exampleTopic.left
  if hear [exampleTopic] scene echo != some .confirm then return false
  if (hear [] scene echo).isSome then return false
  if (hear [exampleTopic, {exampleTopic with left := ⟨"‹Earth›", .exact, 77⟩}] scene echo).isSome then
    return false
  for unknown in [{scene with listener := "A"}, {scene with measure := ""}] do
    if (hear [{exampleTopic with scene := unknown}] unknown echo).isSome then return false
  for changed in [{scene with exchange := 2}, {scene with day := 1}, {scene with speaker := "B"},
      {scene with listener := "C"}, {scene with measure := "другое"}] do
    if (check exampleTopic changed echo).isSome then return false
  return (check {exampleTopic with right := exampleTopic.left} scene echo).isNone

#guard matrix

end Laiu.PercentReadback
