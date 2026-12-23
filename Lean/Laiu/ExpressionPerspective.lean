import Laiu.ExpressionFrames
import Laiu.ExpressionContext
import Laiu.WarmTurns

/-! EXPR-02 · experiment. Re-anchoring a remembered perspective.
    Explicit marks refer to the current utterance. A tick supplied by
    the caller is additional evidence, never inferred from tense alone. -/
namespace Laiu.ExpressionPerspective

open Syntax (Person Time)
open Expression (Words)
open ExpressionFrames (Actor Thought)
open ExpressionContext (Scene)

/-- All points use one externally supplied discrete timeline. -/
def mark (origin tick : Int) : Time :=
  if tick < origin then .past else if origin < tick then .future else .present

theorem translation (s t d : Int) : mark (s+d) (t+d) = mark s t := by
  simp [mark]

/-- Unknown dates are allowed. A proposed exact tick must fit the old words. -/
def shift (s u : Int) (t : Time) (date : Option Int) : Option Time :=
  match date with
  | some d => if mark s d = t then some (mark u d) else none
  | none => match t with
    | .present => some (mark u s)
    | .past => if s ≤ u then some .past else none
    | .future => if u ≤ s then some .future else none
    | .implicit => none

def fits (s : Int) (t : Time) (date : Option Int) (d : Int) : Prop :=
  mark s d = t ∧ (date = none ∨ date = some d)

private theorem before (s : Int) : mark s (s-1) = .past := by
  simp [mark, show s-1 < s by omega]

private theorem later (s : Int) : mark s (s+1) = .future := by
  simp [mark, show ¬s+1 < s by omega, show s < s+1 by omega]

private theorem same (s : Int) : mark s s = .present := by
  simp [mark]

/-- If the algorithm returns a mark, some compatible date exists and
    *every* compatible date has that mark at the new point of speech. -/
theorem safe {s u : Int} {t v : Time} {date : Option Int}
    (h : shift s u t date = some v) :
    (∃ d, fits s t date d) ∧ ∀ d, fits s t date d → mark u d = v := by
  cases date with
  | some d =>
    simp [shift] at h
    obtain ⟨eq, rfl⟩ := h
    exact ⟨⟨d, eq, Or.inr rfl⟩, fun x hx => by
      have := Option.some.inj (hx.2.resolve_left (by simp))
      subst x
      rfl⟩
  | none =>
    simp only [fits, true_or, and_true]
    cases t with
    | implicit => contradiction
    | present =>
      simp [shift] at h
      subst v
      refine ⟨⟨s, same s⟩, ?_⟩
      intro d hd
      unfold mark at hd
      split at hd <;> try contradiction
      split at hd <;> try contradiction
      exact congrArg (mark u) (show d = s by omega)
    | past =>
      simp [shift] at h
      obtain ⟨le, rfl⟩ := h
      refine ⟨⟨s-1, before s⟩, ?_⟩
      intro d hd
      unfold mark at hd
      split at hd
      · simp [mark, show d < u by omega]
      split at hd <;> contradiction
    | future =>
      simp [shift] at h
      obtain ⟨le, rfl⟩ := h
      refine ⟨⟨s+1, later s⟩, ?_⟩
      intro d hd
      unfold mark at hd
      split at hd <;> try contradiction
      split at hd <;> try contradiction
      simp [mark, show ¬d < u by omega, show u < d by omega]

/-- Conversely, a refusal for an explicit mark with no date is necessary.
    Two possible originals would require different words now. -/
theorem ambiguous {s u : Int} {t : Time} (explicit : t ≠ .implicit)
    (h : shift s u t none = none) :
    ∃ x y, mark s x = t ∧ mark s y = t ∧ mark u x ≠ mark u y := by
  cases t with
  | implicit => contradiction
  | present => contradiction
  | past =>
    simp [shift] at h
    refine ⟨u, u-1, ?_, ?_, by simp [same, before]⟩
    · simp [mark, h]
    · simp [mark, show u-1 < s by omega]
  | future =>
    simp [shift] at h
    refine ⟨u, u+1, ?_, ?_, by simp [same, later]⟩
    · simp [mark, h, show ¬u < s by omega]
    · simp [mark, show ¬u+1 < s by omega, show s < u+1 by omega]

/-- Only one separately identified third party in this trial. Her identity
    is supplied afresh in each scene, never guessed from the word «о». -/
structure Context where
  scene : Scene
  grid : Nat
  episode : Nat
  woman : Option Nat := none

def Context.ref (c : Context) : Person → Option Nat
  | .speaker => some c.scene.speaker
  | .listener => some c.scene.listener
  | .woman => c.woman
  | _ => none

def Context.distinct (c : Context) : Bool :=
  c.scene.speaker != c.scene.listener && c.woman != some c.scene.speaker &&
    c.woman != some c.scene.listener

def rename (a b : Context) (p : Person) : Option Person := do
  guard (a.distinct && b.distinct)
  let id ← a.ref p
  let [q] := [Person.speaker, .listener, .woman].filter (fun x => b.ref x == some id)
    | none
  return q

theorem same_person {a b : Context} {p q : Person} (h : rename a b p = some q) :
    ∃ n, a.ref p = some n ∧ b.ref q = some n := by
  simp [rename, Option.bind_eq_some_iff] at h
  obtain ⟨_,n,hn,hq⟩ := h
  split at hq <;> try contradiction
  rename_i _ hxs
  cases hq
  have mem : q ∈ [Person.speaker,.listener,.woman].filter (fun y => b.ref y == some n) := by
    rw [hxs]
    simp
  exact ⟨n, hn, by simpa using (List.mem_filter.mp mem).2⟩

/-- Only the points that need disambiguation must be provided. -/
structure Dates where
  event : Option Int := none
  observer : Option Int := none
  feeling : Option Int := none
  imagining : Option Int := none
  memory : Option Int := none

/-- Transform the parsed tree. The original memory, imaginative act and
    feeling can have different subjects. Never silently discard a modifier. -/
private def move (a b : Context) (d : Dates) (tree : Thought) : Option Thought := do
  let .stance ⟨m, .report .remember, false, none⟩
      (.stance ⟨i, .imagine observer, false, none⟩
        (.stance ⟨f, .miss, false, none⟩ (.lasting event))) := tree | none
  let rebase := shift a.scene.instant b.scene.instant
  let actor := fun (x : Actor) (date : Option Int) => do
    let who ← rename a b x.who
    let time ← rebase x.time date
    pure {x with who, time}
  return .stance ⟨← actor m d.memory, .report .remember, false, none⟩
    (.stance ⟨← actor i d.imagining, .imagine (← rebase observer d.observer), false, none⟩
      (.stance ⟨← actor f d.feeling, .miss, false, none⟩ (.lasting (← rebase event d.event))))

/-- An indirect report of the earlier speaker's statement. It does not
    turn the listener's testimony into their own asserted memory. -/
def relay (a b : Context) (d : Dates) (xs : Words) : Option Words := do
  guard (a.grid = b.grid ∧ a.episode = b.episode)
  let memory ← move a b d (← ExpressionFrames.read xs)
  let who ← rename a b .speaker
  let time := mark b.scene.instant a.scene.instant
  let msg := Thought.stance { actor := {who, time}, mode := .report .say } memory
  guard (ExpressionFrames.read msg.render == some msg)
  return msg.render

private def first : Context := ⟨⟨1,10,7,8⟩,42,3,none⟩
private def next : Context := ⟨⟨1,11,8,9⟩,42,3,some 7⟩

private def heard : Words :=
  ["и","ро","лэ","тэ","и","мэти","ло","эн","лу","тэ","и","мэло","лэ",
   "тэ","то","лури","ри","лэ","ри","эт","эт","эт"]

private def told : Words :=
  ["о","мит","ло","тэ","о","ро","ло","тэ","о","мэти","ло","эн","лэ","тэ",
   "о","мэло","ло","тэ","то","лури","ри","ло","ри","эт","эт","эт","эт"]

private def tomorrow : Dates := {observer := some 11}

example : relay first next tomorrow heard = some told ∧
    relay first next {} heard = none ∧
    relay first next {observer := some 12} heard = some (told.set 12 "лу") ∧
    relay first next {observer := some 10} heard = none ∧
    relay first next {tomorrow with imagining := some 11} heard = none ∧
    relay first next {tomorrow with event := some 9} heard = none ∧
    relay first next {tomorrow with memory := some 9} heard = none ∧
    relay first next {tomorrow with feeling := some 9} heard = none := by native_decide

/-- All five marks remain inside the reported content. The reporting verb
    has a further clock. The event mark samples an interval, not its start. -/
theorem report_meaning {W : Type} (m : ExpressionFrames.Model W) (w : W) :
    ExpressionFrames.interpret m w told =
      some (m.attitude w .woman (.report .say) .past none (fun a =>
        m.attitude a .woman (.report .remember) .past none (fun b =>
          m.attitude b .woman (.imagine .present) .past none (fun c =>
            m.attitude c .woman .miss .past none (fun z =>
              (m.span z).start < m.clock .past ∧ m.clock .past < (m.span z).stop))))) := by
  rfl

example : (WarmTurns.beats heard, (heard.map String.length).sum) = (25,47) ∧
    (WarmTurns.beats told, (told.map String.length).sum) = (30,57) := by native_decide

private def reversed : Context := {first with scene := first.scene.reverse}

-- A new speaker need not imply a new instant. Replacing just the observer
-- or feeler must not relabel the other participants.
example : relay first reversed {} heard =
      some (["а","мит","лэ","тэ"] ++ ExpressionContext.flip heard ++ ["эт"]) ∧
    relay first next tomorrow (heard.set 4 "а") = some (told.set 8 "и") ∧
    relay first next tomorrow (heard.set 10 "а") = some (told.set 14 "и") ∧
    relay first next tomorrow (heard.set 0 "а") = some (told.set 4 "и") ∧
    relay first {next with episode := 4} tomorrow heard = none ∧
    relay first {next with grid := 43} tomorrow heard = none ∧
    relay first {next with woman := none} tomorrow heard = none ∧
    relay first {next with woman := some 8} tomorrow heard = none ∧
    relay first {next with woman := some 42} tomorrow heard = none ∧
    relay first next tomorrow (heard.set 4 "о") = none := by native_decide

-- Remove «эн» but keep «лу». This grammatical sentence moves the act
-- of imagination into the future and gives no observer mark at all.
private def noView : Words :=
  ["и","ро","лэ","тэ","и","мэти","лу","тэ","и","мэло","лэ",
   "тэ","то","лури","ри","лэ","ри","эт","эт","эт"]

private def withView : Words := noView.insertIdx 6 "эн"

example : ExpressionFrames.read withView = some
      (.stance ⟨⟨.speaker,.present,false⟩,.report .remember,false,none⟩
        (.stance ⟨⟨.speaker,.implicit,false⟩,.imagine .future,false,none⟩
          (.stance ⟨⟨.speaker,.present,false⟩,.miss,false,none⟩ (.lasting .present)))) ∧
    ExpressionFrames.read noView = some
      (.stance ⟨⟨.speaker,.present,false⟩,.report .remember,false,none⟩
        (.stance ⟨⟨.speaker,.future,false⟩,.imagine .implicit,false,none⟩
          (.stance ⟨⟨.speaker,.present,false⟩,.miss,false,none⟩ (.lasting .present)))) ∧
    relay first next {observer := some 11, imagining := some 12} noView = none ∧
    relay first next tomorrow heard.dropLast = none ∧
    relay first next tomorrow (heard.eraseIdx 12) = none ∧
    relay first next tomorrow (heard.set 1 "мит") = none ∧
    relay first next tomorrow (heard.insertIdx 12 "мэло") = none := by native_decide

/- Perturb a single absolute point at a time around the original utterance
   (10), then change only the reporting instant. The input is edited by
   word position. Its meaning is checked by role at both ends. -/
private inductive Axis where
  | memory | imagining | observer | feeling | event
  deriving DecidableEq

private def axes : List Axis := [.memory,.imagining,.observer,.feeling,.event]

private def slot : Axis → Nat
  | .memory => 2
  | .imagining => 6
  | .observer => 8
  | .feeling => 12
  | .event => 17

private def tick (changed : Axis) (d : Int) (axis : Axis) : Int :=
  if axis = changed then d else
  match axis with
  | .imagining => 9
  | .observer => 11
  | _ => 10

private def expected (p : Person) (s : Int) (date : Axis → Int) : Thought :=
  let atTime := fun a => mark s (date a)
  .stance ⟨⟨p,atTime .memory,false⟩,.report .remember,false,none⟩
    (.stance ⟨⟨p,atTime .imagining,false⟩,.imagine (atTime .observer),false,none⟩
      (.stance ⟨⟨p,atTime .feeling,false⟩,.miss,false,none⟩ (.lasting (atTime .event))))

private def check (axis : Axis) (d : Int) (s : Nat) : Bool := Id.run do
  let some word := (mark 10 d).words.head? | return false
  let xs := heard.set (slot axis) word
  let date := tick axis d
  let all : Dates := ⟨some (date .event),some (date .observer),some (date .feeling),
                      some (date .imagining),some (date .memory)⟩
  let b := {next with scene.instant := s}
  let target := Thought.stance ⟨⟨.woman,mark s 10,false⟩,.report .say,false,none⟩
      (expected .woman s date)
  return ExpressionFrames.read xs == some (expected .speaker 10 date) &&
    relay first b all xs == some target.render &&
    ExpressionFrames.read target.render == some target &&
    ((relay first b {} xs).isSome ==
      (axes.all fun a => (shift 10 s (mark 10 (date a)) none).isSome))

private def instants : List Nat := [8,9,10,11,12]

example : axes.length * instants.length * instants.length = 125 ∧
    axes.all (fun a => instants.all fun d => instants.all fun s => check a d s) := by
  native_decide

private def withoutDates (s : Nat) : Nat := Id.run do
  let mut n := 0
  for a in axes do
    for d in instants do
      let xs := heard.set (slot a) ((mark 10 d).words.headD "")
      if (relay first {next with scene.instant := s} {} xs).isSome then n := n+1
  return n

example : instants.map withoutDates = [3,3,25,3,3] := by native_decide

end Laiu.ExpressionPerspective
