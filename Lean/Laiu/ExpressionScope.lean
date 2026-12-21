import Laiu.ExpressionFrames

/-! 2д · эксперимент. Одна последовательность вложений с явным источником,
    отношением и действием. Вопрос охватывает всю последовательность. -/
namespace Laiu.ExpressionScope

open Syntax (Person)
open Expression (Strength Words)
open ExpressionFrames (Mode Actor Attitude Activity Thought Model)
open Particles (Question Answer)

inductive Degree where
  | none
  | confidence (value : Strength)
  | intensity (value : Strength)
  deriving Repr, DecidableEq

def degree (a : Attitude) : Option Degree :=
  match a.level, a.mode with
  | none, _ => some .none
  | some d, .suppose | some d, .report .believe => some (.confidence d)
  | some d, .report .fear | some d, .report .hope
  | some d, .miss | some d, .want => some (.intensity d)
  | _, _ => none

inductive Layer where
  | source (who : Person)
  | stance (head : Attitude) (strength : Degree)
  deriving Repr, DecidableEq

structure Reading where
  layers : List Layer
  actor : Actor
  action : Activity
  question : Option Question := none
  deriving Repr, DecidableEq

def Reading.thought (r : Reading) : Thought :=
  r.layers.foldr (fun l body => match l with
    | .source p => .source p body
    | .stance a _ => .stance a body) (.action r.actor r.action)

def Reading.words (r : Reading) : Words :=
  r.thought.render ++ (r.question.map Question.word).toList

private def layers : Thought → Option Reading
  | .action a v => some ⟨[], a, v, none⟩
  | .source p t => do
    let r ← layers t
    return { r with layers := .source p :: r.layers }
  | .stance a t => do
    let r ← layers t
    let d ← degree a
    return { r with layers := .stance a d :: r.layers }
  | _ => none

def parse (xs : Words) : Option Reading := do
  guard (xs.length ≤ 256)
  let q := xs.getLast?.bind Particles.readQuestion
  let body := if q.isSome then xs.dropLast else xs
  let tree ← ExpressionFrames.parse body
  let r ← layers tree
  match r.layers with
  | [] => none
  | .source _ :: _ => guard q.isNone
  | _ => pure ()
  let result := {r with question := q}
  guard (result.words == Pronouns.normalize xs && result.thought == tree)
  return result

/-- Only the question's scope is answered. Its expected answer does not
    set the truth of a report, the feeling, or the embedded action. -/
def answer (r : Reading) (whole : Option Bool) : Option Answer := do
  let _ ← r.question
  if ← whole then return .confirm else return .deny

theorem unbiased (r : Reading) (q : Question) :
    answer {r with question := some q} (some true) = some .confirm ∧
    answer {r with question := some q} (some false) = some .deny ∧
    answer {r with question := some q} none = none := by
  exact ⟨rfl,rfl,rfl⟩

def issue {W : Type} (m : Model W) (w : W) (xs : Words) : Option (Option Question × Prop) :=
  (parse xs).map fun r => (r.question, r.thought.meaning m w)

private def outer := ["мэн","о","тэ","и","тэпо","ааму","тэ","а","нэм","ооу","тэ",
  "у","ли","но","эт","эт","эт"]
private def inner := ["и","тэпо","ааму","тэ","мэн","о","тэ","а","нэм","ооу","тэ",
  "у","ли","но","эт","эт","эт"]

private def feeling {W : Type} (m : Model W) (w : W) :=
  m.attitude w .listener (.report .fear) .implicit (some .weak)
    (fun u => ¬m.action u .man .implicit .sleep)

theorem attributed {W : Type} (m : Model W) (w : W) :
    issue m w outer = some (none, m.source w .woman (fun u =>
      m.attitude u .speaker .suppose .implicit (some .strong) (feeling m))) := by rfl

theorem conjecture {W : Type} (m : Model W) (w : W) :
    issue m w (inner ++ ["лим"]) =
      some (some (.biased .deny), m.attitude w .speaker .suppose .implicit (some .strong)
        (fun u => m.source u .woman (feeling m))) := by rfl

/-- One countermodel. She reports a different situation than the speaker
    supposes. The order of source and conjecture therefore matters. -/
private def witness : Model Bool where
  ordinary _ _ := False
  clock _ := 0
  span _ := ⟨0,1,by decide⟩
  profile _ _ _ _ := False
  danger _ := False
  previous w := w
  attitude w _ mode _ _ child :=
    match mode with
    | .suppose => child false
    | _ => child w
  source _ _ child := child true
  contrast _ _ _ := False
  action w _ _ _ := w = true
  feature _ _ _ _ _ := 0
  history _ _ _ := (⟨0,0⟩,⟨0,0⟩)

theorem order_matters : issue witness true outer ≠ issue witness true inner := by
  change some (α := Option Question × Prop) (none, ¬(false = true)) ≠ some (none, ¬(true = true))
  simp

/-- The expected labels are assembled directly from the independent choice
    of roles, degrees and polarity. Parsing sees only the constructed utterance. -/
private def trial (p q source : Person) (c d : Strength) (a b : Bool)
    (ask : Option Question) : Bool :=
  let neg := fun x : Bool => if x then ["ли"] else []
  let text := [p.word] ++ neg a ++ ["тэпо",c.word,"тэ","мэн",source.word,
    "тэ",q.word,"нэм",d.word,"тэ","и"] ++ neg b ++
    ["ки","лу","эт","эт","эт"] ++ (ask.map Question.word).toList
  let suppose : Attitude := ⟨⟨p,.implicit,a⟩,.suppose,false,some c⟩
  let fear : Attitude := ⟨⟨q,.implicit,false⟩,.report .fear,false,some d⟩
  let target : Reading := ⟨[.stance suppose (.confidence c), .source source,
    .stance fear (.intensity d)],⟨.speaker,.future,b⟩,.go,ask⟩
  parse text == some target

private def matrix : Option Nat := do
  let mut count := 0
  for p in Person.all do
    for q in Person.all do
      for source in [Person.woman, .man] do
        for c in [Strength.strong, .weak] do
          for d in [Strength.strong, .weak] do
            for a in [false,true] do
              for b in [false,true] do
                for ask in [none, some Question.neutral, some (.biased .confirm), some (.biased .deny)] do
                  guard (trial p q source c d a b ask)
                  count := count + 1
  return count

example : matrix = some 21632 := by native_decide

example : (parse ["о","мит","ло","тэ","у","та","тэ","а","ки","лу","эт","эт"]).isSome ∧
    (parse (outer ++ ["эм"])).isNone ∧
    (parse ["о","та","ааму","тэ","а","ки","эт"]).isNone ∧
    (parse ["о","мит","тэ","и","но","эм","эт"]).isNone ∧
    (parse (inner ++ ["эм","эм"])).isNone := by native_decide

end Laiu.ExpressionScope
