import Laiu.DialogueTrial
import Laiu.Echo
import Laiu.ClearFeelings

/-! A two-person permission question about a trial verb. It asks whether
    the current speaker may act on the listener. Nothing in this fragment
    infers permission from affection, an imperative or an action question. -/
namespace Laiu.ContactPermission

open DialogueTrial EmotionalReplies Particles WarmTurns

structure Claim where
  outer : Bool
  inner : Bool
  verb : Contact
  future : Bool
  deriving DecidableEq, Repr

private def neg (b : Bool) : Words := if b then ["ли"] else []

/-- Flip the point of view, never the people involved. -/
def render (asking : Bool) (op : Modality.Operator) (c : Claim) : Words :=
  let who : Syntax.Person := if asking then .speaker else .listener
  let whom : Syntax.Person := if asking then .listener else .speaker
  [who.word] ++ neg c.outer ++ [op.word] ++ neg c.inner ++
    (Action.mk who c.verb c.future whom).body

def readModal (asking : Bool) (ws : Words) : Option (Modality.Operator × Claim) := do
  let subject :: rest := ws | none
  let who ← Syntax.readPerson subject
  let (outer,op :: rest) := Syntax.takeNegation rest | none
  let modal ← Modality.readOperator op
  let (inner,body) := Syntax.takeNegation rest
  let a ← readAction who body
  if (who,a.whom) != (if asking then (.speaker,.listener) else (.listener,.speaker))
    then none
  let c : Claim := ⟨outer,inner,a.verb,a.future⟩
  if render asking modal c != ws then none
  return (modal,c)

structure Prompt where
  claim : Claim
  marker : Question
  deriving DecidableEq, Repr

def Prompt.words (p : Prompt) := render true .permission p.claim ++ [p.marker.word]

def readPrompt (ws : Words) : Option Prompt := do
  let marker ← readQuestion (← ws.getLast?)
  let (.permission,c) ← readModal true ws.dropLast | none
  return ⟨c,marker⟩

def Claim.reply (c : Claim) (a : Answer) : Claim :=
  {c with outer := a.correct c.outer}

def full (c : Claim) := render false .permission c

/-- An empty tail, a polite request and a thank-you all leave the polarity
    to the actual answer. A nickname is a separate, heard address. -/
def courtesy (tail : Words) : Bool :=
  tail.isEmpty || tail == ["малэ"] || tail == [Courtesy.thank.word]

def readShort (ws : Words) : Option (Answer × Words) := do
  let w :: tail := ws | none
  if !courtesy tail then none
  return (← PolarityAnswers.readAnswer [w],tail)

def expand (past : History) (now : Turn) (l : Echo.Line) : Option Echo.Line := do
  if !l.valid then none
  let q ← readPrompt (← single past now)
  let (a,tail) ← readShort l.body
  return {l with body := full (q.claim.reply a) ++ tail}

private def statement (ws : Words) : Words :=
  if courtesy ws.getLast?.toList then ws.dropLast else ws

/-- An explicit reply can pick out an action among multiple offers. Do
    not silently discard unsupported prompts, stale turns or duplicates. -/
def identify (past : History) (now : Turn) (l : Echo.Line) : Option Prompt := do
  if !l.valid then none
  let (.permission,c) ← readModal false (statement l.body) | none
  let qs ← past.mapM fun (old,ws) => if now.reverses old then readPrompt ws else none
  let [q] := qs.filter (fun q =>
    q.claim.reply .confirm == c || q.claim.reply .deny == c) | none
  return q

def compact (past : History) (now : Turn) (target : Echo.Line) : Option Echo.Line := do
  let q ← readPrompt (← single past now)
  let (.permission,c) ← readModal false (statement target.body) | none
  let a : Answer := if c.outer == q.claim.outer then .confirm else .deny
  let short := {target with body := a.word :: target.body.drop (full c).length}
  if expand past now short == some target then some short else none

theorem recovers {past : History} {now : Turn} {target short : Echo.Line}
    (ok : compact past now target = some short) :
    expand past now short = some target ∧ short.address = target.address := by
  obtain ⟨ws,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨q,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨op,c⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · dsimp only at h
    split at h <;> split at h
    all_goals first | contradiction | (rename_i eq; obtain rfl := Option.some.inj h
                                       exact ⟨eq_of_beq eq,rfl⟩)
  · contradiction

/-- Possible worlds compatible with the rules for this actor at this
    reference time. Not permitted to act differs from permitted to refrain. -/
structure Model (W : Type) where
  accessible : Nat → Nat → W → Prop
  acts : W → Nat → Nat → Contact → Bool → Prop

def polarity (negative : Bool) (p : Prop) := if negative then ¬p else p

def denotes {W : Type} (m : Model W) (actor patient time : Nat) (c : Claim) : Prop :=
  polarity c.outer (∃ w, m.accessible actor time w ∧
    polarity c.inner (m.acts w actor patient c.verb c.future))

theorem reply_truth {old now : Turn} (roles : now.reverses old = true)
    {W : Type} (m : Model W) (c : Claim) (a : Answer) :
    denotes m now.listener now.speaker now.referenceTime (c.reply a) ↔
      polarity (a == .deny) (denotes m old.speaker old.listener old.referenceTime c) := by
  obtain ⟨_,x,y,t⟩ := reversed_roles roles
  rw [x,y,t]
  cases c with
  | mk outer inner v f =>
    cases outer <;> cases a <;> simp [denotes,Claim.reply,polarity,Answer.correct] <;> rfl

/-- Every successful expansion has a parsed, live source, one respondent
    and a semantic reading for every interpretation of the action. -/
theorem expansion_truth {past : History} {now : Turn} {l out : Echo.Line}
    (ok : expand past now l = some out) :
    ∃ old ws q a tail, past = [(old,ws)] ∧ readPrompt ws = some q ∧
      readShort l.body = some (a,tail) ∧ out = ⟨l.address,full (q.claim.reply a) ++ tail⟩ ∧
      ∀ {W : Type} (m : Model W), denotes m now.listener now.speaker now.referenceTime
        (q.claim.reply a) ↔ polarity (a == .deny)
          (denotes m old.speaker old.listener old.referenceTime q.claim) := by
  unfold expand at ok
  split at ok
  · contradiction
  obtain ⟨ws,s,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨q,p,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨a,tail⟩,r,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨old,rfl,_,_,_,_⟩ := single_roles s
  have roles : now.reverses old = true := by simpa [single] using s
  exact ⟨old,ws,q,a,tail,rfl,p,r,(Option.some.inj h).symm,fun m => reply_truth roles m _ _⟩

/- The prompt and address have already been understood. Include both lengths
   and all politeness tails in the rival set, even ones we would not suggest. -/
def tails : List Words := [[],["малэ"],[Courtesy.thank.word]]

def variants (q : Prompt) (a : Answer) : List Words :=
  tails.flatMap fun t => [a.word :: t, full (q.claim.reply a) ++ t]

def safe (q : Prompt) (a : Answer) (ws : Words) : Bool :=
  let opposite := if a == .confirm then Answer.deny else Answer.confirm
  (variants q a).contains ws &&
    (variants q opposite).all fun rival => ClearFeelings.separate (ws,rival)

theorem no_opposite {q : Prompt} {a : Answer} {ws : Words} (ok : safe q a ws = true)
    {other : Answer} {rival : Words} (allowed : rival ∈ variants q other)
    {s : String} (first : s ∈ ClearFeelings.possible ws)
    (second : s ∈ ClearFeelings.possible rival) : other = a := by
  by_cases diff : other = a
  · exact diff
  exfalso
  have opp : other = (if a == .confirm then Answer.deny else Answer.confirm) := by
    cases a <;> cases other <;> first | rfl | contradiction
  rw [opp] at allowed
  simp only [safe, Bool.and_eq_true] at ok
  have sep := List.all_eq_true.mp ok.2 rival allowed
  have clear : ∀ t ∈ ClearFeelings.possible ws, t ∉ ClearFeelings.possible rival := by
    simpa [ClearFeelings.separate,List.all_eq_true] using sep
  exact clear s first second

theorem read_render (ask : Bool) (op : Modality.Operator) (c : Claim) :
    readModal ask (render ask op c) = some (op,c) := by
  obtain ⟨outer,inner,v,f⟩ := c
  cases ask <;> cases outer <;> cases inner <;> cases v <;> cases f <;> cases op <;> decide

theorem read_prompt (q : Prompt) : readPrompt q.words = some q := by
  simp [readPrompt, Prompt.words, read_question_word, read_render]

theorem shorter (c : Claim) (a : Answer) (t : Words) :
    (a.word :: t).length + 3 ≤ (full (c.reply a) ++ t).length := by
  simp [full,render,Action.body]
  omega

end Laiu.ContactPermission
