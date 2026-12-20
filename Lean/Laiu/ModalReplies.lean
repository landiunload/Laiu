import Laiu.WarmTurns
import Laiu.WorldSemantics

/-! Replies to a single live modal question. Perspective is independent
    of polarity. In particular, denial does not descend into a modal. -/
namespace Laiu.ModalReplies

open Syntax Modality Particles EmotionalReplies WarmTurns
open WorldSemantics (formulaMeaningAt formulaListMeaningsAt)

private def exchange : Person → Person
  | .speaker => .listener
  | .listener => .speaker
  | p => p

private def reference (w : String) : String :=
  if w == "и" then "а" else if w == "а" then "и" else w

private def nominal (n : Morphology.NounPhrase) : Morphology.NounPhrase :=
  { n with adjectives := n.adjectives.map fun a => { a with reference := a.reference.map reference } }

private def participant : Participant → Participant
  | .person p => .person (exchange p)
  | .nominal n => .nominal (nominal n)

private def argument : Argument → Argument
  | .object p marked => .object (participant p) marked
  | .transfer role p => .transfer role (participant p)
  | .spatial role p => .spatial role (participant p)
  | .property p => .property { p with reference := p.reference.map participant }
  | other => other

/- Move a formula into the other turn's coordinates. Opaque frame
    contents have no verified role map, even if they can be printed. -/
mutual
  def rebase : Formula → Option Formula
    | .noun p n => some (.noun (exchange p) (nominal n))
    | .predicate p v args => some (.predicate (exchange p) v (args.map argument))
    | .grouped _ => none
    | .negate f => (rebase f).map .negate
    | .aspect a c f => (rebase f).map (.aspect a c)
    | .phase p f => (rebase f).map (.phase p)
    | .time t f => (rebase f).map (.time t)
    | .result f => (rebase f).map .result
    | .modal op p f => (rebase f).map (.modal op (exchange p))
    | .coordinate op f fs => do return .coordinate op (← rebase f) (← rebaseList fs)
  def rebaseList : FormulaList → Option FormulaList
    | .nil => some .nil
    | .cons f fs => do return .cons (← rebase f) (← rebaseList fs)
end

/-- Same possible worlds and modal operators, with the two interlocutors
    naming one another in reverse order. Third-person referents stay fixed. -/
def replyView (m : WorldSemantics.Interpretation) : WorldSemantics.Interpretation :=
  { m with
    noun := fun p n => m.noun (exchange p) (nominal n)
    simplePredicate := fun p v args => m.simplePredicate (exchange p) v (args.map argument)
    modal := fun op p => m.modal op (exchange p) }

mutual
  theorem same_worlds (m : WorldSemantics.Interpretation) (f : Formula)
      {g : Formula} (h : rebase f = some g) :
      formulaMeaningAt (replyView m) f = formulaMeaningAt m g := by
    cases f with
    | noun p n | predicate p v args =>
      simp only [rebase, Option.some.injEq] at h
      subst g
      rfl
    | grouped a => simp [rebase] at h
    | negate f | aspect _ _ f | phase _ f | time _ f | result f | modal _ _ f =>
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      funext w
      simp only [formulaMeaningAt, same_worlds m f hr] <;> rfl
    | coordinate op f fs =>
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      funext w
      simp only [formulaMeaningAt, same_worlds m f hr, same_list m fs hrs]
  theorem same_list (m : WorldSemantics.Interpretation) (fs : FormulaList)
      {gs : FormulaList} (h : rebaseList fs = some gs) :
      formulaListMeaningsAt (replyView m) fs = formulaListMeaningsAt m gs := by
    cases fs with
    | nil =>
      obtain rfl := Option.some.inj h
      rfl
    | cons f fs =>
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      funext w
      simp only [formulaListMeaningsAt, same_worlds m f hr, same_list m fs hrs]
end

def answered (q : Clause) (a : Answer) := q.withPolarity (a.correct q.negative)

/-- Denying an already negative question cancels its outer negation.
    Inner negation, time, phase and the structure of the scope are unchanged. -/
theorem answer_scope (m : WorldSemantics.Interpretation) (w : m.World)
    (q : Clause) (a : Answer) :
    formulaMeaningAt m (answered q a).formula w ↔
      match a with
      | .confirm => formulaMeaningAt m q.formula w
      | .deny => ¬ formulaMeaningAt m q.formula w := by
  classical
  cases q with
  | mk p op neg ph t result body =>
    cases a <;> cases neg <;> simp [answered, Answer.correct, Clause.withPolarity,
      Clause.formula, formulaMeaningAt]

/-- A shared place is a separate premise, not implied by sharing a time.
    Ambiguous groups (including polite or plural second person) are rejected
    by replyName. The caller supplies all currently pending questions. -/
def prompt (past : History) (now : Turn) (samePlace : Bool) : Option Clause := do
  let ws ← single past now
  let some ⟨.modal q, _⟩ := YesNoQuestions.parseAddressed (some .one) ws | none
  guard (samePlace || !ws.any (fun w => w == "тоу" || w == "воу"))
  return q

/-- Two independent paths: switch the surface participants and reparse,
    then check the resulting formula in the original speaker's coordinates. -/
def changeTurn (q : Clause) (a : Answer) : Option Clause := do
  let expected := answered q a
  let ws ← (Pronouns.normalize expected.render).mapM PolarityAnswers.replyName
  let some (.modal c) := YesNoQuestions.readPredicate ws | none
  if rebase c.formula == some expected.formula &&
    YesNoQuestions.readPredicate c.render == some (.modal c) then some c else none

def expand (past : History) (now : Turn) (samePlace : Bool) (reply : Words) : Option Clause := do
  let q ← prompt past now samePlace
  let a ← PolarityAnswers.readAnswer reply
  changeTurn q a

theorem live_context {past : History} {now : Turn} {place : Bool} {ws : Words} {c : Clause}
    (ok : expand past now place ws = some c) :
    ∃ old question, past = [(old,question)] ∧ old.speaker ≠ old.listener ∧
      now.speaker = old.listener ∧ now.listener = old.speaker ∧
      now.referenceTime = old.referenceTime ∧
      (place = true ∨ ("тоу" ∉ question ∧ "воу" ∉ question)) := by
  obtain ⟨q,hq,_⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨question,hs,h⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨old,hist,distinct,speaker,listener,time⟩ := single_roles hs
  refine ⟨old,question,hist,distinct,speaker,listener,time,?_⟩
  split at h <;> try contradiction
  by_cases fixed : place = true
  · exact Or.inl fixed
  · right
    have excluded : ∀ w ∈ question, w ≠ "тоу" ∧ w ≠ "воу" := by
      by_cases conflict : question.any (fun w => w == "тоу" || w == "воу") = true
      · simp [guard, fixed, conflict] at h
        contradiction
      · simpa [List.any_eq_true, not_or] using conflict
    exact ⟨fun mem => (excluded _ mem).1 rfl, fun mem => (excluded _ mem).2 rfl⟩

theorem change_verified {q c : Clause} {a : Answer} (h : changeTurn q a = some c) :
    rebase c.formula = some (answered q a).formula ∧
    YesNoQuestions.readPredicate c.render = some (.modal c) := by
  unfold changeTurn at h
  obtain ⟨ws, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i good
  obtain rfl := Option.some.inj h
  simpa using good

theorem expansion_meaning {past : History} {now : Turn} {place : Bool} {ws : Words} {c : Clause}
    (ok : expand past now place ws = some c)
    (m : WorldSemantics.Interpretation) (w : m.World) :
    ∃ q a, prompt past now place = some q ∧ PolarityAnswers.readAnswer ws = some a ∧
      YesNoQuestions.readPredicate c.render = some (.modal c) ∧
      (formulaMeaningAt (replyView m) c.formula w ↔
        match a with
        | .confirm => formulaMeaningAt m q.formula w
        | .deny => ¬ formulaMeaningAt m q.formula w) := by
  obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨same,parsed⟩ := change_verified h
  refine ⟨q,a,hq,ha,parsed,?_⟩
  rw [same_worlds m c.formula same]
  exact answer_scope m w q a

private def agreement (c q : Clause) : Answer :=
  if c.negative == q.negative then .confirm else .deny

/-- Compare successful parses only. The optional object marker can change
    without changing the intended scope. -/
def compact (past : History) (now : Turn) (place : Bool) (full : Words) : Option Words := do
  let some (.modal c) := YesNoQuestions.readPredicate full | none
  let q ← prompt past now place
  let short := PolarityAnswers.short (agreement c q)
  let result ← expand past now place short
  if result.formula == c.formula && short.length < full.length then some short else none

theorem compact_recovers {past : History} {now : Turn} {place : Bool} {full short : Words}
    (ok : compact past now place full = some short) :
    ∃ c r, YesNoQuestions.readPredicate full = some (.modal c) ∧
      expand past now place short = some r ∧ r.formula = c.formula ∧ short.length < full.length := by
  unfold compact at ok
  split at ok <;> try contradiction
  rename_i c parsed
  obtain ⟨q,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i good
  obtain rfl := Option.some.inj h
  exact ⟨c,r,parsed,hr,by simpa using good⟩

/-- A list of open turns is different from alternative transcriptions of
    one turn. Require the same reply to work for every surviving hearing,
    including an unfamiliar or incomplete one. -/
def compactHeard (pending : List (Turn × List Words)) (now : Turn)
    (place : Bool) (full : Words) : Option Words := do
  let [(old, first :: rest)] := pending | none
  let short ← compact [(old, first)] now place full
  if rest.all (fun ws => compact [(old, ws)] now place full == some short) then
    some short
  else none

theorem every_hearing {old now : Turn} {hearings : List Words}
    {place : Bool} {full short : Words}
    (ok : compactHeard [(old,hearings)] now place full = some short) :
    hearings ≠ [] ∧ ∀ ws ∈ hearings, compact [(old,ws)] now place full = some short := by
  cases hearings with
  | nil => contradiction
  | cons first rest =>
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp ok
    split at h <;> try contradiction
    rename_i good
    obtain rfl := Option.some.inj h
    simp [hs, List.all_eq_true] at good ⊢
    exact good

/-- A single short reply must preserve the question's truth conditions
    across *all* candidate hearings, even if they have different wording.
    This is necessary, not sufficient: the compressor also checks form,
    participants, time, place and the full reply. -/
theorem compatible_questions {old now : Turn} {hearings : List Words}
    {place : Bool} {full short x y : Words} {p q : Clause}
    (ok : compactHeard [(old,hearings)] now place full = some short)
    (hx : x ∈ hearings) (hy : y ∈ hearings)
    (hp : prompt [(old,x)] now place = some p)
    (hq : prompt [(old,y)] now place = some q)
    (m : WorldSemantics.Interpretation) (w : m.World) :
    formulaMeaningAt m p.formula w ↔ formulaMeaningAt m q.formula w := by
  have all := (every_hearing ok).2
  obtain ⟨c,r,hc,hr,er,_⟩ := compact_recovers (all x hx)
  obtain ⟨d,s,hd,hs,es,_⟩ := compact_recovers (all y hy)
  obtain ⟨_,a,px,ax,_,tx⟩ := expansion_meaning hr m w
  obtain ⟨_,b,py,ay,_,ty⟩ := expansion_meaning hs m w
  rw [hc] at hd
  cases hd
  rw [hp] at px
  rw [hq] at py
  rw [ax] at ay
  cases px
  cases py
  cases ay
  rw [er] at tx
  rw [es] at ty
  classical
  cases a
  · exact tx.symm.trans ty
  · have h : ¬ formulaMeaningAt m p.formula w ↔ ¬ formulaMeaningAt m q.formula w :=
      tx.symm.trans ty
    exact ⟨fun a => Classical.byContradiction fun b => h.mpr b a,
           fun b => Classical.byContradiction fun a => h.mp a b⟩

/-- Two equally acceptable possibilities, one with the action and one
    without. Desire holds only if the action is preferred in both.
    This is a countermodel, not a lexical definition of ми. -/
private def undecided : WorldSemantics.Interpretation where
  World := Bool
  noun := fun _ _ _ => False
  groupedAction := fun _ _ => False
  simplePredicate := fun _ _ _ w => w = true
  aspect := fun _ _ p => p
  modal := fun _ _ p _ => ∀ w, p w
  phase := fun _ p => p
  time := fun _ p => p
  result := id

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem no_preference :
    ∃ refusal positive, expand [(⟨1,2,0⟩,["ми","ли","ки","эм"])] ⟨2,1,0⟩ false ["ли"] = some refusal ∧
      Modality.parse ["и","ми","ки"] = some positive ∧
      formulaMeaningAt undecided refusal.formula false ∧
      ¬ formulaMeaningAt undecided positive.formula false := by
  let refusal := (Modality.parse ["и","ли","ми","ли","ки"]).get (by decide)
  let positive := (Modality.parse ["и","ми","ки"]).get (by decide)
  refine ⟨refusal, positive, by decide +revert, by decide +revert, ?_, ?_⟩
  · change ¬ ∀ w : Bool, ¬ w = true
    exact fun h => h true rfl
  · change ¬ ∀ w : Bool, w = true
    exact fun h => Bool.false_ne_true (h false)

/-! A detached thank-you is a separate speech act. The two parts come from
    an explicit pause. A flat stream of words is insufficient evidence. -/
namespace Thanks

def line (before : Bool) (body : Words) : List Words :=
  if before then [[Courtesy.thank.word], body] else [body, [Courtesy.thank.word]]

private def transform (f : Words → Option Words) (parts : List Words) : Option (List Words) := do
  let [x,y] := parts | none
  if x = [Courtesy.thank.word] then (f y).map (line true)
  else if y = [Courtesy.thank.word] then (f x).map (line false)
  else none

def shorten (hearings : List (Turn × List Words)) (now : Turn) (place : Bool) :=
  transform (compactHeard hearings now place)

def restore (past : History) (now : Turn) (place : Bool) :=
  transform (fun ws => (expand past now place ws).map Clause.render)

private theorem kept {f : Words → Option Words} {input output : List Words}
    (ok : transform f input = some output) :
    ∃ before body result, input = line before body ∧ output = line before result ∧
      f body = some result := by
  unfold transform at ok
  split at ok <;> try contradiction
  rename_i x y
  split at ok
  · subst x
    obtain ⟨s,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨true,y,s,rfl,rfl,h⟩
  split at ok <;> try contradiction
  subst y
  obtain ⟨s,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨false,x,s,rfl,rfl,h⟩

/-- A thank-you cannot make incompatible questions safe to abbreviate. -/
theorem compatible {old now : Turn} {hearings : List Words} {place : Bool}
    {full short : List Words} {x y : Words} {p q : Clause}
    (ok : shorten [(old,hearings)] now place full = some short)
    (hx : x ∈ hearings) (hy : y ∈ hearings)
    (hp : prompt [(old,x)] now place = some p)
    (hq : prompt [(old,y)] now place = some q)
    (m : WorldSemantics.Interpretation) (w : m.World) :
    formulaMeaningAt m p.formula w ↔ formulaMeaningAt m q.formula w := by
  obtain ⟨_,_,_,_,_,h⟩ := kept ok
  exact compatible_questions h hx hy hp hq m w

/-- Every surviving hearing gives the same answer in the respondent's
    perspective. The thank-you stays on its original side of the pause.
    No assumption about sincerity or intonation is made. -/
theorem faithful {old now : Turn} {hearings : List Words} {place : Bool}
    {full short : List Words}
    (ok : shorten [(old,hearings)] now place full = some short)
    (m : WorldSemantics.Interpretation) (w : m.World) :
    hearings ≠ [] ∧ short.flatten.length < full.flatten.length ∧
    ∃ before body answer c, full = line before body ∧ short = line before answer ∧
      YesNoQuestions.readPredicate body = some (.modal c) ∧
      ∀ ws ∈ hearings, ∃ r,
        restore [(old,ws)] now place short = some (line before r.render) ∧
        YesNoQuestions.readPredicate r.render = some (.modal r) ∧
        (formulaMeaningAt m r.formula w ↔ formulaMeaningAt m c.formula w) := by
  obtain ⟨before,body,answer,rfl,rfl,h⟩ := kept ok
  obtain ⟨nonempty,all⟩ := every_hearing h
  obtain ⟨first,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨c,_,parsed,_,_,lt⟩ := compact_recovers (all first mem)
  refine ⟨nonempty,?_,before,body,answer,c,rfl,rfl,parsed,?_⟩
  · cases before <;> simp [line] <;> omega
  intro ws member
  obtain ⟨d,r,hd,hr,same,_⟩ := compact_recovers (all ws member)
  rw [parsed] at hd
  cases hd
  obtain ⟨_,_,_,_,reparsed,_⟩ := expansion_meaning hr (replyView m) w
  refine ⟨r,?_,reparsed,by rw [same]⟩
  have different : answer ≠ [Courtesy.thank.word] := by
    rintro rfl
    unfold expand at hr
    obtain ⟨_,_,ha⟩ := Option.bind_eq_some_iff.mp hr
    contradiction
  cases before <;> simp [restore, transform, line, different, hr]

end Thanks
end Laiu.ModalReplies
