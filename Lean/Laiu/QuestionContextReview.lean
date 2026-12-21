import Laiu.EmotionalCorrectionExperiment
import Laiu.WarmTurns

/-! LAB20-01. A two-person experiment, separate from the canonical grammar.
    The input log contains *all* open questions, including unsupported ones.
    Topic and identities are supplied by the interlocutors, never inferred. -/
namespace Laiu.QuestionContextReview
open EmotionalReplies (Turn)
open Modality (SimpleAction)
open WarmTurns (Words beats)

structure Scene where
  turn : Turn
  topic : Nat
  deriving DecidableEq, Repr

def Scene.reverse (s : Scene) : Scene :=
  { s with turn := ⟨s.turn.listener,s.turn.speaker,s.turn.referenceTime⟩ }

theorem reverse_twice (s : Scene) : s.reverse.reverse = s := rfl

/-- Two and more saturate: resolving one silently must never revive another. -/
inductive Pending where
  | zero
  | one (asked : Scene) (words : Words)
  | many (latest : Scene)
  deriving DecidableEq, Repr

def Scene.sameExchange (s t : Scene) : Bool := s == t || s == t.reverse

def openQuestion (old : Pending) (s : Scene) (ws : Words) : Pending :=
  match old with
  | .zero => .one s ws
  | .one prior _ | .many prior =>
    if s.sameExchange prior then .many s else .one s ws

theorem competing (s t : Scene) (x y : Words) (live : t.sameExchange s) :
    openQuestion (.one s x) t y = .many t := by simp [openQuestion,live]

theorem reset (s t : Scene) (x y : Words) (changed : ¬ t.sameExchange s) :
    openQuestion (.one s x) t y = .one t y ∧
    openQuestion (.many s) t y = .one t y := by simp [openQuestion,changed]

/-- A new independent statement always keeps its own subject and clock.
    Both ordinary readers must agree on exactly the same simple action. -/
def full (xs : Words) : Option SimpleAction := do
  let .simple a ← EmotionalContent.parse xs | none
  guard (YesNoQuestions.readPredicate xs == some (.emotion a))
  return a

def readShort (live : Pending) (now : Scene) (xs : Words) : Option SimpleAction := do
  let .one before q := live | none
  guard (before.topic == now.topic && now.turn.reverses before.turn)
  let expanded ← EmotionalCorrectionExperiment.answerTurn [(before.turn,q)] now.turn xs
  full expanded

theorem single_open {live now xs a} (ok : readShort live now xs = some a) :
    ∃ before q, live = .one before q ∧ before.topic = now.topic ∧
      before.turn.speaker ≠ before.turn.listener ∧
      now.turn.speaker = before.turn.listener ∧ now.turn.listener = before.turn.speaker ∧
      now.turn.referenceTime = before.turn.referenceTime := by
  cases live with
  | zero | many => simp [readShort] at ok
  | one s q =>
    simp [readShort,guard] at ok
    split at ok
    · rename_i h
      exact ⟨s,q,rfl,h.1,EmotionalReplies.reversed_roles h.2⟩
    · contradiction

def hear (live : Pending) (now : Scene) (xs : Words) : Option SimpleAction :=
  full xs <|> readShort live now xs

theorem independent {xs a} (ok : full xs = some a) (live now) :
    hear live now xs = some a := by simp [hear,ok]

theorem blocked (now old : Scene) (xs : Words) :
    hear .zero now xs = full xs ∧ hear (.many old) now xs = full xs := by
  cases h : full xs <;> simp [hear,readShort,h]

/-- An answer attempt closes the window even on failure. A new question,
    or a reset followed by an explicit restatement, opens a new one. -/
inductive Event where
  | ask (s : Scene) (words : Words)
  | answer (s : Scene) (words : Words)
  | interrupt

def step (old : Pending) : Event → Pending × Option SimpleAction
  | .ask s ws => (openQuestion old s ws,none)
  | .answer s ws => (.zero,hear old s ws)
  | .interrupt => (.zero,none)

theorem no_reuse (old : Pending) (first next : Scene) (xs ys : Words) :
    (step (step old (.answer first xs)).1 (.answer next ys)).2 = full ys :=
  (blocked next first ys).1

private def improves (xs ys : Words) : Bool :=
  beats ys < beats xs && (ys.map String.length).sum < (xs.map String.length).sum &&
  (Phonology.sharedVowelBoundaries ys).length ≤ (Phonology.sharedVowelBoundaries xs).length &&
  (Phonology.sharedConsonantBoundaries ys).length ≤ (Phonology.sharedConsonantBoundaries xs).length &&
  (Phonology.unwantedResemblance ys).isNone

/-- A clarification may omit only the subject when its tense changes.
    The short answer must be decoded without consulting the intended action.
    Do not substitute ordinary pronouns for an explicit clear spelling. -/
private def choose (live : Pending) (now : Scene) (xs : Words) (a : SimpleAction) : Option Words :=
  let options := [["ла"],["ли"],{a with time := .implicit}.render,a.render]
  options.eraseDups.find? fun ys =>
    improves xs ys && (full ys).isNone && readShort live now ys == some a

def suggest (live : Pending) (now : Scene) (xs : Words) : Words :=
  match live, full xs with
  | .one .., some a =>
    if Pronouns.normalize xs == xs then (choose live now xs a).getD xs else xs
  | _, _ => xs

/-- A protocol check for two supplied logs. An unshared history costs the
    full statement. This is not a detector of what a listener remembers. -/
def send (speaker listener : Pending) (now : Scene) (xs : Words) : Words :=
  if speaker = listener then suggest speaker now xs else xs

theorem symmetric (p q : Pending) (now : Scene) (xs : Words) :
    send p q now xs = send q p now xs := by
  by_cases h : p = q
  · subst q; rfl
  · simp [send,h,Ne.symm h]

theorem preserves {p q now xs} (cut : send p q now xs ≠ xs) :
    p = q ∧ ∃ a, full xs = some a ∧ hear q now (send p q now xs) = some a ∧
      readShort q now (send p q now xs) = some a ∧ beats (send p q now xs) < beats xs := by
  by_cases same : p = q
  · subst p
    simp [send] at cut ⊢
    unfold suggest at *
    split <;> rename_i h
    · split
      · rename_i asked words a ok
        cases selected : choose (.one asked words) now xs a with
        | none => simp_all
        | some ys =>
          have found := List.find?_some selected
          simp [improves] at found
          exact ⟨a,h,by simp [hear,found.1.2,found.2],found.2,found.1.1.1.1.1.1⟩
      · simp_all
    · simp_all
  · simp [send,same] at cut

theorem meaning {p q now xs} (cut : send p q now xs ≠ xs) (i : Modality.Interpretation) :
    (hear q now (send p q now xs)).map (·.meaning i) = (full xs).map (·.meaning i) := by
  obtain ⟨_,_,src,dst,_⟩ := preserves cut
  rw [dst,src]

private def first : Scene := ⟨⟨1,2,0⟩,7⟩
private def second := first.reverse
private def future := ["а","ли","рэл","лу","и","эм"]
private def live : Pending := .one first future

private def expand (p : Pending) (s : Scene) (xs : Words) : Option Words :=
  (hear p s xs).map fun a => a.subject.word :: a.render

/-- Contrary to a denial of a negative question, ли before a different verb
    negates that verb. No omitted object is copied into the correction. -/
example : expand live second ["ла"] = some ["и","ли","рэл","лу","а"] ∧
    expand live second ["ли"] = some ["и","рэл","лу","а"] ∧
    expand live second ["ли","тим"] = some ["и","ли","тим","лу"] ∧
    expand live second ["тим","а"] = some ["и","тим","лу","а"] ∧
    expand live second ["тим","ло","а"] = some ["и","тим","ло","а"] ∧
    expand live second ["тим","лэ"] = some ["и","тим","лэ"] ∧
    expand live second ["тим","лоло"] = none ∧
    expand live second ["тим","луви"] = some ["и","тим","лу","луви"] ∧
    expand live second ["и","тим"] = some ["и","тим"] ∧
    expand live second ["ки"] = none := by native_decide

example : send live live second ["и","рэл","лу","а"] = ["ли"] ∧
    send live live second ["и","тим","лу","а"] = ["тим","а"] ∧
    send live live second ["и","тим","ло","а"] = ["тим","ло","а"] ∧
    send live live second ["и","тим","а"] = ["и","тим","а"] ∧
    send live live second ["а","тим","лу","и"] = ["а","тим","лу","и"] ∧
    send live live second ["и","тим","лу","амэ"] = ["и","тим","лу","амэ"] := by native_decide

private def past : Pending := .one first ["нэм","ло","эм"]

/-- Same one-word response, two different clocks or two different subjects.
    No selecting the last question, the only familiar one, or even a duplicate. -/
example : expand past second ["ро"] = some ["и","ро","ло"] ∧
    expand live second ["ро"] = some ["и","ро","лу"] ∧
    expand (.one first ["нэм","эм"]) second ["ро"] = some ["и","ро"] ∧
    expand (.one first ["и","нэм","эм"]) second ["ро"] = some ["а","ро"] ∧
    send live past second ["и","ро","лу"] = ["и","ро","лу"] ∧
    (hear .zero second ["ро"]).isNone ∧
    [future,["нэм","ло","эм"],["ки","эм"]].all (fun other =>
      let two := openQuestion live first other
      (hear two second ["ро"]).isNone && (hear two second ["ли"]).isNone &&
      expand two second ["и","ро","ло"] == some ["и","ро","ло"]) := by native_decide

/-- A topic reset needs extra information beyond the old (turn, question)
    interface. Neither turn IDs nor identical words identify the topic. -/
example :
    let changed := {second with topic := 8}
    EmotionalCorrectionExperiment.answerTurn [(first.turn,future)] changed.turn ["ро"] =
      some ["и","ро","лу"] ∧
    (readShort live changed ["ро"]).isNone ∧
    (readShort live first ["ро"]).isNone ∧
    (readShort live ⟨⟨3,1,0⟩,7⟩ ["ро"]).isNone ∧
    (readShort live ⟨⟨2,3,0⟩,7⟩ ["ро"]).isNone ∧
    (readShort live ⟨⟨2,1,1⟩,7⟩ ["ро"]).isNone ∧
    (readShort (.one ⟨⟨1,1,0⟩,7⟩ future) ⟨⟨1,1,0⟩,7⟩ ["ро"]).isNone ∧
    expand (openQuestion live changed ["нэм","ло","эм"]) changed.reverse ["ро"] =
      some ["и","ро","ло"] ∧
    (openQuestion live second ["ки","эм"]) = .many second ∧
    (step live .interrupt).1 = .zero := by native_decide

/-- The finite vocabulary of checks/laiya_pass20.mjs. Unmarked present is
    retained as written, rather than silently translating it into explicit лэ. -/
private def clauses : List Words := Id.run do
  let mut out := []
  for who in ["и","а"] do
    for neg in [[], ["ли"]] do
      for v in Modality.emotionalVerbs do
        for time in [["ло"],[],["лу"]] do
          for obj in [[],["и"],["а"],["ну"],["ил"]] do
            if obj == [who] || (v == "мэу" && !obj.isEmpty) then continue
            out := ([who] ++ neg ++ [v] ++ time ++ obj) :: out
  return out.reverse

def matrix (limit : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let mut n := 0
  let mut polar := 0
  let mut clarify := 0
  let mut saved := 0
  for source in clauses.take limit do
    let ctx := Pending.one first (source ++ ["эм"])
    for xs in clauses do
      let action ← full xs
      let ys := send ctx ctx second xs
      guard (hear ctx second ys == some action)
      n := n + 1
      if ys != xs then
        if ys == ["ла"] || ys == ["ли"] then polar := polar + 1
        else clarify := clarify + 1
        saved := saved + (beats xs - beats ys)
  return (n,polar,clarify,saved)

/-- The prototype already reads explicit time but its sender always drops
    time first. A different tense can still save the subject on its own. -/
example : (full ["и","тим","ло","а"]).isSome ∧
    (full ["и","тим","ло","а"]).bind
      (EmotionalCorrectionExperiment.compact? ⟨[future],true⟩) = none ∧
    send live live second ["и","тим","ло","а"] = ["тим","ло","а"] := by native_decide

/-- An unchanged number of seams is not a guarantee of audibility.
    A pronounced object marker keeps the object distinct in this pair. -/
example :
    let ctx := Pending.one first ["нэм","эм"]
    expand ctx second ["ро"] = some ["и","ро"] ∧
    expand ctx second ["ро","о"] = some ["и","ро","о"] ∧
    expand ctx second ["ро","ас","о"] = some ["и","ро","ас","о"] ∧
    Phonology.withoutSoundLength "роо" = Phonology.withoutSoundLength "ро" ∧
    Phonology.withoutSoundLength "роасо" ≠ Phonology.withoutSoundLength "ро" := by native_decide

/-- Independent finite control of the dialogue state. The second question
    need not itself license an emotional answer, so never filter it away. -/
def contexts (speaker : Scene) : Option Nat := do
  let mut count := 0
  for v in Modality.emotionalVerbs do
    for p in [[], ["а"], ["и"]] do
      for marker in ["эм","лам","лим"] do
        for time in [[],["ло"],["лэ"],["лу"]] do
          for neg in [[],["ли"]] do
            let q := p ++ neg ++ [v] ++ time ++ [marker]
            for sign in [[],["ли"]] do
              let root := if v == "тим" then "ро" else "тим"
              let ys := sign ++ [root]
              let xs := (if p == ["и"] then "а" else "и") :: ys ++ time
              let listener := speaker.reverse
              let one := (step .zero (.ask speaker q)).1
              let two := (step one (.ask speaker ["ки","эм"])).1
              let target ← full xs
              guard (expand one listener ys == some xs && send one one listener xs == ys)
              for pending in [Pending.zero,two] do
                guard ((hear pending listener ys).isNone && hear pending listener xs == some target &&
                  send pending pending listener xs == xs && send one pending listener xs == xs)
              for changed in [{listener with topic := 10},
                              {listener with turn.referenceTime := 1},
                              {listener with turn.speaker := 3},
                              {listener with turn.listener := 3}] do
                guard ((hear one changed ys).isNone &&
                  openQuestion two changed q == .one changed q &&
                  send one one changed xs == xs)
              count := count + 1
  return count

example : contexts first = some 864 ∧ contexts second = some 864 := by native_decide

end Laiu.QuestionContextReview
