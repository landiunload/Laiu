import Laiu.RestrictionReview

/-! RESTR-01. Read the original words and select just the two neighbouring
    focus positions around an explicit closing эт in a report about giving. -/
open Laiu Laiu.RestrictionReview

private def reading (text : String) : Option String := do
  let raw := if text.endsWith "." then (text.dropEnd 1).toString else text
  let ⟨.report h focus none (.transfer leaf), none⟩ ← parse (raw.splitOn " ") | none
  let e := leaf.event
  let some recipient := e.recipient | none
  guard (h.verb == .say && !h.negative && h.phase == .neutral && !h.result &&
    e.action == .give && !e.negative && e.phase == .neutral && !e.result && e.source.isNone)
  let scope ← match focus, leaf.scope with
    | none, some .recipient => some "recipient"
    | some .content, none => some "message"
    | _, _ => none
  return String.intercalate "|" [h.subject.word, String.join h.time.words, e.actor.word,
    String.join e.time.words, e.item.word, recipient.word, scope]

-- A fresh pair, with food instead of water and independent times. The report
-- describes true; in the actual world false, no transfer occurred at all.
-- Vary other recipients independently of another topic that is also reported.
private def scene (others topics : Bool) : Model Bool where
  content := {
    localModel := fun _ => {
      noun := fun _ _ => False
      groupedAction := fun _ => False
      simplePredicate := fun _ _ _ => False
      aspect := fun _ _ => id
      modal := fun _ _ => id
      phase := fun _ => id
      time := fun _ => id
      result := id }
    reports := fun _ _ _ _ child => child true }
  relevant _ _ := True
  occurred w e := w = true ∧ (others = true ∨ e.recipient = some .listener)
  actors _ _ _ _ := False
  verbs _ _ _ := False
  topics _ _ _ p := topics = true ∧ p = (fun _ => True)

private def transfer : Restriction.Event :=
  ⟨.woman,false,.neutral,.give,.present,false,.food,none,some .listener⟩

private def stem := ["у","мит","ло","тэ","о","му","лэ","вус","куа","а"]

private def asserted (xs : Words) (m : Model Bool) : Prop :=
  match issue m false xs with
  | some (none, p) => p
  | _ => False

-- Both proofs start at issue, so swapping the parser's two slots would fail.
theorem recipient_only_iff (others topics : Bool) :
    asserted (stem ++ ["бу","эт"]) (scene others topics) ↔ others = false := by
  change Restriction.Meaning (scene others topics |>.relevant true)
    (scene others topics |>.occurred true) ⟨transfer,some .recipient⟩ ↔ _
  constructor
  · intro exclusive
    cases others
    · rfl
    · let alt := {transfer with recipient := some Syntax.Person.man}
      exact False.elim (exclusive.2.2 alt ⟨trivial,by decide,rfl⟩ (by decide) ⟨rfl,Or.inl rfl⟩)
  · rintro rfl
    refine ⟨rfl, ⟨rfl, Or.inr rfl⟩, ?_⟩
    intro e available different given
    have same : e = {transfer with recipient := e.recipient} := available.2.2
    have pos : e.negative = false := congrArg Restriction.Event.negative same
    have dest : e.recipient = some Syntax.Person.listener := by
      simpa [Restriction.holds, scene, pos] using given
    exact different (by simpa [dest, transfer] using same)

theorem message_only_iff (others topics : Bool) :
    asserted (stem ++ ["эт","бу"]) (scene others topics) ↔ topics = false := by
  let m := scene others topics
  let p := (Body.transfer ⟨transfer,none⟩).meaning m
  change Restriction.Only (fun q => topics = true ∧ q = fun _ => True)
    (fun q : Bool → Prop => q true) p ↔ _
  constructor
  · intro exclusive
    have different : (fun _ => True) ≠ p := by
      intro equal
      have fact : p false := equal ▸ True.intro
      exact Bool.noConfusion fact.1
    cases topics
    · rfl
    · exact False.elim (exclusive.2 (fun _ => True) ⟨rfl,rfl⟩ different trivial)
  · intro noOther
    exact ⟨⟨rfl, Or.inr rfl⟩, fun _ available => Bool.noConfusion (noOther.symm.trans available.1)⟩

theorem even_both_do_not_imply_a_transfer :
    asserted (stem ++ ["бу","эт"]) (scene false false) ∧
    asserted (stem ++ ["эт","бу"]) (scene false false) ∧
    ¬ (scene false false).occurred false transfer :=
  ⟨(recipient_only_iff _ _).2 rfl, (message_only_iff _ _).2 rfl, fun h => Bool.noConfusion h.1⟩

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println ((reading line.trimAscii.toString).getD "reject")
