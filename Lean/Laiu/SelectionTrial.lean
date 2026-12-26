import Laiu.DialogueTrial
import Laiu.QuestionContextReview
import Laiu.Restriction
import Laiu.Logic

/-! TALK 013 and 038 · Two different restrictions on one answer.
    A choice of quality depends on an earlier request. A demonstrative
    depends on a shared indication, never on a guess about true answers. -/
namespace Laiu.SelectionTrial

open QuestionContextReview (Pending Scene)
open WarmTurns (Words)
open TransferAnswers (Item)

/-- One live question, same topic, reversed participants and same clock. -/
def current (pending : Pending) (now : Scene) : Option (Scene × Words) := do
  let .one before words := pending | none
  if before.topic == now.topic && now.turn.reverses before.turn then some (before, words) else none

theorem current_iff (live : Pending) (now before : Scene) (words : Words) :
    current live now = some (before,words) ↔
      live = .one before words ∧ before.topic = now.topic ∧ now.turn.reverses before.turn := by
  cases live with
  | zero | many => simp [current]
  | one prior q =>
    simp [current]
    grind

/-- Only the request to give the speaker water or food. The experiment
    assumes a single familiar addressee, as in the two-person dialogue deck. -/
def requested : Words → Option Item
  | "мо" :: ws => do
    let some ⟨⟨.listener,false,.neutral,.give,.implicit,false,item,none,some .speaker⟩,none⟩ :=
      Restriction.parse ("а" :: ws) | none
    return item
  | _ => none

structure Offer where
  item : Item
  left : String
  right : String
  deriving DecidableEq, Repr

def offer (request question : Words) : Option Offer := do
  let item ← requested request
  let (a,b) ← DialogueTrial.choices question
  return ⟨item,a,b⟩

/-- "эла" governs the listener's choice. It does not claim that two
    qualities cannot both hold of an object. -/
def Offer.pick (o : Offer) : Words → Option (Item × String)
  | [w] => if Logic.Connector.one.eval [w == o.left, w == o.right] then some (o.item,w) else none
  | _ => none

theorem pick_iff (o : Offer) (diff : o.left ≠ o.right) (i : Item) (w : String) :
    o.pick [w] = some (i,w) ↔ o.item = i ∧ (w = o.left ∨ w = o.right) := by
  cases a : w == o.left <;> cases b : w == o.right <;>
    simp [Offer.pick, a, b, Logic.Connector.eval, Logic.exactlyOne, Logic.noneChosen] <;>
    simp_all <;> grind

/-- The extra adjective turn is a probe, not part of the original scene. -/
def answerOffer (prior : List (Scene × Words)) (pending : Pending) (now : Scene)
    (reply : Words) : Option (Item × String) := do
  let [(requester,request)] := prior | none
  let (_,question) ← current pending now
  guard (requester == now)
  (← offer request question).pick reply

/-- Repeated indications of one object are harmless. Never select the
    first of several distinct objects or silently choose the farthest. -/
def sole : List Nat → Option Nat
  | [] => none
  | x :: xs => if xs.all (· == x) then some x else none

theorem sole_iff (xs : List Nat) (n : Nat) :
    sole xs = some n ↔ n ∈ xs ∧ ∀ m ∈ xs, m = n := by
  cases xs with
  | nil => simp [sole]
  | cons x xs =>
    simp [sole]
    grind

/-- The interlocutors supply the common group and the referents of a
    near/far gesture in the reply scene, independently of the true facts. -/
structure Indication where
  scene : Scene
  noun : String
  members : List Nat
  distance : Deixis.Distance
  targets : List Nat

def Indication.plural (i : Indication) : Bool :=
  !i.members.isEmpty && (sole i.members).isNone

def Indication.focus (i : Indication) := sole (i.members.filter i.targets.contains)

theorem focus_iff (i : Indication) (x : Nat) :
    i.focus = some x ↔ x ∈ i.members ∧ x ∈ i.targets ∧
      ∀ y, y ∈ i.members → y ∈ i.targets → y = x := by
  simp [Indication.focus, sole_iff, and_assoc]

/-- The person is interpreted in the questioner's scene, even after the
    speakers change places. Retain the verb and reference to that scene. -/
structure Claim where
  asked : Scene
  subject : Syntax.Person
  verb : Voice.Verb
  object : Nat
  deriving DecidableEq, Repr

def resolve (live : Pending) (now : Scene) (i : Indication) (reply : Words) : Option Claim := do
  let (asked,question) ← current live now
  let (noun,who,verb) ← DialogueTrial.selectFrom question
  let [w] := reply | none
  guard (i.scene == now && i.noun == noun && i.plural && Deixis.read w == some (i.distance,.one))
  return ⟨asked,who,verb,← i.focus⟩

def check (live : Pending) (now : Scene) (i : Indication) (reply : Words)
    (facts : Claim → Bool) : Option Bool :=
  (resolve live now i reply).map facts

theorem answer_iff (live : Pending) (now asked : Scene) (i : Indication)
    (question : Words) (who : Syntax.Person) (v : Voice.Verb) (x : Nat)
    (ready : current live now = some (asked,question))
    (parsed : DialogueTrial.selectFrom question = some (i.noun,who,v))
    (here : i.scene = now) (many : i.plural) :
    resolve live now i [Deixis.word i.distance .one] = some ⟨asked,who,v,x⟩ ↔
      x ∈ i.members ∧ x ∈ i.targets ∧ ∀ y, y ∈ i.members → y ∈ i.targets → y = x := by
  rw [← focus_iff]
  cases h : i.focus <;> simp [resolve,ready,parsed,here,many,Deixis.read_word,guard,h]

private def a : Scene := ⟨⟨1,2,7⟩,8⟩
private def ask := ["эмас","эн","ариам","а","пи"]
private def field (targets : List Nat) : Indication :=
  ⟨a.reverse,"ари",[1,2,3],.far,targets⟩

/-- Seeing two stars does not block a reference to one of them.
    Conversely even one true answer cannot supply a missing gesture. -/
example : check (.one a ask) a.reverse (field [2,4]) ["во"] (fun c => c.object ≤ 2) = some true ∧
    check (.one a ask) a.reverse (field [2,4]) ["во"] (fun c => c.object == 1) = some false ∧
    check (.one a ask) a.reverse (field [1,2]) ["во"] (fun c => c.object == 1) = none ∧
    check (.one a ask) a.reverse (field []) ["во"] (fun c => c.object == 1) = none := by decide

private def pick (ws : Words) := answerOffer [(a,["мо","му","ил","куа","и"])]
  (.one a.reverse ["эмас","эн","пар","эла","нар"]) a ws

example : pick ["пар"] = some (.water,"пар") ∧ pick ["нар"] = some (.water,"нар") ∧
    pick ["ла"] = none ∧ pick ["пар","на","нар"] = none := by decide

end Laiu.SelectionTrial
