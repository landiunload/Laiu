import Laiu.ExpressionContext

/-! 2е · 2з · 2к. A name is selected from the exchange, never supplied by
    the caller. Operands of renew are normalized expanded word sequences. -/
namespace Laiu.ExpressionContext.Handover
open Expression (Words)

inductive Key where
  | first | second
  deriving Repr, DecidableEq

def Key.word : Key → String
  | .first => "лэмир"
  | .second => "лэрин"

abbrev Entry := Key × Binding Words

/-- Only one or two active definitions. The second may denote the very
    same thing as the first. Its name must nevertheless be recoverable. -/
private def select (entries : List Entry) (q : Words) : Option (Entry × Words) := do
  guard (q.length ≤ 256)
  let first :: rest := entries | none
  match rest with
  | [] => pure ()
  | [other] => guard (first.1 != other.1 && first.2.scope == other.2.scope)
  | _ => none
  if let w :: "ри" :: "тэ" :: tail := q then
    let some chosen := entries.find? (fun e => e.1.word == w) | none
    let "эм" :: "эт" :: reversed := tail.reverse | none
    return (chosen, reversed.reverse ++ ["эм"])
  guard rest.isEmpty
  return (first, q)

def hear (now : Scene) (entries : List Entry) (q : Words) (answer : String) : Option Entry := do
  let ((key, b), body) ← select entries q
  return (key, ← renew now b body answer)

theorem confirmed {now entries q answer out} (ok : hear now entries q answer = some out) :
    ∃ b body, select entries q = some ((out.1, b), body) ∧ now = b.scope.reverse ∧
      out.2.scope = now ∧ answer = "ла" ∧ flip out.2.value = b.value ∧
      body = out.2.value ++ ["эм"] := by
  unfold hear at ok
  obtain ⟨⟨⟨k,b⟩,body⟩,h,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨renewedValue,success,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  exact ⟨b,body,h,renewed success⟩

theorem explicit_when_two {now q a x f g}
    (ok : hear now [f,g] q a = some x) :
    ∃ tail, q = x.1.word :: "ри" :: "тэ" :: tail := by
  obtain ⟨_,_,chosen,_⟩ := confirmed ok
  unfold select at chosen
  simp [guard] at chosen
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  split at chosen
  · split at chosen
    · rename_i e eq
      have hw := List.find?_some eq
      split at chosen <;> simp_all
    · contradiction
  · contradiction

private def scene : Scene := ⟨1,2,3,4⟩
private def f : Entry := (.first, ⟨scene, ["и","но"]⟩)
private def g : Entry := (.second, f.2)
private def q := ["а","но","эм"]

example :
    (hear scene.reverse [f] q "ла").map Prod.fst = some .first ∧
    (hear scene.reverse [f,g] q "ла").isNone ∧
    (hear scene.reverse [g,f] q "ла").isNone ∧
    (hear scene.reverse [f,g] ["лэрин","ри","тэ","а","но","эт","эм"] "ла").map Prod.fst =
      some .second ∧
    (hear scene.reverse [f,g] ["лэрин","ри","тэ","лэмир","эт","эм"] "ла").isNone ∧
    (hear scene.reverse [f,g] ["лэрин","ри","тэ","а","ли","но","эт","эм"] "ла").isNone ∧
    (hear scene.reverse [f,g] ["лэрин","ри","тэ","а","но","эт","эм"] "ли").isNone := by
  native_decide

/-- Each plan is priced in vowel beats and non-space letters. The
    thresholds concern this pair of messages, with no free definitions. -/
def wins (a b : Nat × Nat) := a.1 < b.1 ∧ a.2 < b.2

private def price (turns : List Words) : Nat × Nat :=
  ((turns.flatten.map Phonology.vowelBeats).sum, (turns.flatten.map String.length).sum)

private def first := ["и","лэ","мэу","на","нэм","тэ","а","роки","лу","эт"]
private def remember (ws : Words) := ["а","ро","тэ"] ++ ws ++ ["эт"]
private def introduce (k : Key) (ws : Words) := [k.word,"ри","тэ"] ++ ws ++ ["эт"]

example :
    price [flip first,flip (remember first)] = (28,51) ∧
    price [introduce .first first,flip first ++ ["эм"],["ла"]] = (31,59) ∧
    price [["лэмир"],flip (remember ["лэмир"])] = (8,17) ∧
    price [introduce .first first, introduce .second (remember ["лэмир"]),
      introduce .first (flip first) ++ ["эм"],["ла"],
      introduce .second (flip (remember first)) ++ ["эм"],["ла"]] = (70,137) ∧
    price [["лэмир"],["лэрин"]] = (4,10) := by native_decide

def direct (n : Nat) := (28*n,51*n)
def one (n : Nat) := (31 + 8*n,59 + 17*n)
def two (n : Nat) := (70 + 4*n,137 + 10*n)

theorem thresholds (n : Nat) :
    (wins (one n) (direct n) ↔ n ≥ 2) ∧
    (wins (two n) (direct n) ↔ n ≥ 4) ∧
    (wins (two n) (one n) ↔ n ≥ 12) := by
  simp only [wins, direct, one, two]
  omega

end Laiu.ExpressionContext.Handover
