import Laiu.DialogueTrial
import Laiu.Pronouns

/-! TALK · опыт. Во фразе о сказке желание, факт рассказа и будущее
    действие проверяются независимо. Вежливость и цель реплики из одной
    грамматики не следуют. В общий словарь новые формы не добавляются. -/
namespace Laiu.StoryQuestion

open Syntax
abbrev Words := List String

structure Story where
  teller : Person
  recipient : Person
  topic : Option String
  deriving DecidableEq, Repr

inductive Scope where
  | current | future | wants (holder : Person)
  deriving DecidableEq, Repr

structure Query where
  scope : Scope
  story : Story
  deriving DecidableEq, Repr

def Story.valid (s : Story) : Bool :=
  s.topic.all (Morphology.nouns.contains ·)

private def actor (w : String) := readPerson (Pronouns.normalizeWord w)

private def story (who receiver : String) (topic : Option String) : Option Story := do
  let s : Story := ⟨← actor who, ← actor receiver, topic⟩
  guard s.valid
  return s

private def core : Words → Option Story
  | [p, "мит", "мэра", "куа", r] => story p r none
  | [p, "мит", "мэра", "куа", r, "лэм", n] => story p r (some n)
  | _ => none

def parse : Words → Option Query
  | h :: "ми" :: "тэ" :: rest => do
    let "эм" :: "эт" :: reversed := rest.reverse | none
    return ⟨.wants (← actor h), ← core reversed.reverse⟩
  | p :: "мит" :: "лу" :: rest => do
    let "эм" :: reversed := rest.reverse | none
    return ⟨.future, ← core (p :: "мит" :: reversed.reverse)⟩
  | ws => do
    let "эм" :: reversed := ws.reverse | none
    return ⟨.current, ← core reversed.reverse⟩

def Query.render (q : Query) : Words :=
  let s := q.story
  let rest := ["мэра","куа",s.recipient.word] ++
    (match s.topic with | none => [] | some n => ["лэм",n])
  let start := [s.teller.word,"мит"]
  match q.scope with
  | .current => start ++ rest ++ ["эм"]
  | .future => start ++ ["лу"] ++ rest ++ ["эм"]
  | .wants h => [h.word,"ми","тэ"] ++ start ++ rest ++ ["эт","эм"]

private theorem actor_word (p : Person) : actor p.word = some p := by
  simp [actor, Pronouns.normalize_standard, readPerson_word]

theorem roundtrip (q : Query) (valid : q.story.valid = true) :
    parse q.render = some q := by
  obtain ⟨scope, narrator, recipient, topic⟩ := q
  cases scope <;> cases topic <;>
    simp_all [Query.render, parse, core, story, actor_word, Story.valid, guard]

/-- Событие и желание разных людей могут меняться независимо. -/
structure Scene where
  now : Story → Bool
  later : Story → Bool
  wish : Person → Story → Bool

def answer (s : Scene) (q : Query) : Bool :=
  match q.scope with
  | .current => s.now q.story
  | .future => s.later q.story
  | .wants p => s.wish p q.story

def hear (s : Scene) (xs : Words) := (parse xs).map (answer s)

theorem want_preserved (s : Scene) (p : Person) (t : Story) (h : t.valid = true) :
    hear s (Query.render ⟨.wants p,t⟩) = some (s.wish p t) := by
  simp only [hear, roundtrip ⟨.wants p,t⟩ h]
  rfl

theorem independent (t : Story) (p : Person) (h : t.valid = true) (a b c : Bool) :
    ∃ s : Scene,
    hear s (Query.render ⟨.current,t⟩) = some a ∧
    hear s (Query.render ⟨.future,t⟩) = some b ∧
    hear s (Query.render ⟨.wants p,t⟩) = some c := by
  refine ⟨⟨fun _ => a, fun _ => b, fun _ _ => c⟩, ?_⟩
  simp only [hear, roundtrip ⟨.current,t⟩ h, roundtrip ⟨.future,t⟩ h, roundtrip ⟨.wants p,t⟩ h]
  exact ⟨rfl,rfl,rfl⟩

#guard decide (parse ["а","ми","тэ","и","мит","мэра","куа","а","лэм","ну","эт","эм"] =
  some ⟨.wants .listener, .speaker, .listener, some "ну"⟩)
#guard decide (parse ["авэ","ми","тэ","эмэ","мит","мэра","куа","омэ","эт","эм"] =
  some ⟨.wants .polite, .neutralPlural, .women, none⟩)
#guard (parse ["а","ми","тэ","и","мит","мэра","куа","а","лэм","ну","эм","эт"]).isNone
#guard (parse ["а","ми","тэ","и","мит","мэра","куа","а","лэм","ну","эм"]).isNone
#guard (parse ["а","ми","тэ","и","мит","мэра","куа","а","лэм","ки","эт","эм"]).isNone
#guard (parse ["и","мит","мэра","лэм","ну","куа","а","эм"]).isNone

end Laiu.StoryQuestion
