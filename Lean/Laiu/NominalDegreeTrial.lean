import Laiu.CopularQuestions
import Laiu.Phonology

/-! Эксперимент. Именное подлежащее, явное «ри» и ровно одна роль.
    Грамматику сказуемого и место ориентира задаёт Modality.readArguments. -/
namespace Laiu.NominalDegreeTrial

open Syntax Morphology Modality
abbrev Words := List String

inductive Scope where
  | place (site : Place)
  | comparison (degree : AdjectiveDegree) (reference : Participant)
  deriving DecidableEq, Repr

structure Reading where
  subject : NounForm
  adjective : String
  scope : Scope
  question : Option Particles.Question
  deriving DecidableEq, Repr

/-- Восстановление обычной записи после нормализации ясных местоимений. -/
def Reading.render (r : Reading) : Words :=
  let predicate := match r.scope with
    | .place p => [r.adjective, "ин", p.word]
    | .comparison d x => d.words r.adjective (some x.words)
  [r.subject.word, "ри"] ++ predicate ++ r.question.toList.map Particles.Question.word

private def rootReference : Participant → Bool
  | .person _ => true
  | .nominal n => n.adjectives.isEmpty && nouns.contains n.noun.stem

private def decode (ws : Words) : Option Reading := do
  let q := ws.getLast?.bind Particles.readQuestion
  let body := if q.isSome then ws.dropLast else ws
  let who :: "ри" :: rest := body | none
  let n ← readNounForm who
  guard (nouns.contains n.stem)
  -- Переданный служебный параметр .speaker не становится подлежащим.
  -- В этом фрагменте запрещены и привязка, и прямое дополнение.
  let args ← readArguments .speaker "ри" .implicit rest
  match args with
  | [.property p] =>
    let some d := p.degree | none
    let some x := p.reference | none
    guard (p.meaning.isSome && rootReference x)
    return ⟨n, p.adjective, .comparison d x, q⟩
  | [.property p, .spatial .location (.nominal x)] =>
    guard (p.meaning.isSome && p.degree.isNone && p.reference.isNone && x.adjectives.isEmpty)
    let site ← readPlace x.noun.word
    return ⟨n, p.adjective, .place site, q⟩
  | _ => none

def parse (xs : Words) : Option Reading := do
  let ws := Pronouns.normalize xs
  let r ← decode ws
  let body := if r.question.isSome then ws.dropLast else ws
  if r.render = ws ∧ CopularQuestions.candidates (body.drop 2) = [] ∧
      YesNoQuestions.parseCandidates body = [] then some r else none

/-- Разбор сохраняет всё нормализованное сообщение, включая вопрос,
    и не подменяет ранее доступный простой ответ или вопрос. -/
theorem faithful {xs r} (h : parse xs = some r) :
    let ws := Pronouns.normalize xs
    let body := if r.question.isSome then ws.dropLast else ws
    r.render = ws ∧ CopularQuestions.candidates (body.drop 2) = [] ∧
      YesNoQuestions.parseCandidates body = [] := by
  unfold parse at h
  obtain ⟨a, _, rest⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at rest
  split at rest <;> split at rest <;> simp_all

/-- Для группы нужна внешняя полная область сравнения с самим участником.
    Случай равенства на вершине шкалы оставлен открытым. -/
structure Scene where
  resolve : Participant → Option Nat
  group : Participant → Option (List Nat)
  value : String → Nat → Int
  threshold : String → Int
  inside : Nat → Place → Bool

def Reading.evaluate (r : Reading) (s : Scene) : Option Bool := do
  let actor ← s.resolve (.nominal ⟨[], r.subject⟩)
  let score := s.value r.adjective
  match r.scope with
  | .place p => return s.inside actor p && score actor >= s.threshold r.adjective
  | .comparison .superlative ref =>
    let domain ← s.group ref
    guard (domain.contains actor)
    let others := domain.filter (· != actor)
    if others.any (fun x => score x > score actor) then return false
    guard (others.all (fun x => score x < score actor))
    return true
  | .comparison .more ref => return score actor > score (← s.resolve ref)
  | .comparison .less ref => return score actor < score (← s.resolve ref)
  | .comparison .equative ref => return score actor == score (← s.resolve ref)

private def scene : Scene where
  resolve := fun p => match p.words with
    | ["там"] => some 1
    | ["тив"] => some 2
    | _ => none
  -- Дом (1) и другой объект (3) входят в группу. Сам сад (2) имеет
  -- отдельную оценку для прямого сравнения «дом красивее сада».
  group := fun p => if p.words == ["тив"] then some [1,3] else none
  value := fun _ who => if who == 1 then 4 else 6
  threshold := fun _ => 3
  inside := fun who where_ => who == 1 && where_ == .garden

private def evaluate (s : Scene) (text : String) : Option Bool :=
  (parse (text.splitOn " ")).bind (·.evaluate s)

#guard decide (
  evaluate scene "там ри сим ин тив" = some true ∧
  evaluate scene "там ри сиим ин тив" = some false ∧
  evaluate scene "там ри ув сим эн тив" = some false ∧
  evaluate scene "там ри ов сим эн тив" = some true ∧
  evaluate scene "там ри нал сим тив" = some false ∧
  evaluate {scene with group := fun _ => none} "там ри сиим ин тив" = none ∧
  evaluate {scene with group := fun _ => some [3]} "там ри сиим ин тив" = none ∧
  evaluate {scene with value := fun _ who => if who == 3 then 2 else scene.value "сим" who}
    "там ри сиим ин тив" = some true ∧
  evaluate {scene with value := fun _ who => if who == 3 then 2 else scene.value "сим" who}
    "там ри ув сим эн тив" = some false ∧
  evaluate {scene with value := fun _ _ => 4} "там ри сиим ин тив" = none ∧
  evaluate {scene with value := fun _ _ => 4} "там ри нал сим тив" = some true ∧
  evaluate {scene with value := fun _ who => if who == 1 then 6 else 3}
    "там ри сиим ин тив" = some true ∧
  Phonology.withoutSoundLength "тамрисиминтив" = Phonology.withoutSoundLength "тамрисииминтив")

#guard decide (
  parse ["там","ри","сиим","ин","имэ","эм"] =
    parse ["там","ри","сиим","ин","ии","эм"] ∧
  (parse ["там","ри","сиим","ин","имэ","эм"]).map Reading.render =
    some ["там","ри","сиим","ин","ии","эм"] ∧
  (parse ["ар","ри","ув","пар","эн","ну"]).map Reading.render =
    some ["ар","ри","ув","пар","эн","ну"] ∧
  ["там ри сим", "там ри сиим", "там ри ин тив", "там ри сиим ари",
   "там ри сим эн тив", "там ри нал сим эн и", "там ри ув сим ин тив",
   "там ри ув сим", "там ри сиим ин", "там ри сиим ин тив ин там",
   "там ри ув сим эн сим тив", "то ри сиим ин тив", "и ри сим ин тив"].all
    (fun s => (parse (s.splitOn " ")).isNone) = true)

end Laiu.NominalDegreeTrial
