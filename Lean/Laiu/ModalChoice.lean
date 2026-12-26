import Laiu.ModalReplies
import Laiu.Attribution
import Laiu.Phonology

/-! Опыт. Отдельно проверяем модальный вопрос, оценку возможности события
    и сведения сцены, которые ни один из этих разборов не обязан передать. -/
namespace Laiu.ModalChoice

open Modality Syntax WarmTurns EmotionalReplies
open WorldSemantics (formulaMeaningAt)

inductive Task where
  | walk | reachGarden | takeWater | seeGarden
  deriving DecidableEq, Repr

private def tasks : List Task := [.walk, .reachGarden, .takeWater, .seeGarden]

def Task.verb : Task → KnownVerb
  | .walk | .reachGarden => ⟨"ки", by decide⟩
  | .takeWater => ⟨"кэ", by decide⟩
  | .seeGarden => ⟨"пи", by decide⟩

def Task.arguments : Task → List Argument
  | .walk => []
  | .reachGarden => spatialArguments (some (.direction, .garden))
  | .takeWater => [.object (.nominal ⟨[], ⟨"ил", .singular⟩⟩) false]
  | .seeGarden => [.object (.nominal ⟨[], ⟨"тив", .singular⟩⟩) false]

structure Reading where
  who : Person
  op : Operator
  task : Task
  outer : Bool
  inner : Bool
  deriving DecidableEq, Repr

/-- Формула проверяемой проекции. Время обеих частей здесь настоящее. -/
def Reading.formula (r : Reading) : Formula :=
  let event := Formula.time .present (.phase .neutral (.aspect false false
    (.predicate r.who r.task.verb r.task.arguments)))
  let event := if r.task == .reachGarden then .result event else event
  let body := if r.inner then .negate event else event
  let core := Formula.time .present (.phase .neutral (.modal r.op r.who body))
  if r.outer then .negate core else core

private def ops : List Operator := [.ability, .permission, .desire]

private def project (q : Clause) : Option Reading := do
  guard (ops.contains q.operator)
  let .action (.simple a) := q.complement | none
  let task ← tasks.find? fun t => t.verb == a.verb &&
    t.arguments == a.arguments.map Argument.semantic
  return ⟨q.subject, q.operator, task, q.negative, a.negative⟩

/-- Не угадываем вопрос по глаголу. Нужен однозначный разбор всего входа,
    включая эм. Отклоняем искажение области, участников, времени или результата. -/
def read (ws : Words) : Option Reading := do
  let some ⟨.modal q, .neutral⟩ := YesNoQuestions.parse ws | none
  let r ← project q
  if q.formula == r.formula then some r else none

theorem parsed {ws : Words} {r : Reading} (ok : read ws = some r) :
    ∃ q, YesNoQuestions.parse ws = some ⟨.modal q, .neutral⟩ ∧ q.formula = r.formula := by
  unfold read at ok
  split at ok <;> try contradiction
  rename_i q h
  obtain ⟨x, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i same
  obtain rfl := Option.some.inj ok
  exact ⟨q, h, by simpa using same⟩

/-- Две альтернативы для одного участника и одного конкретного действия.
    Возможности действовать и воздержаться не обязаны быть дополнениями. -/
structure Options where
  act : Bool
  refrain : Bool
  deriving DecidableEq, Repr

def Options.allows (o : Options) (f : Bool → Prop) : Prop :=
  (o.act = true ∧ f true) ∨ (o.refrain = true ∧ f false)

structure Scene where
  capacity : Options
  permission : Options
  preferred : Option Bool
  reports : Option Person → Person → Time → Options
  opportunity : Bool
  decision : Option Bool

/-- Контрмодель для одного действия. При равном предпочтении обоих исходов
    желание требует истинности во всех предпочтительных мирах. -/
def Scene.assess (s : Scene) (op : Operator) (f : Bool → Prop) : Prop :=
  match op with
  | .ability => s.capacity.allows f
  | .permission => s.permission.allows f
  | .desire => match s.preferred with
    | some w => f w
    | none => f true ∧ f false
  | _ => False   -- вне проекции

def model (r : Reading) (s : Scene) : WorldSemantics.Interpretation where
  World := Bool
  noun := fun _ _ _ => False
  groupedAction := fun _ _ => False
  simplePredicate := fun p v args w =>
    p = r.who ∧ v = r.task.verb ∧ args = r.task.arguments ∧ w = true
  aspect := fun _ _ f => f
  phase := fun _ f => f
  time := fun _ f => f
  result := id
  modal := fun op p f _ => p = r.who ∧ s.assess op f

def Reading.holds (r : Reading) (s : Scene) : Prop :=
  let body := fun w : Bool => if r.inner then ¬ w = true else w = true
  if r.outer then ¬ s.assess r.op body else s.assess r.op body

theorem meaning {ws : Words} {r : Reading} (ok : read ws = some r) (s : Scene) :
    ∃ q, YesNoQuestions.parse ws = some ⟨.modal q, .neutral⟩ ∧
      (formulaMeaningAt (model r s) q.formula false ↔ r.holds s) := by
  obtain ⟨q, h, same⟩ := parsed ok
  refine ⟨q, h, ?_⟩
  rw [same]
  by_cases result : r.task == .reachGarden <;>
    cases outer : r.outer <;> cases inner : r.inner <;>
    simp [Reading.formula, Reading.holds, outer, inner, result, formulaMeaningAt, model]

/-- Отдельная реплика с эли о ходьбе. Возвращаем сам разбор с источником.
    Не сворачиваем в него причину, вложенный вопрос или форму с тукин. -/
def report (ws : Words) : Option Attribution.Claim := do
  let c ← Attribution.parse ws
  guard (c.stance != .plain && c.content.travel == .go &&
    c.content.phase == .neutral && !c.content.result && c.content.spatial.isNone)
  return c

/-- Возможность относительно сведений названного источника в данной сцене.
    При отсутствии мэн используем собственную оценку говорящего. -/
def compatible (c : Attribution.Claim) (s : Scene) : Prop :=
  let event := fun w : Bool => if c.content.negative then ¬ w = true else w = true
  let possible := (s.reports c.source c.content.person c.content.time).allows event
  match c.stance with
  | .possible => possible
  | .impossible => ¬ possible
  | .plain => False -- report исключает этот случай

/-- Смена факта доступа или решения совместима со всеми прежними ответами
    в этой модели. Не утверждаем тождество сцен в полном языке. -/
theorem hidden_facts (s : Scene) (available : Bool) (decision : Option Bool) :
    let t := { s with opportunity := available, decision }
    (∀ ws, (read ws).map (·.holds s) = (read ws).map (·.holds t)) ∧
    (∀ ws, (report ws).map (compatible · s) = (report ws).map (compatible · t)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

private def garden : Scene where
  capacity := ⟨true, true⟩
  permission := ⟨true, true⟩
  preferred := some true
  reports := fun source who t =>
    if source == some .woman && who == .listener && t == .future
    then ⟨false, true⟩ else ⟨true, true⟩
  opportunity := false
  decision := some false

private def water : Scene :=
  { garden with
    permission := ⟨false, true⟩
    preferred := none
    opportunity := true
    decision := none }

/-- Сад закрыт. Способность идти, разрешение и желание совместимы
    с отсутствием доступа и решением остаться. -/
theorem closed_garden :
    (∀ op ∈ ops, (Reading.mk .listener op .walk false false).holds garden) ∧
    garden.opportunity = false ∧ garden.decision = some false := by
  simp [ops, Reading.holds, Scene.assess, Options.allows, garden]

/-- Воду взять способен, но не разрешено. Без предпочтения ни одно
    из двух желаний не следует из отсутствия противоположного. -/
theorem not_equivalent :
    (Reading.mk .speaker .ability .takeWater false false).holds water ∧
    (Reading.mk .speaker .permission .takeWater true false).holds water ∧
    (Reading.mk .speaker .desire .takeWater true false).holds water ∧
    ¬ (Reading.mk .speaker .desire .takeWater false true).holds water ∧
    (∀ op ∈ [Operator.ability, .permission],
      (Reading.mk .listener op .walk false true).holds garden ∧
      ¬ (Reading.mk .listener op .walk true false).holds garden) := by
  simp [Reading.holds, water, garden, Scene.assess, Options.allows]

/-- Возможность не идти совместима с возможностью идти. У источника
    может быть иная картина. Доступ не подставляется за источник. -/
theorem source_and_scope :
    ∃ a b c, report ["эли","а","ли","ки","лу"] = some a ∧
      report ["ли","эли","а","ки","лу"] = some b ∧
      report ["мэн","о",",","ли","эли","а","ки","лу"] = some c ∧
      compatible a garden ∧ ¬ compatible b garden ∧ compatible c garden := by
  let walk : Syntax.Phrase := ⟨.listener, false, .neutral, .go, .future, false, none⟩
  refine ⟨⟨none,.possible,{ walk with negative := true }⟩, ⟨none,.impossible,walk⟩,
    ⟨some .woman,.impossible,walk⟩, by decide +revert, by decide +revert, by decide +revert, ?_⟩
  simp [compatible, garden, walk, Options.allows]

-- Проверочные строки строятся отдельно от формул и от разбора.
private def eventWords (task : Task) : Words :=
  match task with
    | .walk => ["ки"]
    | .reachGarden => ["ки","ка","куа","тив"]
    | .takeWater => ["кэ","ил"]
    | .seeGarden => ["пи","тив"]

private def prompt (r : Reading) (marked : Bool := false) : Words :=
  [r.who.word] ++ (if r.outer then ["ли"] else []) ++ [r.op.word] ++
    (if marked then ["лэ"] else []) ++ (if r.inner then ["ли"] else []) ++
    eventWords r.task ++ ["эм"]

private def questions : List Reading :=
  [Person.speaker, Person.listener].flatMap fun who => ops.flatMap fun op =>
    tasks.flatMap fun task => [false, true].flatMap fun outer => [false, true].map fun inner =>
      ⟨who, op, task, outer, inner⟩

private def asked : Turn := ⟨1,2,0⟩
private def replied : Turn := ⟨2,1,0⟩

private def checkReply (r : Reading) (answer : Particles.Answer) : Bool := Id.run do
  let past := [(asked, prompt r)]
  let short := PolarityAnswers.short answer
  let some reply := ModalReplies.expand past replied true short | return false
  let expected := { r with
    who := if r.who == .speaker then .listener else .speaker
    outer := if answer == .confirm then r.outer else !r.outer }
  return reply.formula == expected.formula && reply.render == (prompt expected).dropLast &&
    ModalReplies.compact past replied true reply.render == some short

-- Все 96 вопросов с подтверждением и с отрицанием.
#guard decide (
    questions.length = 96 ∧
    questions.all (fun r => read (prompt r) == some r &&
      checkReply r .confirm && checkReply r .deny) = true)

-- Среди отказов есть грамматичные вопросы за пределами выбранной схемы.
#guard decide (
    [["а","тукин","ки","эм"], ["а","кэнис","тив","эм"], ["а","лип","ил","эм"],
     ["а","ми","ил","эм"], ["а","тил","ки","эм"], ["а","тал","ки","лу","эм"],
     ["а","ми","ки","куа","тив","эм"], ["а","лип","ки"], ["а","тал","ки","эм","эм"],
     ["а","лип","ки","лам"], ["эли","а","ки","эм"]].all (fun ws => (read ws).isNone) ∧
    [["эмри","эли","а","ки"], ["а","ки"], ["эли","а","кэ","ил"],
     ["а","тукин","ло","ка","тэ","а","ки","лу","эт"]].all
      (fun ws => (report ws).isNone))

/- Отдельно проверяем строки из опыта сравнения. Они выходят за
    настоящее время проекции. Положение лу меняет область времени. -/
#guard decide (
    (Modality.parse ["инэ","лип","лу","ки"]).any (fun c =>
      c.operator == .ability && c.time == .future &&
        match c.complement with
        | .action (.simple a) => a.time == .implicit
        | _ => false) ∧
    (Modality.parse ["инэ","ми","ки","лу"]).any (fun c =>
      c.operator == .desire && c.time == .implicit &&
        match c.complement with
        | .action (.simple a) => a.time == .future
        | _ => false))

private def canTake := ["и","лип","кэ","ил","эм"]
private def mayTake := ["и","тал","кэ","ил","эм"]
private def see := ["а","лип","пи","тив","эм"]
private def clearly := ["а","лип","лэ","пи","тив","эм"]
private def unseen := ["а","ли","пи","тив","эм"]

private def reply (q answer : Words) : Option Words :=
  (ModalReplies.expand [(asked, q)] replied true answer).map Clause.render

/- Два вопроса без ответа и два варианта того, что было услышано,
    требуют разных проверок контекста. -/
#guard decide (
    reply canTake ["ла"] = some ["а","лип","кэ","ил"] ∧
    reply mayTake ["ли"] = some ["а","ли","тал","кэ","ил"] ∧
    ModalReplies.expand [(asked, canTake), (asked, mayTake)] replied true ["ли"] = none ∧
    ModalReplies.compactHeard [(asked,[canTake,mayTake])] replied true
      ["а","ли","тал","кэ","ил"] = none ∧
    reply ["а","ли","ми","ки","эм"] ["ли"] = some ["и","ми","ки"] ∧
    reply ["а","ми","ли","ки","эм"] ["ли"] = some ["и","ли","ми","ли","ки"])

private def profile (words : Words) := Phonology.withoutSoundLength (String.join words)

private def direct : List Words :=
  [Person.speaker, Person.listener].flatMap fun who => tasks.flatMap fun task =>
    [false, true].map fun neg =>
      [who.word] ++ (if neg then ["ли"] else []) ++ eventWords task ++ ["эм"]

private def clarify (r : Reading) : Words :=
  prompt r ((direct.map profile).contains (profile (prompt r)))

-- Принимаются обе стороны совпадения. Уточняем только совпавшие
-- вопросы и снова проверяем их разбор, включая обе области отрицания.
#guard decide (
    direct.length = 16 ∧ direct.all (fun ws => (YesNoQuestions.parse ws).isSome) ∧
    (questions.map fun r => profile (prompt r)).Nodup ∧
    (((questions.map (fun r => prompt r) ++ direct).map profile).eraseDups.length = 110) ∧
    (questions.filter fun r => clarify r != prompt r).length = 2 ∧
    questions.all (fun r => read (clarify r) == some r) ∧
    ((questions.map clarify ++ direct).map profile).Nodup)

#guard decide (
    (YesNoQuestions.parse unseen).any (fun c => match c.predicate with
      | .event _ => true | _ => false) ∧
    profile see = profile unseen ∧ profile clearly ≠ profile unseen ∧
    read see = some ⟨.listener,.ability,.seeGarden,false,false⟩ ∧ read clearly = read see ∧
    ModalReplies.compactHeard [(asked,[see,unseen])] replied true ["и","лип","пи","тив"] = none ∧
    ModalReplies.compactHeard [(asked,[see,clearly])] replied true ["и","лип","пи","тив"] =
      some ["ла"] ∧ reply clearly ["ла"] = some ["и","лип","лэ","пи","тив"])

/- Гласные доли и буквы. При переспросе учитываем и первый вопрос.
    Время на молчание и смену говорящего сюда не входит. -/
private def cost (lines : List Words) : Nat × Nat :=
  let letters := String.join lines.flatten
  (Phonology.vowelBeats letters, letters.length)

#guard decide (
    cost [mayTake, ["ли"]] = (6,12) ∧
    cost [canTake, ["ла"], mayTake, ["ли"]] = (12,24) ∧
    cost [canTake, mayTake, ["а","лип","кэ","ил"], ["а","ли","тал","кэ","ил"]] = (19,38) ∧
    cost [canTake, mayTake, mayTake, ["ли"]] = (16,32) ∧
    cost [see, ["ла"]] = (6,13) ∧
    cost [clearly, ["ла"]] = (7,15) ∧
    cost [see, clearly, ["ла"]] = (12,26))

end Laiu.ModalChoice
