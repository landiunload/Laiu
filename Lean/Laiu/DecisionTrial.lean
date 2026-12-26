import Laiu.ModalChoice

/-! Опыт. Рамку решения и три конструкции со словами проб распознаём
    только здесь. Содержание рамки, модальность и роли читает обычная грамматика. -/
namespace Laiu.DecisionTrial

open Syntax
abbrev Words := List String

structure Decision where
  maker : Person
  actor : Person
  destination : Place
  inside : Bool
  denies : Bool
  refrain : Bool
  whether : Bool
  asking : Bool
  deriving DecidableEq, Repr

private def neg (b : Bool) := if b then ["ли"] else []
private def ask (b : Bool) := if b then ["эм"] else []

def Decision.body (d : Decision) : Particles.Utterance :=
  let loc := if d.inside then Relation.location else .direction
  let clause : Phrase := ⟨d.actor, d.refrain, .neutral, .go, .future, false,
    some (loc,d.destination)⟩
  ⟨clause, if d.whether then some .neutral else none⟩

def Decision.render (d : Decision) : Words :=
  [d.maker.word] ++ neg d.denies ++ ["тукин","ло","ка","тэ"] ++
    Particles.renderUtterance d.body ++ ["эт"] ++ ask d.asking

private def parseFrame (words : Words) : Option Decision := do
  let who :: tail := words | none
  let maker ← readPerson who
  let (denies, tail) := takeNegation tail
  let "тукин" :: "ло" :: "ка" :: rest := tail | none
  let .frame content ending ← Frames.parse rest | none
  let q ← Particles.parseUtterance (Frames.render content)
  let some (loc,place) := q.clause.spatial | none
  guard (place != .tree)
  -- Любой другой вид вопроса, цель, время или остаток отвергается при сборке.
  return ⟨maker,q.clause.person,place,loc == .location,denies,q.clause.negative,
    q.question.isSome,Frames.render ending == ["эм"]⟩

def decision (ws : Words) : Option Decision := do
  let normalized := Pronouns.normalize ws
  let d ← parseFrame normalized
  if d.render = normalized then some d else none

/-- Возвращается исходная граница рамки, и чтение её содержимого
    независимо воспроизводится без восстановления опущенных ролей. -/
theorem faithful {ws : Words} {d : Decision} (ok : decision ws = some d) :
    d.render = Pronouns.normalize ws ∧
    Particles.parseUtterance (Particles.renderUtterance d.body) = some d.body := by
  obtain ⟨p, _, h⟩ := Option.bind_eq_some_iff.mp ok
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  exact ⟨by assumption, Particles.parse_utterance_render _⟩

/-- Результат именно того выбора в прошлом. Ключи решения и действия
    независимы. Нельзя заменить выбор, сделанный за меня, моим выбором. -/
abbrev Record := Person → Person → Place → Relation → Option Bool

def Decision.value (d : Decision) (book : Record) :=
  book d.maker d.actor d.destination (if d.inside then .location else .direction)

/-- Вопросительная рамка проверяет наличие любого из двух решений.
    Внешний вопрос запрашивает ответ, не утверждая его. -/
inductive Force where
  | claim (trueInScene : Bool)
  | query (correctConfirmation : Bool)
  deriving DecidableEq, Repr

def Decision.atValue (d : Decision) (chosen : Option Bool) : Force :=
  let yes := if d.whether then chosen.isSome else chosen == some (!d.refrain)
  let answer := if d.denies then !yes else yes
  if d.asking then .query answer else .claim answer

def hear (ws : Words) (book : Record) : Option Force :=
  (decision ws).map (fun d => d.atValue (d.value book))

theorem undecided {ws : Words} {d : Decision} (ok : decision ws = some d)
    (asserts : d.asking = false) (negative : d.denies = true) (question : d.whether = true)
    (book : Record) :
    hear ws book = some (.claim true) ↔ d.value book = none := by
  cases h : d.value book <;>
    simp [hear, ok, Decision.atValue, h, asserts, negative, question]

theorem denied_option {ws : Words} {d : Decision} (ok : decision ws = some d)
    (asserts : d.asking = false) (negative : d.denies = true) (fixed : d.whether = false)
    (book : Record) :
    hear ws book = some (.claim true) ↔ d.value book ≠ some (!d.refrain) := by
  simp [hear, ok, Decision.atValue, asserts, negative, fixed]

theorem no_assertion {ws : Words} {d : Decision} (ok : decision ws = some d)
    (asked : d.asking = true) (book : Record) (b : Bool) :
    hear ws book ≠ some (.claim b) := by
  simp [hear, ok, Decision.atValue, asked]

-- Чужой выбор совместим с прямо противоположным собственным.
private def opposing : Record := fun maker actor _ _ =>
  if maker == .speaker && actor == .listener then some true else some false

#guard decide (
  hear ["и","тукин","ло","ка","тэ","а","ки","лу","куа","тив","эт"] opposing =
    some (.claim true) ∧
  hear ["а","тукин","ло","ка","тэ","а","ли","ки","лу","куа","тив","эт"] opposing =
    some (.claim true) ∧
  hear ["и","ли","тукин","ло","ка","тэ","и","ки","лу","куа","тив","эт"] opposing =
    some (.claim true) ∧
  hear ["и","ли","тукин","ло","ка","тэ","и","ки","лу","куа","тив","эм","эт"] opposing =
    some (.claim false) ∧
  hear ["и","ли","тукин","ло","ка","тэ","и","ки","лу","куа","тив","эт","эм"] opposing =
    some (.query true))

/- Доступ к саду. Условие о проходе проверяем в двух интерпретациях.
   Не расширяем глобальное управление сум и словарь залога. -/
inductive Kind where
  | access | ticket | capable | permitted | forbidden | wants
  deriving DecidableEq, Repr

inductive Fact where
  | earlierClosure (negative : Bool)
  | personal (who : Person) (kind : Kind) (negative : Bool)
  deriving DecidableEq, Repr

def Fact.render : Fact → Words
  | .earlierClosure n => ["тив"] ++ neg n ++ ["сэ","кэнис","ло","ка"]
  | .personal p k n => [p.word] ++ neg n ++ match k with
    | .access => ["сум","лэ","пуриум","куа","тив"]
    | .ticket => ["сум","лэ","бокул","куа","тив"]
    | .capable => ["лип","лэ","ки"]
    | .permitted => ["тал","лэ","ки","ин","тив"]
    | .forbidden => ["тил","лэ","ли","ки","ин","тив"]
    | .wants => ["ми","лэ","ки","ин","тив"]

private def readOrdinary (ws : Words) : Option Fact := do
  let some (.modal c) := YesNoQuestions.readPredicate ws | none
  let .action (.simple a) := c.complement | none
  guard (c.subject == a.subject && a.verb.word == "ки")
  let k ← match c.operator, a.negative with
    | .ability, false => some Kind.capable
    | .permission, false => some Kind.permitted
    | .obligation, true => some Kind.forbidden
    | .desire, false => some Kind.wants
    | _, _ => none
  return .personal c.subject k c.negative

private def parseFact (words : Words) : Option Fact := do
  let who :: tail := words | none
  let (negative, rest) := takeNegation tail
  match rest with
  | ["сэ","кэнис","ло","ка"] => return .earlierClosure negative
  | ["сум","лэ",item,"куа","тив"] =>
    let k ← match item with
      | "пуриум" => some Kind.access
      | "бокул" => some Kind.ticket
      | _ => none
    return .personal (← readPerson who) k negative
  | _ => readOrdinary words

def fact (words : Words) : Option Fact := do
  let ws := Pronouns.normalize words
  let f ← parseFact ws
  if f.render = ws then some f else none

theorem fact_faithful {ws : Words} {f : Fact} (ok : fact ws = some f) :
    f.render = Pronouns.normalize ws := by
  obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp ok
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  assumption

/- Сцены касаются одного указанного человека, одного сада и одного
   момента отсчёта. Право войти и правило о прогулке в саду различны. -/
inductive Rule where
  | allow | forbid | neither
  deriving DecidableEq, Repr

inductive Sense where
  | passage | right
  deriving DecidableEq, Repr

structure Scene where
  closedEarlier : Bool
  gate : Bool
  otherPath : Bool
  right : Bool
  ticket : Bool
  rule : Rule
  capable : Bool
  wants : Bool
  chosen : Option Bool
  deriving DecidableEq, Repr

def Scene.route (s : Scene) := s.gate || s.otherPath

def Scene.matches (s : Scene) (sense : Sense) : Fact → Bool
  | .earlierClosure n => s.closedEarlier != n
  | .personal _ k n =>
    let value := match k with
      | .access => if sense == .passage then s.route else s.right
      | .ticket => s.ticket
      | .permitted => s.rule == .allow
      | .forbidden => s.rule == .forbid
      | .capable => s.capable
      | .wants => s.wants
    value != n

inductive Evidence where
  | observation (f : Fact)
  | ownChoice (d : Decision)
  deriving DecidableEq, Repr

/-- Отдельный вопрос, другого человека и путь к саду нельзя выдавать за
    утверждение о собственном решении гулять в саду. -/
def evidence (who : Person) (ws : Words) : Option Evidence := do
  if let some f := fact ws then
    if let .personal p _ _ := f then guard (p == who)
    return .observation f
  let d ← decision ws
  guard (!d.asking && d.actor == who && d.maker == who && d.inside && d.destination == .garden)
  return .ownChoice d

def agrees (s : Scene) (sense : Sense) : Evidence → Bool
  | .observation f => s.matches sense f
  | .ownChoice d => d.atValue s.chosen == .claim true

private def bits := [false, true]

def scenes : List Scene :=
  bits.flatMap fun past => bits.flatMap fun gate => bits.flatMap fun other =>
  bits.flatMap fun right => bits.flatMap fun ticket => [Rule.allow,.forbid,.neither].flatMap fun rule =>
  bits.flatMap fun can => bits.flatMap fun wants => [none, some false, some true].map fun chosen =>
    ⟨past,gate,other,right,ticket,rule,can,wants,chosen⟩

/-- При неизвестном чтении оставляем миры обоих разборов. Значение слова
    нельзя менять между репликами, чтобы скрыть противоречие. -/
def consistent (sense : Option Sense) (facts : List Evidence) (s : Scene) : Bool :=
  let fits := fun meaning => facts.all (agrees s meaning)
  match sense with
  | some known => fits known
  | none => fits .passage || fits .right

def remaining (who : Person) (sense : Option Sense) (lines : List Words) : Option (List Scene) := do
  let facts ← lines.mapM (evidence who)
  return scenes.filter (consistent sense facts)

inductive Verdict where
  | yes | no | unknown | conflict
  deriving DecidableEq, Repr

def check (worlds : List Scene) (p : Scene → Bool) : Verdict :=
  match worlds.any p, worlds.any (fun s => !p s) with
  | true, true => .unknown
  | true, false => .yes
  | false, true => .no
  | false, false => .conflict

theorem yes_only_if_supported {worlds : List Scene} {p : Scene → Bool}
    (ok : check worlds p = .yes) : worlds ≠ [] ∧ ∀ s ∈ worlds, p s = true := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i pos no
  simp [List.any_eq_true] at pos no
  exact ⟨by intro h; simp [h] at pos, no⟩

theorem every_compatible_scene {who : Person} {sense : Option Sense}
    {lines : List Words} {worlds : List Scene} {p : Scene → Bool}
    (ok : remaining who sense lines = some worlds) (yes : check worlds p = .yes) :
    ∃ facts, lines.mapM (evidence who) = some facts ∧
      (∃ s ∈ scenes, consistent sense facts s = true) ∧
      ∀ s ∈ scenes, consistent sense facts s = true → p s = true := by
  obtain ⟨facts, h, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj rest
  obtain ⟨nonempty, all⟩ := yes_only_if_supported yes
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact ⟨facts,h,⟨s,List.mem_filter.mp hs⟩,
    fun t mem fits => all t (List.mem_filter.mpr ⟨mem,fits⟩)⟩

private def past := ["тив","сэ","кэнис","ло","ка"]
private def ticket := ["и","сум","лэ","бокул","куа","тив"]
private def access := ["и","сум","лэ","пуриум","куа","тив"]
private def noAccess := ["и","ли","сум","лэ","пуриум","куа","тив"]
private def permit := ["и","тал","лэ","ки","ин","тив"]
private def forbid := ["и","тил","лэ","ли","ки","ин","тив"]
private def want := ["и","ми","лэ","ки","ин","тив"]
private def choice := ["и","тукин","ло","ка","тэ","и","ли","ки","лу","ин","тив","эт"]

private def question (lines : List Words) (what : Scene → Bool)
    (sense : Option Sense := none) : Option Verdict :=
  (remaining .speaker sense lines).map (check · what)

-- Известные время, билет и разрешение не доказывают наличия прохода.
-- Условие о свободном пути проверяется отдельно от административного права.
#guard decide (scenes.length = 1152 ∧
  question [past,ticket,permit,want] Scene.route = some .unknown ∧
  question [past,ticket,permit,want,choice] (·.chosen == some false) = some .yes ∧
  question [past,ticket,permit,want,choice,noAccess] Scene.route = some .unknown ∧
  question [past,ticket,permit,want,choice,noAccess] Scene.route (some .passage) = some .no ∧
  question [access,forbid] Scene.route (some .passage) = some .yes ∧
  question [access,forbid] Scene.gate (some .passage) = some .unknown ∧
  question [access,forbid] Scene.right (some .right) = some .yes ∧
  question [access,forbid] Scene.route (some .right) = some .unknown ∧
  question [access,noAccess] Scene.route = some .conflict ∧
  question [permit,forbid] Scene.route = some .conflict ∧
  question [ticket,["а","тал","лэ","ки","ин","тив"]] Scene.route = none ∧
  question [permit,["и","тукин","ло","ка","тэ","и","ки","лу","ин","тив","эт","эм"]]
    Scene.route = none)

-- Утраченная рамка, ложное распознавание времени и подмена содержания.
#guard decide (
  [["и","тукин","ло","ка","тэ","ки","лу","куа","тив","эт"],
   ["и","тукин","ло","ка","тэ","а","ки","лу","куа","тив"],
   ["и","тукин","ло","ка","тэ","и","ки","ло","куа","тив","эт"],
   ["и","тукин","ло","ка","тэ","и","ки","лу","куа","тив","лам","эт"],
   ["и","тукин","ло","ка","тэ","и","ки","лу","куа","тив","эт","эт"]].all
      (fun ws => (decision ws).isNone))

end Laiu.DecisionTrial
