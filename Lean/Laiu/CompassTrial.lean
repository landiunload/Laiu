import Laiu.Frames
import Laiu.Phonology
import Laiu.Pronouns

/-! Опыт. Имена регионов — непрозрачные метки. Название после общей рамки
    распространяется на обе стороны лишь при явном выборе этой гипотезы. -/
namespace Laiu.CompassTrial

open Syntax
abbrev Words := List String

inductive Side where
  | north | south | east | west
  deriving DecidableEq, Repr

def Side.word : Side → String
  | .north => "буман"
  | .south => "нимэк"
  | .east => "пивут"
  | .west => "болум"

def sides : List Side := [.north,.south,.east,.west]

def Side.vertical : Side → Bool
  | .north | .south => true
  | _ => false

def adjacent (a b : Side) := a.vertical != b.vertical

private def side (w : String) := sides.find? (fun s => s.word == w)

-- Два обычных ориентира и однословные именные метки из PUD.
private def valid (w : String) : Bool :=
  if w == "тив" || w == "там" then true else
  match w.toList with
  | '‹' :: first :: tail => first.isUpper && tail.getLast? == some '›' &&
      tail.dropLast.all (fun c => c.isLower || c.isUpper)
  | _ => false

private def relation (w : String) :=
  [Relation.location,.source,.direction].find? (fun r => r.word == w)

inductive Reading where
  | shared (rel : Relation) (a b : Side) (base : String) (extra : Option String)
  | listed (rel : Relation) (a : Side) (left : String) (b : Side) (right : String)
  | bearing (who : Person) (a b : Side)
  deriving DecidableEq, Repr

/-- Полная запись привязывает каждую сторону к её собственной территории.
    В перечислении территории могут различаться. -/
def Reading.render (short : Bool) : Reading → Words
  | .shared rel a b base extra =>
    [rel.word,"ларос","тосу","си","тэ"] ++
      (if short then [a.word,"на",b.word,"эт","си",base]
       else [a.word,"си",base,"на",b.word,"си",base,"эт"]) ++
      extra.toList.flatMap (fun x => ["на",rel.word,x])
  | .listed rel a left b right =>
    [rel.word,a.word,"си",left,"на",rel.word,b.word,"си",right]
  | .bearing who a b => [who.word,"ки","куа","лэсик",a.word,"на",b.word]

private def readShared (allowSharedOwner : Bool) (rel : Relation)
    (framed : Words) (tail : List Words) : Option Reading := do
  let .frame inner .empty ← Frames.parse framed | none
  let (x,y,base,rest) ← match Frames.render inner, tail with
    | [a,"си",l,"на",b,"си",r], xs =>
      if l == r then some (a,b,l,xs) else none
    | [a,"на",b], ["си"] :: [owner] :: xs =>
      if allowSharedOwner then some (a,b,owner,xs) else none
    | _, _ => none
  let a ← side x
  let b ← side y
  guard (valid base && adjacent a b)
  let extra ← match rest with
    | [] => some none
    | [["на"],[prep],[name]] =>
      if prep == rel.word && valid name then some (some name) else none
    | _ => none
  return .shared rel a b base extra

private def decode (allowSharedOwner : Bool) (words : Words) : Option Reading := do
  let tree ← Frames.parse words
  match Frames.chunks tree with
  | [prep] :: ["ларос"] :: ["тосу"] :: ["си"] :: frame :: rest =>
    readShared allowSharedOwner (← relation prep) frame rest
  | [[prep],[x],["си"],[l],["на"],[again], [y],["си"],[r]] =>
    guard (prep == again && valid l && valid r)
    return .listed (← relation prep) (← side x) l (← side y) r
  | [[subject],["ки"],["куа"],["лэсик"],[x],["на"],[y]] =>
    let motion ← Syntax.parse [subject,"ки"]
    let a ← side x
    let b ← side y
    guard (adjacent a b)
    return .bearing motion.person a b
  | _ => none

def parse (ws : Words) (allowSharedOwner : Bool := false) : Option Reading := do
  let words := Pronouns.normalize ws
  let r ← decode allowSharedOwner words
  if r.render false = words ∨ (allowSharedOwner = true ∧ r.render true = words)
  then some r else none

/-- Без гипотезы об общем названии восстанавливается полная запись. -/
theorem faithful {ws : Words} {allow : Bool} {r : Reading} (ok : parse ws allow = some r) :
    r.render false = Pronouns.normalize ws ∨
    (allow = true ∧ r.render true = Pronouns.normalize ws) := by
  obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.mp ok
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  assumption

theorem full_required {ws : Words} {r : Reading} (ok : parse ws = some r) :
    r.render false = Pronouns.normalize ws := by
  simpa using faithful ok

/-- Участок или свидетельство о месте, источнике либо цели.
    Его принадлежность сторонам задаётся картой, а не угадывается по имени. -/
structure Site where
  relation : Relation
  base : String
  areas : List Side

def Site.inBase (s : Site) (role : Relation) (base : String) :=
  s.relation == role && s.base == base

def Site.inPart (s : Site) (role : Relation) (base : String) (a : Side) :=
  s.inBase role base && s.areas.contains a

/-- Направление к цели при ходьбе. Компоненты не задают точный угол,
    положение человека, форму пути или факт прибытия. -/
structure Motion where
  who : Person
  east : Int
  north : Int

def Motion.toward (m : Motion) : Side → Bool
  | .east => m.east > 0
  | .west => m.east < 0
  | .north => m.north > 0
  | .south => m.north < 0

structure Scene where
  sites : List Site
  walking : List Motion

def Reading.holds (s : Scene) : Reading → Bool
  | .shared rel a b base extra =>
    s.sites.any (fun p => p.inPart rel base a && p.inPart rel base b) &&
      extra.all (fun other => s.sites.any (fun p => p.inBase rel other))
  | .listed rel a left b right =>
    s.sites.any (fun p => p.inPart rel left a) && s.sites.any (fun p => p.inPart rel right b)
  | .bearing who a b =>
    s.walking.any (fun m => m.who == who && m.toward a && m.toward b)

/-- Вне фрагмента нет оценки. Отсутствие подходящего места в полной
    тестовой сцене, напротив, даёт some false. -/
def evaluate (ws : Words) (s : Scene) (allowSharedOwner : Bool := false) : Option Bool :=
  (parse ws allowSharedOwner).map (Reading.holds s)

theorem one_witness_suffices {ws : Words} {allow : Bool} {role : Relation}
    {a b : Side} {base : String} {other : Option String} {s : Scene}
    (shared : parse ws allow = some (.shared role a b base other))
    (trueHere : evaluate ws s allow = some true) :
    Reading.holds s (.listed role a base b base) = true := by
  simp [evaluate, shared, Reading.holds, List.any_eq_true] at trueHere
  obtain ⟨⟨p, mem, left, right⟩, _⟩ := trueHere
  simp only [Reading.holds, Bool.and_eq_true, List.any_eq_true]
  exact ⟨⟨p,mem,left⟩, ⟨p,mem,right⟩⟩

theorem bearing_sector {ws : Words} {who : Person} {a b : Side} {s : Scene}
    (ok : parse ws = some (.bearing who a b)) :
    evaluate ws s = some true ↔
      ∃ m ∈ s.walking, m.who = who ∧ m.toward a = true ∧ m.toward b = true := by
  simp [evaluate, ok, Reading.holds, List.any_eq_true, and_assoc]

/-- Цена экономии — отдельное соглашение о сфере си. Ни один результат
    этой функции не годится для строгого режима сам по себе. -/
def candidate (ws : Words) : Option Words := do
  let r ← parse ws
  let short := r.render true
  if parse short true = some r ∧ parse short = none ∧ short.length < ws.length
  then some short else none

theorem candidate_requires_agreement {full short : Words} (ok : candidate full = some short) :
    parse short = none ∧ short.length < full.length ∧
    ∃ r, parse full = some r ∧ parse short true = some r ∧
      ∀ s, evaluate full s = evaluate short s true := by
  obtain ⟨r,h,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i checked
  obtain rfl := Option.some.inj ok
  exact ⟨checked.2.1, checked.2.2, r, h, checked.1, fun _ => by simp [evaluate,h,checked.1]⟩

private def area :=
  "ин ларос тосу си тэ буман си ‹Europe› на болум си ‹Europe› эт".splitOn " "
private def pair := "ин буман си ‹Europe› на ин болум си ‹Europe›".splitOn " "
private def heading := "и ки куа лэсик буман на болум".splitOn " "
private def asia := "ин ларос тосу си тэ нимэк на пивут эт си ‹Asia›".splitOn " "
private def india := "эн ларос тосу си тэ буман на болум эт си ‹India›".splitOn " "
private def outside := area ++ ["на","ин","‹Ukraine›"]

private def separate : Scene :=
  ⟨[⟨.location,"‹Europe›",[.north]⟩, ⟨.location,"‹Europe›",[.west]⟩],[]⟩
private def together : Scene :=
  ⟨[⟨.location,"‹Europe›",[.north,.west]⟩],[]⟩

-- Один носитель двух свойств даёт и оба упоминания, обратное неверно.
-- Удаление внешнего члена теряет ещё одно условие.
#guard decide (
  evaluate area separate = some false ∧ evaluate pair separate = some true ∧
  evaluate area together = some true ∧ evaluate pair together = some true ∧
  evaluate outside together = some false ∧
  evaluate outside ⟨⟨.location,"‹Ukraine›",[]⟩ :: together.sites,[]⟩ = some true ∧
  evaluate outside ⟨⟨.source,"‹Ukraine›",[]⟩ :: together.sites,[]⟩ = some false)

#guard decide (
  evaluate heading ⟨[],[⟨.speaker,-1,1⟩]⟩ = some true ∧
  evaluate heading ⟨[],[⟨.speaker,-4,1⟩]⟩ = some true ∧
  evaluate heading ⟨[],[⟨.speaker,0,1⟩]⟩ = some false ∧
  evaluate heading ⟨[],[⟨.speaker,-1,0⟩,⟨.speaker,0,1⟩]⟩ = some false ∧
  evaluate heading ⟨[],[⟨.listener,-1,1⟩]⟩ = some false ∧
  evaluate heading together = some false ∧
  evaluate area ⟨[],[⟨.speaker,-1,1⟩]⟩ = some false)

#guard decide (
  parse asia = none ∧ parse india = none ∧
  parse asia true = some (.shared .location .south .east "‹Asia›" none) ∧
  parse india true = some (.shared .source .north .west "‹India›" none) ∧
  candidate ("эн ларос тосу си тэ буман си ‹India› на болум си ‹India› эт".splitOn " ") =
    some india ∧
  evaluate india ⟨[⟨.location,"‹India›",[.north,.west]⟩],[]⟩ true = some false ∧
  evaluate india ⟨[⟨.source,"‹India›",[.north,.west]⟩],[]⟩ true = some true)

-- Между противоположными лучами нет единственного меньшего сектора.
-- При перечислении противоположные стороны и разные страны допустимы.
#guard decide (
  parse ("ин буман си ‹Europe› на ин нимэк си ‹Asia›".splitOn " ") =
    some (.listed .location .north "‹Europe›" .south "‹Asia›") ∧
  ["ин буман на болум си ‹Europe›", "ин нимэк на пивут си ‹Asia›",
   "эн буман на болум си ‹India›", "и ки куа лэсик болум на пивут",
   "ин ларос тосу си тэ буман си ‹Europe› на болум си ‹Asia› эт",
   "ин ларос тосу си тэ буман на болум си ‹Europe› эт"].all
    (fun s => (parse (s.splitOn " ") true).isNone))

-- Независимые контрольные векторы. Для всех восьми порядков проверяем
-- оба луча, середину и направление ближе к первому лучу.
private def ray : Side → Int × Int
  | .north => (0,1)
  | .south => (0,-1)
  | .east => (1,0)
  | .west => (-1,0)

private def contrasts (a b : Side) : Bool := Id.run do
  let (x,y) := ray a
  let (u,v) := ray b
  let headingWords := (Reading.bearing .speaker a b).render false
  let aimed := fun dx dy => evaluate headingWords ⟨[],[⟨.speaker,dx,dy⟩]⟩ == some true
  let shared := (Reading.shared .location a b "тив" none).render false
  let swapped := (Reading.shared .location b a "тив" none).render false
  let listed := (Reading.listed .location a "тив" b "тив").render false
  let both : Scene := ⟨[⟨.location,"тив",[a,b]⟩],[]⟩
  let two : Scene := ⟨[⟨.location,"тив",[a]⟩,⟨.location,"тив",[b]⟩],[]⟩
  if x + u == 0 && y + v == 0 || a == b then
    return (parse headingWords).isNone && (parse shared).isNone && evaluate listed two == some true
  return aimed (x + u) (y + v) && aimed (4*x + u) (4*y + v) && !aimed x y && !aimed u v &&
    evaluate shared both == some true && evaluate swapped both == some true &&
    evaluate listed both == some true && evaluate shared two == some false &&
    evaluate listed two == some true

#guard sides.all fun a => sides.all fun b => contrasts a b

end Laiu.CompassTrial
