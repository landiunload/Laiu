import Laiu.NounLink

/-! Experimental fragment for isolated nominal chains with every си present.
    The supplied lexicon admits common nouns only. No clause boundaries,
    personal possessors or choice of lexical sense are inferred here. -/
namespace Laiu.NounChainTrial

inductive Chain (α : Type) where
  | last (noun : α)
  | link (head : α) (owner : Chain α)
  deriving DecidableEq, Repr

variable {α A : Type}

def Chain.nouns : Chain α → List α
  | .last x => [x]
  | .link x tail => x :: tail.nouns

def Chain.render (spell : α → String) : Chain α → List String
  | .last x => [spell x]
  | .link x tail => spell x :: "си" :: tail.render spell

def read (lex : String → Option α) : List String → Option (Chain α)
  | [w] => (lex w).map .last
  | w :: "си" :: rest => do return .link (← lex w) (← read lex rest)
  | _ => none

theorem read_render (lex : String → Option α) (spell : α → String)
    (inverse : ∀ x, lex (spell x) = some x) (c : Chain α) :
    read lex (c.render spell) = some c := by
  induction c <;> simp_all [Chain.render, read]

theorem render_read (lex : String → Option α) (spell : α → String)
    (exactWord : ∀ w x, lex w = some x → spell x = w)
    {ws : List String} {c : Chain α} (ok : read lex ws = some c) :
    c.render spell = ws := by
  induction ws using read.induct generalizing c with
  | case1 w =>
    simp only [read, Option.map_eq_some_iff] at ok
    obtain ⟨x, hit, rfl⟩ := ok
    simp [Chain.render, exactWord w x hit]
  | case2 w rest ih =>
    cases hit : lex w <;> cases step : read lex rest <;>
      simp [read, hit, step] at ok
    subst c
    simp [Chain.render, exactWord _ _ hit, ih step]
  | case3 => simp_all [read]

/-- At each step the owner must itself satisfy the entire right-hand chain. -/
def denotes (kind : α → A → Prop) (rel : A → A → Prop) : Chain α → A → Prop
  | .last x, item => kind x item
  | .link x tail, item => kind x item ∧ ∃ owner, denotes kind rel tail owner ∧ rel item owner

theorem pair_agrees (kind : MorphemeSemantics.Meaning .noun → A → Prop)
    (rel : A → A → Prop) (x y : MorphemeSemantics.Meaning .noun) (item : A) :
    denotes kind rel (.link x (.last y)) item ↔ NounLink.denotes kind rel (x,y) item :=
  Iff.rfl

def holds (domain : List A) (kind : α → A → Bool) (rel : A → A → Bool) :
    Chain α → A → Bool
  | .last x, item => kind x item
  | .link x tail, item =>
      kind x item && domain.any fun owner => holds domain kind rel tail owner && rel item owner

theorem holds_iff (domain : List A) (complete : ∀ a, a ∈ domain)
    (kind : α → A → Bool) (rel : A → A → Bool) (c : Chain α) (item : A) :
    holds domain kind rel c item = true ↔
      denotes (fun x a => kind x a = true) (fun a b => rel a b = true) c item := by
  induction c generalizing item with
  | last => rfl
  | link x tail ih => simp [holds, denotes, List.any_eq_true, complete, ih]

/-- Local pilot inventory, separate from the language lexicon. -/
def pilotWords : List String :=
  ["рэвари", "восуам", "бисурам", "куру", "куро", "мэту", "волак", "мэса", "мопуам",
   "лури", "кису"]

def pilot (w : String) : Option String := if pilotWords.contains w then some w else none

theorem pilot_restore {ws : List String} {c : Chain String} (ok : read pilot ws = some c) :
    c.render id = ws := by
  apply render_read pilot id _ ok
  intro w x hit
  unfold pilot at hit
  split at hit <;> simp_all

example : read pilot ["куру","си","куро"] = some (.link "куру" (.last "куро")) ∧
    read pilot ["мэту","си","волак"] = some (.link "мэту" (.last "волак")) ∧
    read pilot ["мэту","си","лури","си","волак"] =
      some (.link "мэту" (.link "лури" (.last "волак"))) ∧
    read pilot ["мэса","си","мопуам"] = some (.link "мэса" (.last "мопуам")) ∧
    read pilot ["рэвари","восуам","си","бисурам"] = none ∧
    read pilot ["рэвари","си","восуам","бисурам"] = none := by decide

/-- Movement of a body part of the listeners need not relate the movement
    directly to the listeners under the same relation. -/
theorem movement_witness :
    ∃ (c : Chain String) (rel : String → String → Prop),
      read pilot ["рэвари","си","восуам","си","бисурам"] = some c ∧
      denotes Eq rel c "рэвари" ∧ ¬ rel "рэвари" "бисурам" := by
  refine ⟨.link "рэвари" (.link "восуам" (.last "бисурам")),
    fun x y => (x = "рэвари" ∧ y = "восуам") ∨ (x = "восуам" ∧ y = "бисурам"),
    by decide, ?_, by decide⟩
  exact ⟨rfl, "восуам", ⟨rfl, "бисурам", rfl, .inr ⟨rfl,rfl⟩⟩, .inl ⟨rfl,rfl⟩⟩

end Laiu.NounChainTrial
