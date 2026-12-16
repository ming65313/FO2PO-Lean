import FO2PO.Syntax

namespace FO2PO.Guarded

universe u

def Var.other : FO2PO.Var → FO2PO.Var
  | .x => .y
  | .y => .x

/-- The transitive symbol occurs only in guards. Direction `true` means
the guard points from the retained variable to the bound variable. -/
inductive Guarded (n : Nat) where
  | falsum
  | atom (p : Fin n) (v : FO2PO.Var)
  | neg (p : Guarded n)
  | and (p q : Guarded n)
  | some (v : FO2PO.Var) (p : Guarded n)
  | diagonal (v : FO2PO.Var) (p : Guarded n)
  | move (retained : FO2PO.Var) (forward : Bool) (p : Guarded n)
  | pair (p : Guarded n)
  deriving Repr

structure Model (n : Nat) where
  Domain : Type u
  nonempty : Nonempty Domain
  unary : Fin n → Domain → Prop
  T : Domain → Domain → Prop
  trans : ∀ {x y z}, T x y → T y z → T x z

def edge (R : D → D → Prop) (forward : Bool) (a b : D) : Prop :=
  if forward then R a b else R b a

def assignPair (a b : D) : Assignment D
  | .x => a
  | .y => b

def Holds (M : Model n) (e : Assignment M.Domain) : Guarded n → Prop
  | .falsum => False
  | .atom p v => M.unary p (e v)
  | .neg p => ¬ Holds M e p
  | .and p q => Holds M e p ∧ Holds M e q
  | .some v p => ∃ d, Holds M (update e v d) p
  | .diagonal v p => ∃ d, M.T d d ∧ Holds M (update e v d) p
  | .move v dir p => ∃ d, edge M.T dir (e v) d ∧ Holds M (update e (Var.other v) d) p
  | .pair p => ∃ a b, M.T a b ∧ Holds M (assignPair a b) p

def Satisfiable (p : Guarded n) : Prop :=
  ∃ M : Model.{u} n, ∀ e, Holds M e p

def signature (n : Nat) : Signature := List.replicate (n + 1) 1

def symbol (p : Fin (n + 1)) : Fin (signature n).length :=
  p.cast (by simp [signature])

def predicate (p : Fin (n + 1)) (v : FO2PO.Var) : Formula (signature n) :=
  .rel (symbol p) (fun _ => v)

def guard (v w : FO2PO.Var) : Formula (signature n) :=
  (Formula.lt v w).or (.and (.eq v w) (predicate 0 v))

def translate : Guarded n → Formula (signature n)
  | .falsum => .falsum
  | .atom p v => predicate p.succ v
  | .neg p => .neg (translate p)
  | .and p q => .and (translate p) (translate q)
  | .some v p => .ex v (translate p)
  | .diagonal v p => .ex v (.and (predicate 0 v) (translate p))
  | .move v dir p =>
    let w := Var.other v
    .ex w (.and (if dir then guard v w else guard w v) (translate p))
  | .pair p => .ex .x (.ex .y (.and (guard .x .y) (translate p)))

def sentence (p : Guarded n) : Formula.Sentence (signature n) :=
  ⟨(translate p).all .y |>.all .x, by
    constructor <;> simp [Formula.all, Formula.free]⟩

def nodes : Guarded n → Nat
  | .falsum | .atom .. => 1
  | .neg p | .some _ p | .diagonal _ p | .move _ _ p | .pair p => 1 + nodes p
  | .and p q => 1 + nodes p + nodes q

theorem translate_nodes (p : Guarded n) : (translate p).nodes ≤ 11 * nodes p := by
  induction p with
  | falsum | atom => simp [translate, Formula.nodes, nodes, predicate]
  | neg p ih | some _ p ih | diagonal _ p ih | pair p ih =>
    simp only [translate, Formula.nodes, nodes, predicate, guard, Formula.or]
    omega
  | and p q ip iq =>
    simp only [translate, Formula.nodes, nodes]
    omega
  | move v dir p ih =>
    cases dir <;> simp [translate, Formula.nodes, nodes, predicate, guard, Formula.or] <;> omega

theorem sentence_nodes (p : Guarded n) : (sentence p).1.nodes ≤ 11 * nodes p + 6 := by
  have h := translate_nodes p
  simp only [sentence, Formula.all, Formula.nodes]
  omega

def unaryAt (M : FO2PO.Model (signature n)) (p : Fin (n + 1)) (a : M.Domain) : Prop :=
  M.rel (symbol p) (fun _ => a)

@[simp] theorem predicate_holds (M : FO2PO.Model (signature n))
    (e : Assignment M.Domain) (p : Fin (n + 1)) (v : FO2PO.Var) :
    FO2PO.Holds M e (predicate p v) ↔ unaryAt M p (e v) := Iff.rfl

theorem guard_holds (M : FO2PO.Model (signature n)) (e : Assignment M.Domain)
    (a b : FO2PO.Var) :
    FO2PO.Holds M e (guard a b) ↔ M.lt (e a) (e b) ∨ e a = e b ∧ unaryAt M 0 (e a) := by
  classical
  simp [guard, Formula.or, FO2PO.Holds, predicate, unaryAt]
  by_cases h : M.lt (e a) (e b) <;> simp [h]

abbrev expand (M : FO2PO.Model (signature n)) : Model n where
  Domain := M.Domain
  nonempty := M.nonempty
  unary := fun p => unaryAt M p.succ
  T := fun a b => M.lt a b ∨ a = b ∧ unaryAt M 0 a
  trans := by
    intro a b c hab hbc
    rcases hab with h | ⟨rfl, _⟩
    · rcases hbc with h' | ⟨rfl, _⟩
      · exact Or.inl (M.trans h h')
      · exact Or.inl h
    · exact hbc

theorem expand_diagonal (M : FO2PO.Model (signature n)) (a : M.Domain) :
    (expand M).T a a ↔ unaryAt M 0 a := by
  simp [M.irrefl a]

@[simp] theorem update_pair (e : Assignment D) (a b : D) :
    update (update e .x a) .y b = assignPair a b := by
  funext v
  cases v <;> simp [update, assignPair]

theorem expand_correct (M : FO2PO.Model (signature n)) (p : Guarded n)
    (e : Assignment M.Domain) : FO2PO.Holds M e (translate p) ↔ Holds (expand M) e p := by
  induction p generalizing e with
  | falsum => rfl
  | atom => rfl
  | neg p ih => exact not_congr (ih e)
  | and p q ip iq => exact and_congr (ip e) (iq e)
  | some v p ih => exact exists_congr (fun d => ih (update e v d))
  | diagonal v p ih =>
    simp only [translate, FO2PO.Holds, Holds, predicate_holds, update_self, ih]
    apply exists_congr
    intro d
    simp [M.irrefl d]
  | move v dir p ih =>
    simp only [translate, FO2PO.Holds, Holds, ih]
    apply exists_congr
    intro d
    apply and_congr_left'
    cases v <;> cases dir <;>
      simp [edge, Var.other, guard_holds, update]
  | pair p ih =>
    simp only [translate, FO2PO.Holds, Holds, guard_holds, update_pair, ih]
    rfl

private def unpack (r : Fin (signature n).length) : Fin (n + 1) :=
  r.cast (by simp [signature])

private theorem symbol_arity (r : Fin (signature n).length) : (signature n).get r = 1 := by
  change (List.replicate (n + 1) 1)[r.val]'r.isLt = 1
  exact List.getElem_replicate r.isLt

private def pullUnary (M : Model n) (p : Fin (n + 1)) (a : M.Domain) : Prop :=
  if h : p.val = 0 then M.T a a else M.unary ⟨p.val - 1, by omega⟩ a

/-- Lexical copies separate the two ends of a transitive guard. -/
abbrev split (M : Model n) : FO2PO.Model (signature n) where
  Domain := M.Domain × Int
  nonempty := let ⟨a⟩ := M.nonempty; ⟨(a, 0)⟩
  lt := fun a b => M.T a.1 b.1 ∧ a.2 < b.2
  rel := fun r es => pullUnary M (unpack r) (es ⟨0, by rw [symbol_arity]; decide⟩).1
  irrefl := fun _ h => Int.lt_irrefl _ h.2
  trans := fun h₁ h₂ => ⟨M.trans h₁.1 h₂.1, Int.lt_trans h₁.2 h₂.2⟩

@[simp] theorem split_unary_zero (M : Model n) (a : (split M).Domain) :
    unaryAt (split M) 0 a ↔ M.T a.1 a.1 := by
  simp [unaryAt, pullUnary, unpack, symbol]

@[simp] theorem split_unary_succ (M : Model n) (p : Fin n) (a : (split M).Domain) :
    unaryAt (split M) p.succ a ↔ M.unary p a.1 := by
  simp [unaryAt, pullUnary, unpack, symbol]

def project (e : Assignment (D × Int)) : Assignment D := fun v => (e v).1

@[simp] theorem project_update (e : Assignment (D × Int)) (v : FO2PO.Var) (d : D × Int) :
    project (update e v d) = update (project e) v d.1 := by
  funext w
  by_cases h : w = v <;> simp [project, update, h]

@[simp] theorem project_pair (a b : D × Int) :
    project (assignPair a b) = assignPair a.1 b.1 := by
  funext v
  cases v <;> rfl

theorem split_guard (M : Model n) (e : Assignment (split M).Domain) (v w : FO2PO.Var)
    (h : FO2PO.Holds (split M) e (guard v w)) : M.T (e v).1 (e w).1 := by
  rcases (guard_holds _ _ _ _).mp h with hlt | ⟨heq, hdiag⟩
  · exact hlt.1
  · rw [← heq]
    exact (split_unary_zero _ _).mp hdiag

theorem update_other_var (e : Assignment D) (v : FO2PO.Var) (d : D) :
    update e (Var.other v) d v = e v := by
  cases v <;> simp [Var.other, update]

theorem split_correct (M : Model n) (p : Guarded n) (e : Assignment (split M).Domain) :
    FO2PO.Holds (split M) e (translate p) ↔ Holds M (project e) p := by
  induction p generalizing e with
  | falsum => rfl
  | atom => simp [Holds, translate, project]
  | neg p ih => exact not_congr (ih e)
  | and p q ip iq => exact and_congr (ip e) (iq e)
  | some v p ih =>
    simp only [translate, FO2PO.Holds, Holds, ih, project_update]
    exact ⟨fun ⟨⟨d, _⟩, h⟩ => ⟨d, h⟩, fun ⟨d, h⟩ => ⟨(d, 0), h⟩⟩
  | diagonal v p ih =>
    simp only [translate, FO2PO.Holds, Holds, ih, project_update,
      predicate_holds, update_self, split_unary_zero]
    exact ⟨fun ⟨⟨d, _⟩, h⟩ => ⟨d, h⟩, fun ⟨d, h⟩ => ⟨(d, 0), h⟩⟩
  | move v dir p ih =>
    simp only [translate, FO2PO.Holds, Holds, ih, project_update]
    constructor
    · rintro ⟨d, hg, hp⟩
      refine ⟨d.1, ?_, hp⟩
      cases dir
      · exact (by simpa [edge, project, update_other_var] using
          split_guard M (update e (Var.other v) d) (Var.other v) v hg)
      · exact (by simpa [edge, project, update_other_var] using
          split_guard M (update e (Var.other v) d) v (Var.other v) hg)
    · rintro ⟨d, hg, hp⟩
      cases dir
      · refine ⟨(d, (e v).2 - 1), ?_, hp⟩
        apply (guard_holds _ _ _ _).mpr
        left
        simp only [update_self, update_other_var]
        exact ⟨hg, by omega⟩
      · refine ⟨(d, (e v).2 + 1), ?_, hp⟩
        apply (guard_holds _ _ _ _).mpr
        left
        simp only [update_self, update_other_var]
        exact ⟨hg, by omega⟩
  | pair p ih =>
    simp only [translate, FO2PO.Holds, Holds, update_pair, ih, project_pair]
    constructor
    · rintro ⟨a, b, hg, hp⟩
      exact ⟨a.1, b.1, split_guard M (assignPair a b) .x .y hg, hp⟩
    · rintro ⟨a, b, hg, hp⟩
      exact ⟨(a, 0), (b, 1), (guard_holds _ _ _ _).mpr (Or.inl ⟨hg, (show (0 : Int) < 1 by decide)⟩), hp⟩

theorem sentence_holds (M : FO2PO.Model (signature n)) (p : Guarded n)
    (e : Assignment M.Domain) :
    FO2PO.Holds M e (sentence p).1 ↔ ∀ f, FO2PO.Holds M f (translate p) := by
  classical
  simp only [sentence, Formula.all, FO2PO.Holds, not_exists, Classical.not_not, update_pair]
  constructor
  · intro h f
    have heq : assignPair (f .x) (f .y) = f := by
      funext v
      cases v <;> rfl
    simpa only [heq] using h (f .x) (f .y)
  · exact fun h a b => h (assignPair a b)

/-- The semantic reduction from a single transitive guard to one strict partial order. -/
theorem satisfiable_translate (p : Guarded n) :
    Satisfiable.{u} p ↔ FO2PO.Satisfiable.{u} (sentence p) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨split M, fun e => (sentence_holds _ _ e).mpr
      (fun f => (split_correct M p f).mpr (hM (project f)))⟩
  · rintro ⟨M, hM⟩
    exact ⟨expand M, fun e => (expand_correct M p e).mp ((sentence_holds M p e).mp (hM e) e)⟩

end FO2PO.Guarded
