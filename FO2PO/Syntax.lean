import Std

namespace FO2PO

universe u

inductive Var where
  | x
  | y
  deriving DecidableEq, Repr

abbrev Assignment (D : Type u) := Var → D

def update (e : Assignment D) (v : Var) (d : D) : Assignment D :=
  fun w => if w = v then d else e w

@[simp] theorem update_self (e : Assignment D) (v : Var) (d : D) :
    update e v d v = d := by simp [update]

@[simp] theorem update_other (e : Assignment D) (d : D) (h : w ≠ v) :
    update e v d w = e w := by simp [update, h]

/-- A finite relational signature. A symbol's arity is part of its signature. -/
abbrev Signature := List Nat

inductive Formula (σ : Signature) where
  | falsum
  | eq (u v : Var)
  | lt (u v : Var)
  | rel (r : Fin σ.length) (args : Fin (σ.get r) → Var)
  | neg (p : Formula σ)
  | and (p q : Formula σ)
  | ex (v : Var) (p : Formula σ)

namespace Formula

def or (p q : Formula σ) : Formula σ := neg (and (neg p) (neg q))
def all (v : Var) (p : Formula σ) : Formula σ := neg (ex v (neg p))
def imp (p q : Formula σ) : Formula σ := or (neg p) q

def nodes : Formula σ → Nat
  | .falsum | .eq .. | .lt .. | .rel .. => 1
  | .neg p | .ex _ p => 1 + p.nodes
  | .and p q => 1 + p.nodes + q.nodes

def free : Formula σ → Var → Bool
  | .falsum, _ => false
  | .eq u v, w | .lt u v, w => decide (u = w ∨ v = w)
  | .rel r args, w => (List.finRange (σ.get r)).any (fun i => args i == w)
  | .neg p, w => p.free w
  | .and p q, w => p.free w || q.free w
  | .ex v p, w => if w = v then false else p.free w

abbrev Sentence (σ : Signature) := {p : Formula σ // p.free .x = false ∧ p.free .y = false}

end Formula

structure Model (σ : Signature) where
  Domain : Type u
  nonempty : Nonempty Domain
  lt : Domain → Domain → Prop
  rel : (r : Fin σ.length) → (Fin (σ.get r) → Domain) → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z

def Holds (M : Model σ) (e : Assignment M.Domain) : Formula σ → Prop
  | .falsum => False
  | .eq a b => e a = e b
  | .lt a b => M.lt (e a) (e b)
  | .rel r args => M.rel r (fun i => e (args i))
  | .neg p => ¬ Holds M e p
  | .and p q => Holds M e p ∧ Holds M e q
  | .ex v p => ∃ d, Holds M (update e v d) p

theorem holds_congr (M : Model σ) (e f : Assignment M.Domain) (p : Formula σ)
    (h : ∀ v, p.free v = true → e v = f v) : Holds M e p ↔ Holds M f p := by
  induction p generalizing e f with
  | falsum => rfl
  | eq a b =>
    have ha := h a (by simp [Formula.free])
    have hb := h b (by simp [Formula.free])
    simp only [Holds, ha, hb]
  | lt a b =>
    have ha := h a (by simp [Formula.free])
    have hb := h b (by simp [Formula.free])
    simp only [Holds, ha, hb]
  | rel r args =>
    have he : (fun i => e (args i)) = (fun i => f (args i)) := by
      funext i
      apply h
      simp only [Formula.free, List.any_eq_true]
      exact ⟨i, by simp, beq_self_eq_true _⟩
    simp only [Holds, he]
  | neg p ih =>
    exact not_congr (ih e f h)
  | and p q ip iq =>
    exact and_congr (ip e f (fun v hv => h v (by simp [Formula.free, hv])))
      (iq e f (fun v hv => h v (by simp [Formula.free, hv])))
  | ex v p ih =>
    apply exists_congr
    intro d
    apply ih
    intro w hw
    by_cases hwv : w = v
    · subst w
      simp
    · simp only [update, hwv, ite_false]
      exact h w (by simp [Formula.free, hwv, hw])

theorem sentence_assignment_independent (M : Model σ) (p : Formula.Sentence σ)
    (e f : Assignment M.Domain) : Holds M e p.1 ↔ Holds M f p.1 := by
  apply holds_congr
  intro v hv
  cases v
  · simp [p.2.1] at hv
  · simp [p.2.2] at hv

/-- General satisfiability quantifies over all nonempty models in the given universe. -/
def Satisfiable (p : Formula.Sentence σ) : Prop :=
  ∃ M : Model.{u} σ, ∀ e, Holds M e p.1

end FO2PO
