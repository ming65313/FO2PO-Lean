import FO2PO.Syntax

namespace FO2PO.NormalForm

universe u

/-- Each element has exactly one complete unary type, recorded by its color. -/
structure ColoredOrder (k : Nat) where
  Domain : Type u
  nonempty : Nonempty Domain
  color : Domain → Fin k
  lt : Domain → Domain → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z

def Incomparable (M : ColoredOrder k) (x y : M.Domain) : Prop :=
  x ≠ y ∧ ¬ M.lt x y ∧ ¬ M.lt y x

inductive Clause (k : Nat) where
  | b1 (t : Fin k)
  | b2a (t : Fin k)
  | b2b (t s : Fin k)
  | b3 (t s : Fin k)
  | b4 (t s : Fin k)
  | b5a (t : Fin k)
  | b5b (t s : Fin k)
  | b6 (t : Fin k) (targets : List (Fin k))
  | b7 (t : Fin k) (targets : List (Fin k))
  | b8 (t : Fin k) (targets : List (Fin k))
  | b9 (allowed : List (Fin k))
  | b10 (targets : List (Fin k))
  deriving Repr, DecidableEq

structure Input where
  colors : Nat
  clauses : List (Clause colors)

def Holds (M : ColoredOrder k) : Clause k → Prop
  | .b1 t => ∀ x y, M.color x = t → M.color y = t → x = y
  | .b2a t => ∀ x y, M.color x = t → M.color y = t → x ≠ y → Incomparable M x y
  | .b2b t s => ∀ x y, M.color x = t → M.color y = s → Incomparable M x y
  | .b3 t s => ∀ x y, M.color x = t → M.color y = s → M.lt x y
  | .b4 t s => ∀ x y, M.color x = t → M.color y = s → ¬ M.lt x y
  | .b5a t => ∀ x y, M.color x = t → M.color y = t → x ≠ y → M.lt x y ∨ M.lt y x
  | .b5b t s => ∀ x y, M.color x = t → M.color y = s → M.lt x y ∨ M.lt y x
  | .b6 t targets => ∀ x, M.color x = t → ∃ y, M.color y ∈ targets ∧ M.lt x y
  | .b7 t targets => ∀ x, M.color x = t → ∃ y, M.color y ∈ targets ∧ M.lt y x
  | .b8 t targets => ∀ x, M.color x = t → ∃ y, M.color y ∈ targets ∧ Incomparable M x y
  | .b9 allowed => ∀ x, M.color x ∈ allowed
  | .b10 targets => ∃ x, M.color x ∈ targets

def Models (I : Input) (M : ColoredOrder I.colors) : Prop :=
  ∀ c ∈ I.clauses, Holds M c

def Satisfiable (I : Input) : Prop :=
  ∃ M : ColoredOrder.{u} I.colors, Models I M

def chainSpecified (I : Input) (t : Fin I.colors) : Prop :=
  .b5a t ∈ I.clauses ∨ .b1 t ∈ I.clauses

def ProtectedEntanglement (I : Input) : Prop :=
  ∀ t s, .b5b t s ∈ I.clauses → t ≠ s ∧ chainSpecified I t ∧ chainSpecified I s

theorem asymmetric (M : ColoredOrder k) {x y : M.Domain}
    (h : M.lt x y) : ¬ M.lt y x := fun h' => M.irrefl x (M.trans h h')

end FO2PO.NormalForm
