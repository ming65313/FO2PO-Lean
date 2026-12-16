import FO2PO.OrbitPruning

namespace FO2PO.OrbitPruning

universe u

/-- Semantic interface for a correctly enumerated quotient of free profiles.
Transport keeps the target in its original class while moving the source
to any other profile in the same class. -/
structure Quotient {n m : Nat} (X : Type u) (A : Table n m) where
  orbit : X → Fin n
  witnessProtected : X → Fin m → Prop
  witnessFree : X → Fin m → X → Prop
  inhabitedOrbit : ∀ o, ∃ x, orbit x = o
  protectedCorrect : ∀ x e, A.protectedWitness (orbit x) e = true ↔ witnessProtected x e
  edgeCorrect : ∀ o e d, A.edge o e d = true ↔
    ∃ x y, orbit x = o ∧ orbit y = d ∧ witnessFree x e y
  transport : ∀ {x x' e y}, orbit x = orbit x' → witnessFree x e y →
    ∃ y', orbit y' = orbit y ∧ witnessFree x' e y'

namespace Quotient

variable {X : Type u} {A : Table n m} (Q : Quotient X A)

def Closed (S : X → Prop) : Prop :=
  ∀ x, S x → ∀ e, A.obligation (Q.orbit x) e = true →
    Q.witnessProtected x e ∨ ∃ y, S y ∧ Q.witnessFree x e y

def Occupied (S : X → Prop) (o : Fin n) : Prop :=
  ∃ x, S x ∧ Q.orbit x = o

def Expand (C : Fin n → Prop) (x : X) : Prop := C (Q.orbit x)

theorem occupied_of_expand {C : Fin n → Prop} {o : Fin n} :
    Q.Occupied (Q.Expand C) o ↔ C o := by
  constructor
  · rintro ⟨x, hx, eq⟩
    change C (Q.orbit x) at hx
    rwa [eq] at hx
  · intro ho
    obtain ⟨x, hx⟩ := Q.inhabitedOrbit o
    refine ⟨x, ?_, hx⟩
    change C (Q.orbit x)
    rwa [hx]

theorem occupied_admissible {S : X → Prop} (hS : Q.Closed S) :
    A.Admissible (Q.Occupied S) := by
  rintro o ⟨x, hx, rfl⟩ e he
  rcases hS x hx e he with h | ⟨y, hy, hxy⟩
  · exact Or.inl ((Q.protectedCorrect x e).mpr h)
  · exact Or.inr ⟨Q.orbit y, ⟨y, hy, rfl⟩,
      (Q.edgeCorrect _ _ _).mpr ⟨x, y, rfl, rfl, hxy⟩⟩

theorem expand_closed {C : Fin n → Prop} (hC : A.Admissible C) :
    Q.Closed (Q.Expand C) := by
  intro x hx e he
  rcases hC (Q.orbit x) hx e he with hp | ⟨d, hd, hedge⟩
  · exact Or.inl ((Q.protectedCorrect x e).mp hp)
  · obtain ⟨a, b, ha, hb, hab⟩ := (Q.edgeCorrect _ _ _).mp hedge
    obtain ⟨y, hy, hxy⟩ := Q.transport ha hab
    exact Or.inr ⟨y, show C (Q.orbit y) from (hy.trans hb).symm ▸ hd, hxy⟩

/-- Expanding the greatest fixed point gives a witness-closed domain and
contains every witness-closed set of actual profiles. -/
theorem greatest_expansion :
    Q.Closed (Q.Expand (· ∈ A.greatest)) ∧
      ∀ S, Q.Closed S → ∀ x, S x → Q.orbit x ∈ A.greatest := by
  refine ⟨Q.expand_closed A.greatest_admissible, ?_⟩
  intro S hS x hx
  exact A.contained_in_greatest (Q.occupied_admissible hS) _ ⟨x, hx, rfl⟩

end Quotient

end FO2PO.OrbitPruning
