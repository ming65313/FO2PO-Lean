import FO2PO.NormalForm

namespace FO2PO.Decision

abbrev Input := (σ : Signature) × Formula.Sentence σ
abbrev ProtectedInput := {i : NormalForm.Input // NormalForm.ProtectedEntanglement i}

def Sat (i : Input) : Prop := FO2PO.Satisfiable.{0} i.2

def NormalSat (i : NormalForm.Input) : Prop := NormalForm.Satisfiable.{0} i

def ProtectedSat (i : ProtectedInput) : Prop := NormalSat i.1

/-- An executable decision function together with semantic correctness. -/
structure Solver (P : α → Prop) where
  test : α → Bool
  correct : ∀ a, test a = true ↔ P a

/-- Finite disjunctive reduction. Each branch may have a different finite set
of refined types. -/
structure Reduction (P : α → Prop) (Q : β → Prop) where
  branches : α → List β
  correct : ∀ a, P a ↔ ∃ b ∈ branches a, Q b

def Reduction.solve (r : Reduction P Q) (s : Solver Q) : Solver P where
  test a := (r.branches a).any s.test
  correct a := by
    simp only [List.any_eq_true, s.correct]
    exact (r.correct a).symm

def GeneralDecidability : Prop := Nonempty (Solver Sat)

def ExplicitNormalDecidability : Prop := Nonempty (Solver NormalSat)

/-- The executable assembly used once the Scott/sparse normalizer, block
compression, and the protected certificate solver have been supplied. -/
def generalSolver
    (normalize : Reduction Sat NormalSat)
    (compress : Reduction NormalSat ProtectedSat)
    (protectedSolver : Solver ProtectedSat) : Solver Sat :=
  normalize.solve (compress.solve protectedSolver)

theorem generalDecidability_of_stages
    (normalize : Reduction Sat NormalSat)
    (compress : Reduction NormalSat ProtectedSat)
    (protectedSolver : Solver ProtectedSat) : GeneralDecidability :=
  ⟨generalSolver normalize compress protectedSolver⟩

theorem explicitNormalDecidability_of_stages
    (compress : Reduction NormalSat ProtectedSat)
    (protectedSolver : Solver ProtectedSat) : ExplicitNormalDecidability :=
  ⟨compress.solve protectedSolver⟩

end FO2PO.Decision
