import FO2PO.ProtectedBranchExtraction
import FO2PO.Decoding
import FO2PO.GuardedFormulaAssembly

/-!
# Two-variable logic with one strict partial order

The individual correctness theorems below concern all binary strings, including
malformed inputs. The two hardness results use polynomial-time many-one reductions.
-/

namespace FO2PO

open Statements

/-- Satisfiability is decidable for both sentences and explicit normal forms. -/
theorem decidability :
    Decision.GeneralDecidability ∧ Decision.ExplicitNormalDecidability :=
  ⟨ProtectedBranchExtraction.generalDecidability,
   ProtectedBranchExtraction.explicitNormalDecidability⟩

/-- The three Boolean tests decide their respective encoded languages. -/
theorem tests_correct (w : Word) :
    (Decoding.rawTest w = true ↔ RawLanguage w) ∧
    (Decoding.monadicTest w = true ↔ MonadicLanguage w) ∧
    (Decoding.normalTest w = true ↔ NormalLanguage w) :=
  ⟨Decoding.rawTest_correct w, Decoding.monadicTest_correct w,
   Decoding.normalTest_correct w⟩

/-- Both encodings of the satisfiability problem are 2-EXPTIME-hard. -/
theorem hardness :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage :=
  Decoding.GuardedWord.FormulaAssembly.targetsHard

end FO2PO
