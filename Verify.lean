import Lean
import FO2PO

/-! Run with `lake env lean Verify.lean` after `lake build`. -/

#check FO2PO.decidability
#check FO2PO.ProtectedBranchExtraction.input_correct
#check FO2PO.tests_correct
#check FO2PO.hardness

#print axioms FO2PO.decidability
#print axioms FO2PO.ProtectedBranchExtraction.input_correct
#print axioms FO2PO.tests_correct
#print axioms FO2PO.hardness

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``FO2PO.decidability, ``FO2PO.ProtectedBranchExtraction.input_correct,
               ``FO2PO.tests_correct, ``FO2PO.hardness] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
