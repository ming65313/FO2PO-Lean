import FO2PO.GuardedFormulaRuleSyntax
import FO2PO.GuardedFormulaInitialBlanks

/-! Compile a fixed computation plan into a machine that reads the width
from the address field and appends each instruction's encoding. -/
namespace FO2PO.Decoding.GuardedWord.FormulaRuleMachine

open FO2PO.Statements
open FO2PO.Guarded
open FO2PO.Guarded.Alternation
open FormulaComparison FormulaIndex FormulaInputStream FormulaInputCycle
open FormulaInitialClause FormulaStartHeader FormulaSuccessor FormulaAddressNext FormulaRuleSyntax

private abbrev thenRun (a b : AlphabetMachine 7) := a.link b (fun _ => some b.start)

def workTape (width gap : Nat) (tail : List (Cell 6)) (out : Word) : AlphabetTape 7 :=
  comparisonTape [] (addressDigits width 0) true tail (width + 8) gap out []

private def tagBody (v : Var) (offset : Nat) : AlphabetMachine 7 :=
  thenRun (setWidthIndex offset) (writeAtom v)

private def writeTag (v : Var) (offset : Nat) : AlphabetMachine 7 :=
  thenRun (tagBody v offset) restoreInitialIndex

private def tagFuel (v : Var) (offset width bound : Nat) : Nat :=
  (setWidthFuel offset bound width + atomBudget bound v) + restoreFuel bound width

private def tagReserve (offset width : Nat) : Nat := 2 * (width + offset) + 2 * (width + 8)

private def tagGrowth (offset width : Nat) : Nat := 2 * (width + 8) + 2 * (width + offset)

private theorem released_le (index : Nat) : released index ≤ 2 * index := by
  have h := EncodingBounds.encodeNat_length_le index
  unfold released
  omega

private theorem write_tag_run (v : Var) (offset width gap bound : Nat) (tail : List (Cell 6)) (out : Word)
    (number : width + 8 ≤ bound) (tag : width + offset ≤ bound)
    (room : tagReserve offset width ≤ gap) (space : gap + tagGrowth offset width ≤ bound)
    (written : out.length ≤ bound) :
    ∃ spare, spare ≤ gap + tagGrowth offset width ∧ gap ≤ spare + tagReserve offset width ∧
      (writeTag v offset).runFrom (tagFuel v offset width bound) (writeTag v offset).start
        (workTape width gap tail out) =
      some (true, workTape width spare tail (out ++ atomCode v (width + offset))) := by
  let digits := addressDigits width 0
  let left := addressField [] digits true tail
  have size : digits.length = width := addressDigits_length _ _
  unfold tagReserve at room
  unfold tagGrowth at space
  have firstGrowth := released_le (width + 8)
  have lastGrowth := released_le (width + offset)
  obtain ⟨mid, upper, spent, placed⟩ := run_set_width_index offset digits out true tail [] (width + 8) gap bound
    number (by rw [size]; omega) (by rw [size]; omega)
  rw [size] at placed spent
  have atom := write_atom_bounded v left (width + offset) mid bound out tag (by omega) written
  have tagged := (setWidthIndex offset).link_continue (writeAtom v) (fun _ => some (writeAtom v).start)
    placed rfl atom
  obtain ⟨spare, endUpper, endSpent, restored⟩ := run_restore digits (out ++ atomCode v (width + offset))
    true tail [] (width + offset) mid bound tag (by rw [size]; omega) (by rw [size]; omega)
  rw [size] at restored endSpent
  have whole := (tagBody v offset).link_continue restoreInitialIndex
    (fun _ => some restoreInitialIndex.start) tagged rfl restored
  exact ⟨spare, by unfold tagGrowth; omega, by unfold tagReserve; omega, whole⟩

private inductive AddressTest
  | endpoint (v : Var) (last : Bool)
  | equality (u v : Var)

private def AddressTest.fill : AddressTest → Bool
  | .endpoint _ last => last
  | .equality _ _ => false

private def AddressTest.code (width : Nat) : AddressTest → Word
  | .endpoint v last => (Instruction.endpoint v last).code width
  | .equality u v => (Instruction.equality u v).code width

private def AddressTest.machine : AddressTest → AlphabetMachine 7
  | .endpoint v _ => comparisonMachine v
  | .equality u v => writeEqualitySuffix u v

private def AddressTest.fuel (width bound : Nat) : AddressTest → Nat
  | .endpoint _ _ => comparisonFuel bound width
  | .equality u v => equalitySuffixFuel u v bound width

private theorem run_test (test : AddressTest) (width gap bound : Nat) (tail : List (Cell 6)) (out : Word)
    (number : width ≤ bound) (room : 2 * width ≤ gap) (space : gap ≤ bound)
    (written : out.length + (test.code width).length ≤ bound) :
    let digits := List.replicate width test.fill
    ∃ answer spare, spare ≤ gap ∧ gap ≤ spare + 2 * width ∧
      test.machine.runFrom (test.fuel width bound) test.machine.start
        (comparisonTape [] digits true tail 0 gap out []) =
      some (answer, comparisonTape digits [] true tail width spare (out ++ test.code width) []) := by
  cases test with
  | endpoint v last =>
    let digits := List.replicate width last
    have size : digits.length = width := List.length_replicate
    obtain ⟨spare, upper, spent, step⟩ := comparison_run_unpadded v true [] digits out tail 0 gap bound
      (by simpa only [List.length_nil, Nat.zero_add, size] using number)
      (by simpa only [Nat.zero_add, size] using number)
      space (by rw [size]; omega) written
    simp only [List.nil_append, Nat.zero_add, size] at step spent
    exact ⟨false, spare, upper, spent, step⟩
  | equality u v =>
    let digits := List.replicate width false
    have size : digits.length = width := List.length_replicate
    obtain ⟨spare, upper, spent, step⟩ := write_equality_suffix_run u v [] digits out true tail
      0 gap bound (by simp only [List.length_nil, Nat.zero_add, size]; omega)
      (by rw [size]; omega) (by rw [size]; omega) space (by rw [size]; exact written)
    simp only [List.nil_append, Nat.zero_add, size] at step spent
    exact ⟨true, spare, upper, spent, step⟩

private def openTest (test : AddressTest) : AlphabetMachine 7 :=
  thenRun (setEndpoint test.fill) resetIndex

private def throughTest (test : AddressTest) : AlphabetMachine 7 :=
  thenRun (openTest test) test.machine

private def closeTest : AlphabetMachine 7 := thenRun (setEndpoint false) restoreInitialIndex

private def writeTest (test : AddressTest) : AlphabetMachine 7 :=
  thenRun (throughTest test) closeTest

private def testFuel (test : AddressTest) (width bound : Nat) : Nat :=
  ((2 * width + 5) + (2 * (2 * bound + 3) + 1) + test.fuel width bound) +
    ((2 * width + 5) + restoreFuel bound width)

private def testBudget (width : Nat) : Nat := 2 * width + 2 * (width + 8)

private theorem write_test_run (test : AddressTest) (width gap bound : Nat) (tail : List (Cell 6)) (out : Word)
    (number : width + 8 ≤ bound) (room : testBudget width ≤ gap) (space : gap + testBudget width ≤ bound)
    (written : out.length + (test.code width).length ≤ bound) :
    ∃ spare, spare ≤ gap + testBudget width ∧ gap ≤ spare + testBudget width ∧
      (writeTest test).runFrom (testFuel test width bound) (writeTest test).start (workTape width gap tail out) =
      some (true, workTape width spare tail (out ++ test.code width)) := by
  let digits := addressDigits width 0
  let ones := List.replicate width test.fill
  let opened := addressField [] ones true tail
  let result := out ++ test.code width
  have digitsSize : digits.length = width := addressDigits_length _ _
  have onesSize : ones.length = width := List.length_replicate
  have fill := run_set_endpoint test.fill true [] digits (width + 8) gap out tail []
  simp only [List.length_nil, Nat.zero_add, digitsSize] at fill
  have reset := reset_index_run opened [] (width + 8) gap out
  have resetTime : resetFuel (width + 8) ≤ 2 * (2 * bound + 3) + 1 := by
    have h := EncodingBounds.encodeNat_length_le (width + 8)
    unfold resetFuel
    omega
  have start := (setEndpoint test.fill).link_continue resetIndex (fun _ => some resetIndex.start)
    fill rfl (resetIndex.runFrom_le reset resetTime)
  have firstGrowth := released_le (width + 8)
  have lastGrowth := released_le width
  unfold testBudget at room space
  obtain ⟨answer, mid, upper, spent, wrote⟩ := run_test test width (released (width + 8) + gap) bound tail out
    (by omega) (by omega) (by omega) written
  have tested := (openTest test).link_continue test.machine (fun _ => some test.machine.start) start rfl wrote
  have clear := run_set_endpoint false true ones [] width mid result tail []
  simp only [List.length_nil, Nat.add_zero, onesSize, ← addressDigits_zero] at clear
  obtain ⟨spare, endUpper, endSpent, restored⟩ := run_restore digits result true tail [] width mid bound
    (by omega) (by rw [digitsSize]; omega) (by rw [digitsSize]; omega)
  rw [digitsSize] at restored endSpent
  have closed := (setEndpoint false).link_continue restoreInitialIndex
    (fun _ => some restoreInitialIndex.start) clear rfl restored
  have whole := (throughTest test).link_continue closeTest (fun _ => some closeTest.start) tested rfl closed
  exact ⟨spare, by unfold testBudget; omega, by unfold testBudget; omega, whole⟩

private def Instruction.machine : FormulaRuleSyntax.Instruction → AlphabetMachine 7
  | .literal word => appendCode word
  | .taggedAtom v offset => writeTag v offset
  | .endpoint v last => writeTest (.endpoint v last)
  | .equality u v => writeTest (.equality u v)
  | .successor u v => writeSuccessor u v

private def Instruction.fuel (width bound : Nat) : FormulaRuleSyntax.Instruction → Nat
  | .literal word => literalBudget bound word
  | .taggedAtom v offset => tagFuel v offset width bound
  | .endpoint v last => testFuel (.endpoint v last) width bound
  | .equality u v => testFuel (.equality u v) width bound
  | .successor u v => successorFuel u v width bound

private def Instruction.reserve (width : Nat) : FormulaRuleSyntax.Instruction → Nat
  | .literal _ => 0
  | .taggedAtom _ offset => tagReserve offset width
  | .endpoint .. | .equality .. => testBudget width
  | .successor .. => successorReserve width

private def Instruction.growth (width : Nat) : FormulaRuleSyntax.Instruction → Nat
  | .literal _ => 0
  | .taggedAtom _ offset => tagGrowth offset width
  | .endpoint .. | .equality .. => testBudget width
  | .successor .. => successorGrowth width

private def Instruction.indexOffset : FormulaRuleSyntax.Instruction → Nat
  | .taggedAtom _ offset => offset
  | _ => 0

private theorem instruction_run (op : FormulaRuleSyntax.Instruction) (width gap bound : Nat)
    (tail : List (Cell 6)) (out : Word) (number : width + 8 ≤ bound)
    (tag : width + Instruction.indexOffset op ≤ bound) (room : Instruction.reserve width op ≤ gap)
    (space : gap + Instruction.growth width op ≤ bound)
    (written : out.length + (op.code width).length ≤ bound) :
    ∃ spare, spare ≤ gap + Instruction.growth width op ∧ gap ≤ spare + Instruction.reserve width op ∧
      (Instruction.machine op).runFrom (Instruction.fuel width bound op) (Instruction.machine op).start
        (workTape width gap tail out) = some (true, workTape width spare tail (out ++ op.code width)) := by
  cases op with
  | literal word =>
    have ran := write_code_bounded (addressField [] (addressDigits width 0) true tail)
      (width + 8) gap bound out word number (by simpa [Instruction.growth] using space)
      (by change out.length + word.length ≤ bound at written; omega)
    exact ⟨gap, by simp [Instruction.growth], by simp [Instruction.reserve], ran⟩
  | taggedAtom v offset =>
    exact write_tag_run v offset width gap bound tail out number tag room space (by omega)
  | endpoint v last => exact write_test_run (.endpoint v last) width gap bound tail out number room space written
  | equality u v => exact write_test_run (.equality u v) width gap bound tail out number room space written
  | successor u v =>
    obtain ⟨spare, upper, spent, ran⟩ := write_successor_run u v width gap bound out tail room number
      (by change gap + successorGrowth width ≤ bound at space; omega) written
    refine ⟨spare, ?_, spent, ran⟩
    change spare ≤ gap + successorGrowth width
    omega

def writePlan : Plan → AlphabetMachine 7
  | [] => ⟨1, 0, fun _ _ => .halt true⟩
  | op :: rest => thenRun (Instruction.machine op) (writePlan rest)

def planFuel (width bound : Nat) : Plan → Nat
  | [] => 1
  | op :: rest => Instruction.fuel width bound op + planFuel width bound rest

def planReserve (width : Nat) : Plan → Nat
  | [] => 0
  | op :: rest => Instruction.reserve width op + planReserve width rest

def planGrowth (width : Nat) : Plan → Nat
  | [] => 0
  | op :: rest => Instruction.growth width op + planGrowth width rest

def planOffset : Plan → Nat
  | [] => 0
  | op :: rest => max (Instruction.indexOffset op) (planOffset rest)

theorem write_plan_run (plan : Plan) (width gap bound : Nat) (tail : List (Cell 6)) (out : Word)
    (number : width + 8 ≤ bound) (tag : width + planOffset plan ≤ bound)
    (room : planReserve width plan ≤ gap) (space : gap + planGrowth width plan ≤ bound)
    (written : out.length + (planCode width plan).length ≤ bound) :
    ∃ spare, spare ≤ gap + planGrowth width plan ∧ gap ≤ spare + planReserve width plan ∧
      (writePlan plan).runFrom (planFuel width bound plan) (writePlan plan).start (workTape width gap tail out) =
      some (true, workTape width spare tail (out ++ planCode width plan)) := by
  induction plan generalizing gap out with
  | nil =>
    exact ⟨gap, by simp [planGrowth], by simp [planReserve],
      by simp [writePlan, planFuel, planCode, AlphabetMachine.runFrom]⟩
  | cons op rest ih =>
    simp only [planReserve] at room
    simp only [planGrowth] at space
    simp only [planCode, List.flatMap_cons, List.length_append] at written
    have top : Instruction.indexOffset op ≤ planOffset (op :: rest) := Nat.le_max_left _ _
    have bottom : planOffset rest ≤ planOffset (op :: rest) := Nat.le_max_right _ _
    obtain ⟨mid, upper, spent, first⟩ := instruction_run op width gap bound tail out number
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨spare, lastUpper, lastSpent, last⟩ := ih mid (out ++ op.code width) (by omega)
      (by omega) (by omega) (by simp only [List.length_append, planCode]; omega)
    have whole := (Instruction.machine op).link_continue (writePlan rest) (fun _ => some (writePlan rest).start)
      first rfl last
    rw [List.append_assoc] at whole
    exact ⟨spare, by simp only [planGrowth]; omega, by simp only [planReserve]; omega, whole⟩

private theorem testFuel_polynomial (test : AddressTest) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => testFuel test (width n) (bound n)) := by
  let c := Complexity.HasPolyBound.const
  have sweep := (((c 2).mul hw).add (c 5))
  have reset := (((c 2).mul (((c 2).mul hb).add (c 3))).add (c 1))
  have close := sweep.add (restoreFuel_polynomial hb hw)
  have testTime : Complexity.HasPolyBound (fun n => test.fuel (width n) (bound n)) := by
    cases test with
    | endpoint v last => exact comparisonFuel_polynomial hb hw
    | equality u v => exact equalitySuffixFuel_polynomial u v hb hw
  exact (((sweep.add reset).add testTime).add close)

private theorem instructionFuel_polynomial (op : FormulaRuleSyntax.Instruction) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => Instruction.fuel (width n) (bound n) op) := by
  cases op with
  | literal word => exact literalBudget_polynomial word hb
  | taggedAtom v offset => exact ((setWidthFuel_polynomial offset hb hw).add
      (atomBudget_polynomial v hb)).add (restoreFuel_polynomial hb hw)
  | endpoint v last => exact testFuel_polynomial (.endpoint v last) hw hb
  | equality u v => exact testFuel_polynomial (.equality u v) hw hb
  | successor u v => exact successorFuel_polynomial u v hw hb

theorem planFuel_polynomial (plan : Plan) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => planFuel (width n) (bound n) plan) := by
  induction plan with
  | nil => exact Complexity.HasPolyBound.const 1
  | cons op rest ih => exact (instructionFuel_polynomial op hw hb).add ih

theorem planGrowth_polynomial (plan : Plan) {width : Nat → Nat}
    (hw : Complexity.HasPolyBound width) :
    Complexity.HasPolyBound (fun n => planGrowth (width n) plan) := by
  let c := Complexity.HasPolyBound.const
  have linear := (c 2).mul hw
  have base := (c 2).mul (hw.add (c 8))
  have test : Complexity.HasPolyBound (fun n => testBudget (width n)) := linear.add base
  have successor : Complexity.HasPolyBound (fun n => successorGrowth (width n)) := by
    obtain ⟨degree, upper⟩ := (base.add (linear.mul hw)).add linear
    refine ⟨degree, fun n => Nat.le_trans ?_ (upper n)⟩
    unfold successorGrowth
    exact Nat.add_le_add (Nat.add_le_add (released_le _) (Nat.mul_le_mul_right _ (released_le _))) (released_le _)
  induction plan with
  | nil => exact c 0
  | cons op rest ih =>
    cases op with
    | literal _ => exact (c 0).add ih
    | taggedAtom _ offset => exact (base.add ((c 2).mul (hw.add (c offset)))).add ih
    | endpoint _ _ | equality _ _ => exact test.add ih
    | successor _ _ => exact successor.add ih

private def Instruction.factor : FormulaRuleSyntax.Instruction → Nat
  | .literal _ => 0
  | .taggedAtom _ offset => 4 + (2 * offset + 16)
  | .endpoint .. | .equality .. => 20
  | .successor .. => 22

def reserveFactor : Plan → Nat
  | [] => 0
  | op :: rest => Instruction.factor op + reserveFactor rest

private theorem instruction_reserve_le (op : FormulaRuleSyntax.Instruction) (width : Nat) :
    Instruction.reserve width op ≤ Instruction.factor op * ((width + 1) * (width + 1)) := by
  let square := (width + 1) * (width + 1)
  have one : 1 ≤ square := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul (Nat.le_add_left 1 width) (Nat.le_add_left 1 width)
  have linear : width ≤ square := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul (Nat.le_add_right width 1) (Nat.le_add_left 1 width)
  have quadratic : width * width ≤ square :=
    Nat.mul_le_mul (Nat.le_add_right width 1) (Nat.le_add_right width 1)
  have four := Nat.mul_le_mul_left 4 linear
  have two := Nat.mul_le_mul_left 2 quadratic
  have constant : ∀ a, a ≤ a * square := fun a => by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a one
  cases op with
  | literal word => exact Nat.zero_le _
  | taggedAtom v offset =>
    have fixed := constant (2 * offset + 16)
    change tagReserve offset width ≤ (4 + (2 * offset + 16)) * square
    rw [Nat.add_mul]
    unfold tagReserve
    omega
  | endpoint _ _ | equality _ _ =>
    have fixed := constant 16
    change testBudget width ≤ (4 + 16) * square
    rw [Nat.add_mul]
    unfold testBudget
    omega
  | successor _ _ =>
    have fixed := constant 16
    change successorReserve width ≤ (2 + 4 + 16) * square
    simp only [Nat.add_mul]
    unfold successorReserve
    rw [Nat.mul_assoc]
    exact Nat.le_trans (by omega) (Nat.add_le_add (Nat.add_le_add two four) fixed)

theorem planReserve_le (plan : Plan) (width : Nat) :
    planReserve width plan ≤ reserveFactor plan * ((width + 1) * (width + 1)) := by
  induction plan with
  | nil => simp [planReserve, reserveFactor]
  | cons op rest ih =>
    simpa only [planReserve, reserveFactor, Nat.add_mul] using
      Nat.add_le_add (instruction_reserve_le op width) ih

open FormulaInitialBlanks FormulaInputReverse FormulaReserveSetup

def writeComputationRules (P : Program states symbols) : AlphabetMachine 7 :=
  thenRun (setEndpoint false) (writePlan (computationPlan P))

def computationRulesFuel (P : Program states symbols) (width bound : Nat) : Nat :=
  (2 * width + 5) + planFuel width bound (computationPlan P)

theorem computationRulesFuel_polynomial (P : Program states symbols) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => computationRulesFuel P (width n) (bound n)) :=
  ((((Complexity.HasPolyBound.const 2).mul hw).add (Complexity.HasPolyBound.const 5))).add
    (planFuel_polynomial (computationPlan P) hw hb)

theorem write_computation_rules_run (P : Program states symbols) (width gap bound : Nat) (input : Word)
    (number : width + 8 ≤ bound) (tags : width + planOffset (computationPlan P) ≤ bound)
    (room : planReserve width (computationPlan P) ≤ gap)
    (space : gap + planGrowth width (computationPlan P) ≤ bound)
    (written : (encodeInstance P (fun _ => width) input).length ≤ bound) :
    ∃ spare, spare ≤ gap + planGrowth width (computationPlan P) ∧
      (writeComputationRules P).runFrom (computationRulesFuel P width bound) (writeComputationRules P).start
        (afterInitialBlanksTape P width gap input) =
      some (true, inputTape width 0 input [] (inputWorkTail width input) spare
        (encodeInstance P (fun _ => width) input) []) := by
  let out := blankSuffixOutput P width input
  let tail := inputField input [] (inputWorkTail width input)
  let plan := computationPlan P
  have target : encodeInstance P (fun _ => width) input = out ++ planCode width plan := by
    rw [encodeInstance_eq_initial_blanks, computationPlan_code]
  have reset := run_set_endpoint false (decide (highAddress width input.length = 0)) []
    (addressDigits width input.length) (width + 8) gap out tail []
  simp only [List.length_nil, Nat.zero_add, addressDigits_length, ← addressDigits_zero] at reset
  obtain ⟨spare, upper, _, emitted⟩ := write_plan_run plan width gap bound tail out number tags room space
    (by rw [target, List.length_append] at written; exact written)
  have whole := (setEndpoint false).link_continue (writePlan plan) (fun _ => some (writePlan plan).start)
    reset rfl emitted
  refine ⟨spare, upper, ?_⟩
  rw [target]
  simp only [inputTape, highAddress_zero, decide_true]
  exact whole

def writeRawInstance (P : Program states symbols) (degree : Nat) : AlphabetMachine 7 :=
  thenRun (writeRawThroughInitialBlanks P degree (reserveFactor (computationPlan P))) (writeComputationRules P)

theorem write_raw_instance_polynomial (P : Program states symbols) (degree : Nat) :
    ∃ timeDegree gapDegree, ∀ input : Word, let width := Complexity.poly degree input.length
      ∃ gap padding, gap ≤ Complexity.poly gapDegree input.length ∧
        (writeRawInstance P degree).runFrom (Complexity.poly timeDegree input.length)
          (writeRawInstance P degree).start (AlphabetTape.binaryInput 5 input) =
        some (true, (inputTape width 0 input [] (inputWorkTail width input) gap
          (encodeInstance P (Complexity.poly degree) input) []).pad 0 padding) := by
  let c := Complexity.HasPolyBound.const
  let width := Complexity.poly degree
  let plan := computationPlan P
  let copies := reserveFactor plan
  have hw : Complexity.HasPolyBound width := ⟨degree, fun _ => Nat.le_refl _⟩
  obtain ⟨frontDegree, frontGapDegree, front⟩ :=
    write_raw_through_initial_blanks_with_copies_polynomial P degree copies
  obtain ⟨sizeDegree, sizeBound⟩ := encoded_length_polynomial P width hw
  let growth := fun n => planGrowth (width n) plan
  let budget := fun n => Complexity.poly frontGapDegree n + growth n + (width n + 8 + planOffset plan) +
    Complexity.poly sizeDegree n
  have hg : Complexity.HasPolyBound (Complexity.poly frontGapDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  have hs : Complexity.HasPolyBound (Complexity.poly sizeDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  have hb : Complexity.HasPolyBound budget :=
    (((hg.add (planGrowth_polynomial plan hw)).add ((hw.add (c 8)).add (c (planOffset plan)))).add hs)
  have hf : Complexity.HasPolyBound (Complexity.poly frontDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨timeDegree, within⟩ := hf.add (computationRulesFuel_polynomial P hw hb)
  obtain ⟨gapDegree, cap⟩ := hb
  refine ⟨timeDegree, gapDegree, fun input => ?_⟩
  let w := width input.length
  let m := budget input.length
  obtain ⟨gap, padding, upper, reserve, prepared⟩ := front input
  change gap ≤ Complexity.poly frontGapDegree input.length at upper
  change copies * reserveExtra (reserveConstant P) w input.length ≤ gap at reserve
  have grow : growth input.length = planGrowth w plan := rfl
  have extent : m = Complexity.poly frontGapDegree input.length + growth input.length +
      (w + 8 + planOffset plan) + Complexity.poly sizeDegree input.length := rfl
  have reserveSquare := reserveExtra_width_square (reserveConstant P) w input.length (by unfold reserveConstant; omega)
  have room := Nat.le_trans (planReserve_le plan w) (Nat.le_trans (Nat.mul_le_mul_left copies reserveSquare) reserve)
  have written := sizeBound input
  change (encodeInstance P width input).length ≤ Complexity.poly sizeDegree input.length at written
  have same : encodeInstance P (fun _ => w) input = encodeInstance P width input := rfl
  obtain ⟨spare, lastUpper, suffix⟩ := write_computation_rules_run P w gap m input
    (by omega) (by change w + planOffset plan ≤ m; omega) room
    (by change gap + planGrowth w plan ≤ m; omega) (by rw [same]; omega)
  rw [same] at suffix
  obtain ⟨leftover, padded⟩ := (writeComputationRules P).runFrom_pad_right padding suffix
  have whole := (writeRawThroughInitialBlanks P degree copies).link_continue (writeComputationRules P)
    (fun _ => some (writeComputationRules P).start) prepared rfl padded
  exact ⟨spare, leftover, Nat.le_trans (show spare ≤ m by change spare ≤ gap + planGrowth w plan at lastUpper; omega)
    (cap input.length), (writeRawInstance P degree).runFrom_le whole (within input.length)⟩

end FO2PO.Decoding.GuardedWord.FormulaRuleMachine
