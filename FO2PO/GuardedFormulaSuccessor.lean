import FO2PO.GuardedFormulaInitialClause
import FO2PO.GuardedFormulaSuccessorCursor

/-! Serialize address successor in two traversals. The descent emits the
carry branches in increasing address-predicate order. The return branches
are emitted in reverse order, each followed by its equality suffix. -/
namespace FO2PO.Decoding.GuardedWord.FormulaSuccessor

open FO2PO.Statements
open FO2PO.Guarded
open FO2PO.Guarded.Alternation
open FormulaIndex FormulaComparison FormulaStartHeader FormulaInitialClause
open FormulaSuccessorCursor FormulaAddressNext FormulaInputCycle

private abbrev thenRun (a b : AlphabetMachine 7) := a.link b (fun _ => some b.start)

private def operators (ops : List Operator) : Word := ops.flatMap Operator.source

private abbrev AtomGroup := List (Word × Var)

private def carryGroup (u v : Var) : AtomGroup :=
  [(operators [.neg, .and, .neg, .and, .and, .neg], u), ([], v)]

private def stopGroup (u v : Var) : AtomGroup :=
  [(operators [.neg, .and, .and], u), (Operator.neg.source, v)]

private def equalGroup (u v : Var) : AtomGroup :=
  [(operators [.and, .neg, .and, .neg, .and], u), ([], v),
    (operators [.neg, .and, .neg], u), (Operator.neg.source, v)]

private def groupCode (index : Nat) : AtomGroup → Word
  | [] => []
  | (pre, v) :: more => pre ++ atomCode v index ++ groupCode index more

private def writeGroup : AtomGroup → AlphabetMachine 7
  | [] => ⟨1, 0, fun _ _ => .halt true⟩
  | (pre, v) :: more => thenRun (thenRun (appendCode pre) (writeAtom v)) (writeGroup more)

private def groupFuel (bound : Nat) : AtomGroup → Nat
  | [] => 1
  | (pre, v) :: more => (literalBudget bound pre + atomBudget bound v) + groupFuel bound more

private theorem group_fuel_polynomial (group : AtomGroup) {bound : Nat → Nat}
    (hb : Complexity.HasPolyBound bound) : Complexity.HasPolyBound (fun n => groupFuel (bound n) group) := by
  induction group with
  | nil => exact Complexity.HasPolyBound.const 1
  | cons block more ih =>
    obtain ⟨pre, v⟩ := block
    exact ((literalBudget_polynomial pre hb).add (atomBudget_polynomial v hb)).add ih

private theorem write_group_run (group : AtomGroup) (left : List (Cell 6)) (index gap bound : Nat) (out : Word)
    (number : index ≤ bound) (space : gap ≤ bound) (written : out.length + (groupCode index group).length ≤ bound) :
    (writeGroup group).runFrom (groupFuel bound group) (writeGroup group).start (indexTape left index gap out []) =
      some (true, indexTape left index gap (out ++ groupCode index group) []) := by
  induction group generalizing out with
  | nil => simpa only [groupCode, groupFuel, List.append_nil] using
        (show (writeGroup []).runFrom 1 (writeGroup []).start (indexTape left index gap out []) =
          some (true, indexTape left index gap out []) from rfl)
  | cons block more ih =>
    obtain ⟨pre, v⟩ := block
    have extent := written
    simp only [groupCode, List.length_append] at extent
    have first := write_code_bounded left index gap bound out pre number space (by omega)
    have second := write_atom_bounded v left index gap bound (out ++ pre) number space
      (by simp only [List.length_append]; omega)
    have together := (appendCode pre).link_continue (writeAtom v) (fun _ => some (writeAtom v).start) first rfl second
    have following := ih ((out ++ pre) ++ atomCode v index)
      (by simp only [List.length_append]; omega)
    have ran := (thenRun (appendCode pre) (writeAtom v)).link_continue (writeGroup more)
      (fun _ => some (writeGroup more).start) together rfl following
    simp only [groupCode, List.append_assoc]
    simp only [List.append_assoc] at ran
    exact ran

def equalityCode (u v : Var) (indices : List Nat) : Word :=
  indices.flatMap (fun i => groupCode i (equalGroup u v)) ++ endWord true

def returnBranches (u v : Var) : List Nat → Word
  | [] => []
  | i :: rest => (returnBranches u v rest ++ groupCode i (stopGroup u v)) ++ equalityCode u v rest

def descentCode (u v : Var) (indices : List Nat) : Word :=
  indices.flatMap (fun i => groupCode i (carryGroup u v)) ++ Operator.falsum.source

def successorCode (u v : Var) (indices : List Nat) : Word :=
  descentCode u v indices ++ returnBranches u v indices

theorem equalityCode_eq (u v : Var) (ps : List (Fin n)) :
    equalityCode u v (ps.map Fin.val) = encodeSyntax (Addresses.equal u v ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have step : encodeSyntax (Addresses.equal u v (p :: ps)) =
        groupCode p.val (equalGroup u v) ++ encodeSyntax (Addresses.equal u v ps) := by
      change encodeSyntax (.and (.neg (.and (.neg (.and (.atom p u) (.atom p v)))
        (.neg (.and (.neg (.atom p u)) (.neg (.atom p v)))))) (Addresses.equal u v ps)) = _
      simp [encodeSyntax, atomCode, equalGroup, groupCode, operators, Operator.source, List.append_assoc]
    rw [step, ← ih]
    simp [equalityCode, List.append_assoc]

theorem successorCode_eq (u v : Var) (ps : List (Fin n)) :
    successorCode u v (ps.map Fin.val) = encodeSyntax (Addresses.successor u v ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have step : encodeSyntax (Addresses.successor u v (p :: ps)) =
        groupCode p.val (carryGroup u v) ++ encodeSyntax (Addresses.successor u v ps) ++
          groupCode p.val (stopGroup u v) ++ encodeSyntax (Addresses.equal u v ps) := by
      change encodeSyntax (.neg (.and
        (.neg (.and (.and (.neg (.atom p u)) (.atom p v)) (Addresses.successor u v ps)))
        (.neg (.and (.and (.atom p u) (.neg (.atom p v))) (Addresses.equal u v ps))))) = _
      simp [encodeSyntax, atomCode, carryGroup, stopGroup, groupCode, operators, Operator.source, List.append_assoc]
    rw [step, ← ih, ← equalityCode_eq]
    simp [successorCode, descentCode, returnBranches, List.append_assoc]

def indexedCode (group : AtomGroup) (index : Nat) : Nat → Word
  | 0 => []
  | count + 1 => groupCode index group ++ indexedCode group (index + 1) count

private theorem indexed_code_eq (group : AtomGroup) (index count : Nat) :
    indexedCode group index count = (List.range' index count).flatMap (fun i => groupCode i group) := by
  induction count generalizing index with
  | zero => rfl
  | succ count ih =>
    rw [List.range'_succ]
    simpa only [indexedCode, List.flatMap_cons, Nat.add_comm 1] using
      congrArg (groupCode index group ++ ·) (ih (index + 1))

private def indexStep (group : AtomGroup) : AlphabetMachine 7 := thenRun (writeGroup group) (offsetIndex 1)
private abbrev rangeRound (group : AtomGroup) : AlphabetMachine 7 := visitAddress (indexStep group)
private def writeRange (group : AtomGroup) : AlphabetMachine 7 :=
  (rangeRound group).repeatWhen (fun again _ => again)

private def rangeStepFuel (group : AtomGroup) (bound : Nat) :=
  2 * bound + 6 + (groupFuel bound group + offsetFuel 1 bound)

private def rangeFuel (group : AtomGroup) (bound width : Nat) :=
  (width + 1) * rangeStepFuel group bound

private theorem one_offset_polynomial {bound : Nat → Nat} (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => offsetFuel 1 (bound n)) := by
  let c := Complexity.HasPolyBound.const
  unfold offsetFuel
  exact (c 1).add ((c 1).mul ((((c 3).add ((c 5).mul (((c 2).mul hb).add (c 3)))).add (c 18)).add (c 3)))

private theorem range_fuel_polynomial (group : AtomGroup) {bound width : Nat → Nat}
    (hb : Complexity.HasPolyBound bound) (hw : Complexity.HasPolyBound width) :
    Complexity.HasPolyBound (fun n => rangeFuel group (bound n) (width n)) := by
  let c := Complexity.HasPolyBound.const
  have loop := (((c 2).mul hb).add (c 6)).add ((group_fuel_polynomial group hb).add (one_offset_polynomial hb))
  exact (hw.add (c 1)).mul loop

private theorem write_range_run (group : AtomGroup) (index gap bound : Nat) (fits : Bool)
    (done todo out : Word) (tail : List (Cell 6))
    (cells : done.length + todo.length ≤ bound) (position : index + todo.length ≤ bound)
    (room : 2 * todo.length ≤ gap) (space : gap ≤ bound)
    (written : out.length + (indexedCode group index todo.length).length ≤ bound) :
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 * todo.length ∧
      (writeRange group).runFrom (rangeFuel group bound todo.length) (writeRange group).start
        (comparisonTape done todo fits tail index gap out []) =
      some (false, comparisonTape (done ++ todo) [] fits tail (index + todo.length) spare
        (out ++ indexedCode group index todo.length) []) := by
  have start : (writeRange group).start = (rangeRound group).start := rfl
  induction todo generalizing done out index gap with
  | nil =>
    have terminal := visit_address_end (indexStep group) fits done out tail [] index gap
    have roomTime : 2 * done.length + 6 ≤ rangeStepFuel group bound := by
      simp only [List.length_nil, Nat.add_zero] at cells
      unfold rangeStepFuel
      omega
    have ran := (rangeRound group).runFrom_le terminal roomTime
    have stop := (rangeRound group).repeat_stop (fun again _ => again) ran rfl
    refine ⟨gap, Nat.le_refl _, by simp, ?_⟩
    rw [start]
    simpa only [rangeFuel, writeRange, List.length_nil, Nat.zero_add, Nat.one_mul, List.append_nil,
      Nat.add_zero, indexedCode] using stop
  | cons digit todo ih =>
    simp only [List.length_cons] at cells position room written
    let visited := done ++ [digit]
    let left := addressField visited todo fits tail
    let output := out ++ groupCode index group
    have extension := written
    simp only [indexedCode, List.length_append] at extension
    have block := write_group_run group left index gap bound out (by omega) space (by omega)
    obtain ⟨middle, smaller, spent, step⟩ := offset_index_run left [] output 1 index gap bound
      (by omega) (by omega)
    have both := (writeGroup group).link_continue (offsetIndex 1) (fun _ => some (offsetIndex 1).start)
      block rfl step
    have round := visit_address_bit (indexStep group) digit fits done todo out tail [] index gap
      (groupFuel bound group + offsetFuel 1 bound) both
    have time : 2 * done.length + 6 + (groupFuel bound group + offsetFuel 1 bound) ≤
        rangeStepFuel group bound := by unfold rangeStepFuel; omega
    obtain ⟨last, lastLe, lastSpent, rerun⟩ := ih (index + 1) middle visited output
      (by simp only [visited, List.length_append, List.length_cons, List.length_nil]; omega)
      (by omega) (by omega) (by omega) (by simp only [output, List.length_append]; omega)
    have joined := (rangeRound group).repeat_continue (fun again _ => again)
      ((rangeRound group).runFrom_le round time) rfl rerun
    have cost : rangeStepFuel group bound + rangeFuel group bound todo.length =
        rangeFuel group bound (digit :: todo).length := by
      simp only [rangeFuel, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    have finalIndex : (index + 1) + todo.length = index + (digit :: todo).length := by
      simp only [List.length_cons]
      omega
    rw [cost, finalIndex] at joined
    refine ⟨last, by omega, by simp only [List.length_cons]; omega, ?_⟩
    rw [start]
    simpa only [writeRange, visited, output, indexedCode, List.length_cons, List.append_assoc,
      List.singleton_append] using joined

private def throughRange (group : AtomGroup) (endCode : Word) : AlphabetMachine 7 :=
  thenRun (writeRange group) (appendCode endCode)

private def throughRangeFuel (group : AtomGroup) (endCode : Word) (bound width : Nat) :=
  rangeFuel group bound width + literalBudget bound endCode

private theorem through_range_run (group : AtomGroup) (endCode : Word) (index gap bound : Nat) (fits : Bool)
    (done todo out : Word) (tail : List (Cell 6))
    (cells : done.length + todo.length ≤ bound) (position : index + todo.length ≤ bound)
    (room : 2 * todo.length ≤ gap) (space : gap ≤ bound)
    (written : out.length + ((indexedCode group index todo.length) ++ endCode).length ≤ bound) :
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 * todo.length ∧
      (throughRange group endCode).runFrom (throughRangeFuel group endCode bound todo.length)
        (throughRange group endCode).start (comparisonTape done todo fits tail index gap out []) =
      some (true, comparisonTape (done ++ todo) [] fits tail (index + todo.length) spare
        (out ++ (indexedCode group index todo.length ++ endCode)) []) := by
  simp only [List.length_append] at written
  obtain ⟨spare, smaller, used, counted⟩ := write_range_run group index gap bound fits done todo out tail
    cells position room space (by omega)
  have final := write_code_bounded (addressField (done ++ todo) [] fits tail) (index + todo.length) spare bound
    (out ++ indexedCode group index todo.length) endCode position (by omega)
    (by simp only [List.length_append]; omega)
  have complete := (writeRange group).link_continue (appendCode endCode)
    (fun _ => some (appendCode endCode).start) counted rfl final
  rw [List.append_assoc] at complete
  exact ⟨spare, smaller, used, complete⟩

def writeSuccessorDescent (u v : Var) : AlphabetMachine 7 :=
  throughRange (carryGroup u v) Operator.falsum.source

def successorDescentFuel (u v : Var) (bound width : Nat) : Nat :=
  throughRangeFuel (carryGroup u v) Operator.falsum.source bound width

theorem write_successor_descent_run (u v : Var) (digits out : Word) (fits : Bool)
    (tail : List (Cell 6)) (gap bound : Nat)
    (width : digits.length ≤ bound) (room : 2 * digits.length ≤ gap) (space : gap ≤ bound)
    (written : out.length + (descentCode u v (List.range' 0 digits.length)).length ≤ bound) :
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 * digits.length ∧
      (writeSuccessorDescent u v).runFrom (successorDescentFuel u v bound digits.length)
        (writeSuccessorDescent u v).start (comparisonTape [] digits fits tail 0 gap out []) =
      some (true, comparisonTape digits [] fits tail digits.length spare
        (out ++ descentCode u v (List.range' 0 digits.length)) []) := by
  rw [descentCode, ← indexed_code_eq] at written ⊢
  simpa only [writeSuccessorDescent, successorDescentFuel, List.nil_append, Nat.zero_add] using through_range_run (carryGroup u v)
    Operator.falsum.source 0 gap bound fits [] digits out tail (by simpa using width)
      (by simpa using width) room space written

def writeEqualitySuffix (u v : Var) : AlphabetMachine 7 :=
  throughRange (equalGroup u v) (endWord true)

def equalitySuffixFuel (u v : Var) (bound width : Nat) : Nat :=
  throughRangeFuel (equalGroup u v) (endWord true) bound width

theorem write_equality_suffix_run (u v : Var) (done todo out : Word) (fits : Bool) (tail : List (Cell 6))
    (index gap bound : Nat) (cells : done.length + todo.length ≤ bound) (position : index + todo.length ≤ bound)
    (room : 2 * todo.length ≤ gap) (space : gap ≤ bound)
    (written : out.length + (equalityCode u v (List.range' index todo.length)).length ≤ bound) :
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 * todo.length ∧
      (writeEqualitySuffix u v).runFrom (equalitySuffixFuel u v bound todo.length)
        (writeEqualitySuffix u v).start (comparisonTape done todo fits tail index gap out []) =
      some (true, comparisonTape (done ++ todo) [] fits tail (index + todo.length) spare
        (out ++ equalityCode u v (List.range' index todo.length)) []) := by
  rw [equalityCode, ← indexed_code_eq] at written ⊢
  exact through_range_run (equalGroup u v) (endWord true) index gap bound fits done todo out tail
    cells position room space written

theorem successorDescentFuel_polynomial (u v : Var) {bound width : Nat → Nat}
    (hb : Complexity.HasPolyBound bound) (hw : Complexity.HasPolyBound width) :
    Complexity.HasPolyBound (fun n => successorDescentFuel u v (bound n) (width n)) :=
  (range_fuel_polynomial (carryGroup u v) hb hw).add (literalBudget_polynomial Operator.falsum.source hb)

theorem equalitySuffixFuel_polynomial (u v : Var) {bound width : Nat → Nat}
    (hb : Complexity.HasPolyBound bound) (hw : Complexity.HasPolyBound width) :
    Complexity.HasPolyBound (fun n => equalitySuffixFuel u v (bound n) (width n)) :=
  (range_fuel_polynomial (equalGroup u v) hb hw).add (literalBudget_polynomial (endWord true) hb)


private def returnBranchCode (u v : Var) (i j : Nat) : Word :=
  groupCode i (stopGroup u v) ++ equalityCode u v (List.range' (i + 1) j)

private def remainingBranches (u v : Var) : Nat → Nat → Word
  | 0, _ => []
  | i + 1, j => returnBranchCode u v i j ++ remainingBranches u v i (j + 1)

private theorem remaining_branches_eq (u v : Var) (k j : Nat) :
    returnBranches u v (List.range' 0 (k + j)) =
      returnBranches u v (List.range' k j) ++ remainingBranches u v k j := by
  induction k generalizing j with
  | zero => simp [remainingBranches]
  | succ k ih =>
    have count : k + 1 + j = k + (j + 1) := by omega
    rw [count, ih (j + 1), List.range'_succ]
    simp only [returnBranches, remainingBranches, returnBranchCode, List.append_assoc]

private def prepareBranch : AlphabetMachine 7 := thenRun resetIndex countAddress

private def writeBranchHeader (u v : Var) : AlphabetMachine 7 :=
  thenRun prepareBranch (writeGroup (stopGroup u v))

private def throughReopen (u v : Var) : AlphabetMachine 7 :=
  thenRun (writeBranchHeader u v) reopenEqualitySuffix

private def throughBranchIndex (u v : Var) : AlphabetMachine 7 :=
  thenRun (throughReopen u v) (offsetIndex 1)

private def writeReturnBranch (u v : Var) : AlphabetMachine 7 :=
  thenRun (throughBranchIndex u v) (writeEqualitySuffix u v)

private def returnRound (u v : Var) : AlphabetMachine 7 :=
  isolateReturnBranch.link (writeReturnBranch u v) (fun selected =>
    if selected then some (writeReturnBranch u v).start else none)

private def branchFuel (u v : Var) (width bound : Nat) : Nat :=
  (((((2 * (2 * bound + 3) + 1) + countAddressFuel bound width) + groupFuel bound (stopGroup u v)) +
    (2 * width + 6)) + offsetFuel 1 bound) + equalitySuffixFuel u v bound width

private def returnRoundFuel (u v : Var) (width bound : Nat) : Nat :=
  isolateFuel width + branchFuel u v width bound

set_option maxHeartbeats 550000 in
private theorem return_round_run (u v : Var) (i j width gap bound : Nat) (out : Word) (tail : List (Cell 6))
    (size : i + 1 + j = width) (number : width ≤ bound) (room : 2 * width ≤ gap)
    (space : gap + released width ≤ bound)
    (written : out.length + (returnBranchCode u v i j).length ≤ bound) :
    ∃ spare, spare ≤ gap + released width ∧ gap ≤ spare + 2 * width ∧
      (returnRound u v).runFrom (returnRoundFuel u v width bound) (returnRound u v).start
        (comparisonTape (returnAddress (i + 1) j) [] true tail width gap out []) =
      some (true, comparisonTape (returnAddress i (j + 1)) [] true tail width spare
        (out ++ returnBranchCode u v i j) []) := by
  let countDigits := List.replicate i false
  let behind := branchTail j tail
  let left := addressField [] countDigits false behind
  let branchLeft := addressField countDigits [] false behind
  let opened := countDigits ++ [true]
  let rest := List.replicate j true
  let prepared := addressField opened rest true tail
  let resetGap := released width + gap
  let headerOut := out ++ groupCode i (stopGroup u v)
  have start := isolate_return_branch_run i j width gap out tail
  have isolated := isolateReturnBranch.runFrom_le start
    (show isolateFuel (i + 1) ≤ isolateFuel width by unfold isolateFuel; omega)
  have reset := reset_index_run left [] width gap out
  have upperReset : resetFuel width ≤ 2 * (2 * bound + 3) + 1 := by
    have n := EncodingBounds.encodeNat_length_le width
    unfold resetFuel
    omega
  have counted := run_count_address false [] countDigits out behind [] 0 resetGap bound
    (by simp [countDigits]; omega) (by simp [countDigits]; omega) (by simp [countDigits, resetGap]; omega)
  obtain ⟨afterCount, countUpper, countSpent, counted⟩ := counted
  simp only [List.nil_append, Nat.zero_add, countDigits, List.length_replicate] at countSpent counted
  have countTime : countAddressFuel bound i ≤ countAddressFuel bound width := by
    unfold countAddressFuel
    exact Nat.mul_le_mul_right _ (by omega)
  have withIndex := resetIndex.link_continue countAddress (fun _ => some countAddress.start)
    (resetIndex.runFrom_le reset upperReset) rfl (countAddress.runFrom_le counted countTime)
  have headBound := written
  simp only [returnBranchCode, List.length_append] at headBound
  have header := write_group_run (stopGroup u v) branchLeft i afterCount bound out
    (by omega) (by dsimp only [resetGap] at countUpper; omega) (by omega)
  have emitsHeader := prepareBranch.link_continue (writeGroup (stopGroup u v))
    (fun _ => some (writeGroup (stopGroup u v)).start) withIndex rfl header
  have reopened := reopen_equality_suffix_run i j i afterCount headerOut tail
  have reopenTime : reopenFuel i j ≤ 2 * width + 6 := by unfold reopenFuel; omega
  have reopenedRun := (writeBranchHeader u v).link_continue reopenEqualitySuffix
    (fun _ => some reopenEqualitySuffix.start) emitsHeader rfl
    (reopenEqualitySuffix.runFrom_le reopened reopenTime)
  obtain ⟨afterAdvance, advUpper, advSpent, advance⟩ := offset_index_run prepared [] headerOut 1 i afterCount bound
    (by dsimp only [resetGap] at countSpent; omega) (by omega)
  have atEquality := (throughReopen u v).link_continue (offsetIndex 1)
    (fun _ => some (offsetIndex 1).start) reopenedRun rfl advance
  obtain ⟨spare, equalUpper, equalSpent, equals⟩ :=
    write_equality_suffix_run u v opened rest headerOut true tail (i + 1) afterAdvance bound
      (by simp [opened, countDigits, rest]; omega)
      (by simp [rest]; omega)
      (by dsimp only [resetGap] at countSpent; simp [rest]; omega)
      (by dsimp only [resetGap] at countUpper; omega)
      (by simpa only [headerOut, rest, List.length_append, List.length_replicate, Nat.add_assoc] using headBound)
  simp only [rest, List.length_replicate] at equalSpent equals
  have eqTime : equalitySuffixFuel u v bound j ≤ equalitySuffixFuel u v bound width := by
    unfold equalitySuffixFuel throughRangeFuel rangeFuel
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  have branch := (throughBranchIndex u v).link_continue (writeEqualitySuffix u v)
    (fun _ => some (writeEqualitySuffix u v).start) atEquality rfl
    ((writeEqualitySuffix u v).runFrom_le equals eqTime)
  have whole := isolateReturnBranch.link_continue (writeReturnBranch u v)
    (fun selected => if selected then some (writeReturnBranch u v).start else none) isolated rfl branch
  have addressEq : opened ++ rest = returnAddress i (j + 1) := by
    simp only [opened, rest, countDigits, returnAddress, List.append_assoc, List.singleton_append,
      List.replicate_succ]
  rw [addressEq, size] at whole
  refine ⟨spare, by dsimp only [resetGap] at countUpper; omega,
    by dsimp only [resetGap] at countSpent; omega, ?_⟩
  simp only [headerOut, List.append_assoc] at whole
  simp only [returnBranchCode]
  exact whole

private def writeReturns (u v : Var) : AlphabetMachine 7 :=
  (returnRound u v).repeatWhen (fun again _ => again)

private def returnsFuel (u v : Var) (width pending bound : Nat) : Nat :=
  (pending + 1) * returnRoundFuel u v width bound

private theorem returns_run (u v : Var) (k j width gap bound : Nat) (out : Word) (tail : List (Cell 6))
    (size : k + j = width) (number : width ≤ bound)
    (room : (2 * width) * k ≤ gap)
    (space : gap + released width * k ≤ bound)
    (written : out.length + (remainingBranches u v k j).length ≤ bound) :
    ∃ spare, spare ≤ gap + released width * k ∧ gap ≤ spare + (2 * width) * k ∧
      (writeReturns u v).runFrom (returnsFuel u v width k bound) (writeReturns u v).start
        (comparisonTape (returnAddress k j) [] true tail width gap out []) =
      some (false, comparisonTape (returnAddress 0 width) [] true tail width spare
        (out ++ remainingBranches u v k j) []) := by
  have start : (writeReturns u v).start = (returnRound u v).start := rfl
  induction k generalizing j gap out with
  | zero =>
    have endRun := isolate_return_end j width gap out tail
    have stop := isolateReturnBranch.link_stop (writeReturnBranch u v)
      (fun selected => if selected then some (writeReturnBranch u v).start else none) endRun rfl
    have upper : isolateFuel 0 ≤ returnRoundFuel u v width bound := by
      unfold returnRoundFuel isolateFuel
      omega
    have enough := (returnRound u v).runFrom_le stop upper
    have stopped := (returnRound u v).repeat_stop (fun again _ => again) enough rfl
    have jEq : j = width := by omega
    refine ⟨gap, by simp, by simp, ?_⟩
    rw [start]
    simp only [returnsFuel, Nat.zero_add, Nat.one_mul, remainingBranches, List.append_nil, jEq]
    rw [jEq] at stopped
    exact stopped
  | succ k ih =>
    rw [Nat.mul_succ] at room space
    have wholeSize : k + 1 + j = width := size
    have restSize : k + (j + 1) = width := by omega
    have extent := written
    simp only [remainingBranches, List.length_append] at extent
    obtain ⟨mid, upper, spent, step⟩ := return_round_run u v k j width gap bound out tail
      wholeSize number (by omega) (by omega) (by omega)
    obtain ⟨spare, finalUpper, finalSpent, more⟩ := ih (j + 1) mid
      (out ++ returnBranchCode u v k j) restSize (by omega) (by omega)
      (by simp only [List.length_append]; omega)
    have joined := (returnRound u v).repeat_continue (fun again _ => again) step rfl more
    have sum : returnRoundFuel u v width bound + returnsFuel u v width k bound =
        returnsFuel u v width (k + 1) bound := by
      simp only [returnsFuel, Nat.add_mul, Nat.one_mul]
      omega
    rw [sum, List.append_assoc] at joined
    refine ⟨spare, ?_, ?_, joined⟩ <;> rw [Nat.mul_succ] <;> omega


private def successorBody (u v : Var) : AlphabetMachine 7 :=
  thenRun (thenRun resetIndex (writeSuccessorDescent u v)) (writeReturns u v)

/-- Write address successor and restore the zero address and the initial-label
numeral used by the next formula clause. -/
def writeSuccessor (u v : Var) : AlphabetMachine 7 :=
  thenRun (thenRun (successorBody u v) (fillAddress false)) restoreInitialIndex

def successorFuel (u v : Var) (width bound : Nat) : Nat :=
  ((((2 * (2 * bound + 3) + 1) + successorDescentFuel u v bound width) +
    returnsFuel u v width width bound) + (2 * width + 5)) + restoreFuel bound width

def successorReserve (width : Nat) : Nat := 2 * width + (2 * width) * width + 2 * (width + 8)

def successorGrowth (width : Nat) : Nat :=
  released (width + 8) + released width * width + released width

set_option maxHeartbeats 650000 in
theorem write_successor_run (u v : Var) (width gap bound : Nat) (out : Word) (tail : List (Cell 6))
    (room : successorReserve width ≤ gap)
    (number : width + 8 ≤ bound)
    (space : successorGrowth width + gap ≤ bound)
    (written : out.length + (successorCode u v (List.range' 0 width)).length ≤ bound) :
    ∃ spare, spare ≤ successorGrowth width + gap ∧ gap ≤ spare + successorReserve width ∧
      (writeSuccessor u v).runFrom (successorFuel u v width bound) (writeSuccessor u v).start
        (comparisonTape [] (addressDigits width 0) true tail (width + 8) gap out []) =
      some (true, comparisonTape [] (addressDigits width 0) true tail (width + 8) spare
        (out ++ successorCode u v (List.range' 0 width)) []) := by
  let digits := addressDigits width 0
  let left := addressField [] digits true tail
  let opened := out ++ descentCode u v (List.range' 0 width)
  let finished := out ++ successorCode u v (List.range' 0 width)
  let resetGap := released (width + 8) + gap
  have extent := written
  simp only [successorCode, List.length_append] at extent
  have count : digits.length = width := addressDigits_length _ _
  unfold successorReserve at room
  unfold successorGrowth at space
  have reset := reset_index_run left [] (width + 8) gap out
  have resetTime : resetFuel (width + 8) ≤ 2 * (2 * bound + 3) + 1 := by
    have n := EncodingBounds.encodeNat_length_le (width + 8)
    unfold resetFuel
    omega
  obtain ⟨afterDown, downUpper, downSpent, descend⟩ :=
    write_successor_descent_run u v digits out true tail resetGap bound
      (by rw [count]; omega) (by rw [count]; dsimp only [resetGap]; omega)
      (by dsimp only [resetGap]; omega) (by rw [count]; omega)
  rw [count] at downSpent descend
  have returnEq : returnBranches u v (List.range' 0 width) = remainingBranches u v width 0 := by
    simpa [returnBranches] using remaining_branches_eq u v width 0
  have markedEq : digits = returnAddress width 0 := by
    simp only [digits, addressDigits_zero, returnAddress, List.replicate_zero, List.append_nil]
  conv at descend => rhs; rw [markedEq]
  have begun := resetIndex.link_continue (writeSuccessorDescent u v) (fun _ => some (writeSuccessorDescent u v).start)
    (resetIndex.runFrom_le reset resetTime) rfl descend
  obtain ⟨afterUp, upUpper, upSpent, returned⟩ := returns_run u v width 0 width afterDown bound opened tail
    (by simp) (by omega) (by dsimp only [resetGap] at downSpent; omega)
    (by dsimp only [resetGap] at downUpper; omega)
    (by simp only [← returnEq, opened, List.length_append]; omega)
  have withReturns := (thenRun resetIndex (writeSuccessorDescent u v)).link_continue (writeReturns u v)
    (fun _ => some (writeReturns u v).start) begun rfl returned
  have finalWord : opened ++ remainingBranches u v width 0 = finished := by
    rw [← returnEq]
    simp only [opened, finished, successorCode, List.append_assoc]
  rw [finalWord] at withReturns
  have fill := run_fill_address false true (returnAddress 0 width) [] width afterUp finished tail []
  have filled : (fillAddress false).runFrom (2 * width + 5) (fillAddress false).start
      (comparisonTape (returnAddress 0 width) [] true tail width afterUp finished []) =
      some (true, comparisonTape [] digits true tail width afterUp finished []) := by
    simpa only [digits, returnAddress, List.replicate_zero, List.nil_append, List.length_replicate,
      List.length_nil, Nat.add_zero, addressDigits_zero] using fill
  have cleaned := (successorBody u v).link_continue (fillAddress false)
    (fun _ => some (fillAddress false).start) withReturns rfl filled
  obtain ⟨spare, restoredUpper, restoredSpent, restored⟩ := run_restore digits finished true tail [] width afterUp bound
    (by omega) (by rw [count]; omega)
    (by rw [count]; dsimp only [resetGap] at downSpent; omega)
  rw [count] at restoredSpent restored
  have all := (thenRun (successorBody u v) (fillAddress false)).link_continue restoreInitialIndex
    (fun _ => some restoreInitialIndex.start) cleaned rfl restored
  refine ⟨spare, ?_, ?_, all⟩
  · unfold successorGrowth
    dsimp only [resetGap] at downUpper
    omega
  · unfold successorReserve
    dsimp only [resetGap] at downSpent
    omega

private theorem returnsFuel_polynomial (u v : Var) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => returnsFuel u v (width n) (width n) (bound n)) := by
  let c := Complexity.HasPolyBound.const
  have reset := (((c 2).mul (((c 2).mul hb).add (c 3))).add (c 1))
  have sweep := (((c 2).mul hw).add (c 6))
  have branch := ((((reset.add (countAddressFuel_polynomial hb hw)).add
    (group_fuel_polynomial (stopGroup u v) hb)).add sweep).add (one_offset_polynomial hb)).add
    (equalitySuffixFuel_polynomial u v hb hw)
  exact (hw.add (c 1)).mul (sweep.add branch)

theorem successorFuel_polynomial (u v : Var) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => successorFuel u v (width n) (bound n)) := by
  let c := Complexity.HasPolyBound.const
  have reset := (((c 2).mul (((c 2).mul hb).add (c 3))).add (c 1))
  exact (((reset.add (successorDescentFuel_polynomial u v hb hw)).add
    (returnsFuel_polynomial u v hw hb)).add (((c 2).mul hw).add (c 5))).add
    (restoreFuel_polynomial hb hw)

theorem successorCode_addressTags (u v : Var) (width states symbols : Nat) :
    successorCode u v (List.range' 0 width) =
      encodeSyntax (Addresses.successor u v (addressTags width states symbols)) := by
  have enumerated : (addressTags width states symbols).map Fin.val = List.range' 0 width := by
    apply List.ext_getElem
    · simp [addressTags]
    · intro i h₁ h₂
      rw [List.getElem_map, List.getElem_range']
      simpa using FormulaInputCell.addressTags_numbered width states symbols i (by simpa using h₁)
  rw [← enumerated, successorCode_eq]

end FO2PO.Decoding.GuardedWord.FormulaSuccessor
