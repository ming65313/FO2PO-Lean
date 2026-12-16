import FO2PO.GuardedFormulaThresholdEquality

/-! Emit the returns of the threshold recursion in decreasing predicate
order and restore the original address and initial-label numeral. -/
namespace FO2PO.Decoding.GuardedWord.FormulaThresholdReturn

open FO2PO.Statements
open FO2PO.Guarded
open FO2PO.Guarded.Alternation
open FormulaComparison FormulaIndex FormulaOutput FormulaAddressNext FormulaInputCycle FormulaInitialClause
open FormulaStartHeader FormulaThresholdDescent FormulaThresholdCursor FormulaThresholdEquality

private abbrev thenRun (a b : AlphabetMachine 7) := a.link b (fun _ => some b.start)

private def returnHead : Word := Operator.neg.source ++ Operator.and.source

def returnBranchCode (v : Var) (index : Nat) (suffix : Word) (fits : Bool) : Word :=
  (returnHead ++ atomCode v index) ++ comparisonBits v (index + 1) (suffix.map Bool.not) fits

private def flagReturn (v : Var) (index : Nat) (suffix : Word) (fits b : Bool) : Word :=
  if b then returnBranchCode v index suffix fits else []

def returningCode (v : Var) (fits : Bool) (suffix : Word) : Nat → Word → Word
  | _, [] => []
  | index, b :: bs => returningCode v fits suffix (index + 1) bs ++ flagReturn v index (bs ++ suffix) fits b

theorem returningCode_snoc (v : Var) (fits b : Bool) (pending suffix : Word) (index : Nat) :
    returningCode v fits suffix index (pending ++ [b]) =
      flagReturn v (index + pending.length) suffix fits b ++ returningCode v fits (b :: suffix) index pending := by
  induction pending generalizing index with
  | nil => simp [returningCode]
  | cons a rest ih =>
    simp only [List.cons_append, returningCode, ih, List.length_cons, List.append_assoc, List.nil_append]
    rw [show index + 1 + rest.length = index + (rest.length + 1) from by omega]

private theorem ceiling_remainder_true (digits : Word) : (ceilingBits true digits).2 = digits.map Bool.not := by
  induction digits with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [ceilingBits, ih]

private theorem map_not_twice (digits : Word) : (digits.map Bool.not).map Bool.not = digits := by
  induction digits with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [ih]

theorem thresholdParts_returning (v : Var) (ps : List (Fin n)) (index target : Nat) (carry : Bool)
    (numbered : ∀ j (h : j < ps.length), (ps[j]'h).val = index + j) :
    let digits := addressDigits ps.length target
    let flags := (ceilingBits carry digits).2
    (thresholdParts v ps (target + carry.toNat)).2 =
      returningCode v (decide (highAddress ps.length target = 0)) [] index flags := by
  induction ps generalizing index target carry with
  | nil =>
    simp only [List.length_nil, addressDigits, ceilingBits, thresholdParts, returningCode]
  | cons p ps ih =>
    let b := decide (target % 2 = 1)
    let odd := b != carry
    let next := carry || b
    let flags := (ceilingBits next (addressDigits ps.length (target / 2))).2
    let fits := decide (highAddress ps.length (target / 2) = 0)
    have test : decide ((target + carry.toNat) % 2 = 1) = odd := (ceiling_parity target carry).1
    have quotient : (target + carry.toNat) / 2 + (decide ((target + carry.toNat) % 2 = 1)).toNat =
        target / 2 + next.toNat := (ceiling_parity target carry).2
    have first : p.val = index := by
      have val := numbered 0 (by simp)
      change p.val = index + 0 at val
      exact val
    have later : ∀ j (h : j < ps.length), (ps[j]'h).val = (index + 1) + j := by
      intro j h
      have val := numbered (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at val
      rw [val]
      omega
    have recur := ih (index + 1) (target / 2) next later
    change (thresholdParts v ps (target / 2 + next.toNat)).2 = returningCode v fits [] (index + 1) flags at recur
    change (thresholdParts v (p :: ps) (target + carry.toNat)).2 =
      returningCode v fits [] index (odd :: flags)
    rw [thresholdParts, quotient, test]
    simp only [returningCode, List.append_nil]
    by_cases active : odd = true
    · have oddCarry : ∀ a c : Bool, (a != c) = true → (c || a) = true := by decide
      have nextTrue : next = true := oddCarry b carry active
      have floor : (target + carry.toNat) / 2 = target / 2 := odd_branch_floor target carry active
      have original : flags.map Bool.not = addressDigits ps.length (target / 2) := by
        simp only [flags, nextTrue, ceiling_remainder_true, map_not_twice]
      have equality := comparisonBits_eq v ps (index + 1) (target / 2) later
      simp only [active, ite_true, flagReturn, returnBranchCode, floor, recur, original, fits, equality,
        thresholdReturn, first, returnHead, List.append_assoc]
    · have inactive : odd = false := Bool.eq_false_iff.mpr active
      simp only [inactive, Bool.false_eq_true, ite_false, flagReturn, List.append_nil, recur]

private def locateIndex : AlphabetMachine 7 := thenRun resetIndex countAddress
private def writeHead (v : Var) : AlphabetMachine 7 := thenRun (appendCode returnHead) (writeAtom v)
private def beginBranch (v : Var) : AlphabetMachine 7 := thenRun locateIndex (writeHead v)
private def toEquality (v : Var) : AlphabetMachine 7 := thenRun (beginBranch v) (offsetIndex 1)
private def appendEquality (v : Var) : AlphabetMachine 7 := thenRun (toEquality v) (writeThresholdEquality v)
private def oddBranch (v : Var) : AlphabetMachine 7 := thenRun (appendEquality v) unmarkBoundary

private def resetBudget (bound : Nat) : Nat := 2 * (2 * bound + 3) + 1

private def oddFuel (v : Var) (width bound : Nat) : Nat :=
  ((((resetBudget bound + countAddressFuel bound width) + (literalBudget bound returnHead + atomBudget bound v)) +
    offsetFuel 1 bound) + comparisonFuel bound width) + (2 * width + 7)

private def returnStepFuel (v : Var) (width bound : Nat) : Nat := 2 * width + 9 + oddFuel v width bound

def oddGrowth (width : Nat) : Nat := 2 * (width + 8)

private theorem release_le (width index : Nat) (hi : index ≤ width + 8) : released index ≤ oddGrowth width := by
  have len := EncodingBounds.encodeNat_length_le index
  unfold released oddGrowth
  omega

set_option maxHeartbeats 550000 in
private theorem odd_branch_run (v : Var) (pending suffix out : Word) (fits : Bool) (tail : List (Cell 6))
    (width index gap bound : Nat) (size : pending.length + 1 + suffix.length = width)
    (number : width + 8 ≤ bound) (hi : index ≤ width + 8) (room : 2 * width ≤ gap)
    (space : gap + oddGrowth width ≤ bound)
    (written : out.length + (returnBranchCode v pending.length suffix fits).length ≤ bound) :
    ∃ spare, spare ≤ gap + oddGrowth width ∧ gap ≤ spare + 2 * width ∧
      (oddBranch v).runFrom (oddFuel v width bound) (oddBranch v).start
        (comparisonTape [] pending false (suffixField suffix fits tail) index gap out []) =
      some (true, comparisonTape pending (true :: suffix) fits tail width spare
        (out ++ returnBranchCode v pending.length suffix fits) []) := by
  let before := suffixField suffix fits tail
  let left := addressField [] pending false before
  let resetGap := released index + gap
  let branchLeft := boundaryField pending [] suffix fits tail
  let k := pending.length
  let withHead := out ++ (returnHead ++ atomCode v k)
  have reset := reset_index_run left [] index gap out
  have resetTime : resetFuel index ≤ resetBudget bound := by
    have len := EncodingBounds.encodeNat_length_le index
    unfold resetFuel resetBudget
    omega
  obtain ⟨afterCount, countLe, countSpent, counted⟩ := run_count_address false [] pending out before [] 0 resetGap bound
    (by simp; omega) (by simp; omega) (by dsimp only [resetGap]; omega)
  simp only [List.nil_append, Nat.zero_add] at counted
  have nextTime : countAddressFuel bound k ≤ countAddressFuel bound width := by
    unfold countAddressFuel
    exact Nat.mul_le_mul_right _ (by dsimp only [k]; omega)
  have reached := resetIndex.link_continue countAddress (fun _ => some countAddress.start)
    (resetIndex.runFrom_le reset resetTime) rfl (countAddress.runFrom_le counted nextTime)
  have boundary : addressField pending [] false before = branchLeft := by
    simp only [before, branchLeft, addressField, boundaryField, suffixField, List.map_nil, List.append_nil, List.nil_append]
    rfl
  have extent := written
  simp only [returnBranchCode, List.length_append] at extent
  have r := release_le width index hi
  have atMost : afterCount ≤ bound := by dsimp only [resetGap] at countLe; omega
  have openRun := write_code_bounded branchLeft k afterCount bound out returnHead (by dsimp only [k]; omega) atMost (by omega)
  have head := write_atom_bounded v branchLeft k afterCount bound (out ++ returnHead)
    (by dsimp only [k]; omega) atMost (by simp only [List.length_append]; omega)
  have headRun := (appendCode returnHead).link_continue (writeAtom v) (fun _ => some (writeAtom v).start)
    openRun rfl head
  simp only [List.append_assoc] at headRun
  have headed := locateIndex.link_continue (writeHead v) (fun _ => some (writeHead v).start) reached rfl
    (show (writeHead v).runFrom _ _ (indexTape (addressField pending [] false before) k afterCount out []) =
      some (true, indexTape branchLeft k afterCount withHead []) by rw [boundary]; exact headRun)
  obtain ⟨beforeEq, advLe, advSpent, advanced⟩ := offset_index_run branchLeft [] withHead 1 k afterCount bound
    (by dsimp only [resetGap] at countSpent; omega) (by dsimp only [k]; omega)
  have shifted := (beginBranch v).link_continue (offsetIndex 1) (fun _ => some (offsetIndex 1).start) headed rfl advanced
  obtain ⟨spare, eqLe, eqSpent, printed⟩ := write_threshold_equality_run v fits pending [] suffix withHead tail
    (k + 1) beforeEq bound (by simp; omega) (by dsimp only [k]; omega) (by omega)
    (by dsimp only [resetGap, k] at countSpent ⊢; omega)
    (by simp only [withHead, List.length_append, k, Nat.add_assoc]; omega)
  simp only [List.nil_append] at printed
  have equalityTime : comparisonFuel bound suffix.length ≤ comparisonFuel bound width := by
    unfold comparisonFuel
    exact Nat.mul_le_mul_right _ (by omega)
  have equality := (toEquality v).link_continue (writeThresholdEquality v) (fun _ => some (writeThresholdEquality v).start)
    shifted rfl ((writeThresholdEquality v).runFrom_le printed equalityTime)
  have indexEq : k + 1 + suffix.length = width := size
  have outEq : withHead ++ comparisonBits v (k + 1) (suffix.map Bool.not) fits =
      out ++ returnBranchCode v pending.length suffix fits := by
    simp only [withHead, returnBranchCode, k, List.append_assoc]
  rw [indexEq, outEq] at equality
  have clear := unmark_boundary_run pending suffix fits tail width spare (out ++ returnBranchCode v pending.length suffix fits)
  have unmarkTime : unmarkBoundaryFuel pending.length suffix.length ≤ 2 * width + 7 := by
    unfold unmarkBoundaryFuel
    omega
  have result := (appendEquality v).link_continue unmarkBoundary (fun _ => some unmarkBoundary.start)
    equality rfl (unmarkBoundary.runFrom_le clear unmarkTime)
  exact ⟨spare, by dsimp only [resetGap] at countLe; omega, by dsimp only [resetGap] at countSpent; omega, result⟩

def writeThresholdReturns (v : Var) : AlphabetMachine 7 :=
  (returnRound (oddBranch v)).repeatWhen (fun more _ => more)

private def returnsFuel (v : Var) (width count bound : Nat) : Nat :=
  (count + 1) * returnStepFuel v width bound

private theorem snoc_induction {P : Word → Prop} (base : P [])
    (step : ∀ xs b, P xs → P (xs ++ [b])) (xs : Word) : P xs := by
  have rev (ys : Word) : P ys.reverse := by
    induction ys with
    | nil => exact base
    | cons a more ih => rw [List.reverse_cons]; exact step more.reverse a ih
  simpa only [List.reverse_reverse] using rev xs.reverse

private theorem threshold_returns_run (v : Var) (pending suffix out : Word) (fits : Bool) (tail : List (Cell 6))
    (width index gap bound : Nat) (size : pending.length + suffix.length = width)
    (number : width + 8 ≤ bound) (hi : index ≤ width + 8)
    (room : (2 * width) * pending.length ≤ gap)
    (space : gap + oddGrowth width * pending.length ≤ bound)
    (written : out.length + (returningCode v fits suffix 0 pending).length ≤ bound) :
    ∃ last spare, last ≤ width + 8 ∧ spare ≤ gap + oddGrowth width * pending.length ∧
      gap ≤ spare + (2 * width) * pending.length ∧
      (writeThresholdReturns v).runFrom (returnsFuel v width pending.length bound) (writeThresholdReturns v).start
        (comparisonTape pending suffix fits tail index gap out []) =
      some (false, comparisonTape [] (pending ++ suffix) fits tail last spare
        (out ++ returningCode v fits suffix 0 pending) []) := by
  have start : (writeThresholdReturns v).start = (returnRound (oddBranch v)).start := rfl
  induction pending using snoc_induction generalizing suffix index gap out with
  | base =>
    have step := return_round_end (oddBranch v) suffix fits tail index gap out
    have time : 6 ≤ returnStepFuel v width bound := by unfold returnStepFuel; omega
    have stop := (returnRound (oddBranch v)).repeat_stop (fun more _ => more)
      ((returnRound (oddBranch v)).runFrom_le step time) rfl
    refine ⟨index, gap, hi, by simp, by simp, ?_⟩
    rw [start]
    simpa only [writeThresholdReturns, returnsFuel, List.length_nil, Nat.zero_add, Nat.one_mul,
      List.nil_append, returningCode, List.append_nil] using stop
  | step pending b ih =>
    have count : (pending ++ [b]).length = pending.length + 1 := by simp
    have remaining : pending.length + (b :: suffix).length = width := by
      simp only [count, List.length_cons] at size ⊢
      omega
    rw [count, Nat.mul_succ] at room space
    have extent := written
    rw [returningCode_snoc, Nat.zero_add, List.length_append] at extent
    obtain ⟨next, middle, nextIndex, less, spent, step⟩ :
        ∃ next middle, next ≤ width + 8 ∧ middle ≤ gap + oddGrowth width ∧ gap ≤ middle + 2 * width ∧
          (returnRound (oddBranch v)).runFrom (returnStepFuel v width bound) (returnRound (oddBranch v)).start
            (comparisonTape (pending ++ [b]) suffix fits tail index gap out []) =
          some (true, comparisonTape pending (b :: suffix) fits tail next middle
            (out ++ flagReturn v pending.length suffix fits b) []) := by
      cases b with
      | false =>
        have ran := return_round_even (oddBranch v) pending suffix fits tail index gap out
        have time : 2 * pending.length + 9 ≤ returnStepFuel v width bound := by
          simp only [count] at size
          unfold returnStepFuel
          omega
        refine ⟨index, gap, hi, by omega, by omega, ?_⟩
        simpa only [flagReturn, Bool.false_eq_true, ite_false, List.append_nil] using
          (returnRound (oddBranch v)).runFrom_le ran time
      | true =>
        obtain ⟨spare, upper, used, ran⟩ := odd_branch_run v pending suffix out fits tail width index gap bound
          (by simpa only [count] using size) number hi (by omega) (by omega) (by simp [flagReturn] at extent; omega)
        have step := return_round_odd (oddBranch v) pending suffix fits tail index gap (oddFuel v width bound) out ran
        have time : 2 * pending.length + 9 + oddFuel v width bound ≤ returnStepFuel v width bound := by
          simp only [count] at size
          unfold returnStepFuel
          omega
        exact ⟨width, spare, by omega, upper, used, (returnRound (oddBranch v)).runFrom_le step time⟩
    obtain ⟨last, spare, finalIndex, upper, used, rest⟩ :=
      ih (b :: suffix) (out ++ flagReturn v pending.length suffix fits b) next middle remaining nextIndex
        (by omega) (by omega) (by simp only [List.length_append]; omega)
    have all := (returnRound (oddBranch v)).repeat_continue (fun more _ => more) step rfl rest
    have time : returnStepFuel v width bound + returnsFuel v width pending.length bound =
        returnsFuel v width (pending ++ [b]).length bound := by
      simp only [returnsFuel, count, Nat.add_mul, Nat.one_mul]
      omega
    rw [time, List.append_assoc] at all
    refine ⟨last, spare, finalIndex, ?_, ?_, ?_⟩
    · rw [count, Nat.mul_succ]; omega
    · rw [count, Nat.mul_succ]; omega
    · rw [start, returningCode_snoc, Nat.zero_add, List.append_assoc, List.singleton_append]
      exact all


private def throughOriginalAddress (v : Var) : AlphabetMachine 7 :=
  thenRun (writeThresholdReturns v) writeCeilingBits

def writeThresholdReturn (v : Var) : AlphabetMachine 7 :=
  thenRun (throughOriginalAddress v) restoreInitialIndex

def thresholdReturnReserve (width : Nat) : Nat := (2 * width) * width + 2 * (width + 8)

def thresholdReturnGrowth (width : Nat) : Nat := oddGrowth width * (width + 1)

def thresholdReturnFuel (v : Var) (width bound : Nat) : Nat :=
  (returnsFuel v width width bound + (2 * width + 5)) + restoreFuel bound width

theorem write_threshold_return_run (v : Var) (digits out : Word) (fits : Bool) (tail : List (Cell 6))
    (gap bound : Nat) (number : digits.length + 8 ≤ bound)
    (room : thresholdReturnReserve digits.length ≤ gap)
    (space : gap + thresholdReturnGrowth digits.length ≤ bound)
    (written : out.length + (returningCode v fits [] 0 (ceilingBits false digits).2).length ≤ bound) :
    ∃ spare, spare ≤ gap + thresholdReturnGrowth digits.length ∧ gap ≤ spare + thresholdReturnReserve digits.length ∧
      (writeThresholdReturn v).runFrom (thresholdReturnFuel v digits.length bound) (writeThresholdReturn v).start
        (comparisonTape (ceilingBits false digits).2 [] fits tail (digits.length + 8) gap out []) =
      some (true, comparisonTape [] digits fits tail (digits.length + 8) spare
        (out ++ returningCode v fits [] 0 (ceilingBits false digits).2) []) := by
  let flags := (ceilingBits false digits).2
  let width := digits.length
  let full := out ++ returningCode v fits [] 0 flags
  have size : flags.length = width := ceilingBits_length _ _
  change (2 * width) * width + 2 * (width + 8) ≤ gap at room
  change gap + oddGrowth width * (width + 1) ≤ bound at space
  rw [Nat.mul_add, Nat.mul_one] at space
  obtain ⟨last, middle, lastLe, upper, used, returned⟩ := threshold_returns_run v flags [] out fits tail
    width (width + 8) gap bound (by simp [size]) number (Nat.le_refl _)
      (by rw [size]; omega) (by rw [size]; omega) written
  simp only [size, List.append_nil] at returned upper used
  have original := write_ceiling_bits_run flags full fits tail [] last middle
  rw [size, show (ceilingBits false flags).2 = digits from ceilingBits_involutive false digits] at original
  have cleared := (writeThresholdReturns v).link_continue writeCeilingBits (fun _ => some writeCeilingBits.start)
    returned rfl original
  obtain ⟨spare, smaller, consumed, reset⟩ := run_restore digits full fits tail [] last middle bound
    (by omega) number (by change 2 * (width + 8) ≤ middle; omega)
  have releaseBound := release_le width last lastLe
  have ran := (throughOriginalAddress v).link_continue restoreInitialIndex (fun _ => some restoreInitialIndex.start)
    cleared rfl reset
  refine ⟨spare, ?_, ?_, ran⟩
  · change spare ≤ gap + thresholdReturnGrowth width
    simp only [thresholdReturnGrowth, Nat.mul_add, Nat.mul_one]
    omega
  · change gap ≤ spare + thresholdReturnReserve width
    unfold thresholdReturnReserve
    omega

theorem thresholdReturnFuel_polynomial (v : Var) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => thresholdReturnFuel v (width n) (bound n)) := by
  let c := Complexity.HasPolyBound.const
  have reset : Complexity.HasPolyBound (fun n => resetBudget (bound n)) :=
    ((c 2).mul (((c 2).mul hb).add (c 3))).add (c 1)
  have odd := (((((reset.add (countAddressFuel_polynomial hb hw)).add
    ((literalBudget_polynomial returnHead hb).add (atomBudget_polynomial v hb))).add
    (offsetFuel_polynomial 1 hb)).add (comparisonFuel_polynomial hb hw)).add (((c 2).mul hw).add (c 7)))
  have visit : Complexity.HasPolyBound (fun n => returnStepFuel v (width n) (bound n)) :=
    ((((c 2).mul hw).add (c 9)).add odd)
  exact ((((hw.add (c 1)).mul visit).add (((c 2).mul hw).add (c 5)))).add (restoreFuel_polynomial hb hw)

end FO2PO.Decoding.GuardedWord.FormulaThresholdReturn
