import FO2PO.GuardedFormulaReserveTally
import FO2PO.GuardedFormulaFixedPrefix

/-! Reserve space on the empty formula workspace. Each address or input bit
causes one traversal of the retained unary width tally. -/
namespace FO2PO.Decoding.GuardedWord.FormulaReserveSetup

open FO2PO.Statements
open FO2PO.Guarded.Alternation
open FormulaComparison FormulaAddressNext FormulaIndex FormulaInputStream FormulaInputReverse
open FormulaInputCycle FormulaStartTape FormulaReserveTally FormulaFixedPrefix
open FormulaInitialClause FormulaSuccessor

private abbrev thenRun (a b : AlphabetMachine 7) := a.link b (fun _ => some b.start)
private abbrev C := Cell 7
private abbrev widen := AlphabetTape.liftCell (show 6 ≤ 7 by decide)
private abbrev bit := AlphabetTape.binaryCell 5
private def tagged (b : Bool) : C := if b then 6 else 5
private def field (done todo : Word) : List C := done.map tagged ++ todo.map bit
private def tallyTail (width : Nat) (tail : List (Cell 6)) := List.replicate width 1 ++ 3 :: tail

private theorem field_valid (done todo : Word) : admissible (field done todo) := by
  intro a h
  rcases List.mem_append.mp h with m | m
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp m
    cases b <;> decide
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp m
    cases b <;> decide

private theorem field_length (done todo : Word) : (field done todo).length = done.length + todo.length := by
  simp [field]

private theorem workspace_view (addrDone addrTodo inputDone inputTodo : Word) (width index gap : Nat)
    (tail : List (Cell 6)) :
    comparisonTape addrDone addrTodo true (inputField inputDone inputTodo (tallyTail width tail)) index gap [] [] =
      blankWorkspace (tallyLayout (field addrDone addrTodo) (field inputDone inputTodo) 0 width (tail.map widen))
        index gap := by
  have markEq : widen ∘ (fun b : Bool => (if b then 6 else 5 : Cell 6)) = tagged := by
    funext b
    cases b <;> rfl
  have bitEq : widen ∘ AlphabetTape.binaryCell 4 = bit := by
    funext b
    cases b <;> rfl
  have expanded (done todo : Word) (rest : List (Cell 6)) :
      (addressField done todo true rest).map widen = field done todo ++ 4 :: rest.map widen := by
    change ((done.map (fun b : Bool => (if b then 6 else 5 : Cell 6))) ++ todo.map
      (AlphabetTape.binaryCell 4) ++ 4 :: rest).map widen = _
    simp only [List.map_append, List.map_map, List.map_cons, markEq, bitEq, field]
    rfl
  have inputEq : inputField inputDone inputTodo (tallyTail width tail) =
      addressField inputDone inputTodo true (tallyTail width tail) := rfl
  unfold comparisonTape
  rw [indexTape_eq, expanded, inputEq, expanded]
  simp only [blankWorkspace, tallyLayout_unmarked, tallyTail, List.map_append, List.map_cons,
    List.map_replicate, List.map_nil, List.append_nil]
  rfl

def reserveStride (constant width : Nat) : Nat := width * 4 + constant

private def allocateCell (constant : Nat) : AlphabetMachine 7 :=
  thenRun (growFromTally 4) (extendGapBy constant)

private def allocateCellFuel (constant index fieldBound width gapBound : Nat) : Nat :=
  growFromTallyFuel 4 index fieldBound width gapBound + (1 + constant * extendGapFuel index gapBound)

private theorem allocate_cell_run (constant width index gap fieldBound gapBound : Nat)
    (ad atodo md more : Word) (tail : List (Cell 6))
    (size : ad.length + atodo.length + (md.length + more.length) + width ≤ fieldBound)
    (space : gap + reserveStride constant width ≤ gapBound) :
    (allocateCell constant).runFrom (allocateCellFuel constant index fieldBound width gapBound)
      (allocateCell constant).start
      (comparisonTape ad atodo true (inputField md more (tallyTail width tail)) index gap [] []) =
    some (true, comparisonTape ad atodo true (inputField md more (tallyTail width tail)) index
      (gap + reserveStride constant width) [] []) := by
  let left := tallyLayout (field ad atodo) (field md more) 0 width (tail.map widen)
  have grow := grow_from_tally_run 4 index fieldBound width gap gapBound
    (field ad atodo) (field md more) (tail.map widen) (field_valid ad atodo) (field_valid md more)
    (by simpa only [field_length] using size) (by unfold reserveStride at space; omega)
  have constantRun := extend_gap_by_span_run constant index (gap + width * 4) gapBound left
    (by unfold reserveStride at space; omega)
  have linked := (growFromTally 4).link_continue (extendGapBy constant)
    (fun _ => some (extendGapBy constant).start) grow rfl constantRun
  rw [workspace_view, workspace_view]
  have count : gap + width * 4 + constant = gap + reserveStride constant width := by
    unfold reserveStride
    omega
  rw [count] at linked
  exact linked

private def repeatVisit (visit : AlphabetMachine 7) : AlphabetMachine 7 :=
  visit.repeatWhen (fun more _ => more)

/-- A visit marks one digit and reserves one stride. This proof is shared
by the address field and the input field. -/
private theorem repeat_visit_run (visit : AlphabetMachine 7) (tape : Word → Word → Nat → AlphabetTape 7)
    (stride fieldBound gapBound stepFuel : Nat)
    (bitStep : ∀ (done todo : Word) (b : Bool) (gap : Nat), done.length + (b :: todo).length ≤ fieldBound →
      gap + stride ≤ gapBound →
      visit.runFrom stepFuel visit.start (tape done (b :: todo) gap) = some (true, tape (done ++ [b]) todo (gap + stride)))
    (endStep : ∀ (done : Word) (gap : Nat), done.length ≤ fieldBound →
      visit.runFrom stepFuel visit.start (tape done [] gap) = some (false, tape done [] gap))
    (done todo : Word) (gap : Nat) (size : done.length + todo.length ≤ fieldBound)
    (room : gap + todo.length * stride ≤ gapBound) :
    (repeatVisit visit).runFrom ((todo.length + 1) * stepFuel) (repeatVisit visit).start (tape done todo gap) =
      some (false, tape (done ++ todo) [] (gap + todo.length * stride)) := by
  induction todo generalizing done gap with
  | nil =>
    have ran := visit.repeat_stop (fun more _ => more) (endStep done gap (by simpa using size)) rfl
    simpa only [repeatVisit, AlphabetMachine.repeatWhen, List.length_nil, List.append_nil, Nat.zero_add, Nat.zero_mul,
      Nat.add_zero, Nat.one_mul] using ran
  | cons b todo ih =>
    have count : (b :: todo).length * stride = todo.length * stride + stride := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [count] at room
    have size' : (done ++ [b]).length + todo.length ≤ fieldBound := by
      simp only [List.length_cons, List.length_append, List.length_nil] at size ⊢
      omega
    have together := visit.repeat_continue (fun more _ => more) (bitStep done todo b gap size (by omega))
      rfl (ih (done ++ [b]) (gap + stride) size' (by omega))
    have time : stepFuel + (todo.length + 1) * stepFuel = ((b :: todo).length + 1) * stepFuel := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    have space : gap + stride + todo.length * stride = gap + (b :: todo).length * stride := by rw [count]; omega
    rw [time, space, List.append_assoc] at together
    exact together

private def addressVisit (constant : Nat) : AlphabetMachine 7 := visitAddress (allocateCell constant)
private def addressGrow (constant : Nat) : AlphabetMachine 7 := repeatVisit (addressVisit constant)
private def addressStepFuel (constant width length bound : Nat) : Nat :=
  2 * width + 6 + allocateCellFuel constant (width + 8) (2 * width + length) width bound

private theorem address_grow_run (constant width gap bound : Nat) (digits input : Word) (tail : List (Cell 6))
    (count : digits.length = width) (room : gap + width * reserveStride constant width ≤ bound) :
    (addressGrow constant).runFrom ((width + 1) * addressStepFuel constant width input.length bound)
      (addressGrow constant).start
      (comparisonTape [] digits true (inputField [] input (tallyTail width tail)) (width + 8) gap [] []) =
    some (false, comparisonTape digits [] true (inputField [] input (tallyTail width tail))
      (width + 8) (gap + width * reserveStride constant width) [] []) := by
  let tape := fun done todo g => comparisonTape done todo true (inputField [] input (tallyTail width tail))
    (width + 8) g [] []
  have bitStep (done todo : Word) (b : Bool) (g : Nat) (size : done.length + (b :: todo).length ≤ width)
      (space : g + reserveStride constant width ≤ bound) :
      (addressVisit constant).runFrom (addressStepFuel constant width input.length bound) (addressVisit constant).start
        (tape done (b :: todo) g) = some (true, tape (done ++ [b]) todo (g + reserveStride constant width)) := by
    have visited := allocate_cell_run constant width (width + 8) g (2 * width + input.length) bound
      (done ++ [b]) todo [] input tail (by simp at size ⊢; omega) space
    have step := visit_address_bit (allocateCell constant) b true done todo []
      (inputField [] input (tallyTail width tail)) [] (width + 8) g
      (allocateCellFuel constant (width + 8) (2 * width + input.length) width bound) visited
    exact (addressVisit constant).runFrom_le step (by unfold addressStepFuel; omega)
  have endStep (done : Word) (g : Nat) (size : done.length ≤ width) :
      (addressVisit constant).runFrom (addressStepFuel constant width input.length bound) (addressVisit constant).start
        (tape done [] g) = some (false, tape done [] g) := by
    have ran := visit_address_end (allocateCell constant) true done [] (inputField [] input (tallyTail width tail))
      [] (width + 8) g
    exact (addressVisit constant).runFrom_le ran (by unfold addressStepFuel; omega)
  have all := repeat_visit_run (addressVisit constant) tape (reserveStride constant width) width bound
    (addressStepFuel constant width input.length bound) bitStep endStep [] digits gap (by simp [count]) (by rwa [count])
  simpa only [count, List.nil_append, tape, addressGrow] using all

private def inputVisit (constant : Nat) : AlphabetMachine 7 := visitInput (allocateCell constant)
private def inputGrow (constant : Nat) : AlphabetMachine 7 := repeatVisit (inputVisit constant)
private def inputStepFuel (constant width length bound : Nat) : Nat :=
  2 * (width + length) + 8 + allocateCellFuel constant (width + 8) (2 * width + length) width bound

private theorem input_grow_run (constant width gap bound : Nat) (input : Word) (tail : List (Cell 6))
    (room : gap + input.length * reserveStride constant width ≤ bound) :
    (inputGrow constant).runFrom ((input.length + 1) * inputStepFuel constant width input.length bound)
      (inputGrow constant).start
      (inputTape width 0 [] input (tallyTail width tail) gap [] []) =
    some (false, inputTape width 0 input [] (tallyTail width tail)
      (gap + input.length * reserveStride constant width) [] []) := by
  let tape := fun done todo g => inputTape width 0 done todo (tallyTail width tail) g [] []
  have bitStep (done todo : Word) (b : Bool) (g : Nat) (size : done.length + (b :: todo).length ≤ input.length)
      (space : g + reserveStride constant width ≤ bound) :
      (inputVisit constant).runFrom (inputStepFuel constant width input.length bound) (inputVisit constant).start
        (tape done (b :: todo) g) = some (true, tape (done ++ [b]) todo (g + reserveStride constant width)) := by
    have visited := allocate_cell_run constant width (width + 8) g (2 * width + input.length) bound
      [] (addressDigits width 0) (done ++ [b]) todo tail (by simp at size ⊢; omega) space
    have atInput : (allocateCell constant).runFrom
        (allocateCellFuel constant (width + 8) (2 * width + input.length) width bound)
        (allocateCell constant).start (tape (done ++ [b]) todo g) =
        some (true, tape (done ++ [b]) todo (g + reserveStride constant width)) := by
      simpa only [tape, inputTape, highAddress_zero, decide_true] using visited
    have step := visit_input_bit (allocateCell constant) width 0 g
      (allocateCellFuel constant (width + 8) (2 * width + input.length) width bound)
      b done todo [] (tallyTail width tail) [] atInput
    exact (inputVisit constant).runFrom_le step (by unfold inputStepFuel; omega)
  have endStep (done : Word) (g : Nat) (size : done.length ≤ input.length) :
      (inputVisit constant).runFrom (inputStepFuel constant width input.length bound) (inputVisit constant).start
        (tape done [] g) = some (false, tape done [] g) := by
    have ran := visit_input_end (allocateCell constant) width 0 g done [] (tallyTail width tail) []
    exact (inputVisit constant).runFrom_le ran (by unfold inputStepFuel; omega)
  have all := repeat_visit_run (inputVisit constant) tape (reserveStride constant width) input.length bound
    (inputStepFuel constant width input.length bound) bitStep endStep [] input gap (by simp) room
  simpa only [List.nil_append, tape, inputGrow] using all


def reserveExtra (constant width length : Nat) : Nat :=
  constant + (width + length) * reserveStride constant width

private def throughAddressGrow (constant : Nat) : AlphabetMachine 7 :=
  thenRun (extendGapBy constant) (addressGrow constant)

private def restoreAddressAfterGrowth (constant : Nat) : AlphabetMachine 7 :=
  thenRun (throughAddressGrow constant) unmarkAddress

private def throughInputGrow (constant : Nat) : AlphabetMachine 7 :=
  thenRun (restoreAddressAfterGrowth constant) (inputGrow constant)

def allocateReserve (constant : Nat) : AlphabetMachine 7 :=
  thenRun (throughInputGrow constant) unmarkInput

def allocateReserveFuel (constant width length bound : Nat) : Nat :=
  ((((1 + constant * extendGapFuel (width + 8) bound) +
    (width + 1) * addressStepFuel constant width length bound) + (2 * width + 5)) +
    (length + 1) * inputStepFuel constant width length bound) + (2 * (width + length) + 7)

set_option maxHeartbeats 450000 in
theorem allocate_reserve_run (constant width gap bound : Nat) (input : Word) (tail : List (Cell 6))
    (room : gap + reserveExtra constant width input.length ≤ bound) :
    (allocateReserve constant).runFrom (allocateReserveFuel constant width input.length bound)
      (allocateReserve constant).start (inputTape width 0 [] input (tallyTail width tail) gap [] []) =
    some (true, inputTape width 0 [] input (tallyTail width tail)
      (gap + reserveExtra constant width input.length) [] []) := by
  let index := width + 8
  let digits := addressDigits width 0
  let left := addressField [] digits true (inputField [] input (tallyTail width tail))
  let step := reserveStride constant width
  let afterAddress := gap + constant + width * step
  have extent : gap + constant + width * step + input.length * step = gap + reserveExtra constant width input.length := by
    simp only [reserveExtra, step, Nat.add_mul]
    omega
  rw [← extent] at room
  have fixed := extend_gap_by_run constant index gap bound left (by omega)
  have count := addressDigits_length width 0
  have markAddr := address_grow_run constant width (gap + constant) bound digits input tail count
    (by change gap + constant + width * step ≤ bound; omega)
  have grewAddr := (extendGapBy constant).link_continue (addressGrow constant) (fun _ => some (addressGrow constant).start)
    fixed rfl markAddr
  have unmarked := run_unmark_address digits true index afterAddress []
    (inputField [] input (tallyTail width tail)) []
  rw [count] at unmarked
  have addr := (throughAddressGrow constant).link_continue unmarkAddress (fun _ => some unmarkAddress.start)
    grewAddr rfl unmarked
  have next := input_grow_run constant width afterAddress bound input tail
    (by change afterAddress + input.length * step ≤ bound; unfold afterAddress; exact room)
  have beforeInput : inputTape width 0 [] input (tallyTail width tail) afterAddress [] [] =
      comparisonTape [] digits true (inputField [] input (tallyTail width tail)) index afterAddress [] [] := by
    simp only [inputTape, digits, index, highAddress_zero, decide_true]
  rw [beforeInput] at next
  have withInput := (restoreAddressAfterGrowth constant).link_continue (inputGrow constant)
    (fun _ => some (inputGrow constant).start) addr rfl next
  have cleaned := unmark_input_run width 0 (afterAddress + input.length * step) input [] (tallyTail width tail) []
  have all := (throughInputGrow constant).link_continue unmarkInput (fun _ => some unmarkInput.start)
    withInput rfl cleaned
  rw [← extent]
  simp only [inputTape, highAddress_zero, decide_true] at all ⊢
  exact all

theorem allocate_reserve_from_numeral (constant width gap bound : Nat) (input : Word)
    (room : gap + reserveExtra constant width input.length ≤ bound) :
    (allocateReserve constant).runFrom (allocateReserveFuel constant width input.length bound)
      (allocateReserve constant).start (emptyOutputTape width input gap) =
    some (true, emptyOutputTape width input (gap + reserveExtra constant width input.length)) :=
  allocate_reserve_run constant width gap bound input
    (4 :: 1 :: 3 :: 4 :: (input.reverse.map (AlphabetTape.binaryCell 4) ++ [4, 1, 1, 1, 3, 4, 1, 1, 1, 3]))
    room

def reserveConstant (P : Program states symbols) : Nat :=
  140 + 2 * P.start.val + 2 * largestOffset P + 2 * states + 2 * symbols

def blankRegionReserve (_P : Program states symbols) (width : Nat) : Nat :=
  (2 * width) * width + 4 * width + 40 + 2 * states + 2 * symbols

theorem reserve_enough_for_blanks (P : Program states symbols) (width length : Nat) :
    fixedPrefixReserve P width + length * reservePerCell P width + blankRegionReserve P width ≤
      reserveExtra (reserveConstant P) width length := by
  let constant := reserveConstant P
  have linear : width * 20 ≤ width * constant := Nat.mul_le_mul_left _ (by unfold constant reserveConstant; omega)
  have quadratic : width * (2 * width) + width * (2 * width) = width * (width * 4) := by
    rw [← Nat.mul_add, Nat.mul_comm width 4]
    congr 1
    omega
  have product : length * reservePerCell P width ≤ length * reserveStride constant width := by
    apply Nat.mul_le_mul_left
    unfold reservePerCell cycleReserve reserveStride constant reserveConstant
    omega
  have fixedQuadratic : 2 * width * width = width * (2 * width) := Nat.mul_comm _ _
  unfold reserveExtra fixedPrefixReserve spineTestReserve successorReserve initialHeadReserve blankRegionReserve
  simp only [← show constant = reserveConstant P from rfl, Nat.add_mul]
  have unfolded : width * reserveStride constant width = width * (width * 4) + width * constant := by
    simp only [reserveStride, Nat.mul_add]
  rw [unfolded, fixedQuadratic]
  unfold constant reserveConstant at *
  omega

theorem reserve_enough (P : Program states symbols) (width length : Nat) :
    fixedPrefixReserve P width + length * reservePerCell P width ≤ reserveExtra (reserveConstant P) width length :=
  Nat.le_trans (Nat.le_add_right _ _) (reserve_enough_for_blanks P width length)

private theorem extendGapFuel_polynomial {index bound : Nat → Nat}
    (hi : Complexity.HasPolyBound index) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => extendGapFuel (index n) (bound n)) := by
  let c := Complexity.HasPolyBound.const
  obtain ⟨degree, time⟩ := ((c 2).mul hi).add (c 3)
  have encoded : Complexity.HasPolyBound (fun n => (encodeNat (index n)).length) :=
    ⟨degree, fun n => Nat.le_trans (EncodingBounds.encodeNat_length_le (index n)) (time n)⟩
  exact (((c 2).mul encoded).add ((c 2).mul hb)).add (c 5)

theorem allocateReserveFuel_polynomial (constant : Nat) {width length bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hl : Complexity.HasPolyBound length)
    (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => allocateReserveFuel constant (width n) (length n) (bound n)) := by
  let c := Complexity.HasPolyBound.const
  have index := hw.add (c 8)
  have field := ((c 2).mul hw).add hl
  have fixed := (c 1).add ((c constant).mul (extendGapFuel_polynomial index hb))
  have cell := (growFromTallyFuel_polynomial 4 index field hw hb).add fixed
  have aStep := (((c 2).mul hw).add (c 6)).add cell
  have bStep := (((c 2).mul (hw.add hl)).add (c 8)).add cell
  exact (((fixed.add ((hw.add (c 1)).mul aStep)).add (((c 2).mul hw).add (c 5))).add
    ((hl.add (c 1)).mul bStep)).add (((c 2).mul (hw.add hl)).add (c 7))

theorem reserveExtra_polynomial (constant : Nat) {width length : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hl : Complexity.HasPolyBound length) :
    Complexity.HasPolyBound (fun n => reserveExtra constant (width n) (length n)) := by
  let c := Complexity.HasPolyBound.const
  exact (c constant).add ((hw.add hl).mul ((hw.mul (c 4)).add (c constant)))

/-- Repeat the empty-workspace allocator a program-dependent number of times. -/
def allocateReserveCopies (constant : Nat) : Nat → AlphabetMachine 7
  | 0 => allocateReserve constant
  | extra + 1 => thenRun (allocateReserve constant) (allocateReserveCopies constant extra)

theorem allocate_reserve_copies_run (constant extra width gap bound : Nat) (input : Word)
    (room : gap + (extra + 1) * reserveExtra constant width input.length ≤ bound) :
    (allocateReserveCopies constant extra).runFrom
      ((extra + 1) * allocateReserveFuel constant width input.length bound)
      (allocateReserveCopies constant extra).start (emptyOutputTape width input gap) =
      some (true, emptyOutputTape width input (gap + (extra + 1) * reserveExtra constant width input.length)) := by
  let part := reserveExtra constant width input.length
  induction extra generalizing gap with
  | zero =>
    simpa only [allocateReserveCopies, Nat.zero_add, Nat.one_mul] using
      allocate_reserve_from_numeral constant width gap bound input (by simpa only [Nat.zero_add, Nat.one_mul] using room)
  | succ extra ih =>
    change gap + (extra + 1 + 1) * part ≤ bound at room
    rw [Nat.add_mul, Nat.one_mul] at room
    have first := allocate_reserve_from_numeral constant width gap bound input (by change gap + part ≤ bound; omega)
    have rest := ih (gap + part) (by change gap + part + (extra + 1) * part ≤ bound; omega)
    have all := (allocateReserve constant).link_continue (allocateReserveCopies constant extra)
      (fun _ => some (allocateReserveCopies constant extra).start) first rfl rest
    let fuel := allocateReserveFuel constant width input.length bound
    have time : fuel + (extra + 1) * fuel = (extra + 1 + 1) * fuel := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    have layout : gap + part + (extra + 1) * part = gap + (extra + 1 + 1) * part := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    change (thenRun (allocateReserve constant) (allocateReserveCopies constant extra)).runFrom
      (fuel + (extra + 1) * fuel) _ _ = some (true, emptyOutputTape width input (gap + part + (extra + 1) * part)) at all
    rw [time, layout] at all
    exact all

theorem reserveExtra_width_square (constant width length : Nat) (large : 2 ≤ constant) :
    (width + 1) * (width + 1) ≤ reserveExtra constant width length := by
  have h₁ : width * 2 ≤ width * constant := Nat.mul_le_mul_left _ large
  have h₃ : width * (width * 1) ≤ width * (width * 4) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide))
  unfold reserveExtra reserveStride
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at *
  omega

end FO2PO.Decoding.GuardedWord.FormulaReserveSetup
