import FO2PO.GuardedFormulaInputReverse

/-! Initialize the right-hand formula workspace. The address field gives the
runtime width for reserving blanks and computing the first predicate number. -/
namespace FO2PO.Decoding.GuardedWord.FormulaStartTape

open FO2PO.Statements
open FormulaIndex FormulaComparison FormulaAddressNext FormulaInputCycle FormulaInputReverse

private abbrev C := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev larger : 6 ≤ 7 := by decide
private abbrev bits (w : Word) : List C := w.map (AlphabetTape.binaryCell 5)
private abbrev thenRun (a b : AlphabetMachine 7) := a.link b (fun _ => some b.start)

private abbrev seedWorkspace : AlphabetMachine 7 where
  states := 6
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 2 .right
    | 1 => .step 2 1 .right
    | 2 => .step 3 1 .right
    | 3 => .step 4 4 .left
    | 4 => if a = 3 then .step 5 a .right else .step 4 a .left
    | _ => .halt true

theorem run_seed_workspace (left : List (Cell 6)) :
    seedWorkspace.runFrom 9 seedWorkspace.start
      (R (3 :: left.map (AlphabetTape.liftCell larger)) []) =
      some (true, indexTape left 0 0 [] []) := by
  rw [indexTape_eq]
  rfl

/-- Make one blank before the output delimiter while the output is empty. -/
private abbrev extendGap : AlphabetMachine 7 where
  states := 4
  start := 0
  transition q a := match q.val with
    | 0 => if a = 4 then .step 1 0 .right else .step 0 a .right
    | 1 => .step 2 4 .left
    | 2 => if a = 3 then .step 3 a .right else .step 2 a .left
    | _ => .halt true

def extendGapFuel (index gap : Nat) : Nat := 2 * (encodeNat index).length + 2 * gap + 5

/-- The output is empty. The left workspace can contain any cells. -/
def blankWorkspace (left : List (Cell 7)) (index gap : Nat) : AlphabetTape 7 :=
  R (3 :: left) (bits (encodeNat index) ++ (List.replicate gap 0 ++ [4]))

private theorem extend_gap_run (left : List (Cell 7)) (index gap : Nat) :
    extendGap.runFrom (extendGapFuel index gap) extendGap.start (blankWorkspace left index gap) =
      some (true, blankWorkspace left index (gap + 1)) := by
  let back := 3 :: left
  let field := bits (encodeNat index) ++ List.replicate gap 0
  have clear (a : C) (mem : a ∈ field) : a ≠ 3 ∧ a ≠ 4 := by
    rcases List.mem_append.mp mem with num | blanks
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp num
      cases b <;> decide
    · obtain rfl := List.eq_of_mem_replicate blanks
      decide
  have seek := extendGap.sweepRight (0 : Fin 4) id field back [4] (by
    intro a mem
    change (if a = 4 then _ else _) = _
    exact ite_eq_right (clear a mem).2)
  simp only [List.map_id_fun, id_eq] at seek
  have erase := AlphabetMachine.Steps.one (M := extendGap)
    (t := R (field.reverse ++ back) [4])
    (show extendGap.transition (0 : Fin 4) 4 = .step (1 : Fin 4) 0 .right from rfl)
  have plant := AlphabetMachine.Steps.one (M := extendGap)
    (t := R (0 :: (field.reverse ++ back)) [])
    (show extendGap.transition (1 : Fin 4) 0 = .step (2 : Fin 4) 4 .left from rfl)
  have rewind := extendGap.sweepLeft (2 : Fin 4) id (0 :: field.reverse) back [4] (by
    intro a mem
    change (if a = 3 then _ else _) = _
    apply ite_eq_right
    rcases List.mem_cons.mp mem with rfl | h
    · decide
    · exact (clear a (List.mem_reverse.mp h)).1)
  simp only [List.map_id_fun, id_eq, List.reverse_cons, List.reverse_reverse] at rewind
  have cross := AlphabetMachine.Steps.one (M := extendGap)
    (t := L back ((field ++ [0]) ++ [4]))
    (show extendGap.transition (2 : Fin 4) 3 = .step (3 : Fin 4) 3 .right from rfl)
  have path := ((((seek.trans erase).trans plant).trans rewind).trans cross)
  have ran := path.runFrom (show extendGap.transition (3 : Fin 4) _ = .halt true from rfl)
    (show field.length + 1 + 1 + (0 :: field.reverse).length + 1 + 1 ≤ extendGapFuel index gap by
      simp only [extendGapFuel, field, List.length_append, List.length_map, List.length_replicate,
        List.length_cons, List.length_reverse]
      omega)
  have newField : field ++ [0] = bits (encodeNat index) ++ List.replicate (gap + 1) 0 := by
    rw [← List.replicate_append_replicate]
    simp only [field, List.append_assoc]
    rfl
  have endView : (L back ((field ++ [0]) ++ [4])).move 3 .right =
      R back ((bits (encodeNat index) ++ List.replicate (gap + 1) 0) ++ [4]) := by
    rw [← newField]
    rfl
  rw [endView] at ran
  simpa only [blankWorkspace, back, field, List.append_assoc] using ran

def extendGapBy : Nat → AlphabetMachine 7
  | 0 => { states := 1, start := 0, transition := fun _ _ => .halt true }
  | k + 1 => thenRun extendGap (extendGapBy k)

theorem extend_gap_by_span_run (count index gap bound : Nat) (left : List (Cell 7))
    (room : gap + count ≤ bound) :
    (extendGapBy count).runFrom (1 + count * extendGapFuel index bound) (extendGapBy count).start
      (blankWorkspace left index gap) = some (true, blankWorkspace left index (gap + count)) := by
  induction count generalizing gap with
  | zero => simp only [Nat.zero_mul, Nat.add_zero]; rfl
  | succ count ih =>
    have first := extendGap.runFrom_le (extend_gap_run left index gap)
      (show extendGapFuel index gap ≤ extendGapFuel index bound by unfold extendGapFuel; omega)
    have next := ih (gap + 1) (by omega)
    have joined := extendGap.link_continue (extendGapBy count) (fun _ => some (extendGapBy count).start)
      first rfl next
    have time : extendGapFuel index bound + (1 + count * extendGapFuel index bound) =
        1 + (count + 1) * extendGapFuel index bound := by rw [Nat.add_mul, Nat.one_mul]; omega
    have size : gap + 1 + count = gap + (count + 1) := by omega
    rw [time, size] at joined
    exact joined

theorem extend_gap_by_run (count index gap bound : Nat) (left : List (Cell 6))
    (room : gap + count ≤ bound) :
    (extendGapBy count).runFrom (1 + count * extendGapFuel index bound) (extendGapBy count).start
      (indexTape left index gap [] []) = some (true, indexTape left index (gap + count) [] []) := by
  rw [indexTape_eq, indexTape_eq]
  simpa only [blankWorkspace, List.map_nil, List.append_nil] using
    extend_gap_by_span_run count index gap bound (left.map (AlphabetTape.liftCell larger)) room

private abbrev reserveRound (stride : Nat) : AlphabetMachine 7 := visitAddress (extendGapBy stride)

private def reserveDigits (stride : Nat) : AlphabetMachine 7 :=
  (reserveRound stride).repeatWhen (fun again _ => again)

private def reserveStepFuel (stride index width bound : Nat) :=
  2 * width + 7 + stride * extendGapFuel index bound

private def reserveDigitsFuel (stride index width digits bound : Nat) :=
  (digits + 1) * reserveStepFuel stride index width bound

private theorem reserve_digits_run (stride index width bound gap : Nat)
    (fits : Bool) (done digits : Word) (tail : List (Cell 6))
    (size : done.length + digits.length ≤ width) (room : gap + digits.length * stride ≤ bound) :
    (reserveDigits stride).runFrom (reserveDigitsFuel stride index width digits.length bound)
      (reserveDigits stride).start (comparisonTape done digits fits tail index gap [] []) =
      some (false, comparisonTape (done ++ digits) [] fits tail index (gap + digits.length * stride) [] []) := by
  induction digits generalizing done gap with
  | nil =>
    have base := visit_address_end (extendGapBy stride) fits done [] tail [] index gap
    have fuel : 2 * done.length + 6 ≤ reserveStepFuel stride index width bound := by
      simp only [List.length_nil, Nat.add_zero] at size
      unfold reserveStepFuel
      omega
    have ran := (reserveRound stride).runFrom_le base fuel
    have stopped := (reserveRound stride).repeat_stop (fun again _ => again) ran rfl
    have start : (reserveDigits stride).start = (reserveRound stride).start := rfl
    rw [start]
    simpa only [List.length_nil, List.append_nil, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul,
      reserveDigits, reserveDigitsFuel] using stopped
  | cons digit todo ih =>
    have split : (digit :: todo).length * stride = todo.length * stride + stride := by
      simp [Nat.succ_mul]
    rw [split] at room
    have nextRoom : gap + stride + todo.length * stride ≤ bound := by omega
    have nextSize : (done ++ [digit]).length + todo.length ≤ width := by
      simp only [List.length_cons, List.length_nil, List.length_append] at size ⊢
      omega
    have body := extend_gap_by_run stride index gap bound (addressField (done ++ [digit]) todo fits tail) (by omega)
    have step := visit_address_bit (extendGapBy stride) digit fits done todo [] tail [] index gap
      (1 + stride * extendGapFuel index bound) body
    have stepTime : 2 * done.length + 6 + (1 + stride * extendGapFuel index bound) ≤
        reserveStepFuel stride index width bound := by
      simp only [List.length_cons] at size
      unfold reserveStepFuel
      omega
    have prepared := (reserveRound stride).runFrom_le step stepTime
    have together := (reserveRound stride).repeat_continue (fun again _ => again) prepared rfl
      (ih (gap + stride) (done ++ [digit]) nextSize nextRoom)
    have totalTime : reserveStepFuel stride index width bound + reserveDigitsFuel stride index width todo.length bound =
        reserveDigitsFuel stride index width (digit :: todo).length bound := by
      simp only [reserveDigitsFuel, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    have totalGap : gap + stride + todo.length * stride = gap + (digit :: todo).length * stride := by rw [split]; omega
    rw [totalTime, totalGap, List.append_assoc] at together
    exact together


private def seedAndReserve : AlphabetMachine 7 :=
  thenRun (thenRun seedWorkspace (extendGapBy 16)) (reserveDigits 2)

def startNumeral : AlphabetMachine 7 :=
  thenRun (thenRun seedAndReserve unmarkAddress) restoreInitialIndex

def initialReserve (width : Nat) : Nat := 16 + width * 2

def startNumeralFuel (width : Nat) : Nat :=
  ((9 + (1 + 16 * extendGapFuel 0 (initialReserve width))) +
    reserveDigitsFuel 2 0 width width (initialReserve width)) +
    (2 * width + 5) + restoreFuel (width + 8) width

private theorem run_start_numeral (digits : Word) (fits : Bool) (tail : List (Cell 6)) :
    ∃ gap, gap ≤ initialReserve digits.length ∧
      startNumeral.runFrom (startNumeralFuel digits.length) startNumeral.start
        (R ((indexTape (addressField [] digits fits tail) 0 0 [] []).left) []) =
      some (true, comparisonTape [] digits fits tail (digits.length + 8) gap [] []) := by
  let width := digits.length
  let reserve := initialReserve width
  let left := addressField [] digits fits tail
  have seeded := run_seed_workspace left
  have leftView : (indexTape left 0 0 [] []).left = 3 :: left.map (AlphabetTape.liftCell larger) := by
    rw [indexTape_eq]
    rfl
  rw [← leftView] at seeded
  have fixed := extend_gap_by_run 16 0 0 reserve left (by unfold reserve initialReserve; omega)
  have fixedRun := seedWorkspace.link_continue (extendGapBy 16) (fun _ => some (extendGapBy 16).start)
    seeded rfl fixed
  have reserveRun := reserve_digits_run 2 0 width reserve 16 fits [] digits tail (by simp [width])
    (Nat.le_refl _)
  simp only [List.nil_append] at reserveRun
  have prepared := (thenRun seedWorkspace (extendGapBy 16)).link_continue (reserveDigits 2)
    (fun _ => some (reserveDigits 2).start) fixedRun rfl reserveRun
  have unmarked := run_unmark_address digits fits 0 reserve [] tail []
  have cleared := seedAndReserve.link_continue unmarkAddress (fun _ => some unmarkAddress.start)
    prepared rfl unmarked
  obtain ⟨gap, upper, _, initialized⟩ := run_restore digits [] fits tail [] 0 reserve (width + 8)
    (by omega) (Nat.le_refl _) (by unfold reserve initialReserve; omega)
  refine ⟨gap, ?_, ?_⟩
  · have noneReleased : released 0 = 0 := rfl
    simpa only [noneReleased, Nat.zero_add] using upper
  · exact (thenRun seedAndReserve unmarkAddress).link_continue restoreInitialIndex
      (fun _ => some restoreInitialIndex.start) cleared rfl initialized

def emptyOutputTape (width : Nat) (input : Word) (gap : Nat) : AlphabetTape 7 :=
  FormulaInputStream.inputTape width 0 [] input (inputWorkTail width input) gap [] []

theorem run_start_numeral_from_address (width : Nat) (input : Word) :
    ∃ gap, gap ≤ initialReserve width ∧
      startNumeral.runFrom (startNumeralFuel width) startNumeral.start (addressInputTape width input) =
        some (true, emptyOutputTape width input gap) := by
  let digits := addressDigits width 0
  let fits := decide (highAddress width 0 = 0)
  let tail := FormulaInputStream.inputField [] input (inputWorkTail width input)
  obtain ⟨gap, upper, ran⟩ := run_start_numeral digits fits tail
  have len : digits.length = width := addressDigits_length width 0
  rw [len] at upper ran
  let left := addressField [] digits fits tail
  have seedLeft : (indexTape left 0 0 [] []).left = (emptyOutputTape width input 0).left := by
    change (indexTape left 0 0 [] []).left = (indexTape left (width + 8) 0 [] []).left
    rw [indexTape_eq, indexTape_eq]
    rfl
  have source : addressInputTape width input = R ((indexTape left 0 0 [] []).left) [] := by
    rw [seedLeft]
    unfold emptyOutputTape
    rw [← addressInputTape_stream_left width input [] 0]
    rw [addressInputTape_layout]
    rfl
  rw [← source] at ran
  exact ⟨gap, upper, ran⟩

def prepareNumeral (degree : Nat) : AlphabetMachine 7 := thenRun (prepareAddress degree) startNumeral

theorem startNumeralFuel_polynomial {width : Nat → Nat} (hw : Complexity.HasPolyBound width) :
    Complexity.HasPolyBound (fun n => startNumeralFuel (width n)) := by
  let c := Complexity.HasPolyBound.const
  have reserve : Complexity.HasPolyBound (fun n => initialReserve (width n)) :=
    (c 16).add (hw.mul (c 2))
  have extend : Complexity.HasPolyBound (fun n => extendGapFuel 0 (initialReserve (width n))) :=
    (((c (2 * (encodeNat 0).length)).add ((c 2).mul reserve)).add (c 5))
  have stride : Complexity.HasPolyBound (fun n => reserveStepFuel 2 0 (width n) (initialReserve (width n))) :=
    (((c 2).mul hw).add (c 7)).add ((c 2).mul extend)
  have digits : Complexity.HasPolyBound (fun n => reserveDigitsFuel 2 0 (width n) (width n) (initialReserve (width n))) :=
    (hw.add (c 1)).mul stride
  have restore := restoreFuel_polynomial (hw.add (c 8)) hw
  exact ((((c 9).add ((c 1).add ((c 16).mul extend))).add digits).add
    (((c 2).mul hw).add (c 5))).add restore

/-- From the raw input, write the initial predicate number and the delimiter
for an empty output. The source and its zero address remain available. -/
theorem prepare_numeral_polynomial (degree : Nat) :
    ∃ timeDegree, ∀ input : Word, ∃ gap padding,
      gap ≤ initialReserve (Complexity.poly degree input.length) ∧
      (prepareNumeral degree).runFrom (Complexity.poly timeDegree input.length) (prepareNumeral degree).start
        (AlphabetTape.binaryInput 5 input) =
        some (true, (emptyOutputTape (Complexity.poly degree input.length) input gap).pad 0 padding) := by
  obtain ⟨addressDegree, addressRun⟩ := prepare_address_polynomial degree
  let width := Complexity.poly degree
  have addressPoly : Complexity.HasPolyBound (Complexity.poly addressDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  have widthPoly : Complexity.HasPolyBound width := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨timeDegree, within⟩ := addressPoly.add (startNumeralFuel_polynomial widthPoly)
  refine ⟨timeDegree, fun input => ?_⟩
  obtain ⟨p, addressed⟩ := addressRun input
  obtain ⟨gap, bound, seeded⟩ := run_start_numeral_from_address (width input.length) input
  obtain ⟨leftover, extended⟩ := startNumeral.runFrom_pad_right p seeded
  have joined := (prepareAddress degree).link_continue startNumeral (fun _ => some startNumeral.start)
    addressed rfl extended
  exact ⟨gap, leftover, bound, (prepareNumeral degree).runFrom_le joined (within input.length)⟩

end FO2PO.Decoding.GuardedWord.FormulaStartTape
