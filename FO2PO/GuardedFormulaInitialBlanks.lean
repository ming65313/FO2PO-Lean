import FO2PO.GuardedFormulaThresholdReturn

/-! Write the complete blank-region suffix of the initial configuration. -/
namespace FO2PO.Decoding.GuardedWord.FormulaInitialBlanks

open FO2PO.Statements
open FO2PO.Guarded.Alternation
open FormulaInputCycle FormulaComparison FormulaInputStream FormulaInputReverse FormulaRawPrefix
open FormulaBlankClause FormulaThresholdDescent FormulaThresholdReturn FormulaReserveSetup

private abbrev thenRun (a b : AlphabetMachine 7) := a.link b (fun _ => some b.start)

private def blankOffset (P : Program states symbols) : Nat := 2 + states + P.blank.val

def blankSuffixReserve (P : Program states symbols) (width : Nat) : Nat :=
  thresholdReturnReserve width + blankClosingReserve (blankOffset P) width

def blankSuffixGrowth (P : Program states symbols) (width : Nat) : Nat :=
  thresholdReturnGrowth width + released (width + 10 + states + P.blank.val)

def blankSuffixOutput (P : Program states symbols) (width : Nat) (input : Word) : Word :=
  (blankDescentOutput P width input ++ (thresholdParts .x (addressTags width states symbols) input.length).2) ++
    blankClosingCode width states P.blank.val

def afterInitialBlanksTape (P : Program states symbols) (width gap : Nat) (input : Word) : AlphabetTape 7 :=
  inputTape width input.length input [] (inputWorkTail width input) gap (blankSuffixOutput P width input) []

theorem encodeInstance_eq_initial_blanks (P : Program states symbols) (width : Nat → Nat) (input : Word) :
    encodeInstance P width input =
      blankSuffixOutput P (width input.length) input ++ encodeSyntax (computationRules P (width input.length)) := by
  rw [encodeInstance_eq_blank_descent]
  simp only [blankSuffixOutput, List.append_assoc]

def finishInitialBlanks (P : Program states symbols) : AlphabetMachine 7 :=
  thenRun (writeThresholdReturn .x) (writeBlankClosing (blankOffset P))

def finishInitialBlanksFuel (P : Program states symbols) (width bound : Nat) : Nat :=
  thresholdReturnFuel .x width bound + blankClosingFuel (blankOffset P) width bound

def writeInitialBlanks (P : Program states symbols) : AlphabetMachine 7 :=
  thenRun writeBlankThroughDescent (finishInitialBlanks P)

def initialBlanksFuel (P : Program states symbols) (width bound : Nat) : Nat :=
  blankThroughDescentFuel width bound + finishInitialBlanksFuel P width bound

theorem finishInitialBlanksFuel_polynomial (P : Program states symbols) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => finishInitialBlanksFuel P (width n) (bound n)) :=
  (thresholdReturnFuel_polynomial .x hw hb).add (blankClosingFuel_polynomial (blankOffset P) hw hb)

theorem initialBlanksFuel_polynomial (P : Program states symbols) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => initialBlanksFuel P (width n) (bound n)) :=
  (blankThroughDescentFuel_polynomial hw hb).add (finishInitialBlanksFuel_polynomial P hw hb)

theorem finish_initial_blanks_run (P : Program states symbols) (width gap bound : Nat) (input : Word)
    (number : width + 10 + states + P.blank.val ≤ bound) (room : blankSuffixReserve P width ≤ gap)
    (space : gap + blankSuffixGrowth P width ≤ bound) (written : (blankSuffixOutput P width input).length ≤ bound) :
    ∃ spare, spare ≤ gap + blankSuffixGrowth P width ∧ gap ≤ spare + blankSuffixReserve P width ∧
      (finishInitialBlanks P).runFrom (finishInitialBlanksFuel P width bound) (finishInitialBlanks P).start
        (afterBlankDescentTape P width gap input) = some (true, afterInitialBlanksTape P width spare input) := by
  let digits := addressDigits width input.length
  let fits := decide (highAddress width input.length = 0)
  let out := blankDescentOutput P width input
  let tags := addressTags width states symbols
  let rest := (thresholdParts .x tags input.length).2
  let workTail := inputWorkTail width input
  let left := inputField input [] workTail
  have size : tags.length = width := by simp [tags, addressTags]
  have same := thresholdParts_returning .x tags 0 input.length false
    (FormulaInputCell.addressTags_numbered width states symbols)
  have restEq : rest = returningCode .x fits [] 0 (FormulaAddressNext.ceilingBits false digits).2 := by
    simpa only [size, Bool.toNat_false, Nat.add_zero] using same
  have count : digits.length = width := addressDigits_length _ _
  have extent := written
  simp only [blankSuffixOutput, List.length_append] at extent
  change out.length + rest.length + (blankClosingCode width states P.blank.val).length ≤ bound at extent
  unfold blankSuffixReserve at room
  unfold blankSuffixGrowth at space
  obtain ⟨middle, upper, used, returned⟩ := write_threshold_return_run .x digits out fits left gap bound
    (by rw [count]; omega) (by rw [count]; omega) (by rw [count]; omega) (by rw [← restEq]; omega)
  rw [count] at upper used returned
  rw [← restEq] at returned
  obtain ⟨spare, lastUpper, spent, finished⟩ := write_blank_closing_run P width input.length middle bound
    input (out ++ rest) workTail (by unfold blankOffset at room; omega) number (by omega)
    (by simp only [List.length_append]; omega)
  have joined := (writeThresholdReturn .x).link_continue (writeBlankClosing (blankOffset P))
    (fun _ => some (writeBlankClosing (blankOffset P)).start) returned rfl finished
  refine ⟨spare, by unfold blankSuffixGrowth; omega,
    by unfold blankSuffixReserve blankOffset; omega, joined⟩

/-- Fill the whole blank-region clause and return to the standard address and
input layout for the computation rules. -/
theorem write_initial_blanks_run (P : Program states symbols) (width gap bound : Nat) (input : Word)
    (number : width + 10 + states + P.blank.val ≤ bound) (room : blankSuffixReserve P width ≤ gap)
    (space : gap + blankSuffixGrowth P width ≤ bound) (written : (blankSuffixOutput P width input).length ≤ bound) :
    ∃ spare, spare ≤ gap + blankSuffixGrowth P width ∧ gap ≤ spare + blankSuffixReserve P width ∧
      (writeInitialBlanks P).runFrom (initialBlanksFuel P width bound) (writeInitialBlanks P).start
        (afterRawPrefixTape P width gap input) = some (true, afterInitialBlanksTape P width spare input) := by
  have opening := write_blank_through_descent_run P width gap bound input (by omega) (by omega)
    (by simp only [blankSuffixOutput, List.length_append] at written; omega)
  obtain ⟨spare, upper, lower, closing⟩ := finish_initial_blanks_run P width gap bound input number room space written
  have all := writeBlankThroughDescent.link_continue (finishInitialBlanks P) (fun _ => some (finishInitialBlanks P).start)
    opening rfl closing
  exact ⟨spare, upper, lower, all⟩


theorem blankSuffixReserve_le (P : Program states symbols) (width : Nat) :
    blankSuffixReserve P width ≤ blankRegionReserve P width := by
  have valid := P.blank.isLt
  unfold blankSuffixReserve blankRegionReserve thresholdReturnReserve blankClosingReserve blankOffset
  omega

private def growthLimit (P : Program states symbols) (width : Nat) : Nat :=
  2 * (width + 8) * (width + 1) + 2 * (width + 10 + states + P.blank.val)

private theorem growth_le (P : Program states symbols) (width : Nat) :
    blankSuffixGrowth P width ≤ growthLimit P width := by
  have length := EncodingBounds.encodeNat_length_le (width + 10 + states + P.blank.val)
  unfold blankSuffixGrowth growthLimit thresholdReturnGrowth FormulaThresholdReturn.oddGrowth released
  omega

def writeRawThroughInitialBlanks (P : Program states symbols) (widthDegree : Nat) (extra : Nat := 0) : AlphabetMachine 7 :=
  thenRun (writeRawThroughInput P widthDegree extra) (writeInitialBlanks P)

theorem write_raw_through_initial_blanks_with_copies_polynomial (P : Program states symbols) (widthDegree extra : Nat) :
    ∃ timeDegree gapDegree, ∀ input : Word, let width := Complexity.poly widthDegree input.length
      ∃ gap padding, gap ≤ Complexity.poly gapDegree input.length ∧
        extra * reserveExtra (reserveConstant P) width input.length ≤ gap ∧
        (writeRawThroughInitialBlanks P widthDegree extra).runFrom (Complexity.poly timeDegree input.length)
          (writeRawThroughInitialBlanks P widthDegree extra).start (AlphabetTape.binaryInput 5 input) =
        some (true, (afterInitialBlanksTape P width gap input).pad 0 padding) := by
  let c := Complexity.HasPolyBound.const
  let width := Complexity.poly widthDegree
  have hw : Complexity.HasPolyBound width := ⟨widthDegree, fun _ => Nat.le_refl _⟩
  obtain ⟨rawDegree, rawGapDegree, raw⟩ := write_raw_through_input_with_copies_polynomial P widthDegree extra
  obtain ⟨outputDegree, outputBound⟩ := encoded_length_polynomial P width hw
  let rawGap := Complexity.poly rawGapDegree
  let total := Complexity.poly outputDegree
  let bound := fun n => rawGap n + growthLimit P (width n) + (width n + 10 + states + P.blank.val) + total n
  have hr : Complexity.HasPolyBound rawGap := ⟨_, fun _ => Nat.le_refl _⟩
  have ho : Complexity.HasPolyBound total := ⟨_, fun _ => Nat.le_refl _⟩
  have number := (((hw.add (c 10)).add (c states)).add (c P.blank.val))
  have growth : Complexity.HasPolyBound (fun n => growthLimit P (width n)) :=
    ((((c 2).mul (hw.add (c 8))).mul (hw.add (c 1)))).add ((c 2).mul number)
  have hb : Complexity.HasPolyBound bound := (((hr.add growth).add number).add ho)
  have beforeTime : Complexity.HasPolyBound (Complexity.poly rawDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨timeDegree, within⟩ := beforeTime.add (initialBlanksFuel_polynomial P hw hb)
  obtain ⟨gapDegree, gapWithin⟩ := hb
  refine ⟨timeDegree, gapDegree, fun input => ?_⟩
  let w := width input.length
  let budget := bound input.length
  obtain ⟨gap, padding, upper, lower, prepared⟩ := raw input
  change gap ≤ rawGap input.length at upper
  have h := blankSuffixReserve_le P w
  change blankRegionReserve P w + extra * reserveExtra (reserveConstant P) w input.length ≤ gap at lower
  have room : blankSuffixReserve P w ≤ gap := by omega
  have len := outputBound input
  change (encodeInstance P width input).length ≤ total input.length at len
  rw [encodeInstance_eq_initial_blanks] at len
  simp only [List.length_append] at len
  change (blankSuffixOutput P w input).length + _ ≤ total input.length at len
  have capacity : budget =
      rawGap input.length + growthLimit P w + (w + 10 + states + P.blank.val) + total input.length := rfl
  have limit := growth_le P w
  obtain ⟨spare, lastUpper, spent, wrote⟩ := write_initial_blanks_run P w gap budget input (by omega)
    room (by omega) (by omega)
  obtain ⟨leftover, padded⟩ := (writeInitialBlanks P).runFrom_pad_right padding wrote
  have all := (writeRawThroughInput P widthDegree extra).link_continue (writeInitialBlanks P)
    (fun _ => some (writeInitialBlanks P).start) prepared rfl padded
  exact ⟨spare, leftover, Nat.le_trans (show spare ≤ budget by omega) (gapWithin input.length),
    by change extra * reserveExtra (reserveConstant P) w input.length ≤ spare; omega,
    (writeRawThroughInitialBlanks P widthDegree extra).runFrom_le all (within input.length)⟩

theorem write_raw_through_initial_blanks_polynomial (P : Program states symbols) (widthDegree : Nat) :
    ∃ timeDegree gapDegree, ∀ input : Word, let width := Complexity.poly widthDegree input.length
      ∃ gap padding, gap ≤ Complexity.poly gapDegree input.length ∧
        (writeRawThroughInitialBlanks P widthDegree).runFrom (Complexity.poly timeDegree input.length)
          (writeRawThroughInitialBlanks P widthDegree).start (AlphabetTape.binaryInput 5 input) =
        some (true, (afterInitialBlanksTape P width gap input).pad 0 padding) := by
  simpa only [Nat.zero_mul, Nat.zero_le, true_and] using
    write_raw_through_initial_blanks_with_copies_polynomial P widthDegree 0

end FO2PO.Decoding.GuardedWord.FormulaInitialBlanks
