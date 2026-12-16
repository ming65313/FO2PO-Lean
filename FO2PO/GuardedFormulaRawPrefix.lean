import FO2PO.GuardedFormulaReserveSetup

/-! From a raw word, allocate the formula workspace and serialize the target
through the last input conjunct of the initial configuration. -/
namespace FO2PO.Decoding.GuardedWord.FormulaRawPrefix

open FO2PO.Statements
open FO2PO.Guarded.Alternation
open FormulaInputCycle FormulaInputStream FormulaInputReverse FormulaStartTape FormulaStartHeader
open FormulaFixedPrefix FormulaReserveSetup FormulaSuccessor

private abbrev thenRun (a b : AlphabetMachine 7) := a.link b (fun _ => some b.start)

def reservedGapBound (P : Program states symbols) (width length : Nat) (extra : Nat := 0) : Nat :=
  initialReserve width + (extra + 1) * reserveExtra (reserveConstant P) width length

private theorem reservedGapBound_polynomial (P : Program states symbols) (extra : Nat) {width : Nat → Nat}
    (hw : Complexity.HasPolyBound width) :
    Complexity.HasPolyBound (fun n => reservedGapBound P (width n) n extra) :=
  (((Complexity.HasPolyBound.const 16).add (hw.mul (Complexity.HasPolyBound.const 2)))).add
    ((Complexity.HasPolyBound.const (extra + 1)).mul
      (reserveExtra_polynomial (reserveConstant P) hw Complexity.HasPolyBound.argument))

def prepareReserve (P : Program states symbols) (degree : Nat) (extra : Nat := 0) : AlphabetMachine 7 :=
  thenRun (prepareNumeral degree) (allocateReserveCopies (reserveConstant P) extra)

theorem prepare_reserve_copies_polynomial (P : Program states symbols) (degree extra : Nat) :
    ∃ timeDegree, ∀ input : Word, let width := Complexity.poly degree input.length
      ∃ gap padding, (extra + 1) * reserveExtra (reserveConstant P) width input.length ≤ gap ∧
        gap ≤ reservedGapBound P width input.length extra ∧
        (prepareReserve P degree extra).runFrom (Complexity.poly timeDegree input.length)
          (prepareReserve P degree extra).start (AlphabetTape.binaryInput 5 input) =
        some (true, (emptyOutputTape width input gap).pad 0 padding) := by
  let width := Complexity.poly degree
  let constant := reserveConstant P
  let allocate := allocateReserveCopies constant extra
  have widthPoly : Complexity.HasPolyBound width := ⟨degree, fun _ => Nat.le_refl _⟩
  have spacePoly := reservedGapBound_polynomial P extra widthPoly
  have reserveTime := (Complexity.HasPolyBound.const (extra + 1)).mul
    (allocateReserveFuel_polynomial constant widthPoly Complexity.HasPolyBound.argument spacePoly)
  obtain ⟨numeralDegree, numeral⟩ := prepare_numeral_polynomial degree
  have numPoly : Complexity.HasPolyBound (Complexity.poly numeralDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨timeDegree, within⟩ := numPoly.add reserveTime
  refine ⟨timeDegree, fun input => ?_⟩
  let w := width input.length
  let space := reservedGapBound P w input.length extra
  obtain ⟨gap, padding, upper, setup⟩ := numeral input
  let amount := (extra + 1) * reserveExtra constant w input.length
  have room : gap + amount ≤ space := by unfold space reservedGapBound amount w width constant; omega
  have didAllocate := allocate_reserve_copies_run constant extra w gap space input room
  obtain ⟨sparePadding, padded⟩ := allocate.runFrom_pad_right padding didAllocate
  have all := (prepareNumeral degree).link_continue allocate (fun _ => some allocate.start) setup rfl padded
  exact ⟨gap + amount, sparePadding, Nat.le_add_left _ _, room, (prepareReserve P degree extra).runFrom_le all (within input.length)⟩

def prepareReservedVocabulary (P : Program states symbols) (degree : Nat) (extra : Nat := 0) : AlphabetMachine 7 :=
  thenRun (prepareReserve P degree extra) (writeVocabulary states symbols)

theorem prepare_vocabulary_with_copies_polynomial (P : Program states symbols) (degree extra : Nat) :
    ∃ timeDegree, ∀ input : Word, let width := Complexity.poly degree input.length
      ∃ gap padding, (extra + 1) * reserveExtra (reserveConstant P) width input.length ≤ gap ∧
        gap ≤ reservedGapBound P width input.length extra ∧
        (prepareReservedVocabulary P degree extra).runFrom (Complexity.poly timeDegree input.length)
          (prepareReservedVocabulary P degree extra).start (AlphabetTape.binaryInput 5 input) =
        some (true, (vocabularyTape states symbols width input gap).pad 0 padding) := by
  let width := Complexity.poly degree
  have widthPoly : Complexity.HasPolyBound width := ⟨degree, fun _ => Nat.le_refl _⟩
  have spacePoly := reservedGapBound_polynomial P extra widthPoly
  have vocabPoly := vocabularyFuelWithGap_polynomial states symbols widthPoly spacePoly
  obtain ⟨reserveDegree, reserved⟩ := prepare_reserve_copies_polynomial P degree extra
  have reservePoly : Complexity.HasPolyBound (Complexity.poly reserveDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨timeDegree, within⟩ := reservePoly.add vocabPoly
  refine ⟨timeDegree, fun input => ?_⟩
  let w := width input.length
  let writer := writeVocabulary states symbols
  obtain ⟨gap, padding, lower, upper, didReserve⟩ := reserved input
  have wrote := write_vocabulary_with_gap_run states symbols w gap (reservedGapBound P w input.length extra) input upper
  obtain ⟨leftover, padded⟩ := writer.runFrom_pad_right padding wrote
  have all := (prepareReserve P degree extra).link_continue writer (fun _ => some writer.start) didReserve rfl padded
  exact ⟨gap, leftover, lower, upper, (prepareReservedVocabulary P degree extra).runFrom_le all (within input.length)⟩

theorem prepare_reserve_polynomial (P : Program states symbols) (degree : Nat) :
    ∃ timeDegree, ∀ input : Word, let width := Complexity.poly degree input.length
      ∃ gap padding, reserveExtra (reserveConstant P) width input.length ≤ gap ∧
        gap ≤ reservedGapBound P width input.length ∧
        (prepareReserve P degree).runFrom (Complexity.poly timeDegree input.length)
          (prepareReserve P degree).start (AlphabetTape.binaryInput 5 input) =
        some (true, (emptyOutputTape width input gap).pad 0 padding) := by
  simpa only [Nat.zero_add, Nat.one_mul] using prepare_reserve_copies_polynomial P degree 0

theorem prepare_vocabulary_with_reserve_polynomial (P : Program states symbols) (degree : Nat) :
    ∃ timeDegree, ∀ input : Word, let width := Complexity.poly degree input.length
      ∃ gap padding, reserveExtra (reserveConstant P) width input.length ≤ gap ∧
        gap ≤ reservedGapBound P width input.length ∧
        (prepareReservedVocabulary P degree).runFrom (Complexity.poly timeDegree input.length)
          (prepareReservedVocabulary P degree).start (AlphabetTape.binaryInput 5 input) =
        some (true, (vocabularyTape states symbols width input gap).pad 0 padding) := by
  simpa only [Nat.zero_add, Nat.one_mul] using prepare_vocabulary_with_copies_polynomial P degree 0

theorem prepare_reserved_vocabulary_polynomial (P : Program states symbols) (degree : Nat) :
    ∃ timeDegree, ∀ input : Word, let width := Complexity.poly degree input.length
      ∃ gap padding, fixedPrefixReserve P width + input.length * reservePerCell P width ≤ gap ∧
        gap ≤ reservedGapBound P width input.length ∧
        (prepareReservedVocabulary P degree).runFrom (Complexity.poly timeDegree input.length)
          (prepareReservedVocabulary P degree).start (AlphabetTape.binaryInput 5 input) =
        some (true, (vocabularyTape states symbols width input gap).pad 0 padding) := by
  obtain ⟨timeDegree, writes⟩ := prepare_vocabulary_with_reserve_polynomial P degree
  refine ⟨timeDegree, fun input => ?_⟩
  obtain ⟨gap, padding, lower, upper, ran⟩ := writes input
  exact ⟨gap, padding, Nat.le_trans (reserve_enough P _ _) lower, upper, ran⟩

private def workingBound (P : Program states symbols) (extra width length total : Nat) : Nat :=
  released (width + 8) + (fixedPrefixGrowth P width + reservedGapBound P width length extra) +
    length * reservePerCell P width + (width + 10 + P.start.val) + (width + largestOffset P) + length + total

private theorem released_polynomial {index : Nat → Nat} (hi : Complexity.HasPolyBound index) :
    Complexity.HasPolyBound (fun n => released (index n)) := by
  obtain ⟨d, encoded⟩ := ((Complexity.HasPolyBound.const 2).mul hi).add (Complexity.HasPolyBound.const 3)
  refine ⟨d, fun n => ?_⟩
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (EncodingBounds.encodeNat_length_le (index n)) (encoded n))

private theorem workingBound_polynomial (P : Program states symbols) (extra : Nat) {width total : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (ht : Complexity.HasPolyBound total) :
    Complexity.HasPolyBound (fun n => workingBound P extra (width n) n (total n)) := by
  let c := Complexity.HasPolyBound.const
  let arg := Complexity.HasPolyBound.argument
  have r0 := released_polynomial hw
  have r8 := released_polynomial (hw.add (c 8))
  have headIndex := (hw.add (c 10)).add (c P.start.val)
  have rHead := released_polynomial headIndex
  have succ := (r8.add (r0.mul hw)).add r0
  have growth := ((((c 2).mul (r0.add r8)).add succ).add rHead).add r8
  have unit : Complexity.HasPolyBound (fun n => reservePerCell P (width n)) :=
    (((c 2).mul (hw.add (c (largestOffset P)))).add ((c 2).mul (hw.add (c 8))))
  exact (((((r8.add (growth.add (reservedGapBound_polynomial P extra hw))).add (arg.mul unit)).add headIndex).add
    (hw.add (c (largestOffset P)))).add arg).add ht

def writeRawThroughInput (P : Program states symbols) (degree : Nat) (extra : Nat := 0) : AlphabetMachine 7 :=
  thenRun (prepareReservedVocabulary P degree extra) (writeThroughInput P)

def afterRawPrefixTape (P : Program states symbols) (width gap : Nat) (input : Word) : AlphabetTape 7 :=
  inputTape width input.length input [] (inputWorkTail width input) gap
    (instancePrefix P width ++ inputChunks P width 0 input) []

/-- Starting on the raw binary word, finish the vocabulary declaration,
the entire fixed prefix, and every input conjunct. The retained tail
and the spare workspace are available to the suffix writer. -/
theorem write_raw_through_input_with_copies_polynomial (P : Program states symbols) (degree extra : Nat) :
    ∃ timeDegree gapDegree, ∀ input : Word, let width := Complexity.poly degree input.length
      ∃ spare padding, spare ≤ Complexity.poly gapDegree input.length ∧
        blankRegionReserve P width + extra * reserveExtra (reserveConstant P) width input.length ≤ spare ∧
        (writeRawThroughInput P degree extra).runFrom (Complexity.poly timeDegree input.length)
          (writeRawThroughInput P degree extra).start (AlphabetTape.binaryInput 5 input) =
        some (false, (afterRawPrefixTape P width spare input).pad 0 padding) := by
  let width := Complexity.poly degree
  have widthPoly : Complexity.HasPolyBound width := ⟨degree, fun _ => Nat.le_refl _⟩
  obtain ⟨outputDegree, outputBound⟩ := encoded_length_polynomial P width widthPoly
  let total := Complexity.poly outputDegree
  have totalPoly : Complexity.HasPolyBound total := ⟨_, fun _ => Nat.le_refl _⟩
  let bound := fun n => workingBound P extra (width n) n (total n)
  have boundPoly := workingBound_polynomial P extra widthPoly totalPoly
  have bodyTime := throughInputFuel_polynomial P widthPoly Complexity.HasPolyBound.argument boundPoly
  obtain ⟨gapDegree, gapUpper⟩ := boundPoly
  obtain ⟨setupDegree, prep⟩ := prepare_vocabulary_with_copies_polynomial P degree extra
  have prepTime : Complexity.HasPolyBound (Complexity.poly setupDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨timeDegree, within⟩ := prepTime.add bodyTime
  refine ⟨timeDegree, gapDegree, fun input => ?_⟩
  let w := width input.length
  let m := bound input.length
  let machine := writeThroughInput P
  obtain ⟨gap, padding, fullReserve, upper, prepared⟩ := prep input
  change gap ≤ reservedGapBound P w input.length extra at upper
  have original := reserve_enough_for_blanks P w input.length
  change (extra + 1) * reserveExtra (reserveConstant P) w input.length ≤ gap at fullReserve
  rw [Nat.add_mul, Nat.one_mul] at fullReserve
  have lower : fixedPrefixReserve P w + input.length * reservePerCell P w + blankRegionReserve P w +
      extra * reserveExtra (reserveConstant P) w input.length ≤ gap := by omega
  have bytes : (instancePrefix P w).length + (inputChunks P w 0 input).length ≤ total input.length := by
    have whole := outputBound input
    change (encodeInstance P width input).length ≤ total input.length at whole
    have split := encodeInstance_eq_chunks P width input
    change encodeInstance P width input = instancePrefix P w ++
      (input.zipIdx).flatMap (fun entry => inputChunk P w entry.2 entry.1) ++ instanceSuffix P w input.length at split
    rw [split, ← inputChunks_eq] at whole
    simp only [List.length_append] at whole
    exact Nat.le_trans (Nat.le_add_right _ _) (by simpa only [Nat.add_assoc] using whole)
  have extent : m =
      released (w + 8) + (fixedPrefixGrowth P w + reservedGapBound P w input.length extra) +
      input.length * reservePerCell P w + (w + 10 + P.start.val) + (w + largestOffset P) +
      input.length + total input.length := rfl
  obtain ⟨spare, saved, used, ran⟩ := write_through_input_exact_bounds P w gap m input (inputWorkTail w input)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨leftover, padded⟩ := machine.runFrom_pad_right padding ran
  have all := (prepareReservedVocabulary P degree extra).link_continue machine (fun _ => some machine.start)
    prepared rfl padded
  have size : spare ≤ m := by omega
  exact ⟨spare, leftover, Nat.le_trans size (gapUpper input.length),
    by change blankRegionReserve P w + extra * reserveExtra (reserveConstant P) w input.length ≤ spare; omega,
    (writeRawThroughInput P degree extra).runFrom_le all (within input.length)⟩

theorem write_raw_through_input_with_reserve_polynomial (P : Program states symbols) (degree : Nat) :
    ∃ timeDegree gapDegree, ∀ input : Word, let width := Complexity.poly degree input.length
      ∃ spare padding, spare ≤ Complexity.poly gapDegree input.length ∧ blankRegionReserve P width ≤ spare ∧
        (writeRawThroughInput P degree).runFrom (Complexity.poly timeDegree input.length)
          (writeRawThroughInput P degree).start (AlphabetTape.binaryInput 5 input) =
        some (false, (afterRawPrefixTape P width spare input).pad 0 padding) := by
  simpa only [Nat.zero_mul, Nat.add_zero] using write_raw_through_input_with_copies_polynomial P degree 0

theorem write_raw_through_input_polynomial (P : Program states symbols) (degree : Nat) :
    ∃ timeDegree gapDegree, ∀ input : Word, let width := Complexity.poly degree input.length
      ∃ spare padding, spare ≤ Complexity.poly gapDegree input.length ∧
        (writeRawThroughInput P degree).runFrom (Complexity.poly timeDegree input.length)
          (writeRawThroughInput P degree).start (AlphabetTape.binaryInput 5 input) =
        some (false, (afterRawPrefixTape P width spare input).pad 0 padding) := by
  obtain ⟨timeDegree, gapDegree, writes⟩ := write_raw_through_input_with_reserve_polynomial P degree
  refine ⟨timeDegree, gapDegree, fun input => ?_⟩
  obtain ⟨gap, padding, upper, _, ran⟩ := writes input
  exact ⟨gap, padding, upper, ran⟩

end FO2PO.Decoding.GuardedWord.FormulaRawPrefix
