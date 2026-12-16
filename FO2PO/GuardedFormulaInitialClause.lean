import FO2PO.GuardedFormulaStartHeader

/-! Output clauses of the initial configuration on the formula-work tape.
The running predicate number and address digits are read from the tape. -/
namespace FO2PO.Decoding.GuardedWord.FormulaInitialClause

open FO2PO.Statements
open FO2PO.Guarded
open FO2PO.Guarded.Alternation
open FormulaComparison FormulaIndex FormulaOutput FormulaAddressNext FormulaInputCycle FormulaStartHeader

private abbrev larger : 6 ≤ 7 := by decide
private abbrev thenRun (a b : AlphabetMachine 7) := a.link b (fun _ => some b.start)

def atomCode (v : Var) (index : Nat) : Word := encodeNat 1 ++ encodeNat index ++ encodeVar v

def writeAtom (v : Var) : AlphabetMachine 7 := (appendAtom v).liftAlphabet larger

private theorem write_atom_run (v : Var) (left : List (Cell 6)) (index gap : Nat) (out : Word) :
    (writeAtom v).runFrom (atomFuelWithGap (encodeNat index).length out.length gap v) (writeAtom v).start
      (indexTape left index gap out []) = some (true, indexTape left index gap (out ++ atomCode v index) []) := by
  let p : Fin (index + 1) := ⟨index, Nat.lt_succ_self _⟩
  have wrote := (appendAtom v).liftAlphabet_run larger (append_atom_with_gap_run left [] out gap p v)
  rw [List.append_nil] at wrote
  exact run_index_unpadded (writeAtom v) wrote

theorem comparison_run_unpadded (v : Var) (fits : Bool) (done digits out : Word)
    (tail : List (Cell 6)) (index gap bound : Nat)
    (widthBound : done.length + digits.length ≤ bound)
    (indexBound : index + digits.length ≤ bound)
    (gapBound : gap ≤ bound) (room : 2 * digits.length ≤ gap)
    (outputBound : out.length + (comparisonBits v index digits fits).length ≤ bound) :
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 * digits.length ∧
      (comparisonMachine v).runFrom (comparisonFuel bound digits.length) (comparisonMachine v).start
        (comparisonTape done digits fits tail index gap out []) =
      some (false, comparisonTape (done ++ digits) [] fits tail (index + digits.length) spare
        (out ++ comparisonBits v index digits fits) []) := by
  obtain ⟨spare, smaller, spent, ran⟩ := run_comparison v fits done digits out tail [] index gap bound
    widthBound indexBound gapBound room outputBound
  rw [List.append_nil] at ran
  exact ⟨spare, smaller, spent, run_index_unpadded (comparisonMachine v) ran⟩

def literalBudget (bound : Nat) (word : Word) : Nat :=
  literalFuel (3 * bound + 3) bound word.length

def atomBudget (bound : Nat) (v : Var) : Nat := atomFuelWithGap (2 * bound + 3) bound bound v

theorem write_code_bounded (left : List (Cell 6)) (index gap bound : Nat) (out word : Word)
    (number : index ≤ bound) (space : gap ≤ bound) (written : out.length ≤ bound) :
    (appendCode word).runFrom (literalBudget bound word) (appendCode word).start
      (indexTape left index gap out []) = some (true, indexTape left index gap (out ++ word) []) := by
  have n := EncodingBounds.encodeNat_length_le index
  exact (appendCode word).runFrom_le (append_code_run left index gap out word)
    (literalFuel_le (by omega) written (Nat.le_refl _))

theorem write_atom_bounded (v : Var) (left : List (Cell 6)) (index gap bound : Nat) (out : Word)
    (number : index ≤ bound) (space : gap ≤ bound) (written : out.length ≤ bound) :
    (writeAtom v).runFrom (atomBudget bound v) (writeAtom v).start
      (indexTape left index gap out []) = some (true, indexTape left index gap (out ++ atomCode v index) []) := by
  have n := EncodingBounds.encodeNat_length_le index
  have time : atomFuelWithGap (encodeNat index).length out.length gap v ≤ atomBudget bound v := by
    cases v <;> exact atomFuel_le (show (encodeNat index).length ≤ 2 * bound + 3 by omega) written space _
  exact (writeAtom v).runFrom_le (write_atom_run v left index gap out) time

private def writeLabel (before after : Word) : AlphabetMachine 7 :=
  thenRun (thenRun (appendCode before) (writeAtom .x)) (appendCode after)

private def resetAfterLabel (before after : Word) : AlphabetMachine 7 :=
  thenRun (writeLabel before after) resetIndex

/-- Emit a fixed opening, the initial-configuration label, a fixed
separator, and the address test specified by the digits on tape. -/
def writeLabelTest (before after : Word) : AlphabetMachine 7 :=
  thenRun (resetAfterLabel before after) (comparisonMachine .x)

private def labelTestCode (before after digits : Word) (fits : Bool) : Word :=
  ((before ++ atomCode .x (digits.length + 8)) ++ after) ++ comparisonBits .x 0 digits fits

def labelTestFuel (before after : Word) (width bound : Nat) : Nat :=
  ((literalBudget bound before + atomBudget bound .x + literalBudget bound after) +
    (2 * (2 * bound + 3) + 1)) + comparisonFuel bound width

theorem write_label_test_run (before after digits out : Word) (fits : Bool) (tail : List (Cell 6))
    (gap bound : Nat) (room : 2 * digits.length ≤ gap) (number : digits.length + 8 ≤ bound)
    (space : released (digits.length + 8) + gap ≤ bound)
    (written : out.length + (labelTestCode before after digits fits).length ≤ bound) :
    ∃ spare, spare ≤ released (digits.length + 8) + gap ∧ gap ≤ spare + 2 * digits.length ∧
      (writeLabelTest before after).runFrom (labelTestFuel before after digits.length bound)
        (writeLabelTest before after).start (comparisonTape [] digits fits tail (digits.length + 8) gap out []) =
      some (false, comparisonTape digits [] fits tail digits.length spare
        (out ++ labelTestCode before after digits fits) []) := by
  let initial := digits.length + 8
  let left := addressField [] digits fits tail
  let resetGap := released initial + gap
  let pre := out ++ before
  let labeled := pre ++ atomCode .x initial
  let openTest := labeled ++ after
  have outBound : openTest.length + (comparisonBits .x 0 digits fits).length ≤ bound := by
    simpa only [openTest, labeled, pre, initial, labelTestCode, List.length_append, Nat.add_assoc] using written
  have fixed := write_code_bounded left initial gap bound out before number (by omega) (by omega)
  have atom := write_atom_bounded .x left initial gap bound pre number (by omega)
    (by simp only [openTest, labeled, List.length_append] at outBound; omega)
  have both := (appendCode before).link_continue (writeAtom .x) (fun _ => some (writeAtom .x).start) fixed rfl atom
  have sep := write_code_bounded left initial gap bound labeled after number (by omega)
    (by simp only [openTest, List.length_append] at outBound; omega)
  have label := (thenRun (appendCode before) (writeAtom .x)).link_continue (appendCode after)
    (fun _ => some (appendCode after).start) both rfl sep
  have cleared := reset_index_run left [] initial gap openTest
  have time : resetFuel initial ≤ 2 * (2 * bound + 3) + 1 := by
    have h := EncodingBounds.encodeNat_length_le initial
    unfold resetFuel
    omega
  have reset := (writeLabel before after).link_continue resetIndex (fun _ => some resetIndex.start)
    label rfl (resetIndex.runFrom_le cleared time)
  obtain ⟨spare, smaller, spent, compared⟩ := comparison_run_unpadded .x fits [] digits openTest tail
    0 resetGap bound (by simp; omega) (by omega) space (by omega) outBound
  have joined := (resetAfterLabel before after).link_continue (comparisonMachine .x)
    (fun _ => some (comparisonMachine .x).start) reset rfl compared
  refine ⟨spare, smaller, ?_, ?_⟩
  · dsimp only [resetGap] at spent
    omega
  · simp only [List.nil_append, Nat.zero_add, pre, labeled, openTest, initial, List.append_assoc] at joined
    simp only [labelTestCode, List.append_assoc]
    exact joined

private def headOpen : Word :=
  Operator.and.source ++ Operator.neg.source ++ (Operator.some .x).source ++ Operator.and.source

private def headLabelSep : Word := Operator.and.source
private def headResult : Word := Operator.neg.source ++ Operator.and.source
private def headClose : Word := Operator.and.source

def initialHeadCode (width q : Nat) : Word :=
  (((labelTestCode headOpen headLabelSep (addressDigits width 0) true ++ headResult) ++
    atomCode .x (width + 9)) ++ atomCode .x (width + 10 + q)) ++ headClose

theorem initialHeadCode_eq (P : Program states symbols) (width : Nat) :
    initialHeadCode width P.start.val =
      Operator.and.source ++ encodeSyntax (Addresses.initialHead (initialTag width states symbols)
        (headTag width states symbols) (stateTag width symbols P.start) (addressTags width states symbols)) ++
      Operator.and.source := by
  let ps := addressTags width states symbols
  have size : ps.length = width := by simp [ps, addressTags]
  have high := highAddress_zero width
  have compared := comparisonBits_eq .x ps 0 0 (FormulaInputCell.addressTags_numbered width states symbols)
  rw [size, high] at compared
  have i : (initialTag width states symbols).val = width + 8 := rfl
  have h : (headTag width states symbols).val = width + 9 := rfl
  have q : (stateTag width symbols P.start).val = width + 10 + P.start.val := rfl
  simp only [initialHeadCode, labelTestCode, addressDigits_length, ← i, ← h, ← q,
    show comparisonBits .x 0 (addressDigits width 0) true =
      encodeSyntax (Addresses.equalTo .x ps 0) from compared]
  change _ = Operator.and.source ++ encodeSyntax
    (.neg (.some .x (.and (.atom (initialTag width states symbols) .x) (.and
      (Addresses.equalTo .x ps 0)
      (.neg (.and (.atom (headTag width states symbols) .x) (.atom (stateTag width symbols P.start) .x))))))) ++
    Operator.and.source
  simp [headOpen, headLabelSep, headResult, headClose, atomCode, Operator.source, encodeSyntax, List.append_assoc]


private def headAtoms (q : Nat) : AlphabetMachine 7 :=
  thenRun
    (thenRun (thenRun (offsetIndex 9) (appendCode headResult)) (writeAtom .x))
    (thenRun (offsetIndex (q + 1)) (writeAtom .x))

private def closeInitialHead : AlphabetMachine 7 :=
  thenRun (thenRun (appendCode headClose) unmarkAddress) restoreInitialIndex

def writeInitialHead (q : Nat) : AlphabetMachine 7 :=
  thenRun (thenRun (writeLabelTest headOpen headLabelSep) (headAtoms q)) closeInitialHead

private def headAtomsFuel (q bound : Nat) : Nat :=
  ((offsetFuel 9 bound + literalBudget bound headResult) + atomBudget bound .x) +
    (offsetFuel (q + 1) bound + atomBudget bound .x)

def initialHeadFuel (q width bound : Nat) : Nat :=
  (labelTestFuel headOpen headLabelSep width bound + headAtomsFuel q bound) +
    ((literalBudget bound headClose + (2 * width + 5)) + restoreFuel bound width)

def initialHeadReserve (q width : Nat) : Nat :=
  2 * width + 2 * (10 + q) + 2 * (width + 8)

set_option maxHeartbeats 600000 in
/-- Write the initial-head clause and return to the initial-label numeral
with the zero address unmarked. The bound covers the output and work field. -/
theorem write_initial_head_run (q width gap bound : Nat) (out : Word) (tail : List (Cell 6))
    (room : initialHeadReserve q width ≤ gap)
    (indexBound : width + 10 + q ≤ bound)
    (space : released (width + 8) + gap ≤ bound)
    (written : out.length + (initialHeadCode width q).length ≤ bound) :
    ∃ spare, spare ≤ released (width + 10 + q) + (released (width + 8) + gap) ∧
      gap ≤ spare + initialHeadReserve q width ∧
      (writeInitialHead q).runFrom (initialHeadFuel q width bound) (writeInitialHead q).start
        (comparisonTape [] (addressDigits width 0) true tail (width + 8) gap out []) =
      some (true, comparisonTape [] (addressDigits width 0) true tail (width + 8) spare
        (out ++ initialHeadCode width q) []) := by
  let digits := addressDigits width 0
  let labelCode := labelTestCode headOpen headLabelSep digits true
  let start := out ++ labelCode
  let opposed := start ++ headResult
  let withHead := opposed ++ atomCode .x (width + 9)
  let withState := withHead ++ atomCode .x (width + 10 + q)
  let complete := withState ++ headClose
  let marked := addressField digits [] true tail
  have len : digits.length = width := addressDigits_length _ _
  have extent : complete.length ≤ bound := by
    simpa only [complete, withState, withHead, opposed, start, labelCode, digits, initialHeadCode,
      List.length_append, Nat.add_assoc] using written
  have headExtent : withState.length ≤ bound := by
    simp only [complete, List.length_append] at extent
    omega
  have prefixExtent : start.length ≤ bound := by
    simp only [withState, withHead, opposed, List.length_append] at headExtent
    omega
  have opposedExtent : opposed.length ≤ bound := by
    simp only [withState, withHead, List.length_append] at headExtent
    omega
  have middleExtent : withHead.length ≤ bound := by
    simp only [withState, List.length_append] at headExtent
    omega
  unfold initialHeadReserve at room
  obtain ⟨g₁, g₁Le, g₁Spent, label⟩ := write_label_test_run headOpen headLabelSep digits out true tail gap bound
    (by rw [len]; omega) (by rw [len]; omega) (by rwa [len])
    (by simpa only [start, List.length_append] using prefixExtent)
  rw [len] at g₁Le g₁Spent label
  obtain ⟨g₂, g₂Le, g₂Spent, headNum⟩ :=
    offset_index_run marked [] start 9 width g₁ bound (by omega) (by omega)
  have result := write_code_bounded marked (width + 9) g₂ bound start headResult
    (by omega) (by omega) prefixExtent
  have head := write_atom_bounded .x marked (width + 9) g₂ bound opposed
    (by omega) (by omega) opposedExtent
  have labeledHead := (offsetIndex 9).link_continue (appendCode headResult)
    (fun _ => some (appendCode headResult).start) headNum rfl result
  have headDone := (thenRun (offsetIndex 9) (appendCode headResult)).link_continue (writeAtom .x)
    (fun _ => some (writeAtom .x).start) labeledHead rfl head
  obtain ⟨g₃, g₃Le, g₃Spent, stateNum⟩ :=
    offset_index_run marked [] withHead (q + 1) (width + 9) g₂ bound (by omega) (by omega)
  have stateIndex : width + 9 + (q + 1) = width + 10 + q := by omega
  rw [stateIndex] at stateNum
  have state := write_atom_bounded .x marked (width + 10 + q) g₃ bound withHead
    indexBound (by omega) middleExtent
  have stateDone := (offsetIndex (q + 1)).link_continue (writeAtom .x)
    (fun _ => some (writeAtom .x).start) stateNum rfl state
  have atoms := (thenRun (thenRun (offsetIndex 9) (appendCode headResult)) (writeAtom .x)).link_continue
    (thenRun (offsetIndex (q + 1)) (writeAtom .x)) (fun _ => some (thenRun (offsetIndex (q + 1)) (writeAtom .x)).start)
    headDone rfl stateDone
  have throughAtoms := (writeLabelTest headOpen headLabelSep).link_continue (headAtoms q)
    (fun _ => some (headAtoms q).start) label rfl atoms
  have closing := write_code_bounded marked (width + 10 + q) g₃ bound withState headClose
    indexBound (by omega) headExtent
  have clean := run_unmark_address digits true (width + 10 + q) g₃ complete tail []
  rw [len] at clean
  have unmarked := (appendCode headClose).link_continue unmarkAddress (fun _ => some unmarkAddress.start)
    closing rfl clean
  obtain ⟨spare, saved, restoreSpent, restored⟩ := run_restore digits complete true tail [] (width + 10 + q) g₃ bound
    indexBound (by rw [len]; omega) (by rw [len]; omega)
  rw [len] at restored restoreSpent
  have returned := (thenRun (appendCode headClose) unmarkAddress).link_continue restoreInitialIndex
    (fun _ => some restoreInitialIndex.start) unmarked rfl restored
  have done := (thenRun (writeLabelTest headOpen headLabelSep) (headAtoms q)).link_continue closeInitialHead
    (fun _ => some closeInitialHead.start) throughAtoms rfl returned
  refine ⟨spare, by omega, by unfold initialHeadReserve; omega, ?_⟩
  simp only [labelCode, start, opposed, withHead, withState, complete, digits, List.append_assoc] at done
  simp only [initialHeadCode, List.append_assoc]
  exact done

theorem literalBudget_polynomial (word : Word) {bound : Nat → Nat} (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => literalBudget (bound n) word) := by
  let c := Complexity.HasPolyBound.const
  unfold literalBudget literalFuel roundFuel
  exact (c (word.length + 1)).mul (((c 2).mul ((((c 3).mul hb).add (c 3)).add
    (hb.add (c word.length)))).add (c 5))

theorem atomBudget_polynomial (v : Var) {bound : Nat → Nat} (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => atomBudget (bound n) v) :=
  by
    unfold atomBudget atomFuelWithGap literalFuel copyFuelWithGap roundFuel
    repeat first
      | exact hb
      | apply Complexity.HasPolyBound.const
      | apply Complexity.HasPolyBound.add
      | apply Complexity.HasPolyBound.mul

theorem offsetFuel_polynomial (offset : Nat) {bound : Nat → Nat} (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => offsetFuel offset (bound n)) := by
  let c := Complexity.HasPolyBound.const
  unfold offsetFuel
  exact (c 1).add ((c offset).mul ((((c 3).add ((c 5).mul (((c 2).mul hb).add (c 3)))).add
    (c 18)).add (c 3)))

theorem labelTestFuel_polynomial (before after : Word) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => labelTestFuel before after (width n) (bound n)) := by
  let c := Complexity.HasPolyBound.const
  have reset := (((c 2).mul (((c 2).mul hb).add (c 3))).add (c 1))
  exact ((((literalBudget_polynomial before hb).add (atomBudget_polynomial .x hb)).add
    (literalBudget_polynomial after hb)).add reset).add (comparisonFuel_polynomial hb hw)

theorem initialHeadFuel_polynomial (q : Nat) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => initialHeadFuel q (width n) (bound n)) := by
  let c := Complexity.HasPolyBound.const
  have left := labelTestFuel_polynomial headOpen headLabelSep hw hb
  have atom := atomBudget_polynomial .x hb
  have atoms := (((offsetFuel_polynomial 9 hb).add (literalBudget_polynomial headResult hb)).add atom).add
    ((offsetFuel_polynomial (q + 1) hb).add atom)
  have unmark := ((c 2).mul hw).add (c 5)
  exact (left.add atoms).add (((literalBudget_polynomial headClose hb).add unmark).add (restoreFuel_polynomial hb hw))

theorem initial_head_clause_run (P : Program states symbols) (width gap bound : Nat) (input out : Word) (tail : List (Cell 6))
    (room : initialHeadReserve P.start.val width ≤ gap)
    (indexBound : width + 10 + P.start.val ≤ bound)
    (space : released (width + 8) + gap ≤ bound)
    (written : out.length + (Operator.and.source ++ encodeSyntax
      (Addresses.initialHead (initialTag width states symbols) (headTag width states symbols)
        (stateTag width symbols P.start) (addressTags width states symbols)) ++ Operator.and.source).length ≤ bound) :
    ∃ spare, spare ≤ released (width + 10 + P.start.val) + (released (width + 8) + gap) ∧
      gap ≤ spare + initialHeadReserve P.start.val width ∧
      (writeInitialHead P.start.val).runFrom (initialHeadFuel P.start.val width bound)
        (writeInitialHead P.start.val).start
        (FormulaInputStream.inputTape width 0 [] input tail gap out []) =
      some (true, FormulaInputStream.inputTape width 0 [] input tail spare (out ++
        (Operator.and.source ++ encodeSyntax (Addresses.initialHead (initialTag width states symbols)
          (headTag width states symbols) (stateTag width symbols P.start) (addressTags width states symbols)) ++
          Operator.and.source)) []) := by
  have high := highAddress_zero width
  simp only [FormulaInputStream.inputTape, high, decide_true]
  rw [← initialHeadCode_eq P width] at written ⊢
  exact write_initial_head_run P.start.val width gap bound out (FormulaInputStream.inputField [] input tail)
    room indexBound space written


private def spineFirstOpen : Word :=
  Operator.and.source ++ Operator.and.source ++ Operator.and.source ++
    (Operator.some .x).source ++ Operator.and.source

def spineFirstCode (width : Nat) : Word :=
  labelTestCode spineFirstOpen [] (List.replicate width true) true

private def spineFirstClause (width states symbols : Nat) : Word :=
  Operator.and.source ++ Operator.and.source ++ Operator.and.source ++
    encodeSyntax (.some .x (.and (.atom (initialTag width states symbols) .x)
      (Addresses.equalTo .x (addressTags width states symbols) (2 ^ width - 1))))

theorem spineFirstCode_eq (width states symbols : Nat) :
    spineFirstCode width = spineFirstClause width states symbols := by
  let ps := addressTags width states symbols
  have size : ps.length = width := by simp [ps, addressTags]
  have comparison := comparisonBits_eq .x ps 0 (2 ^ width - 1)
    (FormulaInputCell.addressTags_numbered width states symbols)
  rw [size, (last_address width).1, (last_address width).2] at comparison
  have initial : (initialTag width states symbols).val = width + 8 := rfl
  simp only [spineFirstCode, labelTestCode, List.length_replicate, ← initial, List.append_nil,
    show comparisonBits .x 0 (List.replicate width true) true =
      encodeSyntax (Addresses.equalTo .x ps (2 ^ width - 1)) from comparison]
  simp [spineFirstClause, spineFirstOpen, ps, atomCode, Operator.source, encodeSyntax, List.append_assoc]

private def throughSpineTest (value : Bool) (before after : Word) : AlphabetMachine 7 :=
  thenRun (fillAddress value) (writeLabelTest before after)

private def spineTest (value : Bool) (before after : Word) : AlphabetMachine 7 :=
  thenRun (thenRun (throughSpineTest value before after) (fillAddress false)) restoreInitialIndex

private def spineTestFuel (before after : Word) (width bound : Nat) : Nat :=
  (((2 * width + 5) + labelTestFuel before after width bound) + (2 * width + 5)) +
    restoreFuel bound width

def spineTestReserve (width : Nat) : Nat := 2 * width + 2 * (width + 8)

private theorem run_spine_test (value : Bool) (before after : Word) (width gap bound : Nat)
    (out : Word) (tail : List (Cell 6))
    (room : spineTestReserve width ≤ gap)
    (number : width + 8 ≤ bound)
    (space : released (width + 8) + gap ≤ bound)
    (written : out.length + (labelTestCode before after (List.replicate width value) true).length ≤ bound) :
    ∃ spare, spare ≤ released width + (released (width + 8) + gap) ∧
      gap ≤ spare + spineTestReserve width ∧
      (spineTest value before after).runFrom (spineTestFuel before after width bound) (spineTest value before after).start
        (comparisonTape [] (addressDigits width 0) true tail (width + 8) gap out []) =
      some (true, comparisonTape [] (addressDigits width 0) true tail (width + 8) spare
        (out ++ labelTestCode before after (List.replicate width value) true) []) := by
  let digits := List.replicate width value
  let prefixOut := out ++ labelTestCode before after digits true
  have set := run_fill_address value true [] (addressDigits width 0) (width + 8) gap out tail []
  simp only [List.length_nil, addressDigits_length, Nat.zero_add] at set
  unfold spineTestReserve at room
  obtain ⟨middle, upper, spent, compared⟩ := write_label_test_run before after digits out true tail gap bound
    (by simp [digits]; omega) (by simpa [digits] using number) (by simpa [digits] using space) written
  have len : digits.length = width := by simp [digits]
  rw [len] at upper spent compared
  have began := (fillAddress value).link_continue (writeLabelTest before after)
    (fun _ => some (writeLabelTest before after).start) set rfl compared
  have zeroed := run_fill_address false true digits [] width middle prefixOut tail []
  simp only [List.length_nil, len, Nat.add_zero, ← addressDigits_zero] at zeroed
  have filled := (throughSpineTest value before after).link_continue (fillAddress false)
    (fun _ => some (fillAddress false).start) began rfl zeroed
  obtain ⟨spare, remains, restoreSpent, restored⟩ := run_restore (addressDigits width 0) prefixOut true tail [] width middle bound
    (by omega) (by simp; omega) (by simp; omega)
  simp only [addressDigits_length] at restored restoreSpent
  have joined := (thenRun (throughSpineTest value before after) (fillAddress false)).link_continue restoreInitialIndex
    (fun _ => some restoreInitialIndex.start) filled rfl restored
  exact ⟨spare, by omega, by unfold spineTestReserve; omega, joined⟩

private theorem spineTestFuel_polynomial (before after : Word) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => spineTestFuel before after (width n) (bound n)) := by
  let c := Complexity.HasPolyBound.const
  have sweep := ((c 2).mul hw).add (c 5)
  exact ((sweep.add (labelTestFuel_polynomial before after hw hb)).add sweep).add
    (restoreFuel_polynomial hb hw)

def writeSpineFirst : AlphabetMachine 7 := spineTest true spineFirstOpen []

def spineFirstFuel (width bound : Nat) : Nat := spineTestFuel spineFirstOpen [] width bound

theorem write_spine_first_run (width gap bound : Nat) (out : Word) (tail : List (Cell 6))
    (room : spineTestReserve width ≤ gap)
    (number : width + 8 ≤ bound)
    (space : released (width + 8) + gap ≤ bound)
    (written : out.length + (spineFirstCode width).length ≤ bound) :
    ∃ spare, spare ≤ released width + (released (width + 8) + gap) ∧
      gap ≤ spare + spineTestReserve width ∧
      writeSpineFirst.runFrom (spineFirstFuel width bound) writeSpineFirst.start
        (comparisonTape [] (addressDigits width 0) true tail (width + 8) gap out []) =
      some (true, comparisonTape [] (addressDigits width 0) true tail (width + 8) spare
        (out ++ spineFirstCode width) []) :=
  run_spine_test true spineFirstOpen [] width gap bound out tail room number space written

theorem spineFirstFuel_polynomial {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => spineFirstFuel (width n) (bound n)) :=
  spineTestFuel_polynomial spineFirstOpen [] hw hb


private def spineSecondOpen : Word := Operator.neg.source ++ (Operator.some .x).source ++ Operator.and.source
private def spineSecondSep : Word := Operator.and.source ++ Operator.neg.source
private def spineMove : Word := Operator.neg.source ++ (Operator.move .x false).source ++ Operator.and.source

def spineBeforeSuccessorCode (width : Nat) : Word :=
  (labelTestCode spineSecondOpen spineSecondSep (List.replicate width false) true ++ spineMove) ++
    atomCode .y (width + 8)

def writeSpineBeforeSuccessor : AlphabetMachine 7 :=
  thenRun (thenRun (spineTest false spineSecondOpen spineSecondSep) (appendCode spineMove)) (writeAtom .y)

def spineBeforeSuccessorFuel (width bound : Nat) : Nat :=
  (spineTestFuel spineSecondOpen spineSecondSep width bound + literalBudget bound spineMove) + atomBudget bound .y

theorem write_spine_before_successor_run (width gap bound : Nat) (out : Word) (tail : List (Cell 6))
    (room : spineTestReserve width ≤ gap)
    (number : width + 8 ≤ bound)
    (space : released width + (released (width + 8) + gap) ≤ bound)
    (written : out.length + (spineBeforeSuccessorCode width).length ≤ bound) :
    ∃ spare, spare ≤ released width + (released (width + 8) + gap) ∧
      gap ≤ spare + spineTestReserve width ∧
      writeSpineBeforeSuccessor.runFrom (spineBeforeSuccessorFuel width bound) writeSpineBeforeSuccessor.start
        (comparisonTape [] (addressDigits width 0) true tail (width + 8) gap out []) =
      some (true, comparisonTape [] (addressDigits width 0) true tail (width + 8) spare
        (out ++ spineBeforeSuccessorCode width) []) := by
  let tested := out ++ labelTestCode spineSecondOpen spineSecondSep (List.replicate width false) true
  let moved := tested ++ spineMove
  let left := addressField [] (addressDigits width 0) true tail
  have extent : moved.length ≤ bound := by
    simp only [spineBeforeSuccessorCode, List.length_append] at written
    simp only [moved, tested, List.length_append]
    omega
  have earlierBound : tested.length ≤ bound := by
    simp only [moved, List.length_append] at extent
    omega
  obtain ⟨spare, upper, spent, testedRun⟩ := run_spine_test false spineSecondOpen spineSecondSep width gap bound
    out tail room number (by omega) (by simpa only [tested, List.length_append] using earlierBound)
  have movedRun := write_code_bounded left (width + 8) spare bound tested spineMove number (by omega) earlierBound
  have withMove := (spineTest false spineSecondOpen spineSecondSep).link_continue (appendCode spineMove)
    (fun _ => some (appendCode spineMove).start) testedRun rfl movedRun
  have y := write_atom_bounded .y left (width + 8) spare bound moved number (by omega) extent
  have all := (thenRun (spineTest false spineSecondOpen spineSecondSep) (appendCode spineMove)).link_continue
    (writeAtom .y) (fun _ => some (writeAtom .y).start) withMove rfl y
  refine ⟨spare, upper, spent, ?_⟩
  simp only [spineBeforeSuccessorCode, List.append_assoc]
  simp only [moved, tested, List.append_assoc] at all
  exact all

theorem spineBeforeSuccessorFuel_polynomial {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => spineBeforeSuccessorFuel (width n) (bound n)) :=
  ((spineTestFuel_polynomial spineSecondOpen spineSecondSep hw hb).add
    (literalBudget_polynomial spineMove hb)).add (atomBudget_polynomial .y hb)

theorem initialSpine_prefix_eq (width states symbols : Nat) :
    Operator.and.source ++ Operator.and.source ++ encodeSyntax
      (Addresses.initialSpine (initialTag width states symbols) (addressTags width states symbols)) =
    spineFirstCode width ++ spineBeforeSuccessorCode width ++
      encodeSyntax (Addresses.successor .x .y (addressTags width states symbols)) := by
  let ps := addressTags width states symbols
  have size : ps.length = width := by simp [ps, addressTags]
  have addressZero := comparisonBits_eq .x ps 0 0 (FormulaInputCell.addressTags_numbered width states symbols)
  rw [size, addressDigits_zero, highAddress_zero] at addressZero
  have initial : (initialTag width states symbols).val = width + 8 := rfl
  have number : 2 ^ ps.length - 1 = 2 ^ width - 1 := by rw [size]
  rw [spineFirstCode_eq width states symbols]
  unfold Addresses.initialSpine
  change Operator.and.source ++ Operator.and.source ++ encodeSyntax
    (.and (.some .x (.and (.atom (initialTag width states symbols) .x)
      (Addresses.equalTo .x ps (2 ^ ps.length - 1))))
      (.neg (.some .x (.and (.atom (initialTag width states symbols) .x)
        (.and (.neg (Addresses.equalTo .x ps 0)) (.neg (.move .x false (.and
          (.atom (initialTag width states symbols) .y) (Addresses.successor .x .y ps))))))))) = _
  rw [number]
  simp only [spineBeforeSuccessorCode, labelTestCode, List.length_replicate, ← initial,
    show comparisonBits .x 0 (List.replicate width false) true =
      encodeSyntax (Addresses.equalTo .x ps 0) from addressZero]
  simp [spineFirstClause, spineSecondOpen, spineSecondSep, spineMove, atomCode, ps,
    Operator.source, encodeSyntax, List.append_assoc]

/-- The fixed front of the target has a single remaining syntax segment
between the two verified parts of the initial chain and the head clause. -/
theorem instancePrefix_clauses (P : Program states symbols) (width : Nat) :
    instancePrefix P width =
      vocabularyCode states symbols width ++ spineFirstCode width ++ spineBeforeSuccessorCode width ++
      encodeSyntax (Addresses.successor .x .y (addressTags width states symbols)) ++ initialHeadCode width P.start.val := by
  calc
    _ = vocabularyCode states symbols width ++
        (Operator.and.source ++ Operator.and.source ++ encodeSyntax
          (Addresses.initialSpine (initialTag width states symbols) (addressTags width states symbols))) ++
        initialHeadCode width P.start.val := by
      rw [initialHeadCode_eq P]
      simp [instancePrefix, vocabularyCode, List.append_assoc]
    _ = _ := by rw [initialSpine_prefix_eq]; simp only [List.append_assoc]


def writeSpineOpening : AlphabetMachine 7 := thenRun writeSpineFirst writeSpineBeforeSuccessor

def spineOpeningFuel (width bound : Nat) : Nat :=
  spineFirstFuel width bound + spineBeforeSuccessorFuel width bound

theorem write_spine_opening_run (width gap bound : Nat) (out : Word) (tail : List (Cell 6))
    (room : 2 * spineTestReserve width ≤ gap)
    (number : width + 8 ≤ bound)
    (space : 2 * (released width + released (width + 8)) + gap ≤ bound)
    (written : out.length + (spineFirstCode width ++ spineBeforeSuccessorCode width).length ≤ bound) :
    ∃ spare, spare ≤ 2 * (released width + released (width + 8)) + gap ∧
      gap ≤ spare + 2 * spineTestReserve width ∧
      writeSpineOpening.runFrom (spineOpeningFuel width bound) writeSpineOpening.start
        (comparisonTape [] (addressDigits width 0) true tail (width + 8) gap out []) =
      some (true, comparisonTape [] (addressDigits width 0) true tail (width + 8) spare
        (out ++ (spineFirstCode width ++ spineBeforeSuccessorCode width)) []) := by
  simp only [List.length_append] at written
  obtain ⟨middle, upper, spent, first⟩ := write_spine_first_run width gap bound out tail
    (by omega) number (by omega) (by omega)
  obtain ⟨spare, lastUpper, lastSpent, second⟩ :=
    write_spine_before_successor_run width middle bound (out ++ spineFirstCode width) tail
      (by omega) number (by omega) (by simp only [List.length_append]; omega)
  have both := writeSpineFirst.link_continue writeSpineBeforeSuccessor
    (fun _ => some writeSpineBeforeSuccessor.start) first rfl second
  rw [List.append_assoc] at both
  exact ⟨spare, by omega, by omega, both⟩

theorem spineOpeningFuel_polynomial {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => spineOpeningFuel (width n) (bound n)) :=
  (spineFirstFuel_polynomial hw hb).add (spineBeforeSuccessorFuel_polynomial hw hb)

end FO2PO.Decoding.GuardedWord.FormulaInitialClause
