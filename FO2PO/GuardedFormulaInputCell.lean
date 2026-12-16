import FO2PO.GuardedFormulaComparison
import FO2PO.GuardedFormulaIndexReset
import FO2PO.GuardedFormulaAddressNext

/-! Write the conjunct for one input cell of the initial configuration.
The machine is uniform in the address width and the cell address. Its
only numeric control parameter is the compile-time symbol offset. -/
namespace FO2PO.Decoding.GuardedWord.FormulaInputCell

open FO2PO.Statements
open FO2PO.Guarded
open FormulaIndex FormulaComparison FormulaOutput
open FO2PO.Guarded.Alternation

private abbrev larger : 6 ≤ 7 := by decide
private abbrev thenRun (A B : AlphabetMachine 7) : AlphabetMachine 7 :=
  A.link B (fun _ => some B.start)

private def atomWord (index : Nat) : Word := encodeNat 1 ++ encodeNat index ++ encodeVar .x

private def inputPrefix : Word :=
  Operator.and.source ++ Operator.neg.source ++ (Operator.some .x).source ++ Operator.and.source

private def beforeAddress : Word := Operator.and.source
private def afterAddress : Word := Operator.neg.source

private def aroundAtom (before after : Word) : AlphabetMachine 7 :=
  thenRun (thenRun ((appendLiteral before).liftAlphabet larger) ((appendAtom .x).liftAlphabet larger))
    ((appendLiteral after).liftAlphabet larger)

private def decorated (before after : Word) (index : Nat) : Word :=
  before ++ atomWord index ++ after

private def decorationFuel (before after : Word) (size gap output : Nat) : Nat :=
  literalFuel (size + gap) output before.length +
    atomFuelWithGap size (output + before.length) gap .x +
    literalFuel (size + gap) (output + before.length + (encodeNat 1).length + size + 1) after.length

private theorem aroundAtom_run (before after out : Word) (left padding : List (Cell 6))
    (index gap : Nat) :
    (aroundAtom before after).runFrom (decorationFuel before after (encodeNat index).length gap out.length)
      (aroundAtom before after).start
      (indexTape left index gap out (List.replicate (decorated before after index).length 0 ++ padding)) =
    some (true, indexTape left index gap (out ++ decorated before after index) padding) := by
  let p : Fin (index + 1) := ⟨index, Nat.lt_succ_self _⟩
  let lastPadding := List.replicate after.length (0 : Cell 6) ++ padding
  let atomPadding := List.replicate (atomWord index).length (0 : Cell 6) ++ lastPadding
  have first := (appendLiteral before).liftAlphabet_run larger
    (append_literal_with_gap_run left atomPadding (encodeNat index) out before gap)
  have middle := (appendAtom .x).liftAlphabet_run larger
    (append_atom_with_gap_run left lastPadding (out ++ before) gap p .x)
  have last := (appendLiteral after).liftAlphabet_run larger
    (append_literal_with_gap_run left padding (encodeNat index) (out ++ before ++ atomWord index) after gap)
  have joined := ((appendLiteral before).liftAlphabet larger).link_continue
    ((appendAtom .x).liftAlphabet larger) (fun _ => some ((appendAtom .x).liftAlphabet larger).start)
    first rfl middle
  have result := (thenRun ((appendLiteral before).liftAlphabet larger) ((appendAtom .x).liftAlphabet larger)).link_continue
    ((appendLiteral after).liftAlphabet larger) (fun _ => some ((appendLiteral after).liftAlphabet larger).start)
    joined rfl last
  have reserve : List.replicate before.length (0 : Cell 6) ++ atomPadding =
      List.replicate (decorated before after index).length 0 ++ padding := by
    simp only [atomPadding, lastPadding, decorated, List.length_append, ← List.append_assoc,
      List.replicate_append_replicate, Nat.add_assoc]
  simp only [aroundAtom, decorationFuel, indexTape, reserve, List.length_append, atomWord,
    encodeVar, List.length_singleton, decorated, List.append_assoc, Nat.add_assoc, p] at result ⊢
  exact result

private theorem decorationFuel_le (before after : Word) {n gap output bound : Nat}
    (hn : n ≤ 2 * bound + 3) (hg : gap ≤ bound) (ho : output ≤ bound) :
    decorationFuel before after n gap output ≤ decorationFuel before after (2 * bound + 3) bound bound := by
  unfold decorationFuel
  exact Nat.add_le_add (Nat.add_le_add (literalFuel_le (by omega) ho (Nat.le_refl _))
    (atomFuel_le hn (by omega) hg .x)) (literalFuel_le (by omega) (by omega) (Nat.le_refl _))

private def prefixMachine : AlphabetMachine 7 := aroundAtom inputPrefix beforeAddress
private def suffixMachine : AlphabetMachine 7 := aroundAtom afterAddress []

private def throughReset : AlphabetMachine 7 := thenRun prefixMachine resetIndex
private def throughAddress : AlphabetMachine 7 := thenRun throughReset (comparisonMachine .x)
private def throughSymbol (offset : Nat) : AlphabetMachine 7 := thenRun throughAddress (offsetIndex offset)

def inputCellMachine (offset : Nat) : AlphabetMachine 7 := thenRun (throughSymbol offset) suffixMachine

/-- Exact word written by the prepared-tape input-cell program. -/
def cellEncoding (width address offset : Nat) : Word :=
  decorated inputPrefix beforeAddress (width + 8) ++
    comparisonBits .x 0 (addressDigits width address) (decide (highAddress width address = 0)) ++
    decorated afterAddress [] (width + offset)

theorem addressTags_numbered (width states symbols j : Nat)
    (h : j < (addressTags width states symbols).length) :
    ((addressTags width states symbols)[j]'h).val = 0 + j := by
  let f : Fin width → Vocab width states symbols := fun i => Name.index (.address i)
  have hm : j < ((List.finRange width).map f).length := h
  have hj : j < (List.finRange width).length := by simpa only [List.length_map] using hm
  calc
    _ = (f ((List.finRange width)[j]'hj)).val := congrArg Fin.val (List.getElem_map f (h := hm))
    _ = j := by rw [List.getElem_finRange] <;> rfl
    _ = 0 + j := (Nat.zero_add _).symm

private theorem inputSyntax (label symbol : Fin n) (ps : List (Fin n)) (address : Nat) :
    Addresses.initialInputCell label symbol ps address =
      .neg (.some .x (.and (.atom label .x) (.and (Addresses.equalTo .x ps address) (.neg (.atom symbol .x))))) :=
  rfl

theorem cellEncoding_eq_inputChunk (P : Program states symbols) (width address : Nat) (b : Bool) :
    cellEncoding width address (10 + states + (P.inputSymbol b).val) = inputChunk P width address b := by
  let ps := addressTags width states symbols
  have arity : ps.length = width := by simp [ps, addressTags]
  have addressWord := comparisonBits_eq .x ps 0 address (addressTags_numbered width states symbols)
  rw [arity] at addressWord
  have symbolNumber : (symbolTag width states (P.inputSymbol b)).val =
      width + (10 + states + (P.inputSymbol b).val) := by
    change width + 10 + states + (P.inputSymbol b).val = _
    omega
  have initialNumber : (initialTag width states symbols).val = width + 8 := rfl
  rw [cellEncoding, addressWord, inputChunk, inputSyntax, ← initialNumber, ← symbolNumber]
  simp [ps, decorated, inputPrefix, beforeAddress, afterAddress, atomWord, Operator.source, encodeSyntax,
    List.append_assoc]

/-- A common time bound for both atom-writing stages, the address loop,
resetting the numeral and advancing to the selected symbol's index. -/
def inputCellFuel (bound width offset : Nat) : Nat :=
  decorationFuel inputPrefix beforeAddress (2 * bound + 3) bound bound + (2 * (2 * bound + 3) + 1) +
    comparisonFuel bound width + offsetFuel offset bound +
    decorationFuel afterAddress [] (2 * bound + 3) bound bound

private theorem decorationFuel_polynomial (pre post : Word) {size gap output : Nat → Nat}
    (hs : Complexity.HasPolyBound size) (hg : Complexity.HasPolyBound gap)
    (ho : Complexity.HasPolyBound output) :
    Complexity.HasPolyBound (fun n => decorationFuel pre post (size n) (gap n) (output n)) := by
  unfold decorationFuel literalFuel atomFuelWithGap copyFuelWithGap roundFuel
  repeat first
  | exact hs
  | exact hg
  | exact ho
  | apply Complexity.HasPolyBound.const
  | apply Complexity.HasPolyBound.add
  | apply Complexity.HasPolyBound.mul

theorem inputCellFuel_polynomial {bound width offset : Nat → Nat}
    (hb : Complexity.HasPolyBound bound) (hw : Complexity.HasPolyBound width)
    (ho : Complexity.HasPolyBound offset) :
    Complexity.HasPolyBound (fun n => inputCellFuel (bound n) (width n) (offset n)) := by
  open Complexity in
  have encoded := ((HasPolyBound.const 2).mul hb).add (HasPolyBound.const 3)
  have reset := ((Complexity.HasPolyBound.const 2).mul encoded).add (Complexity.HasPolyBound.const 1)
  have budget : Complexity.HasPolyBound (fun n => offsetFuel (offset n) (bound n)) := by
    unfold offsetFuel
    exact (Complexity.HasPolyBound.const 1).add (ho.mul
      ((((Complexity.HasPolyBound.const 3).add ((Complexity.HasPolyBound.const 5).mul encoded)).add
        (Complexity.HasPolyBound.const 18)).add (Complexity.HasPolyBound.const 3)))
  exact ((((decorationFuel_polynomial inputPrefix beforeAddress encoded hb hb).add reset).add
    (comparisonFuel_polynomial hb hw)).add budget).add (decorationFuel_polynomial afterAddress [] encoded hb hb)

set_option maxHeartbeats 500000 in
/-- From a prepared little-endian address and the initial label's numeral,
the machine appends the complete input conjunct, without changing cells
outside the work fields and the new output. -/
theorem run_input_cell (width address offset gap bound : Nat) (out : Word)
    (tail padding : List (Cell 6))
    (room : 2 * (width + offset) ≤ gap)
    (indices : width + 8 ≤ bound ∧ width + offset ≤ bound)
    (gapBound : (encodeNat (width + 8)).length - 3 + gap ≤ bound)
    (outBound : out.length + (cellEncoding width address offset).length ≤ bound) :
    let digits := addressDigits width address
    let fits := decide (highAddress width address = 0)
    ∃ spare, spare ≤ (encodeNat (width + 8)).length - 3 + gap ∧
      gap ≤ spare + 2 * (width + offset) ∧
      (inputCellMachine offset).runFrom (inputCellFuel bound width offset) (inputCellMachine offset).start
        (comparisonTape [] digits fits tail (width + 8) gap out
          (List.replicate (cellEncoding width address offset).length 0 ++ padding)) =
      some (true, comparisonTape digits [] fits tail (width + offset) spare
        (out ++ cellEncoding width address offset) padding) := by
  let digits := addressDigits width address
  let fits := decide (highAddress width address = 0)
  let headWord := decorated inputPrefix beforeAddress (width + 8)
  let comparison := comparisonBits .x 0 digits fits
  let suffix := decorated afterAddress [] (width + offset)
  let afterComparison := List.replicate suffix.length (0 : Cell 6) ++ padding
  let afterPrefix := List.replicate comparison.length (0 : Cell 6) ++ afterComparison
  let resetGap := (encodeNat (width + 8)).length - 3 + gap
  have extent : out.length + (headWord.length + comparison.length + suffix.length) ≤ bound := by
    simpa only [cellEncoding, headWord, comparison, suffix, digits, fits, List.length_append, Nat.add_assoc] using outBound
  have widthEq : digits.length = width := addressDigits_length _ _
  have initialGap : gap ≤ resetGap := by dsimp [resetGap]; omega
  have wrotePrefix := aroundAtom_run inputPrefix beforeAddress out (addressField [] digits fits tail)
    afterPrefix (width + 8) gap
  have beforeFuel := decorationFuel_le inputPrefix beforeAddress
    (n := (encodeNat (width + 8)).length) (gap := gap) (output := out.length) (bound := bound)
    (Nat.le_trans (EncodingBounds.encodeNat_length_le _) (by omega)) (by omega) (by omega)
  have prefixRan := prefixMachine.runFrom_le wrotePrefix beforeFuel
  have reset := reset_index_run (addressField [] digits fits tail) afterPrefix (width + 8) gap (out ++ headWord)
  have countBound := EncodingBounds.encodeNat_length_le (width + 8)
  have resetBudget : resetFuel (width + 8) ≤ 2 * (2 * bound + 3) + 1 := by unfold resetFuel; omega
  have resetRan := resetIndex.runFrom_le reset resetBudget
  have first := prefixMachine.link_continue resetIndex (fun _ => some resetIndex.start) prefixRan rfl resetRan
  obtain ⟨spare, smaller, used, wroteAddress⟩ := run_comparison .x fits [] digits (out ++ headWord) tail
    afterComparison 0 resetGap bound (by simp [widthEq]; omega) (by simp [widthEq]; omega) gapBound
    (by rw [widthEq]; omega)
    (by
      change (out ++ headWord).length + comparison.length ≤ bound
      simp only [List.length_append]
      omega)
  rw [widthEq, List.nil_append, Nat.zero_add] at wroteAddress
  have beforeOffset : 2 * offset ≤ spare := by rw [widthEq] at used; omega
  obtain ⟨finalGap, finalLe, finalUsed, advanced⟩ := offset_index_run (addressField digits [] fits tail) afterComparison
    (out ++ headWord ++ comparison) offset width spare bound beforeOffset indices.2
  have wroteSuffix := aroundAtom_run afterAddress [] (out ++ headWord ++ comparison) (addressField digits [] fits tail)
    padding (width + offset) finalGap
  have endLength := EncodingBounds.encodeNat_length_le (width + offset)
  have suffixBudget := decorationFuel_le afterAddress []
    (n := (encodeNat (width + offset)).length) (gap := finalGap)
    (output := (out ++ headWord ++ comparison).length) (bound := bound)
    (by omega) (by omega) (by simp only [List.length_append]; omega)
  have suffixRan := suffixMachine.runFrom_le wroteSuffix suffixBudget
  have withAddress := throughReset.link_continue (comparisonMachine .x) (fun _ => some (comparisonMachine .x).start)
    first rfl wroteAddress
  have withOffset := throughAddress.link_continue (offsetIndex offset) (fun _ => some (offsetIndex offset).start)
    withAddress rfl advanced
  have result := (throughSymbol offset).link_continue suffixMachine (fun _ => some suffixMachine.start)
    withOffset rfl suffixRan
  have reserve : List.replicate headWord.length (0 : Cell 6) ++ afterPrefix =
      List.replicate (cellEncoding width address offset).length 0 ++ padding := by
    simp only [afterPrefix, afterComparison, cellEncoding, headWord, comparison, suffix, digits, fits,
      List.length_append, ← List.append_assoc, List.replicate_append_replicate, Nat.add_assoc]
  refine ⟨finalGap, Nat.le_trans finalLe smaller, ?_, ?_⟩
  · rw [widthEq] at used
    omega
  simp only [inputCellMachine, inputCellFuel, comparisonTape, cellEncoding, headWord, comparison,
    digits, fits, reserve, List.append_assoc] at result ⊢
  exact result

/-- The prepared-tape writer emits the very same input chunk used by the
alternating-machine-to-formula reduction. -/
theorem run_input_chunk (P : Program states symbols) (b : Bool) (width address gap bound : Nat)
    (out : Word) (tail padding : List (Cell 6))
    (room : 2 * (width + (10 + states + (P.inputSymbol b).val)) ≤ gap)
    (indices : width + 8 ≤ bound ∧ width + (10 + states + (P.inputSymbol b).val) ≤ bound)
    (gapBound : (encodeNat (width + 8)).length - 3 + gap ≤ bound)
    (outBound : out.length + (inputChunk P width address b).length ≤ bound) :
    let offset := 10 + states + (P.inputSymbol b).val
    let digits := addressDigits width address
    let fits := decide (highAddress width address = 0)
    ∃ spare, spare ≤ (encodeNat (width + 8)).length - 3 + gap ∧
      gap ≤ spare + 2 * (width + offset) ∧
      (inputCellMachine offset).runFrom (inputCellFuel bound width offset) (inputCellMachine offset).start
        (comparisonTape [] digits fits tail (width + 8) gap out
          (List.replicate (inputChunk P width address b).length 0 ++ padding)) =
      some (true, comparisonTape digits [] fits tail (width + offset) spare
        (out ++ inputChunk P width address b) padding) := by
  have encoded := cellEncoding_eq_inputChunk P width address b
  have work := run_input_cell width address (10 + states + (P.inputSymbol b).val) gap bound
    out tail padding room indices gapBound (by rw [encoded]; exact outBound)
  simpa only [encoded] using work


def inputCellAndNextMachine (offset : Nat) : AlphabetMachine 7 :=
  thenRun (inputCellMachine offset) FormulaAddressNext.nextAddress

theorem inputCellAndNextFuel_polynomial {bound width offset : Nat → Nat}
    (hb : Complexity.HasPolyBound bound) (hw : Complexity.HasPolyBound width)
    (ho : Complexity.HasPolyBound offset) :
    Complexity.HasPolyBound (fun n =>
      inputCellFuel (bound n) (width n) (offset n) + (2 * width n + 5)) :=
  (inputCellFuel_polynomial hb hw ho).add
    (((Complexity.HasPolyBound.const 2).mul hw).add (Complexity.HasPolyBound.const 5))

/-- Append the current input chunk and advance the address field for the
next input position, in one fixed finite-control program. -/
theorem run_input_chunk_and_next (P : Program states symbols) (b : Bool) (width address gap bound : Nat)
    (out : Word) (tail padding : List (Cell 6))
    (room : 2 * (width + (10 + states + (P.inputSymbol b).val)) ≤ gap)
    (indices : width + 8 ≤ bound ∧ width + (10 + states + (P.inputSymbol b).val) ≤ bound)
    (gapBound : (encodeNat (width + 8)).length - 3 + gap ≤ bound)
    (outBound : out.length + (inputChunk P width address b).length ≤ bound) :
    let offset := 10 + states + (P.inputSymbol b).val
    ∃ spare, spare ≤ (encodeNat (width + 8)).length - 3 + gap ∧
      gap ≤ spare + 2 * (width + offset) ∧
      (inputCellAndNextMachine offset).runFrom (inputCellFuel bound width offset + (2 * width + 5))
        (inputCellAndNextMachine offset).start
        (comparisonTape [] (addressDigits width address) (decide (highAddress width address = 0))
          tail (width + 8) gap out (List.replicate (inputChunk P width address b).length 0 ++ padding)) =
      some (true, comparisonTape [] (addressDigits width (address + 1))
        (decide (highAddress width (address + 1) = 0)) tail (width + offset) spare
        (out ++ inputChunk P width address b) padding) := by
  let offset := 10 + states + (P.inputSymbol b).val
  obtain ⟨spare, saved, spent, wrote⟩ :=
    run_input_chunk P b width address gap bound out tail padding room indices gapBound outBound
  have advanced := FormulaAddressNext.run_next_address width address (width + offset) spare
    (out ++ inputChunk P width address b) tail padding
  exact ⟨spare, saved, spent, (inputCellMachine offset).link_continue FormulaAddressNext.nextAddress
    (fun _ => some FormulaAddressNext.nextAddress.start) wrote rfl advanced⟩

end FO2PO.Decoding.GuardedWord.FormulaInputCell
