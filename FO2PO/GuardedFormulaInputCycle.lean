import FO2PO.GuardedFormulaInputCell

/-! Restore the initial-label numeral after writing an input cell. Its
value is recovered from the address field's actual runtime width. -/
namespace FO2PO.Decoding.GuardedWord.FormulaInputCycle

open FO2PO.Statements
open FO2PO.Guarded.Alternation
open FormulaComparison FormulaIndex FormulaAddressNext FormulaInputCell

private abbrev thenRun (A B : AlphabetMachine 7) : AlphabetMachine 7 :=
  A.link B (fun _ => some B.start)

private def resetToOffset (offset : Nat) : AlphabetMachine 7 := thenRun resetIndex (offsetIndex offset)
private def throughCountAt (offset : Nat) : AlphabetMachine 7 := thenRun (resetToOffset offset) countAddress

def setWidthIndex (offset : Nat) : AlphabetMachine 7 := thenRun (throughCountAt offset) unmarkAddress

def released (index : Nat) : Nat := (encodeNat index).length - 3

def setWidthFuel (offset bound width : Nat) : Nat :=
  (2 * (2 * bound + 3) + 1) + offsetFuel offset bound + countAddressFuel bound width + (2 * width + 5)

theorem setWidthFuel_polynomial (offset : Nat) {bound width : Nat → Nat}
    (hb : Complexity.HasPolyBound bound) (hw : Complexity.HasPolyBound width) :
    Complexity.HasPolyBound (fun n => setWidthFuel offset (bound n) (width n)) := by
  have encoded := ((Complexity.HasPolyBound.const 2).mul hb).add (Complexity.HasPolyBound.const 3)
  have reset := ((Complexity.HasPolyBound.const 2).mul encoded).add (Complexity.HasPolyBound.const 1)
  have oneAdvance := ((((Complexity.HasPolyBound.const 3).add
    ((Complexity.HasPolyBound.const 5).mul encoded)).add (Complexity.HasPolyBound.const 18)).add
      (Complexity.HasPolyBound.const 3))
  have offsetTime := (Complexity.HasPolyBound.const 1).add ((Complexity.HasPolyBound.const offset).mul oneAdvance)
  have last := ((Complexity.HasPolyBound.const 2).mul hw).add (Complexity.HasPolyBound.const 5)
  exact (((reset.add offsetTime).add (countAddressFuel_polynomial hb hw)).add last)

/-- Count the address width from a fixed offset and unmark the digits
without changing their value or the completed output. -/
theorem run_set_width_index (offset : Nat) (digits out : Word) (fits : Bool) (tail padding : List (Cell 6)) (index gap bound : Nat)
    (hi : index ≤ bound) (hw : digits.length + offset ≤ bound) (room : 2 * (digits.length + offset) ≤ gap) :
    ∃ spare, spare ≤ released index + gap ∧ gap ≤ spare + 2 * (digits.length + offset) ∧
      (setWidthIndex offset).runFrom (setWidthFuel offset bound digits.length) (setWidthIndex offset).start
        (comparisonTape [] digits fits tail index gap out padding) =
      some (true, comparisonTape [] digits fits tail (digits.length + offset) spare out padding) := by
  let resetGap := released index + gap
  let left := addressField [] digits fits tail
  have reset := reset_index_run left padding index gap out
  have codeBound := EncodingBounds.encodeNat_length_le index
  have resetTime : resetFuel index ≤ 2 * (2 * bound + 3) + 1 := by unfold resetFuel; omega
  have resetRan := resetIndex.runFrom_le reset resetTime
  have bigger : gap ≤ resetGap := Nat.le_add_left _ _
  obtain ⟨offsetGap, offsetLe, offsetSpent, offsetRan⟩ :=
    offset_index_run left padding out offset 0 resetGap bound (by omega) (by omega)
  rw [Nat.zero_add] at offsetRan
  have first := resetIndex.link_continue (offsetIndex offset) (fun _ => some (offsetIndex offset).start)
    resetRan rfl offsetRan
  obtain ⟨spare, spareLe, countSpent, counted⟩ := run_count_address fits [] digits out tail padding
    offset offsetGap bound (by simp; omega) (by omega) (by omega)
  rw [List.nil_append, Nat.add_comm offset] at counted
  have through := (resetToOffset offset).link_continue countAddress (fun _ => some countAddress.start) first rfl counted
  have last := run_unmark_address digits fits (digits.length + offset) spare out tail padding
  exact ⟨spare, Nat.le_trans spareLe offsetLe, by omega,
    (throughCountAt offset).link_continue unmarkAddress (fun _ => some unmarkAddress.start) through rfl last⟩

def restoreInitialIndex : AlphabetMachine 7 := setWidthIndex 8

def restoreFuel (bound width : Nat) : Nat := setWidthFuel 8 bound width

theorem restoreFuel_polynomial {bound width : Nat → Nat}
    (hb : Complexity.HasPolyBound bound) (hw : Complexity.HasPolyBound width) :
    Complexity.HasPolyBound (fun n => restoreFuel (bound n) (width n)) :=
  setWidthFuel_polynomial 8 hb hw

theorem run_restore (digits out : Word) (fits : Bool) (tail padding : List (Cell 6)) (index gap bound : Nat)
    (hi : index ≤ bound) (hw : digits.length + 8 ≤ bound) (room : 2 * (digits.length + 8) ≤ gap) :
    ∃ spare, spare ≤ released index + gap ∧ gap ≤ spare + 2 * (digits.length + 8) ∧
      restoreInitialIndex.runFrom (restoreFuel bound digits.length) restoreInitialIndex.start
        (comparisonTape [] digits fits tail index gap out padding) =
      some (true, comparisonTape [] digits fits tail (digits.length + 8) spare out padding) :=
  run_set_width_index 8 digits out fits tail padding index gap bound hi hw room

def cellOffset (P : Program states symbols) (b : Bool) : Nat := 10 + states + (P.inputSymbol b).val

def cycleReserve (width offset : Nat) : Nat := 2 * (width + offset) + 2 * (width + 8)

def cycleGrowth (width offset : Nat) : Nat := released (width + 8) + released (width + offset)

def cycleFuel (bound width offset : Nat) : Nat :=
  inputCellFuel bound width offset + (2 * width + 5) + restoreFuel bound width

theorem cycleFuel_polynomial {bound width offset : Nat → Nat}
    (hb : Complexity.HasPolyBound bound) (hw : Complexity.HasPolyBound width)
    (ho : Complexity.HasPolyBound offset) :
    Complexity.HasPolyBound (fun n => cycleFuel (bound n) (width n) (offset n)) :=
  (inputCellAndNextFuel_polynomial hb hw ho).add (restoreFuel_polynomial hb hw)

def cycleMachine (offset : Nat) : AlphabetMachine 7 :=
  thenRun (inputCellAndNextMachine offset) restoreInitialIndex

/-- A complete recurrent step. The address is advanced and the cursor is
back on the initial-label numeral expected by the next invocation. -/
theorem run_cycle (P : Program states symbols) (b : Bool) (width address gap bound : Nat)
    (out : Word) (tail padding : List (Cell 6))
    (room : cycleReserve width (cellOffset P b) ≤ gap)
    (indices : width + 8 ≤ bound ∧ width + cellOffset P b ≤ bound)
    (gapBound : released (width + 8) + gap ≤ bound)
    (outBound : out.length + (inputChunk P width address b).length ≤ bound) :
    let offset := cellOffset P b
    ∃ spare, spare ≤ cycleGrowth width offset + gap ∧ gap ≤ spare + cycleReserve width offset ∧
      (cycleMachine offset).runFrom (cycleFuel bound width offset) (cycleMachine offset).start
        (comparisonTape [] (addressDigits width address) (decide (highAddress width address = 0))
          tail (width + 8) gap out (List.replicate (inputChunk P width address b).length 0 ++ padding)) =
      some (true, comparisonTape [] (addressDigits width (address + 1))
        (decide (highAddress width (address + 1) = 0)) tail (width + 8) spare
        (out ++ inputChunk P width address b) padding) := by
  let offset := cellOffset P b
  change cycleReserve width offset ≤ gap at room
  unfold cycleReserve at room
  have enough : 2 * (width + offset) ≤ gap := by omega
  obtain ⟨mid, midLe, midSpent, produced⟩ :=
    run_input_chunk_and_next P b width address gap bound out tail padding enough indices gapBound outBound
  change mid ≤ released (width + 8) + gap at midLe
  change gap ≤ mid + 2 * (width + offset) at midSpent
  obtain ⟨spare, spareLe, spent, restored⟩ :=
    run_restore (addressDigits width (address + 1)) (out ++ inputChunk P width address b)
      (decide (highAddress width (address + 1) = 0)) tail padding (width + offset) mid bound
      indices.2 (by rw [addressDigits_length]; exact indices.1)
      (by rw [addressDigits_length]; omega)
  rw [addressDigits_length] at restored spent
  refine ⟨spare, ?_, ?_, ?_⟩
  · change spare ≤ released (width + 8) + released (width + offset) + gap
    omega
  · change gap ≤ spare + (2 * (width + offset) + 2 * (width + 8))
    omega
  · exact (inputCellAndNextMachine offset).link_continue restoreInitialIndex
      (fun _ => some restoreInitialIndex.start) produced rfl restored

end FO2PO.Decoding.GuardedWord.FormulaInputCycle
