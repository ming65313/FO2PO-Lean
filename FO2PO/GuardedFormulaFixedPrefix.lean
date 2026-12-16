import FO2PO.GuardedFormulaSuccessor

/-! Finish the target formula prefix after writing the vocabulary declaration.
The input, address, and numeral are ready for the input stream at the end. -/
namespace FO2PO.Decoding.GuardedWord.FormulaFixedPrefix

open FO2PO.Statements
open FO2PO.Guarded
open FO2PO.Guarded.Alternation
open FormulaComparison FormulaInputCycle FormulaInputStream
open FormulaStartHeader FormulaInitialClause FormulaSuccessor

private abbrev thenRun (a b : AlphabetMachine 7) := a.link b (fun _ => some b.start)

def writeFixedPrefix (P : Program states symbols) : AlphabetMachine 7 :=
  thenRun (thenRun writeSpineOpening (writeSuccessor .x .y)) (writeInitialHead P.start.val)

def fixedPrefixFuel (P : Program states symbols) (width bound : Nat) : Nat :=
  (spineOpeningFuel width bound + successorFuel .x .y width bound) + initialHeadFuel P.start.val width bound

def fixedPrefixReserve (P : Program states symbols) (width : Nat) : Nat :=
  2 * spineTestReserve width + successorReserve width + initialHeadReserve P.start.val width

def fixedPrefixGrowth (P : Program states symbols) (width : Nat) : Nat :=
  2 * (released width + released (width + 8)) + successorGrowth width +
    released (width + 10 + P.start.val) + released (width + 8)

theorem fixedPrefixFuel_polynomial (P : Program states symbols) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => fixedPrefixFuel P (width n) (bound n)) :=
  ((spineOpeningFuel_polynomial hw hb).add (successorFuel_polynomial .x .y hw hb)).add
    (initialHeadFuel_polynomial P.start.val hw hb)

set_option maxHeartbeats 500000 in
/-- Write the rest of the fixed prefix on a tape that already holds the
vocabulary declaration and has enough workspace for the numeral. -/
theorem write_fixed_prefix_run (P : Program states symbols) (width gap bound : Nat) (input : Word)
    (tail : List (Cell 6)) (room : fixedPrefixReserve P width ≤ gap)
    (number : width + 10 + P.start.val ≤ bound)
    (space : fixedPrefixGrowth P width + gap ≤ bound)
    (written : (instancePrefix P width).length ≤ bound) :
    ∃ spare, spare ≤ fixedPrefixGrowth P width + gap ∧ gap ≤ spare + fixedPrefixReserve P width ∧
      (writeFixedPrefix P).runFrom (fixedPrefixFuel P width bound) (writeFixedPrefix P).start
        (inputTape width 0 [] input tail gap (vocabularyCode states symbols width) []) =
      some (true, inputTape width 0 [] input tail spare (instancePrefix P width) []) := by
  let workTail := inputField [] input tail
  let vocab := vocabularyCode states symbols width
  let first := spineFirstCode width ++ spineBeforeSuccessorCode width
  let succWord := successorCode .x .y (List.range' 0 width)
  let beforeHead := (vocab ++ first) ++ succWord
  let headWord := initialHeadCode width P.start.val
  have target : instancePrefix P width = beforeHead ++ headWord := by
    rw [instancePrefix_clauses, ← successorCode_addressTags]
    simp only [vocab, first, succWord, beforeHead, headWord, List.append_assoc]
  have extent : beforeHead.length + headWord.length ≤ bound := by
    simpa only [target, List.length_append] using written
  have beforeExtent := extent
  simp only [beforeHead, List.length_append] at beforeExtent
  unfold fixedPrefixReserve at room
  unfold fixedPrefixGrowth at space
  obtain ⟨afterSpine, spineUpper, spineSpent, spine⟩ := write_spine_opening_run width gap bound vocab workTail
    (by omega) (by omega) (by omega) (by simpa only [first] using (show vocab.length + first.length ≤ bound by omega))
  obtain ⟨afterSucc, succUpper, succSpent, succ⟩ := write_successor_run .x .y width afterSpine bound (vocab ++ first) workTail
    (by omega) (by omega) (by omega)
    (by
      simp only [List.length_append]
      change vocab.length + first.length + succWord.length ≤ bound
      omega)
  obtain ⟨spare, headUpper, headSpent, head⟩ := write_initial_head_run P.start.val width afterSucc bound
    beforeHead workTail (by omega) number (by omega) extent
  have withSucc := writeSpineOpening.link_continue (writeSuccessor .x .y)
    (fun _ => some (writeSuccessor .x .y).start) spine rfl succ
  have all := (thenRun writeSpineOpening (writeSuccessor .x .y)).link_continue (writeInitialHead P.start.val)
    (fun _ => some (writeInitialHead P.start.val).start) withSucc rfl head
  refine ⟨spare, by unfold fixedPrefixGrowth; omega, by unfold fixedPrefixReserve; omega, ?_⟩
  rw [target]
  simp only [inputTape, highAddress_zero, decide_true]
  exact all


def writeThroughInput (P : Program states symbols) : AlphabetMachine 7 :=
  thenRun (writeFixedPrefix P) (streamMachine P)

def throughInputFuel (P : Program states symbols) (width length bound : Nat) : Nat :=
  fixedPrefixFuel P width bound + streamFuel P bound width length

theorem throughInputFuel_polynomial (P : Program states symbols) {width length bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hl : Complexity.HasPolyBound length)
    (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => throughInputFuel P (width n) (length n) (bound n)) :=
  (fixedPrefixFuel_polynomial P hw hb).add (streamFuel_polynomial P hb hw hl)

theorem write_through_input_exact_bounds (P : Program states symbols) (width gap bound : Nat) (input : Word)
    (tail : List (Cell 6))
    (room : fixedPrefixReserve P width + input.length * reservePerCell P width ≤ gap)
    (headIndex : width + 10 + P.start.val ≤ bound)
    (symbolIndex : width + largestOffset P ≤ bound)
    (space : released (width + 8) + (fixedPrefixGrowth P width + gap) +
      input.length * reservePerCell P width ≤ bound)
    (inputSize : input.length ≤ bound)
    (written : (instancePrefix P width).length + (inputChunks P width 0 input).length ≤ bound) :
    ∃ spare, spare ≤ fixedPrefixGrowth P width + gap + input.length * reservePerCell P width ∧
      gap ≤ spare + (fixedPrefixReserve P width + input.length * reservePerCell P width) ∧
      (writeThroughInput P).runFrom (throughInputFuel P width input.length bound) (writeThroughInput P).start
        (inputTape width 0 [] input tail gap (vocabularyCode states symbols width) []) =
      some (false, inputTape width input.length input [] tail spare
        (instancePrefix P width ++ inputChunks P width 0 input) []) := by
  obtain ⟨middle, upper, spent, head⟩ := write_fixed_prefix_run P width gap bound input tail
    (by omega) headIndex (by omega) (by omega)
  obtain ⟨spare, saved, used, padded⟩ := run_stream P width 0 middle bound
    [] input (instancePrefix P width) tail [] (by omega) (by omega) ⟨by omega, symbolIndex⟩
    (by simpa using inputSize) written
  simp only [List.append_nil, Nat.zero_add, List.nil_append, inputTape, comparisonTape] at padded
  have body := run_index_unpadded (streamMachine P) padded
  have all := (writeFixedPrefix P).link_continue (streamMachine P) (fun _ => some (streamMachine P).start)
    head rfl body
  exact ⟨spare, by omega, by omega, all⟩

theorem write_through_input_exact (P : Program states symbols) (width gap bound : Nat) (input : Word)
    (tail : List (Cell 6))
    (room : fixedPrefixReserve P width + input.length * reservePerCell P width ≤ gap)
    (headIndex : width + 10 + P.start.val ≤ bound)
    (symbolIndex : width + largestOffset P ≤ bound)
    (space : released (width + 8) + (fixedPrefixGrowth P width + gap) +
      input.length * reservePerCell P width ≤ bound)
    (inputSize : input.length ≤ bound)
    (written : (instancePrefix P width).length + (inputChunks P width 0 input).length ≤ bound) :
    ∃ spare, spare ≤ fixedPrefixGrowth P width + gap + input.length * reservePerCell P width ∧
      (writeThroughInput P).runFrom (throughInputFuel P width input.length bound) (writeThroughInput P).start
        (inputTape width 0 [] input tail gap (vocabularyCode states symbols width) []) =
      some (false, inputTape width input.length input [] tail spare
        (instancePrefix P width ++ inputChunks P width 0 input) []) := by
  obtain ⟨spare, upper, _, ran⟩ := write_through_input_exact_bounds P width gap bound input tail
    room headIndex symbolIndex space inputSize written
  exact ⟨spare, upper, ran⟩

theorem write_through_input_run (P : Program states symbols) (width gap bound : Nat) (input : Word)
    (tail : List (Cell 6))
    (room : fixedPrefixReserve P width + input.length * reservePerCell P width ≤ gap)
    (headIndex : width + 10 + P.start.val ≤ bound)
    (symbolIndex : width + largestOffset P ≤ bound)
    (space : released (width + 8) + (fixedPrefixGrowth P width + gap) +
      input.length * reservePerCell P width ≤ bound)
    (inputSize : input.length ≤ bound)
    (written : (instancePrefix P width).length + (inputChunks P width 0 input).length ≤ bound) :
    ∃ spare result, spare ≤ fixedPrefixGrowth P width + gap + input.length * reservePerCell P width ∧
      (writeThroughInput P).runFrom (throughInputFuel P width input.length bound) (writeThroughInput P).start
        (inputTape width 0 [] input tail gap (vocabularyCode states symbols width) []) =
      some (false, result) ∧
      result.encoded.SameContents (inputTape width input.length input [] tail spare
        (instancePrefix P width ++ inputChunks P width 0 input) []).encoded := by
  obtain ⟨spare, upper, ran⟩ := write_through_input_exact P width gap bound input tail
    room headIndex symbolIndex space inputSize written
  exact ⟨spare, _, upper, ran, Tape.SameContents.refl _⟩

end FO2PO.Decoding.GuardedWord.FormulaFixedPrefix
