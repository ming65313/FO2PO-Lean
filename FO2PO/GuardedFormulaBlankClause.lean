import FO2PO.GuardedFormulaRawPrefix

/-! The syntax around the blank-region address test. The left address
and the retained input are preserved when the opening is emitted. -/
namespace FO2PO.Decoding.GuardedWord.FormulaBlankClause

open FO2PO.Statements
open FO2PO.Guarded
open FO2PO.Guarded.Alternation
open FormulaComparison FormulaIndex FormulaInputStream FormulaInputReverse
open FormulaInitialClause FormulaStartHeader FormulaRawPrefix FormulaInputCycle

private abbrev thenRun (a b : AlphabetMachine 7) := a.link b (fun _ => some b.start)

private def beforeLabel : Word :=
  endWord true ++ Operator.neg.source ++ (Operator.some .x).source ++ Operator.and.source

private def afterLabel : Word := Operator.and.source

def blankOpeningCode (width : Nat) : Word :=
  (beforeLabel ++ atomCode .x (width + 8)) ++ afterLabel

def blankClosingCode (width states blank : Nat) : Word :=
  Operator.neg.source ++ atomCode .x (width + 10 + states + blank)

theorem instanceSuffix_blank_parts (P : Program states symbols) (width length : Nat) :
    instanceSuffix P width length =
      blankOpeningCode width ++ encodeSyntax (Addresses.atLeast .x (addressTags width states symbols) length) ++
        blankClosingCode width states P.blank.val ++ encodeSyntax (computationRules P width) := by
  let label := initialTag width states symbols
  let blank := symbolTag width states P.blank
  let test := Addresses.atLeast .x (addressTags width states symbols) length
  change encodeSyntax (.neg .falsum : Guarded (signatureSize width states symbols)) ++
    encodeSyntax (.neg (.some .x (.and (.atom label .x) (.and test (.neg (.atom blank .x)))))) ++
    encodeSyntax (computationRules P width) = _
  have labelNumber : label.val = width + 8 := rfl
  have blankNumber : blank.val = width + 10 + states + P.blank.val := rfl
  simp [blankOpeningCode, blankClosingCode, beforeLabel, afterLabel, atomCode, endWord, Operator.source,
    encodeSyntax, labelNumber, blankNumber, test, List.append_assoc]

def writeBlankOpening : AlphabetMachine 7 :=
  thenRun (thenRun (appendCode beforeLabel) (writeAtom .x)) (appendCode afterLabel)

def blankOpeningFuel (bound : Nat) : Nat :=
  literalBudget bound beforeLabel + atomBudget bound .x + literalBudget bound afterLabel

theorem write_blank_opening_run (width address gap bound : Nat) (input out : Word)
    (tail : List (Cell 6)) (number : width + 8 ≤ bound) (room : gap ≤ bound)
    (written : out.length + (blankOpeningCode width).length ≤ bound) :
    writeBlankOpening.runFrom (blankOpeningFuel bound) writeBlankOpening.start
      (inputTape width address input [] tail gap out []) =
    some (true, inputTape width address input [] tail gap (out ++ blankOpeningCode width) []) := by
  let index := width + 8
  let digits := addressDigits width address
  let fits := decide (highAddress width address = 0)
  let left := addressField [] digits fits (inputField input [] tail)
  have extent := written
  simp only [blankOpeningCode, List.length_append] at extent
  have first := write_code_bounded left index gap bound out beforeLabel number room (by omega)
  have second := write_atom_bounded .x left index gap bound (out ++ beforeLabel) number room
    (by simp only [List.length_append]; omega)
  have third := write_code_bounded left index gap bound ((out ++ beforeLabel) ++ atomCode .x index)
    afterLabel number room (by simp only [index, List.length_append]; omega)
  have both := (appendCode beforeLabel).link_continue (writeAtom .x)
    (fun _ => some (writeAtom .x).start) first rfl second
  have all := (thenRun (appendCode beforeLabel) (writeAtom .x)).link_continue (appendCode afterLabel)
    (fun _ => some (appendCode afterLabel).start) both rfl third
  simp only [List.append_assoc] at all
  simp only [blankOpeningCode, List.append_assoc]
  exact all

theorem blankOpeningFuel_polynomial {bound : Nat → Nat} (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => blankOpeningFuel (bound n)) :=
  ((literalBudget_polynomial beforeLabel hb).add (atomBudget_polynomial .x hb)).add
    (literalBudget_polynomial afterLabel hb)

def afterBlankOpeningTape (P : Program states symbols) (width gap : Nat) (input : Word) : AlphabetTape 7 :=
  inputTape width input.length input [] (inputWorkTail width input) gap
    ((instancePrefix P width ++ inputChunks P width 0 input) ++ blankOpeningCode width) []

theorem write_blank_opening_after_prefix (P : Program states symbols) (width gap bound : Nat) (input : Word)
    (number : width + 8 ≤ bound) (room : gap ≤ bound)
    (written : (instancePrefix P width ++ inputChunks P width 0 input).length + (blankOpeningCode width).length ≤ bound) :
    writeBlankOpening.runFrom (blankOpeningFuel bound) writeBlankOpening.start (afterRawPrefixTape P width gap input) =
      some (true, afterBlankOpeningTape P width gap input) :=
  write_blank_opening_run width input.length gap bound input (instancePrefix P width ++ inputChunks P width 0 input)
    (inputWorkTail width input) number room written


private def finishBlankAtom : AlphabetMachine 7 := thenRun (appendCode Operator.neg.source) (writeAtom .x)

private def atBlankSymbol (offset : Nat) : AlphabetMachine 7 := thenRun (offsetIndex offset) finishBlankAtom

def writeBlankClosing (offset : Nat) : AlphabetMachine 7 :=
  thenRun (atBlankSymbol offset) restoreInitialIndex

def blankClosingReserve (offset width : Nat) : Nat := 2 * offset + 2 * (width + 8)

def blankClosingFuel (offset width bound : Nat) : Nat :=
  (offsetFuel offset bound + (literalBudget bound Operator.neg.source + atomBudget bound .x)) +
    restoreFuel bound width

theorem write_blank_closing_run (P : Program states symbols) (width address gap bound : Nat)
    (input out : Word) (tail : List (Cell 6))
    (room : blankClosingReserve (2 + states + P.blank.val) width ≤ gap)
    (number : width + 10 + states + P.blank.val ≤ bound) (space : gap ≤ bound)
    (written : out.length + (blankClosingCode width states P.blank.val).length ≤ bound) :
    ∃ spare, spare ≤ gap + released (width + 10 + states + P.blank.val) ∧
      gap ≤ spare + blankClosingReserve (2 + states + P.blank.val) width ∧
      (writeBlankClosing (2 + states + P.blank.val)).runFrom
        (blankClosingFuel (2 + states + P.blank.val) width bound) (writeBlankClosing (2 + states + P.blank.val)).start
        (inputTape width address input [] tail gap out []) =
      some (true, inputTape width address input [] tail spare
        (out ++ blankClosingCode width states P.blank.val) []) := by
  let offset := 2 + states + P.blank.val
  let symbol := width + 10 + states + P.blank.val
  let digits := addressDigits width address
  let fits := decide (highAddress width address = 0)
  let rest := inputField input [] tail
  let left := addressField [] digits fits rest
  have numberEq : width + 8 + offset = symbol := by unfold offset symbol; omega
  unfold blankClosingReserve at room
  obtain ⟨middle, shrank, spent, advance⟩ := offset_index_run left [] out offset (width + 8) gap bound
    (by unfold offset; omega) (by rw [numberEq]; exact number)
  rw [numberEq] at advance
  have extent := written
  simp only [blankClosingCode, List.length_append] at extent
  have prefixRun := write_code_bounded left symbol middle bound out Operator.neg.source number (by omega) (by omega)
  have atom := write_atom_bounded .x left symbol middle bound (out ++ Operator.neg.source) number (by omega)
    (by simp only [List.length_append]; omega)
  have emit := (appendCode Operator.neg.source).link_continue (writeAtom .x)
    (fun _ => some (writeAtom .x).start) prefixRun rfl atom
  have first := (offsetIndex offset).link_continue finishBlankAtom (fun _ => some finishBlankAtom.start) advance rfl emit
  let result := out ++ blankClosingCode width states P.blank.val
  obtain ⟨spare, upper, used, restored⟩ := run_restore digits result fits rest [] symbol middle bound
    number (by simp [digits]; omega) (by unfold offset at spent; simp [digits]; omega)
  simp only [digits, addressDigits_length] at restored used
  simp only [List.append_assoc] at first
  have all := (atBlankSymbol offset).link_continue restoreInitialIndex (fun _ => some restoreInitialIndex.start)
    first rfl restored
  refine ⟨spare, by dsimp only [symbol] at upper; omega, ?_, all⟩
  unfold blankClosingReserve
  dsimp only [offset] at spent
  omega

theorem blankClosingFuel_polynomial (offset : Nat) {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => blankClosingFuel offset (width n) (bound n)) :=
  ((offsetFuel_polynomial offset hb).add ((literalBudget_polynomial Operator.neg.source hb).add
    (atomBudget_polynomial .x hb))).add (restoreFuel_polynomial hb hw)

end FO2PO.Decoding.GuardedWord.FormulaBlankClause
