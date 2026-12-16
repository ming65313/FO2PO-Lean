import FO2PO.GuardedFormulaStartTape

/-! Serialize the unary vocabulary size at the start of the formula.
The variable part is obtained by a pass over the runtime address digits. -/
namespace FO2PO.Decoding.GuardedWord.FormulaStartHeader

open FO2PO.Statements
open FO2PO.Guarded.Alternation
open FormulaStartTape FormulaIndex FormulaComparison FormulaOutput FormulaAddressNext
open FormulaInputReverse FormulaInputStream

private abbrev C := Cell 7
private abbrev larger : 6 ≤ 7 := by decide
private abbrev bits (w : Word) : List C := w.map (AlphabetTape.binaryCell 5)
private abbrev thenRun (a b : AlphabetMachine 7) := a.link b (fun _ => some b.start)

def appendCode (word : Word) : AlphabetMachine 7 :=
  (appendLiteral word).liftAlphabet larger

private theorem padding_view (left : List (Cell 6)) (index gap : Nat) (out : Word) (n : Nat) :
    indexTape left index gap out (List.replicate n 0) = (indexTape left index gap out []).pad 0 n := by
  rw [indexTape_eq, indexTape_eq]
  have nonempty := EncodingBounds.encodeNat_length_ge index
  cases e : encodeNat index with
  | nil => simp [e] at nonempty
  | cons b more =>
    simp only [List.map_cons, List.cons_append, List.map_replicate, List.map_nil,
      AlphabetTape.liftCell_zero, AlphabetTape.pad, AlphabetTape.pointRight, AlphabetTape.readSide,
      List.append_assoc, List.replicate_zero, List.append_nil]

private theorem last_written (left : List (Cell 6)) (index gap : Nat) (out : Word) :
    (indexTape left index gap out []).right.getLast? ≠ some 0 := by
  have nonempty := EncodingBounds.encodeNat_length_ge index
  cases e : encodeNat index with
  | nil => simp [e] at nonempty
  | cons b more =>
    rw [indexTape_eq]
    simp only [e, List.map_cons, List.cons_append, List.map_nil, List.append_nil,
      AlphabetTape.pointRight, AlphabetTape.readSide]
    have last : (4 :: bits out).getLast? ≠ some 0 := by
      change ([4] ++ bits out).getLast? ≠ some 0
      rw [List.getLast?_append, List.getLast?_map]
      cases out.getLast? with
      | none => decide
      | some d => cases d <;> decide
    rw [List.getLast?_append, List.getLast?_append]
    cases h : (4 :: bits out).getLast? with
    | none =>
      have eq : (4 :: bits out).getLast? = some ((4 :: bits out).getLast (by simp)) :=
        List.getLast?_eq_some_getLast (by simp)
      rw [eq] at h
      cases h
    | some a =>
      rw [h] at last
      exact last

/-- An explicit right-hand reserve can be replaced by implicit blanks
when the run ends on a canonical formula workspace. -/
theorem run_index_unpadded (M : AlphabetMachine 7) {q : Fin M.states} {fuel amount : Nat}
    {left nextLeft : List (Cell 6)} {index nextIndex gap nextGap : Nat} {out nextOut : Word}
    {answer : Bool}
    (ran : M.runFrom fuel q (indexTape left index gap out (List.replicate amount 0)) =
      some (answer, indexTape nextLeft nextIndex nextGap nextOut [])) :
    M.runFrom fuel q (indexTape left index gap out []) =
      some (answer, indexTape nextLeft nextIndex nextGap nextOut []) := by
  rw [padding_view] at ran
  obtain ⟨actual, rest, rawRun, same⟩ := M.runFrom_unpad_right amount ran
  cases rest with
  | zero =>
    have exactTape : indexTape nextLeft nextIndex nextGap nextOut [] = actual := by
      simpa [AlphabetTape.pad] using same
    rw [exactTape]
    exact rawRun
  | succ rest =>
    have right := congrArg (fun tape : AlphabetTape 7 => tape.right.getLast?) same
    simp only [AlphabetTape.pad, List.getLast?_append, List.getLast?_replicate, Nat.succ_ne_zero,
      ite_false, Option.some_or] at right
    exact (last_written nextLeft nextIndex nextGap nextOut right).elim

theorem append_code_run (left : List (Cell 6)) (index gap : Nat) (out word : Word) :
    (appendCode word).runFrom (literalFuel ((encodeNat index).length + gap) out.length word.length)
      (appendCode word).start (indexTape left index gap out []) =
      some (true, indexTape left index gap (out ++ word) []) := by
  have ran := (appendLiteral word).liftAlphabet_run larger
    (append_literal_with_gap_run left [] (encodeNat index) out word gap)
  rw [List.append_nil] at ran
  exact run_index_unpadded (appendCode word) ran

private abbrev headerRound : AlphabetMachine 7 := visitAddress (appendCode [true])

private def headerWalk : AlphabetMachine 7 := headerRound.repeatWhen (fun again _ => again)

private def headerStepFuel (width field bound : Nat) := 2 * width + 6 + literalFuel field bound 1

private theorem header_walk_run (width field bound index gap : Nat) (fits : Bool) (done digits out : Word)
    (tail : List (Cell 6)) (size : done.length + digits.length ≤ width)
    (fieldSize : (encodeNat index).length + gap ≤ field) (outSize : out.length + digits.length ≤ bound) :
    headerWalk.runFrom ((digits.length + 1) * headerStepFuel width field bound) headerWalk.start
      (comparisonTape done digits fits tail index gap out []) =
      some (false, comparisonTape (done ++ digits) [] fits tail index gap
        (out ++ List.replicate digits.length true) []) := by
  have start : headerWalk.start = headerRound.start := rfl
  induction digits generalizing done out with
  | nil =>
    have base := visit_address_end (appendCode [true]) fits done out tail [] index gap
    have time : 2 * done.length + 6 ≤ headerStepFuel width field bound := by
      simp only [List.length_nil, Nat.add_zero] at size
      unfold headerStepFuel
      omega
    have ran := headerRound.runFrom_le base time
    have stopped := headerRound.repeat_stop (fun again _ => again) ran rfl
    rw [start]
    simpa only [headerWalk, List.length_nil, List.replicate_zero, List.append_nil, Nat.zero_add,
      Nat.one_mul] using stopped
  | cons digit todo ih =>
    have nextSize : (done ++ [digit]).length + todo.length ≤ width := by
      simp only [List.length_cons, List.length_nil, List.length_append] at size ⊢
      omega
    have nextOut : (out ++ [true]).length + todo.length ≤ bound := by
      simp only [List.length_cons, List.length_nil, List.length_append] at outSize ⊢
      omega
    have body := append_code_run (addressField (done ++ [digit]) todo fits tail) index gap out [true]
    have step := visit_address_bit (appendCode [true]) digit fits done todo out tail [] index gap
      (literalFuel ((encodeNat index).length + gap) out.length 1) body
    have time : 2 * done.length + 6 + literalFuel ((encodeNat index).length + gap) out.length 1 ≤
        headerStepFuel width field bound := by
      have app := literalFuel_le fieldSize (show out.length ≤ bound by omega) (Nat.le_refl 1)
      unfold headerStepFuel
      omega
    have joined := headerRound.repeat_continue (fun again _ => again) (headerRound.runFrom_le step time)
      rfl (ih (done ++ [digit]) (out ++ [true]) nextSize nextOut)
    have totalTime : headerStepFuel width field bound + (todo.length + 1) * headerStepFuel width field bound =
        ((digit :: todo).length + 1) * headerStepFuel width field bound := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    rw [totalTime, List.append_assoc, List.append_assoc] at joined
    exact joined

private def fixedHeader (states symbols : Nat) : Word :=
  List.replicate (10 + states + symbols) true ++ [false]

def vocabularyCode (states symbols width : Nat) : Word :=
  List.replicate (signatureSize width states symbols) true ++ [false]

private theorem vocabularyCode_eq (states symbols width : Nat) :
    vocabularyCode states symbols width =
      List.replicate width true ++ fixedHeader states symbols := by
  unfold vocabularyCode fixedHeader
  rw [← List.append_assoc, List.replicate_append_replicate]
  congr 2
  unfold signatureSize
  omega

/-- The emitted word is exactly the vocabulary declaration of the target. -/
theorem vocabularyCode_prefix (P : Program states symbols) (width : Nat) :
    (instancePrefix P width).take (vocabularyCode states symbols width).length =
      vocabularyCode states symbols width := by
  unfold instancePrefix
  simp only [List.append_assoc] at ⊢
  unfold vocabularyCode
  rw [← List.append_assoc]
  exact List.take_left

def writeVocabulary (states symbols : Nat) : AlphabetMachine 7 :=
  thenRun (thenRun headerWalk (appendCode (fixedHeader states symbols))) unmarkAddress

private def fieldBudget (width gapBound : Nat) : Nat := 2 * (width + 8) + 3 + gapBound

def vocabularyFuelWithGap (states symbols width gapBound : Nat) : Nat :=
  ((width + 1) * headerStepFuel width (fieldBudget width gapBound) width +
    literalFuel (fieldBudget width gapBound) width (fixedHeader states symbols).length) + (2 * width + 5)

def vocabularyFuel (states symbols width : Nat) : Nat :=
  vocabularyFuelWithGap states symbols width (initialReserve width)

private theorem run_write_vocabulary (states symbols width gap gapBound : Nat) (fits : Bool) (digits : Word)
    (tail : List (Cell 6)) (size : digits.length = width) (reserve : gap ≤ gapBound) :
    (writeVocabulary states symbols).runFrom (vocabularyFuelWithGap states symbols width gapBound)
      (writeVocabulary states symbols).start (comparisonTape [] digits fits tail (width + 8) gap [] []) =
      some (true, comparisonTape [] digits fits tail (width + 8) gap (vocabularyCode states symbols width) []) := by
  let index := width + 8
  let code := vocabularyCode states symbols width
  have enough : (encodeNat index).length + gap ≤ fieldBudget width gapBound := by
    have h := EncodingBounds.encodeNat_length_le index
    unfold index fieldBudget at *
    omega
  have written := header_walk_run width (fieldBudget width gapBound) width index gap fits [] digits [] tail
    (by simp [size]) enough (by simp [size])
  simp only [List.nil_append, size] at written
  let fixed := fixedHeader states symbols
  have addFixed := append_code_run (addressField digits [] fits tail) index gap (List.replicate width true) fixed
  have time : literalFuel ((encodeNat index).length + gap) (List.replicate width true).length fixed.length ≤
      literalFuel (fieldBudget width gapBound) width fixed.length :=
    literalFuel_le enough (by simp) (Nat.le_refl fixed.length)
  have extended := (appendCode fixed).runFrom_le addFixed time
  change (appendCode fixed).runFrom _ _ _ = some (true, comparisonTape digits [] fits tail index gap
    (List.replicate width true ++ fixed) []) at extended
  rw [← vocabularyCode_eq] at extended
  have joined := headerWalk.link_continue (appendCode fixed) (fun _ => some (appendCode fixed).start)
    written rfl extended
  have finish := run_unmark_address digits fits index gap code tail []
  rw [size] at finish
  exact (thenRun headerWalk (appendCode fixed)).link_continue unmarkAddress
    (fun _ => some unmarkAddress.start) joined rfl finish

def vocabularyTape (states symbols width : Nat) (input : Word) (gap : Nat) : AlphabetTape 7 :=
  inputTape width 0 [] input (inputWorkTail width input) gap (vocabularyCode states symbols width) []

theorem write_vocabulary_with_gap_run (states symbols width gap gapBound : Nat) (input : Word)
    (room : gap ≤ gapBound) :
    (writeVocabulary states symbols).runFrom (vocabularyFuelWithGap states symbols width gapBound)
      (writeVocabulary states symbols).start (emptyOutputTape width input gap) =
      some (true, vocabularyTape states symbols width input gap) :=
  run_write_vocabulary states symbols width gap gapBound (decide (highAddress width 0 = 0)) (addressDigits width 0)
    (inputField [] input (inputWorkTail width input)) (addressDigits_length width 0) room

theorem write_vocabulary_run (states symbols width gap : Nat) (input : Word)
    (room : gap ≤ initialReserve width) :
    (writeVocabulary states symbols).runFrom (vocabularyFuel states symbols width)
      (writeVocabulary states symbols).start (emptyOutputTape width input gap) =
      some (true, vocabularyTape states symbols width input gap) :=
  write_vocabulary_with_gap_run states symbols width gap (initialReserve width) input room

theorem vocabularyFuelWithGap_polynomial (states symbols : Nat) {width gap : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (reserve : Complexity.HasPolyBound gap) :
    Complexity.HasPolyBound (fun n => vocabularyFuelWithGap states symbols (width n) (gap n)) := by
  let c := Complexity.HasPolyBound.const
  have field : Complexity.HasPolyBound (fun n => fieldBudget (width n) (gap n)) :=
    ((((c 2).mul (hw.add (c 8))).add (c 3)).add reserve)
  have literal (length : Nat) :
      Complexity.HasPolyBound (fun n => literalFuel (fieldBudget (width n) (gap n)) (width n) length) := by
    unfold literalFuel roundFuel
    exact (c (length + 1)).mul (((c 2).mul (field.add (hw.add (c length)))).add (c 5))
  have step : Complexity.HasPolyBound (fun n => headerStepFuel (width n) (fieldBudget (width n) (gap n)) (width n)) :=
    (((c 2).mul hw).add (c 6)).add (literal 1)
  exact ((((hw.add (c 1)).mul step).add (literal (fixedHeader states symbols).length)).add
    (((c 2).mul hw).add (c 5)))

theorem vocabularyFuel_polynomial (states symbols : Nat) {width : Nat → Nat} (hw : Complexity.HasPolyBound width) :
    Complexity.HasPolyBound (fun n => vocabularyFuel states symbols (width n)) :=
  vocabularyFuelWithGap_polynomial states symbols hw
    ((Complexity.HasPolyBound.const 16).add (hw.mul (Complexity.HasPolyBound.const 2)))

def prepareVocabulary (states symbols degree : Nat) : AlphabetMachine 7 :=
  thenRun (prepareNumeral degree) (writeVocabulary states symbols)

theorem prepare_vocabulary_polynomial (states symbols degree : Nat) :
    ∃ timeDegree, ∀ input : Word, ∃ gap padding,
      gap ≤ initialReserve (Complexity.poly degree input.length) ∧
      (prepareVocabulary states symbols degree).runFrom (Complexity.poly timeDegree input.length)
        (prepareVocabulary states symbols degree).start (AlphabetTape.binaryInput 5 input) =
        some (true, (vocabularyTape states symbols (Complexity.poly degree input.length) input gap).pad 0 padding) := by
  obtain ⟨numeralDegree, numeralRun⟩ := prepare_numeral_polynomial degree
  let width := Complexity.poly degree
  have numeralPoly : Complexity.HasPolyBound (Complexity.poly numeralDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  have widthPoly : Complexity.HasPolyBound width := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨timeDegree, within⟩ := numeralPoly.add (vocabularyFuel_polynomial states symbols widthPoly)
  refine ⟨timeDegree, fun input => ?_⟩
  obtain ⟨gap, pad, room, prepared⟩ := numeralRun input
  let writer := writeVocabulary states symbols
  obtain ⟨leftover, written⟩ := writer.runFrom_pad_right pad
    (write_vocabulary_run states symbols (width input.length) gap input room)
  have joined := (prepareNumeral degree).link_continue writer (fun _ => some writer.start) prepared rfl written
  exact ⟨gap, leftover, room, (prepareVocabulary states symbols degree).runFrom_le joined (within input.length)⟩

end FO2PO.Decoding.GuardedWord.FormulaStartHeader
