import FO2PO.GuardedFormulaInputCycle

/-! Traverse the retained input bits of a prepared formula tape. The
input bits are marked in place. A fresh address and the initial-label
numeral are restored at the end of each completed round. -/
namespace FO2PO.Decoding.GuardedWord.FormulaInputStream

open FO2PO.Statements
open FO2PO.Guarded.Alternation
open FormulaComparison FormulaInputCycle

private abbrev C := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev larger : 6 ≤ 7 := by decide
private abbrev widen := AlphabetTape.liftCell larger
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev bits (w : Word) : List C := w.map bit
private def mark6 (b : Bool) : Cell 6 := if b then 6 else 5
private def marked (b : Bool) : C := if b then 6 else 5
private def sentinel (fits : Bool) : C := if fits then 4 else 0

/-- The input follows the address field, with nearest cells first. -/
def inputField (done todo : Word) (tail : List (Cell 6)) : List (Cell 6) :=
  done.map mark6 ++ todo.map (AlphabetTape.binaryCell 4) ++ 4 :: tail

def inputTape (width address : Nat) (done todo : Word) (tail : List (Cell 6))
    (gap : Nat) (out : Word) (padding : List (Cell 6)) : AlphabetTape 7 :=
  comparisonTape [] (addressDigits width address) (decide (highAddress width address = 0))
    (inputField done todo tail) (width + 8) gap out padding

private def scanned (digits : Word) (fits : Bool) (done : Word) : List C :=
  bits digits ++ sentinel fits :: done.map marked

private def rightSide (width gap : Nat) (out : Word) (padding : List (Cell 6)) : List C :=
  bits (encodeNat (width + 8)) ++ (List.replicate gap 0 ++ 4 :: (bits out ++ padding.map widen))

private theorem inputTape_view (width address : Nat) (done todo : Word)
    (tail padding : List (Cell 6)) (gap : Nat) (out : Word) :
    inputTape width address done todo tail gap out padding =
      R (3 :: (scanned (addressDigits width address) (decide (highAddress width address = 0)) done ++
        bits todo ++ 4 :: tail.map widen)) (rightSide width gap out padding) := by
  have bitEq : widen ∘ AlphabetTape.binaryCell 4 = bit := by
    funext b
    cases b <;> exact Fin.ext rfl
  have markEq : widen ∘ mark6 = marked := by
    funext b
    cases b <;> exact Fin.ext rfl
  have lastEq (f : Bool) : widen (if f then 4 else 0 : Cell 6) = sentinel f := by
    cases f <;> exact Fin.ext rfl
  unfold inputTape comparisonTape
  rw [FormulaIndex.indexTape_eq]
  change R (3 :: List.map widen ((addressDigits width address).map (AlphabetTape.binaryCell 4) ++
    (if decide (highAddress width address = 0) then 4 else 0) :: inputField done todo tail)) _ = _
  simp only [inputField, scanned, rightSide, List.map_append, List.map_cons, List.map_map, bitEq, markEq,
    lastEq, List.append_assoc, List.cons_append]
  rfl

private theorem scanned_length (digits : Word) (fits : Bool) (done : Word) :
    (scanned digits fits done).length = digits.length + done.length + 1 := by
  simp only [scanned, List.length_append, List.length_map, List.length_cons]
  omega

private theorem scanned_clear (digits : Word) (fits : Bool) (done : Word) :
    ∀ a ∈ scanned digits fits done, a ≠ 3 := by
  intro a mem
  rcases List.mem_append.mp mem with h | h
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    cases b <;> decide
  · rcases List.mem_cons.mp h with rfl | h
    · cases fits <;> decide
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      cases b <;> decide

private def rawBit (a : C) : Bool := a == 1 || a == 2
private def markedBit (a : C) : Bool := a == 5 || a == 6

private def findInput : AlphabetMachine 7 where
  states := 4
  start := 0
  transition q a :=
    match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | 2 => if rawBit a then .step 2 a .left else .step 3 a .left
    | _ => if markedBit a then .step 3 a .left else .halt (rawBit a)

private theorem find_run (digits done : Word) (fits : Bool) (a : C) (left right : List C)
    (nonempty : right ≠ []) (unmarked : markedBit a = false) :
    findInput.runFrom (digits.length + done.length + 4) findInput.start
      (R (3 :: (scanned digits fits done ++ a :: left)) right) =
    some (rawBit a, L (a :: left) ((scanned digits fits done).reverse ++ 3 :: right)) := by
  let rest := done.map marked ++ a :: left
  let all := scanned digits fits done ++ a :: left
  have enter : findInput.Steps 2 findInput.start (R (3 :: all) right)
      (2 : Fin 4) (L all (3 :: right)) := by
    cases right with
    | nil => exact (nonempty rfl).elim
    | cons b bs =>
      have first := AlphabetMachine.Steps.one (M := findInput) (t := R (3 :: all) (b :: bs))
        (show findInput.transition findInput.start b = .step (1 : Fin 4) b .left from rfl)
      have second := AlphabetMachine.Steps.one (M := findInput) (t := L (3 :: all) (b :: bs))
        (show findInput.transition (1 : Fin 4) 3 = .step (2 : Fin 4) 3 .left from rfl)
      exact first.trans second
  have scan := findInput.sweepLeft (2 : Fin 4) id (bits digits) (sentinel fits :: rest) (3 :: right) (by
    intro c hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
    cases b <;> rfl)
  have pastDigits : findInput.Steps digits.length (2 : Fin 4) (L all (3 :: right))
      (2 : Fin 4) (L (sentinel fits :: rest) ((bits digits).reverse ++ 3 :: right)) := by
    simpa only [all, scanned, rest, bits, List.length_map, List.map_id_fun, id_eq,
      List.append_assoc, List.cons_append] using scan
  have boundary := AlphabetMachine.Steps.one (M := findInput)
    (t := L (sentinel fits :: rest) ((bits digits).reverse ++ 3 :: right))
    (show findInput.transition (2 : Fin 4) (sentinel fits) =
      .step (3 : Fin 4) (sentinel fits) .left from by cases fits <;> rfl)
  have skip := findInput.sweepLeft (3 : Fin 4) id (done.map marked) (a :: left)
    (sentinel fits :: ((bits digits).reverse ++ 3 :: right)) (by
      intro c hc
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
      cases b <;> rfl)
  have pastInput : findInput.Steps done.length (3 : Fin 4)
      (L rest (sentinel fits :: ((bits digits).reverse ++ 3 :: right)))
      (3 : Fin 4) (L (a :: left) ((scanned digits fits done).reverse ++ 3 :: right)) := by
    simpa only [rest, scanned, List.length_map, List.map_id_fun, id_eq, List.reverse_append,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using skip
  exact (((enter.trans pastDigits).trans boundary).trans pastInput).runFrom
    (show findInput.transition (3 : Fin 4) a = _ from by
      change (if markedBit a then _ else _) = _
      simp only [unmarked, Bool.false_eq_true] <;> rfl)
    (by omega)

private def emitSelected (P : Program states symbols) : AlphabetMachine 7 :=
  chooseAfter (returnToIndex true) (cycleMachine (cellOffset P false)) (cycleMachine (cellOffset P true))

private def stopStream : AlphabetMachine 7 := (returnToIndex false).withAnswer false

private def streamRound (P : Program states symbols) : AlphabetMachine 7 :=
  chooseAfter findInput stopStream (emitSelected P)

def streamMachine (P : Program states symbols) : AlphabetMachine 7 :=
  (streamRound P).repeatWhen (fun again _ => again)

private theorem stream_start (P : Program states symbols) :
    (streamMachine P).start = (streamRound P).start := rfl

private theorem round_bit (P : Program states symbols) (b : Bool) (width address gap bound : Nat)
    (done todo out : Word) (tail padding : List (Cell 6))
    (room : cycleReserve width (cellOffset P b) ≤ gap)
    (indices : width + 8 ≤ bound ∧ width + cellOffset P b ≤ bound)
    (gapBound : released (width + 8) + gap ≤ bound)
    (outBound : out.length + (inputChunk P width address b).length ≤ bound) :
    ∃ spare, spare ≤ cycleGrowth width (cellOffset P b) + gap ∧
      gap ≤ spare + cycleReserve width (cellOffset P b) ∧
      (streamRound P).runFrom (2 * (width + done.length) + 8 +
        cycleFuel bound width (cellOffset P b)) (streamRound P).start
        (inputTape width address done (b :: todo) tail gap out
          (List.replicate (inputChunk P width address b).length 0 ++ padding)) =
      some (true, inputTape width (address + 1) (done ++ [b]) todo tail spare
        (out ++ inputChunk P width address b) padding) := by
  let digits := addressDigits width address
  let fits := decide (highAddress width address = 0)
  let span := scanned digits fits done
  let left := bits todo ++ 4 :: tail.map widen
  let rest := List.replicate (inputChunk P width address b).length (0 : Cell 6) ++ padding
  let right := rightSide width gap out rest
  have nonempty : right ≠ [] := by simp [right, rightSide]
  have before : inputTape width address done (b :: todo) tail gap out rest =
      R (3 :: (span ++ bit b :: left)) right := by
    simp only [inputTape_view, digits, fits, span, left, right, bits, List.map_cons, List.append_assoc, List.cons_append]
  have after : inputTape width address (done ++ [b]) todo tail gap out rest =
      R (3 :: (span ++ marked b :: left)) right := by
    simp only [inputTape_view, digits, fits, span, left, right, scanned, List.map_append, List.map_singleton,
      List.append_assoc, List.cons_append, List.nil_append]
  have clean := find_run digits done fits (bit b) left right nonempty (by cases b <;> decide)
  rw [show rawBit (bit b) = true from by cases b <;> decide, ← before, addressDigits_length] at clean
  have selected := return_bit_from_span b span left right (scanned_clear digits fits done)
  change (returnToIndex true).runFrom _ _ (L (bit b :: left) (span.reverse ++ 3 :: right)) =
    some (b, R (3 :: (span ++ marked b :: left)) right) at selected
  rw [← after, show span.length = width + done.length + 1 from by
    dsimp only [span]; rw [scanned_length, addressDigits_length]] at selected
  obtain ⟨spare, saved, spent, written⟩ := run_cycle P b width address gap bound out
    (inputField (done ++ [b]) todo tail) padding room indices gapBound outBound
  change (cycleMachine (cellOffset P b)).runFrom _ _
    (inputTape width address (done ++ [b]) todo tail gap out rest) =
    some (true, inputTape width (address + 1) (done ++ [b]) todo tail spare
      (out ++ inputChunk P width address b) padding) at written
  have emitted : (emitSelected P).runFrom (width + done.length + 1 + 3 +
      cycleFuel bound width (cellOffset P b)) (emitSelected P).start (L (bit b :: left) (span.reverse ++ 3 :: right)) =
      some (true, inputTape width (address + 1) (done ++ [b]) todo tail spare
        (out ++ inputChunk P width address b) padding) := by
    cases b
    · exact choose_false (returnToIndex true) (cycleMachine (cellOffset P false))
        (cycleMachine (cellOffset P true)) selected written
    · exact choose_true (returnToIndex true) (cycleMachine (cellOffset P false))
        (cycleMachine (cellOffset P true)) selected written
  have result := choose_true findInput stopStream (emitSelected P) clean emitted
  refine ⟨spare, saved, spent, ?_⟩
  have fuel : width + done.length + 4 + (width + done.length + 1 + 3 +
      cycleFuel bound width (cellOffset P b)) =
    2 * (width + done.length) + 8 + cycleFuel bound width (cellOffset P b) := by omega
  rwa [fuel] at result

private theorem round_end (P : Program states symbols) (width address gap : Nat)
    (done out : Word) (tail padding : List (Cell 6)) :
    (streamRound P).runFrom (2 * (width + done.length) + 8) (streamRound P).start
      (inputTape width address done [] tail gap out padding) =
    some (false, inputTape width address done [] tail gap out padding) := by
  let digits := addressDigits width address
  let fits := decide (highAddress width address = 0)
  let span := scanned digits fits done
  let left := tail.map widen
  let right := rightSide width gap out padding
  have nonempty : right ≠ [] := by simp [right, rightSide]
  have view : inputTape width address done [] tail gap out padding = R (3 :: (span ++ 4 :: left)) right := by
    simp only [inputTape_view, digits, fits, span, left, right, bits, List.map_nil, List.append_assoc, List.nil_append]
  have clean := find_run digits done fits 4 left right nonempty rfl
  rw [show rawBit 4 = false from rfl, ← view, addressDigits_length] at clean
  have selected := return_end_from_span span left right (scanned_clear digits fits done)
  change (returnToIndex false).runFrom _ _
    (L (4 :: left) (span.reverse ++ 3 :: right)) = some (true, R (3 :: (span ++ 4 :: left)) right) at selected
  rw [← view, show span.length = width + done.length + 1 from by
    dsimp only [span]; rw [scanned_length, addressDigits_length]] at selected
  have ended := (returnToIndex false).withAnswer_run false selected
  have result := choose_false findInput stopStream (emitSelected P) clean ended
  have fuel : width + done.length + 4 + (width + done.length + 1 + 3) =
    2 * (width + done.length) + 8 := by omega
  rwa [fuel] at result



/-- Visit one more input bit, preserving the address. The supplied
subroutine operates at the numeral after the input bit has been marked. -/
def visitInput (body : AlphabetMachine 7) : AlphabetMachine 7 :=
  chooseAfter findInput stopStream ((returnToIndex true).link body (fun _ => some body.start))

theorem visit_input_bit (body : AlphabetMachine 7) (width address gap fuel : Nat) (b : Bool)
    (done todo out : Word) (tail padding : List (Cell 6)) {answer : Bool} {result : AlphabetTape 7}
    (ran : body.runFrom fuel body.start
      (inputTape width address (done ++ [b]) todo tail gap out padding) = some (answer, result)) :
    (visitInput body).runFrom (2 * (width + done.length) + 8 + fuel) (visitInput body).start
      (inputTape width address done (b :: todo) tail gap out padding) = some (answer, result) := by
  let digits := addressDigits width address
  let fits := decide (highAddress width address = 0)
  let span := scanned digits fits done
  let left := bits todo ++ 4 :: tail.map widen
  let right := rightSide width gap out padding
  have shape : inputTape width address done (b :: todo) tail gap out padding =
      R (3 :: (span ++ bit b :: left)) right := by
    simp only [inputTape_view, digits, fits, span, left, right, bits, List.map_cons, List.append_assoc, List.cons_append]
  have after : inputTape width address (done ++ [b]) todo tail gap out padding =
      R (3 :: (span ++ marked b :: left)) right := by
    simp only [inputTape_view, digits, fits, span, left, right, scanned, List.map_append, List.map_singleton,
      List.append_assoc, List.cons_append, List.nil_append]
  have clean := find_run digits done fits (bit b) left right (by simp [right, rightSide]) (by cases b <;> decide)
  rw [show rawBit (bit b) = true from by cases b <;> decide, ← shape, addressDigits_length] at clean
  have selected := return_bit_from_span b span left right (scanned_clear digits fits done)
  change (returnToIndex true).runFrom _ _ (L (bit b :: left) (span.reverse ++ 3 :: right)) =
    some (b, R (3 :: (span ++ marked b :: left)) right) at selected
  rw [← after, show span.length = width + done.length + 1 from by
    dsimp only [span]; rw [scanned_length, addressDigits_length]] at selected
  have visited := (returnToIndex true).link_continue body (fun _ => some body.start) selected rfl ran
  have joined := choose_true findInput stopStream ((returnToIndex true).link body (fun _ => some body.start))
    clean visited
  have time : width + done.length + 4 + (width + done.length + 1 + 3 + fuel) =
      2 * (width + done.length) + 8 + fuel := by omega
  rwa [time] at joined

theorem visit_input_end (body : AlphabetMachine 7) (width address gap : Nat)
    (done out : Word) (tail padding : List (Cell 6)) :
    (visitInput body).runFrom (2 * (width + done.length) + 8) (visitInput body).start
      (inputTape width address done [] tail gap out padding) =
    some (false, inputTape width address done [] tail gap out padding) := by
  let digits := addressDigits width address
  let fits := decide (highAddress width address = 0)
  let span := scanned digits fits done
  let left := tail.map widen
  let right := rightSide width gap out padding
  have view : inputTape width address done [] tail gap out padding = R (3 :: (span ++ 4 :: left)) right := by
    simp only [inputTape_view, digits, fits, span, left, right, bits, List.map_nil, List.append_assoc, List.nil_append]
  have clean := find_run digits done fits 4 left right (by simp [right, rightSide]) rfl
  rw [show rawBit 4 = false from rfl, ← view, addressDigits_length] at clean
  have selected := return_end_from_span span left right (scanned_clear digits fits done)
  change (returnToIndex false).runFrom _ _ (L (4 :: left) (span.reverse ++ 3 :: right)) =
    some (true, R (3 :: (span ++ 4 :: left)) right) at selected
  rw [← view, show span.length = width + done.length + 1 from by
    dsimp only [span]; rw [scanned_length, addressDigits_length]] at selected
  have ended := (returnToIndex false).withAnswer_run false selected
  have result := choose_false findInput stopStream ((returnToIndex true).link body (fun _ => some body.start))
    clean ended
  have fuel : width + done.length + 4 + (width + done.length + 1 + 3) =
    2 * (width + done.length) + 8 := by omega
  rwa [fuel] at result

private def unmarkSymbol (a : C) : C := if a = 6 then 2 else 1

abbrev unmarkInput : AlphabetMachine 7 where
  states := 6
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | 2 => if rawBit a then .step 2 a .left else .step 3 a .left
    | 3 => if a = 4 then .step 4 a .right else .step 3 (unmarkSymbol a) .left
    | 4 => if a = 3 then .step 5 a .right else .step 4 a .right
    | _ => .halt true

theorem unmark_input_run (width address gap : Nat) (input out : Word) (tail padding : List (Cell 6)) :
    unmarkInput.runFrom (2 * (width + input.length) + 7) unmarkInput.start
      (inputTape width address input [] tail gap out padding) =
    some (true, inputTape width address [] input tail gap out padding) := by
  let degrees := addressDigits width address
  let digits := bits degrees
  let fence := sentinel (decide (highAddress width address = 0))
  let fenceTail := 4 :: tail.map widen
  let right := rightSide width gap out padding
  let old := input.map marked
  let left := digits ++ fence :: (old ++ fenceTail)
  have rightSome : right ≠ [] := by simp [right, rightSide]
  have enter : unmarkInput.Steps 2 unmarkInput.start (R (3 :: left) right) (2 : Fin 6)
      (L left (3 :: right)) := by
    cases h : right with
    | nil => exact (rightSome h).elim
    | cons a as =>
      exact .step (write := a) (direction := .left) rfl
        (.step (write := 3) (direction := .left) rfl (.refl _ _))
  have scan := unmarkInput.sweepLeft (2 : Fin 6) id digits (fence :: (old ++ fenceTail)) (3 :: right) (by
    intro a m
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp m
    cases b <;> rfl)
  simp only [List.map_id_fun, id_eq] at scan
  let scannedAddress := digits.reverse ++ 3 :: right
  have cross := AlphabetMachine.Steps.one (M := unmarkInput)
    (t := L (fence :: (old ++ fenceTail)) scannedAddress)
    (show unmarkInput.transition (2 : Fin 6) fence = .step (3 : Fin 6) fence .left by
      unfold fence
      cases decide (highAddress width address = 0) <;> rfl)
  have rewriteBits := unmarkInput.sweepLeft (3 : Fin 6) unmarkSymbol old fenceTail (fence :: scannedAddress) (by
    intro a m
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp m
    cases b <;> rfl)
  have digitEq : unmarkSymbol ∘ marked = bit := by
    funext b
    cases b <;> rfl
  have restored : old.reverse.map unmarkSymbol = (bits input).reverse := by
    simp only [old, List.map_reverse, List.map_map, digitEq]
  rw [restored] at rewriteBits
  have turn := AlphabetMachine.Steps.one (M := unmarkInput)
    (t := L fenceTail ((bits input).reverse ++ fence :: scannedAddress))
    (show unmarkInput.transition (3 : Fin 6) 4 = .step (4 : Fin 6) 4 .right from rfl)
  let back := (bits input).reverse ++ fence :: digits.reverse
  have rewind := unmarkInput.sweepRight (4 : Fin 6) id back fenceTail (3 :: right) (by
    intro a m
    change (if a = 3 then _ else _) = _
    apply ite_eq_right
    rcases List.mem_append.mp m with m | m
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
      cases b <;> decide
    · rcases List.mem_cons.mp m with rfl | m
      · unfold fence
        cases decide (highAddress width address = 0) <;> decide
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
        cases b <;> decide)
  have shape : back.reverse = digits ++ fence :: bits input := by
    simp [back, List.reverse_append, List.append_assoc]
  simp only [List.map_id_fun, id_eq, shape] at rewind
  have pass : unmarkInput.Steps back.length (4 : Fin 6)
      (R fenceTail ((bits input).reverse ++ fence :: scannedAddress))
      (4 : Fin 6) (R (digits ++ fence :: (bits input ++ fenceTail)) (3 :: right)) := by
    simpa only [back, scannedAddress, List.append_assoc, List.cons_append] using rewind
  have exit := AlphabetMachine.Steps.one (M := unmarkInput)
    (t := R (digits ++ fence :: (bits input ++ fenceTail)) (3 :: right))
    (show unmarkInput.transition (4 : Fin 6) 3 = .step (5 : Fin 6) 3 .right from rfl)
  have ran := (((((enter.trans scan).trans cross).trans rewriteBits).trans turn).trans pass).trans exit
  have time : 2 + digits.length + 1 + old.length + 1 + back.length + 1 + 1 ≤
      2 * (width + input.length) + 7 := by
    simp only [back, digits, degrees, old, List.length_append, List.length_reverse, List.length_cons,
      List.length_map, addressDigits_length]
    omega
  have halted := ran.runFrom (show unmarkInput.transition (5 : Fin 6) _ = .halt true from rfl) time
  simp only [inputTape_view, scanned, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  exact halted

/-- The middle part of an instance, beginning at an arbitrary address. -/
def inputChunks (P : Program states symbols) (width : Nat) : Nat → Word → Word
  | _, [] => []
  | address, b :: rest => inputChunk P width address b ++ inputChunks P width (address + 1) rest

theorem inputChunks_eq (P : Program states symbols) (width address : Nat) (w : Word) :
    inputChunks P width address w = (w.zipIdx address).flatMap (fun entry => inputChunk P width entry.2 entry.1) := by
  induction w generalizing address with
  | nil => rfl
  | cons b rest ih => simp [inputChunks, List.zipIdx_cons, ih]

def largestOffset (P : Program states symbols) : Nat := max (cellOffset P false) (cellOffset P true)

private theorem offset_le (P : Program states symbols) (b : Bool) : cellOffset P b ≤ largestOffset P := by
  cases b
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

def reservePerCell (P : Program states symbols) (width : Nat) : Nat := cycleReserve width (largestOffset P)

private theorem reserve_le (P : Program states symbols) (b : Bool) (width : Nat) :
    cycleReserve width (cellOffset P b) ≤ reservePerCell P width := by
  have h := offset_le P b
  unfold reservePerCell cycleReserve
  omega

private theorem growth_le (P : Program states symbols) (b : Bool) (width : Nat) :
    cycleGrowth width (cellOffset P b) ≤ reservePerCell P width := by
  have a := EncodingBounds.encodeNat_length_le (width + 8)
  have c := EncodingBounds.encodeNat_length_le (width + cellOffset P b)
  have reserve := reserve_le P b width
  unfold cycleGrowth released at *
  unfold cycleReserve at reserve
  omega

private theorem cycleFuel_offset_le {bound width low high : Nat} (h : low ≤ high) :
    cycleFuel bound width low ≤ cycleFuel bound width high := by
  unfold cycleFuel FormulaInputCell.inputCellFuel FormulaIndex.offsetFuel
  have hm := Nat.mul_le_mul_right (3 + 5 * (2 * bound + 3) + 18 + 3) h
  omega

private def roundBudget (P : Program states symbols) (bound width : Nat) : Nat :=
  2 * (width + bound) + 8 + cycleFuel bound width (largestOffset P)

def streamFuel (P : Program states symbols) (bound width length : Nat) : Nat :=
  (length + 1) * roundBudget P bound width

theorem streamFuel_polynomial (P : Program states symbols) {bound width length : Nat → Nat}
    (hb : Complexity.HasPolyBound bound) (hw : Complexity.HasPolyBound width)
    (hl : Complexity.HasPolyBound length) :
    Complexity.HasPolyBound (fun n => streamFuel P (bound n) (width n) (length n)) :=
  (hl.add (Complexity.HasPolyBound.const 1)).mul
    (((((Complexity.HasPolyBound.const 2).mul (hw.add hb)).add
      (Complexity.HasPolyBound.const 8)).add
      (cycleFuel_polynomial hb hw (Complexity.HasPolyBound.const (largestOffset P)))))

set_option maxHeartbeats 400000 in
/-- One finite-control machine emits every input clause. The gap estimate
accounts for both directions of change of the variable-length numeral. -/
theorem run_stream (P : Program states symbols) (width address gap bound : Nat)
    (done todo out : Word) (tail padding : List (Cell 6))
    (space : todo.length * reservePerCell P width ≤ gap)
    (extent : released (width + 8) + gap + todo.length * reservePerCell P width ≤ bound)
    (indices : width + 8 ≤ bound ∧ width + largestOffset P ≤ bound)
    (inputSize : done.length + todo.length ≤ bound)
    (outputSize : out.length + (inputChunks P width address todo).length ≤ bound) :
    ∃ spare, spare ≤ gap + todo.length * reservePerCell P width ∧
      gap ≤ spare + todo.length * reservePerCell P width ∧
      (streamMachine P).runFrom (streamFuel P bound width todo.length) (streamMachine P).start
        (inputTape width address done todo tail gap out
          (List.replicate (inputChunks P width address todo).length 0 ++ padding)) =
      some (false, inputTape width (address + todo.length) (done ++ todo) [] tail spare
        (out ++ inputChunks P width address todo) padding) := by
  induction todo generalizing address gap done out with
  | nil =>
    have ran := round_end P width address gap done out tail padding
    have time : 2 * (width + done.length) + 8 ≤ roundBudget P bound width := by
      simp only [List.length_nil, Nat.add_zero] at inputSize
      unfold roundBudget
      omega
    have final := (streamRound P).repeat_stop (fun again _ => again)
      ((streamRound P).runFrom_le ran time) rfl
    refine ⟨gap, by simp, by simp, ?_⟩
    rw [stream_start]
    simpa [streamMachine, streamFuel, inputChunks] using final
  | cons b more ih =>
    let word := inputChunk P width address b
    let rest := inputChunks P width (address + 1) more
    let after := List.replicate rest.length (0 : Cell 6) ++ padding
    have headLe := reserve_le P b width
    have headGrow := growth_le P b width
    have sizeEq : (b :: more).length * reservePerCell P width = more.length * reservePerCell P width + reservePerCell P width := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [sizeEq] at space extent
    have nextOffset := offset_le P b
    have headTime : width + cellOffset P b ≤ bound := by have h := indices.2; omega
    have outHead : out.length + word.length ≤ bound := by
      simp only [inputChunks, List.length_append] at outputSize
      change out.length + (word.length + rest.length) ≤ bound at outputSize
      omega
    obtain ⟨spare, saved, spent, one⟩ :=
      round_bit P b width address gap bound done more out tail after (by omega) ⟨indices.1, headTime⟩
        (by omega) outHead
    have laterSpace : more.length * reservePerCell P width ≤ spare := by omega
    have laterExtent : released (width + 8) + spare + more.length * reservePerCell P width ≤ bound := by
      omega
    have laterInput : (done ++ [b]).length + more.length ≤ bound := by
      simp only [List.length_append, List.length_cons, List.length_nil] at inputSize ⊢
      omega
    have laterOutput : (out ++ word).length + rest.length ≤ bound := by
      simp only [inputChunks, List.length_append] at outputSize
      change out.length + (word.length + rest.length) ≤ bound at outputSize
      simp only [List.length_append]
      omega
    obtain ⟨finalGap, finalLe, finalSpent, later⟩ :=
      ih (address + 1) spare (done ++ [b]) (out ++ word) laterSpace laterExtent laterInput laterOutput
    have time : 2 * (width + done.length) + 8 + cycleFuel bound width (cellOffset P b) ≤
        roundBudget P bound width := by
      unfold roundBudget
      have h := cycleFuel_offset_le (bound := bound) (width := width) nextOffset
      omega
    have together := (streamRound P).repeat_continue (fun again _ => again)
      ((streamRound P).runFrom_le one time) rfl later
    have paddingEq : List.replicate word.length (0 : Cell 6) ++ after =
        List.replicate (inputChunks P width address (b :: more)).length 0 ++ padding := by
      simp only [after, inputChunks, ← List.append_assoc, List.replicate_append_replicate,
        word, rest, List.length_append]
    have timeEq : roundBudget P bound width + streamFuel P bound width more.length =
        streamFuel P bound width (b :: more).length := by
      simp only [streamFuel, List.length_cons, Nat.succ_mul]
      omega
    have addressEq : address + 1 + more.length = address + (b :: more).length := by
      simp only [List.length_cons]
      omega
    refine ⟨finalGap, ?_, ?_, ?_⟩
    · rw [sizeEq]
      omega
    · rw [sizeEq]
      omega
    · rw [stream_start]
      rw [timeEq, addressEq] at together
      simpa only [streamMachine, word, rest, paddingEq, inputChunks, List.append_assoc,
        List.singleton_append] using together


private theorem inputTape_pad (width address gap amount : Nat) (done todo out : Word)
    (tail : List (Cell 6)) :
    inputTape width address done todo tail gap out (List.replicate amount 0) =
      (inputTape width address done todo tail gap out []).pad 0 amount := by
  rw [inputTape_view, inputTape_view]
  let right := rightSide width gap out []
  have nonempty : right ≠ [] := by simp [right, rightSide]
  have padded : rightSide width gap out (List.replicate amount 0) = right ++ List.replicate amount 0 := by
    simp only [rightSide, right, List.map_replicate, AlphabetTape.liftCell_zero, List.map_nil, List.append_nil,
      List.append_assoc, List.cons_append]
  rw [padded]
  let left := 3 :: (scanned (addressDigits width address) (decide (highAddress width address = 0)) done ++
    bits todo ++ 4 :: tail.map widen)
  change R left (right ++ List.replicate amount 0) = (R left right).pad 0 amount
  generalize right = cells at nonempty ⊢
  cases cells with
  | nil => exact (nonempty rfl).elim
  | cons a as => simp [AlphabetTape.pointRight, AlphabetTape.pad, AlphabetTape.readSide]

/-- Explicit right padding can be replaced by the tape's implicit blanks. -/
theorem run_stream_unpadded (P : Program states symbols) (width address gap bound : Nat)
    (done todo out : Word) (tail : List (Cell 6))
    (space : todo.length * reservePerCell P width ≤ gap)
    (extent : released (width + 8) + gap + todo.length * reservePerCell P width ≤ bound)
    (indices : width + 8 ≤ bound ∧ width + largestOffset P ≤ bound)
    (inputSize : done.length + todo.length ≤ bound)
    (outputSize : out.length + (inputChunks P width address todo).length ≤ bound) :
    ∃ spare result, spare ≤ gap + todo.length * reservePerCell P width ∧
      (streamMachine P).runFrom (streamFuel P bound width todo.length) (streamMachine P).start
        (inputTape width address done todo tail gap out []) = some (false, result) ∧
      result.encoded.SameContents
        (inputTape width (address + todo.length) (done ++ todo) [] tail spare
          (out ++ inputChunks P width address todo) []).encoded := by
  obtain ⟨spare, saved, _, ran⟩ := run_stream P width address gap bound done todo out tail []
    space extent indices inputSize outputSize
  rw [List.append_nil, inputTape_pad] at ran
  obtain ⟨result, unused, exactRun, same⟩ := (streamMachine P).runFrom_unpad_right _ ran
  refine ⟨spare, result, saved, exactRun, ?_⟩
  rw [same]
  exact (AlphabetTape.encoded_pad result 0 unused).symm

/-- The cursor is on the initial-label numeral. The prefix has already been
written. The source bits in the work field are all unmarked. -/
def initialStreamTape (P : Program states symbols) (width : Nat) (w : Word) : AlphabetTape 7 :=
  inputTape width 0 [] w [] (w.length * reservePerCell P width) (instancePrefix P width) []

def finalStreamGapBound (P : Program states symbols) (width length : Nat) : Nat :=
  2 * (length * reservePerCell P width)

private def streamBound (P : Program states symbols) (width length total : Nat) : Nat :=
  2 * (width + 8) + 2 * (length * reservePerCell P width) +
    (width + 8) + (width + largestOffset P) + length + total

private theorem streamBound_polynomial (P : Program states symbols) {width total : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (ht : Complexity.HasPolyBound total) :
    Complexity.HasPolyBound (fun n => streamBound P (width n) n (total n)) := by
  unfold streamBound reservePerCell cycleReserve
  repeat first
  | exact hw
  | exact ht
  | exact Complexity.HasPolyBound.argument
  | apply Complexity.HasPolyBound.const
  | apply Complexity.HasPolyBound.add
  | apply Complexity.HasPolyBound.mul

/-- For every raw input word, the middle-stage machine has a single
polynomial time bound on its prepared tape and emits exactly the
input-dependent middle segment. -/
theorem run_word_from_prepared (P : Program states symbols) (widthDegree : Nat) :
    ∃ timeDegree, ∀ w : Word, let width := Complexity.poly widthDegree w.length
      ∃ spare result, spare ≤ finalStreamGapBound P width w.length ∧
        (streamMachine P).runFrom (Complexity.poly timeDegree w.length) (streamMachine P).start
          (initialStreamTape P width w) = some (false, result) ∧
        result.encoded.SameContents
          (inputTape width w.length w [] [] spare
            (instancePrefix P width ++ (w.zipIdx).flatMap (fun e => inputChunk P width e.2 e.1)) []).encoded := by
  let width := Complexity.poly widthDegree
  have widthPoly : Complexity.HasPolyBound width := ⟨widthDegree, fun _ => Nat.le_refl _⟩
  obtain ⟨lengthDegree, lengthBound⟩ := encoded_length_polynomial P width widthPoly
  let total := Complexity.poly lengthDegree
  have totalPoly : Complexity.HasPolyBound total := ⟨lengthDegree, fun _ => Nat.le_refl _⟩
  obtain ⟨timeDegree, within⟩ := streamFuel_polynomial P (streamBound_polynomial P widthPoly totalPoly)
    widthPoly Complexity.HasPolyBound.argument
  refine ⟨timeDegree, fun w => ?_⟩
  let bits := width w.length
  let gap := w.length * reservePerCell P bits
  let bound := streamBound P bits w.length (total w.length)
  have full : (encodeInstance P width w).length ≤ total w.length := lengthBound w
  have middle := encodeInstance_eq_chunks P width w
  change encodeInstance P width w =
    instancePrefix P bits ++ (w.zipIdx).flatMap (fun e => inputChunk P bits e.2 e.1) ++
      instanceSuffix P bits w.length at middle
  have outBound : (instancePrefix P bits).length + (inputChunks P bits 0 w).length ≤ total w.length := by
    rw [inputChunks_eq]
    rw [middle, List.length_append, List.length_append] at full
    omega
  have releasedBound : released (bits + 8) ≤ 2 * (bits + 8) := by
    have h := EncodingBounds.encodeNat_length_le (bits + 8)
    unfold released
    omega
  have extent : released (bits + 8) + gap + w.length * reservePerCell P bits ≤ bound := by
    dsimp only [gap, bound, streamBound]
    omega
  obtain ⟨spare, result, saved, ran, contents⟩ := run_stream_unpadded P bits 0 gap bound [] w
    (instancePrefix P bits) [] (Nat.le_refl _) extent
    (by dsimp only [bound, streamBound]; omega) (by dsimp only [bound, streamBound]; simp; omega)
    (by dsimp only [bound, streamBound]; omega)
  refine ⟨spare, result, ?_, (streamMachine P).runFrom_le ran (within w.length), ?_⟩
  · change spare ≤ finalStreamGapBound P bits w.length
    unfold finalStreamGapBound
    dsimp only [gap] at saved
    omega
  simpa only [List.nil_append, Nat.zero_add, inputChunks_eq] using contents


/-- Clear the work fields and leave the cursor at the output. No letter
of the assembled word is read or overwritten by this machine. -/
private abbrev exposeFrame (clearTail : Bool) : AlphabetMachine 7 where
  states := 8
  start := 0
  transition q a :=
    match q.val with
    | 0 => .step 1 7 .left
    | 1 => .step 2 0 .left
    | 2 => if rawBit a then .step 2 0 .left else .step 3 0 .left
    | 3 => if markedBit a then .step 3 0 .left
        else if clearTail then .step 7 0 .left else .step 4 0 .right
    | 4 => if a = 7 then .step 5 0 .right else .step 4 0 .right
    | 5 => if a = 4 then .step 6 0 .right else .step 5 0 .right
    | 7 => if a = 0 then .step 4 0 .right else .step 7 0 .left
    | _ => .halt true

def exposeOutput : AlphabetMachine 7 := exposeFrame false

/-- Erase a contiguous nonblank scratch field beyond the input delimiter. -/
def exposeRetainedOutput : AlphabetMachine 7 := exposeFrame true

def exposeFuel (width count gap : Nat) : Nat :=
  2 * (width + count) + (encodeNat (width + 8)).length + gap + 8

def exposeRetainedFuel (width count gap tailLength : Nat) : Nat :=
  exposeFuel width count gap + 2 * (tailLength + 1)

private theorem expose_turn (clearTail : Bool) (tail right : List C)
    (empty : clearTail = false → tail = []) (valid : ∀ a ∈ tail, a ≠ 0) :
    let extra := if clearTail then tail.length + 1 else 0
    (exposeFrame clearTail).Steps (1 + extra) (3 : Fin 8) (L (4 :: tail) right)
      (4 : Fin 8) (R [0] (List.replicate extra 0 ++ right)) := by
  cases clearTail with
  | false =>
    rw [empty rfl]
    exact .one (a := 0) (d := .right) rfl
  | true =>
    let M := exposeFrame true
    have enter := AlphabetMachine.Steps.one (M := M) (t := L (4 :: tail) right)
      (show M.transition (3 : Fin 8) 4 = .step (7 : Fin 8) 0 .left from rfl)
    have erase := M.sweepLeft (7 : Fin 8) (fun _ => 0) tail [] (0 :: right) (by
      intro a ha
      change (if a = 0 then _ else _) = _
      exact ite_eq_right (valid a ha))
    simp only [List.append_nil, List.map_const', List.length_reverse] at erase
    have exit := AlphabetMachine.Steps.one (M := M) (t := L [] (List.replicate tail.length 0 ++ 0 :: right))
      (show M.transition (7 : Fin 8) 0 = .step (4 : Fin 8) 0 .right from rfl)
    have ran := (enter.trans erase).trans exit
    simp only [ite_true, List.replicate_succ', List.append_assoc, List.singleton_append]
    simp only [Nat.add_assoc] at ran
    exact ran

private theorem expose_run (digits done numeral out : Word) (fits clearTail : Bool) (front : C) (gap : Nat)
    (tail : List C) (empty : clearTail = false → tail = []) (valid : ∀ a ∈ tail, a ≠ 0) :
    let extra := if clearTail then tail.length + 1 else 0
    (exposeFrame clearTail).runFrom (2 * (digits.length + done.length) + numeral.length + gap + 9 + 2 * extra)
      (exposeFrame clearTail).start (R (3 :: (scanned digits fits done ++ 4 :: tail))
        (front :: (bits numeral ++ List.replicate gap 0 ++ 4 :: bits out))) =
    some (true, (AlphabetTape.binaryInput 5 out).pad
      (digits.length + done.length + numeral.length + gap + 5 + extra) 0) := by
  let M := exposeFrame clearTail
  let extra := if clearTail then tail.length + 1 else 0
  let scan := scanned digits fits done ++ 4 :: tail
  let addressTail := sentinel fits :: done.map marked ++ 4 :: tail
  let remainder := bits numeral ++ List.replicate gap 0
  let right := remainder ++ 4 :: bits out
  have enter : M.Steps 2 M.start (R (3 :: scan) (front :: right))
      (2 : Fin 8) (L scan (0 :: 7 :: right)) := by
    exact .step (write := 7) (direction := .left) rfl
      (.step (write := 0) (direction := .left) rfl (.refl _ _))
  have address := M.sweepLeft (2 : Fin 8) (fun _ => 0) (bits digits) addressTail
    (0 :: 7 :: right) (by
      intro c mem
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
      cases b <;> rfl)
  let afterAddress := List.replicate digits.length (0 : C) ++ 0 :: 7 :: right
  have addressed : M.Steps digits.length (2 : Fin 8) (L scan (0 :: 7 :: right))
      (2 : Fin 8) (L addressTail afterAddress) := by
    simpa only [scan, scanned, addressTail, afterAddress, bits, List.length_map, List.map_const',
      List.length_reverse, List.append_assoc, List.cons_append] using address
  have crossBoundary := AlphabetMachine.Steps.one (M := M) (d := .left)
    (t := L addressTail afterAddress) (a := 0)
    (show M.transition (2 : Fin 8) (sentinel fits) = .step (3 : Fin 8) 0 .left from by cases fits <;> rfl)
  have read := M.sweepLeft (3 : Fin 8) (fun _ => 0) (done.map marked) (4 :: tail) (0 :: afterAddress) (by
    intro c mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl)
  let length := done.length + 1 + digits.length + 1
  let cleared := List.replicate length (0 : C)
  have clearedEq : List.replicate done.length (0 : C) ++ 0 :: afterAddress = cleared ++ 7 :: right := by
    have shape : 0 :: afterAddress =
        (List.replicate 1 (0 : C) ++ List.replicate digits.length 0 ++ List.replicate 1 0) ++ 7 :: right := by
      simp [afterAddress, List.append_assoc]
    rw [shape]
    simp only [cleared, length, ← List.append_assoc, List.replicate_append_replicate, Nat.add_assoc]
  have readInput : M.Steps done.length (3 : Fin 8)
      (L (done.map marked ++ 4 :: tail) (0 :: afterAddress)) (3 : Fin 8) (L (4 :: tail) (cleared ++ 7 :: right)) := by
    simpa only [List.length_map, List.map_const', List.length_reverse, clearedEq] using read
  let total := extra + length
  let clearedAll := List.replicate total (0 : C)
  have turn := expose_turn clearTail tail (cleared ++ 7 :: right) empty valid
  have turn' : M.Steps (1 + extra) (3 : Fin 8) (L (4 :: tail) (cleared ++ 7 :: right))
      (4 : Fin 8) (R [0] (clearedAll ++ 7 :: right)) := by
    simpa only [extra, clearedAll, total, cleared, ← List.append_assoc, List.replicate_append_replicate] using turn
  have returned := M.sweepRight (4 : Fin 8) id clearedAll [0] (7 :: right) (by
    intro c mem
    obtain rfl := List.eq_of_mem_replicate mem
    rfl)
  let workLeft := List.replicate (total + 1) (0 : C)
  have back : M.Steps total (4 : Fin 8) (R [0] (clearedAll ++ 7 :: right)) (4 : Fin 8)
      (R workLeft (7 :: right)) := by
    simpa only [clearedAll, workLeft, List.length_replicate, List.reverse_replicate, List.map_id_fun,
      id_eq, List.replicate_succ', List.singleton_append] using returned
  have unmark := AlphabetMachine.Steps.one (M := M) (t := R workLeft (7 :: right))
    (show M.transition (4 : Fin 8) 7 = .step (5 : Fin 8) 0 .right from rfl)
  have seek := M.sweepRight (5 : Fin 8) (fun _ => 0) remainder (0 :: workLeft) (4 :: bits out) (by
    intro c mem
    rcases List.mem_append.mp mem with char | blank
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp char
      cases b <;> rfl
    · obtain rfl := List.eq_of_mem_replicate blank
      rfl)
  have remainingLength : remainder.length = numeral.length + gap := by
    simp only [remainder, bits, List.length_append, List.length_map, List.length_replicate]
  let newLeft := List.replicate (remainder.length + total + 2) (0 : C)
  have there : M.Steps remainder.length (5 : Fin 8) (R (0 :: workLeft) right)
      (5 : Fin 8) (R newLeft (4 :: bits out)) := by
    have blanks : 0 :: workLeft = List.replicate (total + 2) (0 : C) := by simp [workLeft, List.replicate_succ]
    have joined : List.replicate remainder.length (0 : C) ++ 0 :: workLeft = newLeft := by
      rw [blanks, List.replicate_append_replicate]
      simp only [newLeft, Nat.add_assoc]
    simpa only [right, List.map_const', List.length_reverse, joined] using seek
  have arrive := AlphabetMachine.Steps.one (M := M) (t := R newLeft (4 :: bits out))
    (show M.transition (5 : Fin 8) 4 = .step (6 : Fin 8) 0 .right from rfl)
  have trace := ((((((enter.trans addressed).trans crossBoundary).trans readInput).trans turn').trans back).trans
    unmark).trans (there.trans arrive)
  have fuel : 2 + digits.length + 1 + done.length + (1 + extra) + total + 1 + (remainder.length + 1) + 1 ≤
      2 * (digits.length + done.length) + numeral.length + gap + 9 + 2 * extra := by
    dsimp only [total, length]
    omega
  have ran := trace.runFrom (show M.transition (6 : Fin 8) _ = .halt true from rfl) fuel
  have finalLength : remainder.length + total + 2 + 1 =
      digits.length + done.length + numeral.length + gap + 5 + extra := by
    dsimp only [total, length]
    omega
  have finalTape : (R newLeft (4 :: bits out)).move 0 .right =
      (AlphabetTape.binaryInput 5 out).pad (digits.length + done.length + numeral.length + gap + 5 + extra) 0 := by
    rw [AlphabetTape.binaryInput_pointRight, ← finalLength]
    simp only [newLeft, AlphabetTape.pointRight, AlphabetTape.readSide, AlphabetTape.pad, AlphabetTape.move,
      List.nil_append, List.replicate_succ, List.replicate_zero, List.append_nil]
  rw [finalTape] at ran
  simpa only [scan, right, remainder, List.append_assoc] using ran

/-- The (possibly empty) output is left in the binary block layout used
by the finite-alphabet projector. -/
theorem run_expose_output (width address gap : Nat) (done out : Word) :
    ∃ result, exposeOutput.runFrom (exposeFuel width done.length gap) exposeOutput.start
      (inputTape width address done [] [] gap out []) = some (true, result) ∧
      result.encoded.SameContents (Tape.input (AlphabetTape.packedWord 5 out)) := by
  let digits := addressDigits width address
  let fits := decide (highAddress width address = 0)
  have nonempty := EncodingBounds.encodeNat_length_ge (width + 8)
  cases h : encodeNat (width + 8) with
  | nil => simp [h] at nonempty
  | cons b numeral =>
    have ran := expose_run digits done numeral out fits false (bit b) gap [] (fun _ => rfl) (by simp)
    simp only [Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.add_zero] at ran
    have time : 2 * (digits.length + done.length) + numeral.length + gap + 9 = exposeFuel width done.length gap := by
      unfold exposeFuel
      simp only [digits, addressDigits_length, h, List.length_cons]
      omega
    rw [time] at ran
    have shape : inputTape width address done [] [] gap out [] =
        R (3 :: (scanned digits fits done ++ [4]))
          (bit b :: (bits numeral ++ List.replicate gap 0 ++ 4 :: bits out)) := by
      simp only [inputTape_view, rightSide, fits, digits, bits, h, List.map_cons, List.map_nil,
        List.append_nil, List.append_assoc, List.cons_append]
    rw [← shape] at ran
    exact ⟨_, ran, (AlphabetTape.encoded_pad _ _ _).trans (AlphabetTape.encoded_binaryInput 5 out)⟩


theorem run_expose_retained_output (width address gap : Nat) (done out : Word) (tail : List (Cell 6))
    (valid : ∀ a ∈ tail, a ≠ 0) :
    ∃ result, exposeRetainedOutput.runFrom (exposeRetainedFuel width done.length gap tail.length)
      exposeRetainedOutput.start (inputTape width address done [] tail gap out []) = some (true, result) ∧
      result.encoded.SameContents (Tape.input (AlphabetTape.packedWord 5 out)) := by
  let digits := addressDigits width address
  let fits := decide (highAddress width address = 0)
  have nonempty := EncodingBounds.encodeNat_length_ge (width + 8)
  have validLift (a : C) (mem : a ∈ tail.map widen) : a ≠ 0 := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
    intro e
    exact valid b hb (Fin.ext (congrArg (fun c : C => c.val) e))
  cases h : encodeNat (width + 8) with
  | nil => simp [h] at nonempty
  | cons b numeral =>
    have ran := expose_run digits done numeral out fits true (bit b) gap (tail.map widen)
      (by intro h'; cases h') validLift
    simp only [ite_true, List.length_map] at ran
    have time : 2 * (digits.length + done.length) + numeral.length + gap + 9 + 2 * (tail.length + 1) =
        exposeRetainedFuel width done.length gap tail.length := by
      unfold exposeRetainedFuel exposeFuel
      simp only [digits, addressDigits_length, h, List.length_cons]
      omega
    rw [time] at ran
    have shape : inputTape width address done [] tail gap out [] =
        R (3 :: (scanned digits fits done ++ 4 :: tail.map widen))
          (bit b :: (bits numeral ++ List.replicate gap 0 ++ 4 :: bits out)) := by
      simp only [inputTape_view, rightSide, fits, digits, bits, h, List.map_cons, List.map_nil,
        List.append_nil, List.append_assoc, List.cons_append]
    rw [← shape] at ran
    exact ⟨_, ran, (AlphabetTape.encoded_pad _ _ _).trans (AlphabetTape.encoded_binaryInput 5 out)⟩

end FO2PO.Decoding.GuardedWord.FormulaInputStream
