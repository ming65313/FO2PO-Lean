import FO2PO.GuardedFormulaComparison

/-! Restore the marked bits of a completed address field and advance that
little-endian address in place. The predicate numeral and the already
written output are preserved. -/
namespace FO2PO.Decoding.GuardedWord.FormulaAddressNext

open FO2PO.Statements
open FormulaComparison

private abbrev C := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev larger : 6 ≤ 7 := by decide
private abbrev widen := AlphabetTape.liftCell larger
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev bits (w : Word) : List C := w.map bit

private def marked (b : Bool) : C := if b then 6 else 5
private def sentinel (fits : Bool) : C := if fits then 4 else 0

/-- The Boolean result is the carry past the last stored bit. -/
def addCarry (carry : Bool) : Word → Bool × Word
  | [] => (carry, [])
  | digit :: more =>
    let result := addCarry (carry && digit) more
    (result.1, (carry != digit) :: result.2)

@[simp] theorem addCarry_length (carry : Bool) (w : Word) : (addCarry carry w).2.length = w.length := by
  induction w generalizing carry with
  | nil => rfl
  | cons digit tail ih => simp [addCarry, ih]

theorem addCarry_address (width address : Nat) (carry : Bool) :
    (addCarry carry (addressDigits width address)).2 = addressDigits width (address + carry.toNat) ∧
      highAddress width (address + carry.toNat) =
        highAddress width address + (addCarry carry (addressDigits width address)).1.toNat := by
  induction width generalizing address carry with
  | zero => exact ⟨rfl, rfl⟩
  | succ width ih =>
    let digit := decide (address % 2 = 1)
    have nextBit : (carry != digit) = decide ((address + carry.toNat) % 2 = 1) := by
      cases carry
      · by_cases h : address % 2 = 1 <;> simp [digit, h]
      · by_cases h : address % 2 = 1
        · have even : (address + 1) % 2 ≠ 1 := by omega
          simp [digit, h, even]
        · have odd : (address + 1) % 2 = 1 := by omega
          simp [digit, h, odd]
    have quotient : (address + carry.toNat) / 2 = address / 2 + (carry && digit).toNat := by
      cases carry
      · simp
      · by_cases h : address % 2 = 1
        · simp [digit, h]
          omega
        · simp [digit, h]
          omega
    have after := ih (address / 2) (carry && digit)
    constructor
    · change (carry != digit) :: (addCarry (carry && digit) (addressDigits width (address / 2))).2 =
        decide ((address + carry.toNat) % 2 = 1) :: addressDigits width ((address + carry.toNat) / 2)
      rw [nextBit, quotient, after.1]
    · change highAddress width ((address + carry.toNat) / 2) =
        highAddress width (address / 2) + (addCarry (carry && digit) (addressDigits width (address / 2))).1.toNat
      rw [quotient, after.2]

private def carryState (carry : Bool) : Fin 6 := if carry then 2 else 3

private def updateDigit (carry : Bool) (a : C) : AlphabetAction 6 7 :=
  if a = 5 ∨ a = 6 then
    let digit := a == 6
    .step (carryState (carry && digit)) (bit (carry != digit)) .left
  else .step 4 (if carry then 0 else a) .right

private def shiftAddress (initialCarry : Bool) : AlphabetMachine 7 where
  states := 6
  start := 0
  transition q a :=
    match q.val with
    | 0 => .step 1 a .left
    | 1 => .step (carryState initialCarry) a .left
    | 2 => updateDigit true a
    | 3 => updateDigit false a
    | 4 => if a = 3 then .step 5 3 .right else .step 4 a .right
    | _ => .halt true

def nextAddress : AlphabetMachine 7 := shiftAddress true

/-- Restore the address digits without adding one. -/
def unmarkAddress : AlphabetMachine 7 := shiftAddress false

private theorem scan_digits (initialCarry carry : Bool) (digits : Word) (left right : List C) :
    (shiftAddress initialCarry).Steps digits.length (carryState carry) (L (digits.map marked ++ left) right)
      (carryState (addCarry carry digits).1) (L left (bits (addCarry carry digits).2.reverse ++ right)) := by
  induction digits generalizing carry right with
  | nil => exact .refl _ _
  | cons b bs ih =>
    have step : (shiftAddress initialCarry).Steps 1 (carryState carry)
        (L ((b :: bs).map marked ++ left) right) (carryState (carry && b))
        (L (bs.map marked ++ left) (bit (carry != b) :: right)) := by
      exact AlphabetMachine.Steps.one (M := shiftAddress initialCarry) (d := .left)
        (t := L ((b :: bs).map marked ++ left) right) (a := bit (carry != b))
        (by cases b <;> cases carry <;> rfl)
    have tail := ih (carry && b) (bit (carry != b) :: right)
    have ran := step.trans tail
    simpa only [addCarry, List.length_cons, Nat.add_comm 1, List.reverse_cons, List.map_append,
      List.map_singleton, List.append_assoc, List.singleton_append] using ran

private theorem shift_run (initialCarry : Bool) (digits : Word) (fits : Bool) (left right : List C)
    (nonempty : right ≠ []) :
    (shiftAddress initialCarry).runFrom (2 * digits.length + 5) (shiftAddress initialCarry).start
      (R (3 :: (digits.map marked ++ sentinel fits :: left)) right) =
    some (true, R (3 :: (bits (addCarry initialCarry digits).2 ++
      sentinel (fits && !(addCarry initialCarry digits).1) :: left)) right) := by
  let remaining := digits.map marked ++ sentinel fits :: left
  let result := addCarry initialCarry digits
  let newSentinel := sentinel (fits && !result.1)
  let reversed := bits result.2.reverse
  have enter : (shiftAddress initialCarry).Steps 2 (shiftAddress initialCarry).start (R (3 :: remaining) right)
      (carryState initialCarry) (L remaining (3 :: right)) := by
    cases right with
    | nil => exact (nonempty rfl).elim
    | cons b bs =>
      have first := AlphabetMachine.Steps.one (M := shiftAddress initialCarry)
        (t := R (3 :: remaining) (b :: bs))
        (show (shiftAddress initialCarry).transition (shiftAddress initialCarry).start b = .step (1 : Fin 6) b .left from rfl)
      have second := AlphabetMachine.Steps.one (M := shiftAddress initialCarry)
        (t := L (3 :: remaining) (b :: bs))
        (show (shiftAddress initialCarry).transition (1 : Fin 6) 3 = .step (carryState initialCarry) 3 .left from rfl)
      exact first.trans second
  have erase := scan_digits initialCarry initialCarry digits (sentinel fits :: left) (3 :: right)
  have turn : (shiftAddress initialCarry).Steps 1 (carryState result.1)
      (L (sentinel fits :: left) (reversed ++ 3 :: right)) (4 : Fin 6)
      (R (newSentinel :: left) (reversed ++ 3 :: right)) := by
    exact AlphabetMachine.Steps.one (M := shiftAddress initialCarry) (d := .right)
      (t := L (sentinel fits :: left) (reversed ++ 3 :: right)) (a := newSentinel)
      (by
        have action (carry : Bool) : (shiftAddress initialCarry).transition (carryState carry) (sentinel fits) =
            .step (4 : Fin 6) (sentinel (fits && !carry)) .right := by
          cases carry <;> cases fits <;> rfl
        exact action result.1)
  have sweep := (shiftAddress initialCarry).sweepRight (4 : Fin 6) id reversed (newSentinel :: left) (3 :: right) (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  have back : (shiftAddress initialCarry).Steps digits.length (4 : Fin 6) (R (newSentinel :: left) (reversed ++ 3 :: right))
      (4 : Fin 6) (R (bits result.2 ++ newSentinel :: left) (3 :: right)) := by
    simpa only [reversed, bits, List.length_map, List.length_reverse, ← List.map_reverse, List.reverse_reverse,
      List.map_id_fun, id_eq, result, addCarry_length] using sweep
  have cross := AlphabetMachine.Steps.one (M := shiftAddress initialCarry)
    (t := R (bits result.2 ++ newSentinel :: left) (3 :: right))
    (show (shiftAddress initialCarry).transition (4 : Fin 6) 3 = .step (5 : Fin 6) 3 .right from rfl)
  exact ((((enter.trans erase).trans turn).trans back).trans cross).runFrom
    (by rfl) (by omega)

private theorem view (done pending : Word) (fits : Bool) (tail padding : List (Cell 6))
    (index gap : Nat) (out : Word) :
    comparisonTape done pending fits tail index gap out padding =
      R (3 :: (done.map marked ++ bits pending ++ sentinel fits :: tail.map widen))
        (bits (encodeNat index) ++ (List.replicate gap 0 ++ 4 :: (bits out ++ padding.map widen))) := by
  have m : widen ∘ (fun b : Bool => (if b then 6 else 5 : Cell 6)) = marked := by
    funext b
    cases b <;> exact Fin.ext rfl
  have b : widen ∘ AlphabetTape.binaryCell 4 = bit := by
    funext b
    cases b <;> exact Fin.ext rfl
  have e : widen (if fits then 4 else 0 : Cell 6) = sentinel fits := by
    cases fits <;> exact Fin.ext rfl
  unfold comparisonTape
  rw [FormulaIndex.indexTape_eq]
  change R (3 :: List.map widen ((done.map (fun b : Bool => (if b then 6 else 5 : Cell 6))) ++
      pending.map (AlphabetTape.binaryCell 4) ++ (if fits then 4 else 0) :: tail)) _ = _
  simp only [List.map_append, List.map_map, List.map_cons, m, b, e]

/-- The next address is ready to pass back to the address-formula writer. -/
theorem run_next_address (width address index gap : Nat) (out : Word) (tail padding : List (Cell 6)) :
    nextAddress.runFrom (2 * width + 5) nextAddress.start
      (comparisonTape (addressDigits width address) [] (decide (highAddress width address = 0))
        tail index gap out padding) =
    some (true, comparisonTape [] (addressDigits width (address + 1))
      (decide (highAddress width (address + 1) = 0)) tail index gap out padding) := by
  let digits := addressDigits width address
  let right := bits (encodeNat index) ++ (List.replicate gap 0 ++ 4 :: (bits out ++ padding.map widen))
  have nonempty : right ≠ [] := by simp [right]
  have advance := addCarry_address width address true
  have carry : (decide (highAddress width address = 0) && !(addCarry true digits).1) =
      decide (highAddress width (address + 1) = 0) := by
    have high := advance.2
    change highAddress width (address + 1) =
      highAddress width address + (addCarry true digits).1.toNat at high
    rw [high]
    cases (addCarry true digits).1 <;> simp
  have low : (addCarry true digits).2 = addressDigits width (address + 1) := advance.1
  have size : digits.length = width := addressDigits_length _ _
  have ran := shift_run true digits (decide (highAddress width address = 0)) (tail.map widen) right nonempty
  rw [size, low, carry] at ran
  simpa only [nextAddress, view, List.map_nil, List.nil_append, List.append_assoc, digits, right] using ran


@[simp] theorem addCarry_false (digits : Word) : addCarry false digits = (false, digits) := by
  induction digits with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [addCarry, ih]

theorem run_unmark_address (digits : Word) (fits : Bool) (index gap : Nat) (out : Word)
    (tail padding : List (Cell 6)) :
    unmarkAddress.runFrom (2 * digits.length + 5) unmarkAddress.start
      (comparisonTape digits [] fits tail index gap out padding) =
      some (true, comparisonTape [] digits fits tail index gap out padding) := by
  let right := bits (encodeNat index) ++ (List.replicate gap 0 ++ 4 :: (bits out ++ padding.map widen))
  have nonempty : right ≠ [] := by simp [right]
  have ran := shift_run false digits fits (tail.map widen) right nonempty
  simpa only [unmarkAddress, addCarry_false, Bool.not_false, Bool.and_true, view, List.map_nil,
    List.nil_append, List.append_assoc, right] using ran


private def fillWithSentinel (value forceFits : Bool) : AlphabetMachine 7 where
  states := 5
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | 2 => if a = 0 ∨ a = 4 then .step 3 (if forceFits then 4 else a) .right else .step 2 (bit value) .left
    | 3 => if a = 3 then .step 4 a .right else .step 3 a .right
    | _ => .halt true

private theorem fill_address_span (value forceFits fits : Bool) (span left right : List C)
    (usable : ∀ a ∈ span, ¬(a = 0 ∨ a = 4)) (nonempty : right ≠ []) :
    (fillWithSentinel value forceFits).runFrom (2 * span.length + 5) (fillWithSentinel value forceFits).start
      (R (3 :: (span ++ sentinel fits :: left)) right) =
    some (true, R (3 :: (List.replicate span.length (bit value) ++ sentinel (forceFits || fits) :: left)) right) := by
  let M := fillWithSentinel value forceFits
  let endMarker := sentinel fits
  let rest := endMarker :: left
  let copies := List.replicate span.length (bit value)
  have enter : M.Steps 2 M.start (R (3 :: (span ++ rest)) right) (2 : Fin 5)
      (L (span ++ rest) (3 :: right)) := by
    cases right with
    | nil => exact (nonempty rfl).elim
    | cons a more =>
      exact .step (write := a) (direction := .left) rfl
        (.step (write := 3) (direction := .left) rfl (.refl _ _))
  have fill := M.sweepLeft (2 : Fin 5) (fun _ => bit value) span rest (3 :: right) (by
    intro a mem
    change (if a = 0 ∨ a = 4 then _ else _) = _
    exact ite_eq_right (usable a mem))
  simp only [List.map_const', List.length_reverse] at fill
  let newRest := sentinel (forceFits || fits) :: left
  have turn := AlphabetMachine.Steps.one (M := M) (t := L rest (copies ++ 3 :: right))
    (show M.transition (2 : Fin 5) endMarker = .step (3 : Fin 5) (sentinel (forceFits || fits)) .right by
      cases forceFits <;> cases fits <;> rfl)
  have rewind := M.sweepRight (3 : Fin 5) id copies newRest (3 :: right) (by
    intro a mem
    obtain rfl := List.eq_of_mem_replicate mem
    cases value <;> rfl)
  have reverseCopies : copies.reverse = copies := by simp [copies]
  simp only [reverseCopies, List.map_id_fun, id_eq] at rewind
  have exit := AlphabetMachine.Steps.one (M := M)
    (t := R (copies ++ newRest) (3 :: right))
    (show M.transition (3 : Fin 5) 3 = .step (4 : Fin 5) 3 .right from rfl)
  have path := (((enter.trans fill).trans turn).trans rewind).trans exit
  exact path.runFrom (show M.transition (4 : Fin 5) _ = .halt true from rfl) (by
    simp only [copies, List.length_replicate]
    omega)

private theorem run_fill_with_sentinel (value forceFits fits : Bool) (done pending : Word) (index gap : Nat)
    (out : Word) (tail padding : List (Cell 6)) :
    (fillWithSentinel value forceFits).runFrom (2 * (done.length + pending.length) + 5) (fillWithSentinel value forceFits).start
      (comparisonTape done pending fits tail index gap out padding) =
    some (true, comparisonTape [] (List.replicate (done.length + pending.length) value) (forceFits || fits)
      tail index gap out padding) := by
  let span := done.map marked ++ bits pending
  let right := bits (encodeNat index) ++ (List.replicate gap 0 ++ 4 :: (bits out ++ padding.map widen))
  have usable (a : C) (mem : a ∈ span) : ¬(a = 0 ∨ a = 4) := by
    rcases List.mem_append.mp mem with m | m
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp m
      cases b <;> decide
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp m
      cases b <;> decide
  have ran := fill_address_span value forceFits fits span (tail.map widen) right usable (by simp [right])
  simpa only [view, span, right, List.length_map, List.length_append, List.map_nil,
    List.nil_append, List.map_replicate] using ran


/-- Clear visit marks and set all address digits to the given bit. -/
def fillAddress (value : Bool) : AlphabetMachine 7 := fillWithSentinel value false

theorem run_fill_address (value fits : Bool) (done pending : Word) (index gap : Nat)
    (out : Word) (tail padding : List (Cell 6)) :
    (fillAddress value).runFrom (2 * (done.length + pending.length) + 5) (fillAddress value).start
      (comparisonTape done pending fits tail index gap out padding) =
    some (true, comparisonTape [] (List.replicate (done.length + pending.length) value) fits
      tail index gap out padding) := run_fill_with_sentinel value false fits done pending index gap out tail padding

/-- Install the canonical all-zero or all-one address, including the delimiter
indicating that the address fits. -/
def setEndpoint (value : Bool) : AlphabetMachine 7 := fillWithSentinel value true

theorem run_set_endpoint (value fits : Bool) (done pending : Word) (index gap : Nat)
    (out : Word) (tail padding : List (Cell 6)) :
    (setEndpoint value).runFrom (2 * (done.length + pending.length) + 5) (setEndpoint value).start
      (comparisonTape done pending fits tail index gap out padding) =
    some (true, comparisonTape [] (List.replicate (done.length + pending.length) value) true
      tail index gap out padding) := run_fill_with_sentinel value true fits done pending index gap out tail padding

/-- The parity of each successive ceiling-halved threshold. The returned
Boolean is the carry into the high part after the last low bit. -/
def ceilingBits (carry : Bool) : Word → Bool × Word
  | [] => (carry, [])
  | b :: bs =>
    let rest := ceilingBits (carry || b) bs
    (rest.1, (b != carry) :: rest.2)

@[simp] theorem ceilingBits_length (carry : Bool) (digits : Word) :
    (ceilingBits carry digits).2.length = digits.length := by
  induction digits generalizing carry with
  | nil => rfl
  | cons b bs ih => simp [ceilingBits, ih]

theorem ceilingBits_involutive (carry : Bool) (digits : Word) :
    (ceilingBits carry (ceilingBits carry digits).2).2 = digits := by
  induction digits generalizing carry with
  | nil => rfl
  | cons b bs ih =>
    cases carry <;> cases b <;> simp [ceilingBits, ih]

private def ceilingScan (carry : Bool) : Fin 8 := if carry then 2 else 3
private def ceilingBack (zero : Bool) : Fin 8 := if zero then 4 else 5
private def ceilingEnd (zero : Bool) : Fin 8 := if zero then 6 else 7

private def ceilingAction (carry : Bool) (a : C) : AlphabetAction 8 7 :=
  if a = 1 ∨ a = 2 then
    let b := a == 2
    .step (ceilingScan (carry || b)) (bit (b != carry)) .left
  else .step (ceilingBack ((a == 4) && !carry)) a .right

/-- Rewrite the address into threshold parity bits and return true
when the high part of the remaining threshold is zero. -/
abbrev writeCeilingBits : AlphabetMachine 7 where
  states := 8
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => .step (ceilingScan false) a .left
    | 2 => ceilingAction true a
    | 3 => ceilingAction false a
    | 4 => if a = 3 then .step 6 3 .right else .step 4 a .right
    | 5 => if a = 3 then .step 7 3 .right else .step 5 a .right
    | 6 => .halt true
    | _ => .halt false

private theorem scan_ceiling (carry : Bool) (digits : Word) (left right : List C) :
    writeCeilingBits.Steps digits.length (ceilingScan carry) (L (bits digits ++ left) right)
      (ceilingScan (ceilingBits carry digits).1) (L left (bits (ceilingBits carry digits).2.reverse ++ right)) := by
  induction digits generalizing carry right with
  | nil => exact .refl _ _
  | cons b bs ih =>
    have step : writeCeilingBits.Steps 1 (ceilingScan carry) (L (bits (b :: bs) ++ left) right)
        (ceilingScan (carry || b)) (L (bits bs ++ left) (bit (b != carry) :: right)) := by
      exact AlphabetMachine.Steps.one (M := writeCeilingBits) (d := .left)
        (t := L (bits (b :: bs) ++ left) right) (a := bit (b != carry))
        (by cases b <;> cases carry <;> rfl)
    have more := ih (carry || b) (bit (b != carry) :: right)
    simpa only [ceilingBits, List.length_cons, Nat.add_comm 1, List.reverse_cons, List.map_append,
      List.map_singleton, List.append_assoc, List.singleton_append] using step.trans more

private theorem ceiling_span_run (digits : Word) (fits : Bool) (left right : List C) (nonempty : right ≠ []) :
    writeCeilingBits.runFrom (2 * digits.length + 5) writeCeilingBits.start
      (R (3 :: (bits digits ++ sentinel fits :: left)) right) =
    some (fits && !(ceilingBits false digits).1,
      R (3 :: (bits (ceilingBits false digits).2 ++ sentinel fits :: left)) right) := by
  let addr := bits digits ++ sentinel fits :: left
  let result := ceilingBits false digits
  let zero := fits && !result.1
  let rewritten := bits result.2.reverse
  have enter : writeCeilingBits.Steps 2 writeCeilingBits.start (R (3 :: addr) right)
      (ceilingScan false) (L addr (3 :: right)) := by
    cases right with
    | nil => exact (nonempty rfl).elim
    | cons a as =>
      exact .step (write := a) (direction := .left) rfl
        (.step (write := 3) (direction := .left) rfl (.refl _ _))
  have scan := scan_ceiling false digits (sentinel fits :: left) (3 :: right)
  have turn : writeCeilingBits.Steps 1 (ceilingScan result.1)
      (L (sentinel fits :: left) (rewritten ++ 3 :: right)) (ceilingBack zero)
      (R (sentinel fits :: left) (rewritten ++ 3 :: right)) := by
    have edge (carry : Bool) : writeCeilingBits.transition (ceilingScan carry) (sentinel fits) =
        .step (ceilingBack (fits && !carry)) (sentinel fits) .right := by
      cases carry <;> cases fits <;> rfl
    exact AlphabetMachine.Steps.one (M := writeCeilingBits) (a := sentinel fits) (d := .right)
      (t := L (sentinel fits :: left) (rewritten ++ 3 :: right)) (edge result.1)
  have rewind := writeCeilingBits.sweepRight (ceilingBack zero) id rewritten (sentinel fits :: left)
    (3 :: right) (by
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      cases b <;> cases zero <;> rfl)
  have back : writeCeilingBits.Steps digits.length (ceilingBack zero)
      (R (sentinel fits :: left) (rewritten ++ 3 :: right)) (ceilingBack zero)
      (R (bits result.2 ++ sentinel fits :: left) (3 :: right)) := by
    simpa only [rewritten, bits, List.length_map, List.length_reverse, ← List.map_reverse, List.reverse_reverse,
      List.map_id_fun, id_eq, result, ceilingBits_length] using rewind
  have exit := AlphabetMachine.Steps.one (M := writeCeilingBits)
    (t := R (bits result.2 ++ sentinel fits :: left) (3 :: right))
    (show writeCeilingBits.transition (ceilingBack zero) 3 = .step (ceilingEnd zero) 3 .right by
      cases zero <;> rfl)
  have halt (a : C) : writeCeilingBits.transition (ceilingEnd zero) a = .halt zero := by cases zero <;> rfl
  exact ((((enter.trans scan).trans turn).trans back).trans exit).runFrom (halt _) (by omega)

theorem write_ceiling_bits_run (digits out : Word) (fits : Bool) (tail padding : List (Cell 6))
    (index gap : Nat) :
    writeCeilingBits.runFrom (2 * digits.length + 5) writeCeilingBits.start
      (comparisonTape [] digits fits tail index gap out padding) =
    some (fits && !(ceilingBits false digits).1,
      comparisonTape [] (ceilingBits false digits).2 fits tail index gap out padding) := by
  let right := bits (encodeNat index) ++ (List.replicate gap 0 ++ 4 :: (bits out ++ padding.map widen))
  have ran := ceiling_span_run digits fits (tail.map widen) right (by simp [right])
  simpa only [view, List.map_nil, List.nil_append, right] using ran

end FO2PO.Decoding.GuardedWord.FormulaAddressNext
