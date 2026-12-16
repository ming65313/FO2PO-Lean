import FO2PO.AlphabetProgram
import FO2PO.BinaryTableauVerifier
import FO2PO.Decoding

/-! A fixed-width binary register between two markers. A left-to-right
pass propagates a carry or borrow. The return pass restores the head and
keeps the carry or borrow out in the machine's answer. -/
namespace FO2PO.Statements.TableauRegisterTape

open Decoding (bitsValue)

def value (w : Word) : Nat := bitsValue w.reverse

private theorem value_cons (b : Bool) (w : Word) :
    value (b :: w) = 2 * value w + b.toNat := by
  simp only [value, List.reverse_cons, Decoding.EncodedSuccessor.bitsValue_snoc]

private def digit (increase active b : Bool) : Bool × Bool :=
  if active then (b == increase, !b) else (false, b)

private def pass (update : Bool → Bool → Bool × Bool) (active : Bool) : Word → Bool × Word
  | [] => (active, [])
  | b :: w =>
    let next := update active b
    let tail := pass update next.1 w
    (tail.1, next.2 :: tail.2)

def adjust (increase : Bool) (active : Bool) (w : Word) : Bool × Word :=
  pass (digit increase) active w

private theorem pass_length (update : Bool → Bool → Bool × Bool) (active : Bool) (w : Word) :
    (pass update active w).2.length = w.length := by
  induction w generalizing active with
  | nil => rfl
  | cons b w ih => simp only [pass, List.length_cons, ih]

theorem adjust_length (increase active : Bool) (w : Word) :
    (adjust increase active w).2.length = w.length :=
  pass_length (digit increase) active w

private theorem digit_balance (increase active b : Bool) :
    (digit increase active b).2.toNat +
        (if increase then 2 * (digit increase active b).1.toNat else active.toNat) =
      b.toNat + (if increase then active.toNat else 2 * (digit increase active b).1.toNat) := by
  cases increase <;> cases active <;> cases b <;> decide

theorem adjust_value (increase active : Bool) (w : Word) :
    let result := adjust increase active w
    let wrap := result.1.toNat * 2 ^ w.length
    value result.2 + (if increase then wrap else active.toNat) =
      value w + (if increase then active.toNat else wrap) := by
  induction w generalizing active with
  | nil => cases increase <;> cases active <;> decide
  | cons b w ih =>
    have tail := ih (digit increase active b).1
    have low := digit_balance increase active b
    have twice : (adjust increase (digit increase active b).1 w).1.toNat * (2 ^ w.length * 2) =
        2 * ((adjust increase (digit increase active b).1 w).1.toNat * 2 ^ w.length) := by ac_rfl
    simp only [adjust] at tail twice ⊢
    simp only [pass, value_cons, List.length_cons, Nat.pow_succ, twice]
    cases increase <;> simp only [Bool.false_eq_true, ↓reduceIte] at tail low ⊢ <;> omega

theorem value_lt (w : Word) : value w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp only [value_cons, List.length_cons, Nat.pow_succ,
      Bool.toNat_false, Bool.toNat_true] <;> omega

def encode : Nat → Nat → Word
  | 0, _ => []
  | width + 1, n => decide (n % 2 = 1) :: encode width (n / 2)

@[simp] theorem encode_length (width n : Nat) : (encode width n).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih => simp only [encode, List.length_cons, ih]

theorem encode_value (width n : Nat) (fits : n < 2 ^ width) : value (encode width n) = n := by
  induction width generalizing n with
  | zero =>
    have empty : n = 0 := by simpa using fits
    subst n
    rfl
  | succ width ih =>
    rw [Nat.pow_succ] at fits
    rw [encode, value_cons, ih (n / 2) (by omega)]
    by_cases odd : n % 2 = 1 <;> simp [odd] <;> omega

def initialWord (exponent : Nat) : Word := List.replicate exponent false ++ [true, false, false]

theorem initialWord_spec (exponent : Nat) :
    (initialWord exponent).length = exponent + 3 ∧ value (initialWord exponent) = 2 ^ exponent := by
  refine ⟨by simp [initialWord], ?_⟩
  induction exponent with
  | zero => rfl
  | succ exponent ih =>
    rw [initialWord, List.replicate_succ, List.cons_append, value_cons]
    change 2 * value (initialWord exponent) + 0 = _
    rw [ih, Nat.pow_succ, Nat.add_zero, Nat.mul_comm]

theorem below_seek_limit (w : Word) (exponent : Nat) (within : exponent ≤ w.length) :
    value w < 3 * 2 ^ exponent ↔ value (w.drop exponent) < 3 := by
  induction exponent generalizing w with
  | zero => simp
  | succ exponent ih =>
    cases w with
    | nil => simp at within
    | cons b w =>
      have width : exponent ≤ w.length := by simpa using within
      rw [List.drop_succ_cons, ← ih w width, value_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

theorem value_append (low high : Word) :
    value (low ++ high) = value low + 2 ^ low.length * value high := by
  induction low with
  | nil => simp [value, bitsValue]
  | cons b low ih =>
    rw [List.cons_append, value_cons, ih, value_cons, List.length_cons, Nat.pow_succ, Nat.mul_add]
    have place : 2 * (2 ^ low.length * value high) = (2 ^ low.length * 2) * value high := by ac_rfl
    rw [place]
    omega

/-- If the original input fits below the bias, a nonblank initial symbol
can occur only when the high part of the address is exactly two. -/
theorem read_initial (M : Machine) (input w : Word) (exponent : Nat) (width : exponent ≤ w.length)
    (inputFits : input.length ≤ 2 ^ exponent) :
    let low := value (w.take exponent)
    (AlternatingTableau.initial M input).observe (AlternatingTableau.Binary.position (2 ^ exponent) (value w)) =
      if value (w.drop exponent) = 2 then
        ⟨(input[low]?).elim .blank Symbol.ofBit, if low = 0 then some (.running M.start) else none⟩
      else ⟨.blank, none⟩ := by
  let low := value (w.take exponent)
  let high := value (w.drop exponent)
  let power := 2 ^ exponent
  have parts : value w = low + power * high := by
    have split := value_append (w.take exponent) (w.drop exponent)
    rwa [List.take_append_drop, List.length_take, Nat.min_eq_left width] at split
  have lowFits : low < power := by
    have fits := value_lt (w.take exponent)
    rwa [List.length_take, Nat.min_eq_left width] at fits
  have positive : 0 < power := Nat.two_pow_pos _
  change (AlternatingTableau.initial M input).observe (AlternatingTableau.Binary.position power (value w)) =
    if high = 2 then
    ⟨(input[low]?).elim .blank Symbol.ofBit, if low = 0 then some (.running M.start) else none⟩
    else ⟨.blank, none⟩
  rw [AlternatingTableau.Binary.initial_cell_at_address]
  by_cases block : high = 2
  · rw [ite_eq_left block]
    have addr : value w = low + power * 2 := by simpa only [block] using parts
    have nonneg : ¬value w < 2 * power := by omega
    have atOrigin : (value w = 2 * power) ↔ low = 0 := by omega
    have index : value w - 2 * power = low := by omega
    rw [ite_eq_right nonneg, index]
    simp only [atOrigin]
  · rw [ite_eq_right block]
    by_cases before : high < 2
    · have bound := Nat.mul_le_mul_left power (show high ≤ 1 by omega)
      have negative : value w < 2 * power := by omega
      have offOrigin : value w ≠ 2 * power := by omega
      simp [negative, offOrigin]
    · have bound := Nat.mul_le_mul_left power (show 3 ≤ high by omega)
      have nonneg : ¬value w < 2 * power := by omega
      have offOrigin : value w ≠ 2 * power := by omega
      have outside : input[value w - 2 * power]? = none := List.getElem?_eq_none (by omega)
      simp [nonneg, offOrigin, outside]

theorem increment (w : Word) (room : value w + 1 < 2 ^ w.length) :
    (adjust true true w).1 = false ∧ value (adjust true true w).2 = value w + 1 := by
  have balance := adjust_value true true w
  change value (adjust true true w).2 + (adjust true true w).1.toNat * 2 ^ w.length = value w + 1 at balance
  cases flag : (adjust true true w).1 <;> simp [flag] at balance ⊢ <;> omega

theorem decrement (w : Word) (positive : 0 < value w) :
    (adjust false true w).1 = false ∧ value (adjust false true w).2 = value w - 1 := by
  have balance := adjust_value false true w
  change value (adjust false true w).2 + 1 =
    value w + (adjust false true w).1.toNat * 2 ^ w.length at balance
  have range := value_lt (adjust false true w).2
  rw [adjust_length] at range
  cases flag : (adjust false true w).1 <;> simp [flag] at balance ⊢ <;> omega

def bitCell (b : Bool) : Cell 4 := if b then 2 else 1
def cells (w : Word) : List (Cell 4) := w.map bitCell
private def scanState (active : Bool) : Fin 6 := if active then 1 else 0
private def rewindState (overflow : Bool) : Fin 6 := if overflow then 3 else 2
private def haltState (overflow : Bool) : Fin 6 := if overflow then 5 else 4

private def scanAction (update : Bool → Bool → Bool × Bool) (active : Bool) (a : Cell 4) :
    AlphabetAction 6 4 :=
  if a = 4 then .step (rewindState active) a .left
  else if a = bitCell false ∨ a = bitCell true then
    let upd := update active (a == bitCell true)
    .step (scanState upd.1) (bitCell upd.2) .right
  else .halt false

private def rewindAction (overflow : Bool) (a : Cell 4) : AlphabetAction 6 4 :=
  if a = 3 then .step (haltState overflow) a .right else .step (rewindState overflow) a .left

private def passMachine (update : Bool → Bool → Bool × Bool) : AlphabetMachine 4 where
  states := 6
  start := scanState true
  transition q a := match q.val with
    | 0 => scanAction update false a
    | 1 => scanAction update true a
    | 2 => rewindAction false a
    | 3 => rewindAction true a
    | 4 => .halt false
    | _ => .halt true

def machine (increase : Bool) : AlphabetMachine 4 := passMachine (digit increase)

def layout (left : List (Cell 4)) (w : Word) (right : List (Cell 4)) : AlphabetTape 4 :=
  AlphabetTape.pointRight (3 :: left) (cells w ++ 4 :: right)

theorem layout_size (left : List (Cell 4)) (w : Word) (right : List (Cell 4)) :
    (layout left w right).left.length + (layout left w right).right.length + 1 =
      left.length + w.length + right.length + 2 := by
  cases w <;> simp [layout, AlphabetTape.pointRight, AlphabetTape.readSide, cells] <;> omega

private theorem scan_bit (update : Bool → Bool → Bool × Bool) (active b : Bool) :
    (passMachine update).transition (scanState active) (bitCell b) =
      .step (scanState (update active b).1) (bitCell (update active b).2) .right := by
  cases active <;> cases b <;> rfl

private theorem scan (update : Bool → Bool → Bool × Bool) (active : Bool) (w : Word)
    (left right : List (Cell 4)) :
    (passMachine update).Steps w.length (scanState active)
      (AlphabetTape.pointRight left (cells w ++ right)) (scanState (pass update active w).1)
      (AlphabetTape.pointRight (cells (pass update active w).2.reverse ++ left) right) := by
  induction w generalizing active left with
  | nil => exact .refl _ _
  | cons b w ih =>
    let upd := update active b
    have step := AlphabetMachine.Steps.step (M := passMachine update)
      (t := AlphabetTape.pointRight left (bitCell b :: (cells w ++ right)))
      (scan_bit update active b) (ih upd.1 (bitCell upd.2 :: left))
    simpa only [pass, cells, List.length_cons, List.reverse_cons, List.map_cons,
      List.map_append, List.map_nil, List.cons_append, List.nil_append, List.append_assoc, upd] using step

private theorem rewind_bit (update : Bool → Bool → Bool × Bool) (overflow b : Bool) :
    (passMachine update).transition (rewindState overflow) (bitCell b) =
      .step (rewindState overflow) (bitCell b) .left := by
  cases overflow <;> cases b <;> rfl

private theorem rewind (update : Bool → Bool → Bool × Bool) (overflow : Bool) (w : Word)
    (left right : List (Cell 4)) :
    (passMachine update).Steps w.length (rewindState overflow)
      (AlphabetTape.pointLeft (cells w.reverse ++ 3 :: left) (4 :: right))
      (rewindState overflow) (AlphabetTape.pointLeft (3 :: left) (cells w ++ 4 :: right)) := by
  have steps := (passMachine update).sweepLeft (rewindState overflow) id (cells w.reverse)
    (3 :: left) (4 :: right) (by
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact rewind_bit update overflow b)
  simpa only [cells, List.length_map, List.length_reverse, List.map_id_fun, id_eq, List.map_reverse,
    List.reverse_reverse] using steps

private theorem run_pass (update : Bool → Bool → Bool × Bool) (w : Word) (left right : List (Cell 4)) :
    (passMachine update).runFrom (2 * w.length + 3) (passMachine update).start (layout left w right) =
      some ((pass update true w).1, layout left (pass update true w).2 right) := by
  let out := (pass update true w).2
  let overflow := (pass update true w).1
  have length : out.length = w.length := pass_length update true w
  have forward := scan update true w (3 :: left) (4 :: right)
  have endMark : (passMachine update).transition (scanState overflow) 4 =
      .step (rewindState overflow) 4 .left := by cases overflow <;> rfl
  have rewindSteps := AlphabetMachine.Steps.step (M := passMachine update)
    (t := AlphabetTape.pointRight (cells out.reverse ++ 3 :: left) (4 :: right))
    endMark (rewind update overflow out left right)
  have startMark : (passMachine update).transition (rewindState overflow) 3 =
      .step (haltState overflow) 3 .right := by cases overflow <;> rfl
  have finish := AlphabetMachine.Steps.one (M := passMachine update)
    (t := AlphabetTape.pointLeft (3 :: left) (cells out ++ 4 :: right)) startMark
  have halt : (passMachine update).transition (haltState overflow) (layout left out right).head =
      .halt overflow := by cases overflow <;> rfl
  exact ((forward.trans rewindSteps).trans finish).runFrom halt (by omega)

theorem run (increase : Bool) (w : Word) (left right : List (Cell 4)) :
    (machine increase).runFrom (2 * w.length + 3) (machine increase).start (layout left w right) =
      some ((adjust increase true w).1, layout left (adjust increase true w).2 right) :=
  run_pass (digit increase) w left right

theorem compiled_run (increase : Bool) (w : Word) (left right : List (Cell 4)) :
    ∃ out, (machine increase).compile.runFrom
        ((2 * w.length + 3) * AlphabetMachine.instructionBound 4) (machine increase).compile.start
        (layout left w right).encoded = some ((adjust increase true w).1, out) ∧
      out.SameContents (layout left (adjust increase true w).2 right).encoded :=
  (machine increase).compile_run (run increase w left right)

private def keepUnlessOne (stillZero b : Bool) : Bool × Bool := (stillZero && !b, b)

def zeroMachine : AlphabetMachine 4 := passMachine keepUnlessOne

private theorem pass_zero (active : Bool) (w : Word) :
    pass keepUnlessOne active w = (active && decide (value w = 0), w) := by
  induction w generalizing active with
  | nil => simp [pass, value, bitsValue]
  | cons b w ih =>
    simp only [pass, keepUnlessOne, ih, value_cons]
    have twice : (2 * value w = 0) ↔ value w = 0 := by omega
    cases b <;> simp [twice]

theorem run_zero (w : Word) (left right : List (Cell 4)) :
    zeroMachine.runFrom (2 * w.length + 3) zeroMachine.start (layout left w right) =
      some (decide (value w = 0), layout left w right) := by
  have trace := run_pass keepUnlessOne w left right
  rw [pass_zero] at trace
  exact trace

theorem compiled_zero (w : Word) (left right : List (Cell 4)) :
    ∃ out, zeroMachine.compile.runFrom ((2 * w.length + 3) * AlphabetMachine.instructionBound 4)
        zeroMachine.compile.start (layout left w right).encoded = some (decide (value w = 0), out) ∧
      out.SameContents (layout left w right).encoded :=
  zeroMachine.compile_run (run_zero w left right)

private def highRewind (answer : Bool) : Fin 12 := if answer then 9 else 8
private def highHalt (answer : Bool) : Fin 12 := if answer then 11 else 10

private def topAfter (erase : Bool) (top : Word) : Word :=
  if erase then [false, false, false] else top

private def highMachine (erase : Bool) (test : Nat → Bool) : AlphabetMachine 4 where
  states := 12
  start := 0
  transition q a :=
    let bit := a == bitCell true
    let keep := if erase then bitCell false else a
    let finish (base : Nat) := AlphabetAction.step (highRewind (test (base + bit.toNat))) keep .left
    match q.val with
    | 0 => if a = 4 then .step 1 a .left else .step 0 a .right
    | 1 => .step (if bit then 3 else 2) keep .left
    | 2 => .step (if bit then 5 else 4) keep .left
    | 3 => .step (if bit then 7 else 6) keep .left
    | 4 => finish 0
    | 5 => finish 2
    | 6 => finish 4
    | 7 => finish 6
    | 8 => if a = 3 then .step 10 a .right else .step 8 a .left
    | 9 => if a = 3 then .step 11 a .right else .step 9 a .left
    | 10 => .halt false
    | _ => .halt true

private theorem high_window (erase : Bool) (test : Nat → Bool) (lo mid hi : Bool) (left right : List (Cell 4)) :
    (highMachine erase test).Steps 3 (1 : Fin 12)
      (AlphabetTape.pointLeft (bitCell hi :: bitCell mid :: bitCell lo :: left) right)
      (highRewind (test (value [lo, mid, hi])))
      (AlphabetTape.pointLeft left (cells (topAfter erase [lo, mid, hi]) ++ right)) := by
  let afterHigh : Fin 12 := if hi then 3 else 2
  let afterMiddle : Fin 12 := if hi then (if mid then 7 else 6) else (if mid then 5 else 4)
  let keep (b : Bool) := if erase then bitCell false else bitCell b
  have high : (highMachine erase test).transition (1 : Fin 12) (bitCell hi) =
      .step afterHigh (keep hi) .left := by
    cases hi <;> rfl
  have middle : (highMachine erase test).transition afterHigh (bitCell mid) =
      .step afterMiddle (keep mid) .left := by
    cases hi <;> cases mid <;> rfl
  have low : (highMachine erase test).transition afterMiddle (bitCell lo) =
      .step (highRewind (test (value [lo, mid, hi]))) (keep lo) .left := by
    cases hi <;> cases mid <;> cases lo <;> rfl
  cases erase <;> exact .step high (.step middle (.step low (.refl _ _)))

private theorem run_high_with_bits (erase : Bool) (test : Nat → Bool) (lower : Word) (lo mid hi : Bool)
    (left right : List (Cell 4)) :
    let w := lower ++ [lo, mid, hi]
    (highMachine erase test).runFrom (2 * w.length + 3) (highMachine erase test).start (layout left w right) =
      some (test (value [lo, mid, hi]), layout left (lower ++ topAfter erase [lo, mid, hi]) right) := by
  let program := highMachine erase test
  let w := lower ++ [lo, mid, hi]
  let top := topAfter erase [lo, mid, hi]
  let out := lower ++ top
  let answer := test (value [lo, mid, hi])
  have forward := program.sweepRight program.start id (cells w) (3 :: left)
    (4 :: right) (by
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      cases b <;> rfl)
  simp only [List.map_id_fun, id_eq] at forward
  have endMark : program.transition (0 : Fin 12) 4 = .step (1 : Fin 12) 4 .left := rfl
  have window := AlphabetMachine.Steps.step (M := program)
    (t := AlphabetTape.pointRight (cells w.reverse ++ 3 :: left) (4 :: right))
    endMark (by
      simpa only [w, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.append_assoc, cells, List.map_cons, List.map_nil, List.map_append,
        AlphabetTape.pointLeft, AlphabetTape.pointRight, AlphabetTape.move, AlphabetTape.readSide] using
        high_window erase test lo mid hi (cells lower.reverse ++ 3 :: left) (4 :: right))
  have backward := program.sweepLeft (highRewind answer) id (cells lower.reverse) (3 :: left)
    (cells top ++ 4 :: right) (by
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      cases answer <;> cases b <;> rfl)
  have backward' : program.Steps lower.length (highRewind answer)
      (AlphabetTape.pointLeft (cells lower.reverse ++ 3 :: left) (cells top ++ 4 :: right))
      (highRewind answer) (AlphabetTape.pointLeft (3 :: left) (cells out ++ 4 :: right)) := by
    simpa only [out, cells, List.length_map, List.length_reverse, List.map_id_fun, id_eq,
      List.map_reverse, List.reverse_reverse, List.map_append, List.append_assoc] using backward
  have startMark : program.transition (highRewind answer) 3 = .step (highHalt answer) 3 .right := by
    cases answer <;> rfl
  have finish := AlphabetMachine.Steps.one (M := program)
    (t := AlphabetTape.pointLeft (3 :: left) (cells out ++ 4 :: right)) startMark
  have halt : program.transition (highHalt answer) (layout left out right).head = .halt answer := by
    cases answer <;> rfl
  have forward' : program.Steps w.length program.start (layout left w right)
      program.start (AlphabetTape.pointRight (cells w.reverse ++ 3 :: left) (4 :: right)) := by
    simpa only [layout, cells, List.length_map, List.map_reverse] using forward
  exact (((forward'.trans window).trans backward').trans finish).runFrom halt (by simp [w]; omega)

private theorem run_high (erase : Bool) (test : Nat → Bool) (exponent : Nat) (w : Word) (width : w.length = exponent + 3)
    (left right : List (Cell 4)) :
    (highMachine erase test).runFrom (2 * w.length + 3) (highMachine erase test).start (layout left w right) =
      some (test (value (w.drop exponent)), layout left (w.take exponent ++ topAfter erase (w.drop exponent)) right) := by
  let lower := w.take exponent
  have decompose : lower ++ w.drop exponent = w := List.take_append_drop _ _
  generalize suffixEq : w.drop exponent = suffix at decompose ⊢
  have suffixLength : suffix.length = 3 := by rw [← suffixEq, List.length_drop, width]; omega
  match suffix with
  | [lo, mid, hi] =>
    have trace := run_high_with_bits erase test lower lo mid hi left right
    dsimp only at trace
    rw [decompose] at trace
    exact trace
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at suffixLength

/-- The three high bits decide the comparison with three times a power of two. -/
def seekMachine : AlphabetMachine 4 := highMachine false (fun high => decide (high < 3))

theorem run_seek (exponent : Nat) (w : Word) (width : w.length = exponent + 3)
    (left right : List (Cell 4)) :
    seekMachine.runFrom (2 * w.length + 3) seekMachine.start (layout left w right) =
      some (decide (value w < 3 * 2 ^ exponent), layout left w right) := by
  have test := below_seek_limit w exponent (by omega)
  simpa only [seekMachine, topAfter, Bool.false_eq_true, ↓reduceIte, List.take_append_drop, ← test] using
    run_high false (fun high => decide (high < 3)) exponent w width left right

theorem compiled_seek (exponent : Nat) (w : Word) (width : w.length = exponent + 3)
    (left right : List (Cell 4)) :
    ∃ out, seekMachine.compile.runFrom ((2 * w.length + 3) * AlphabetMachine.instructionBound 4)
        seekMachine.compile.start (layout left w right).encoded =
      some (decide (value w < 3 * 2 ^ exponent), out) ∧ out.SameContents (layout left w right).encoded :=
  seekMachine.compile_run (run_seek exponent w width left right)

def inputBlockMachine : AlphabetMachine 4 := highMachine false (fun high => decide (high = 2))

theorem run_inputBlock (exponent : Nat) (w : Word) (width : w.length = exponent + 3)
    (left right : List (Cell 4)) :
    inputBlockMachine.runFrom (2 * w.length + 3) inputBlockMachine.start (layout left w right) =
      some (decide (value (w.drop exponent) = 2), layout left w right) := by
  simpa only [inputBlockMachine, topAfter, Bool.false_eq_true, ↓reduceIte, List.take_append_drop] using
    run_high false (fun high => decide (high = 2)) exponent w width left right

theorem compiled_inputBlock (exponent : Nat) (w : Word) (width : w.length = exponent + 3)
    (left right : List (Cell 4)) :
    ∃ out, inputBlockMachine.compile.runFrom ((2 * w.length + 3) * AlphabetMachine.instructionBound 4)
        inputBlockMachine.compile.start (layout left w right).encoded =
      some (decide (value (w.drop exponent) = 2), out) ∧ out.SameContents (layout left w right).encoded :=
  inputBlockMachine.compile_run (run_inputBlock exponent w width left right)

def inputIndexMachine : AlphabetMachine 4 := highMachine true (fun high => decide (high = 2))

theorem run_inputIndex (exponent : Nat) (w : Word) (width : w.length = exponent + 3)
    (left right : List (Cell 4)) :
    inputIndexMachine.runFrom (2 * w.length + 3) inputIndexMachine.start (layout left w right) =
      some (decide (value (w.drop exponent) = 2), layout left (w.take exponent ++ [false, false, false]) right) :=
  run_high true (fun high => decide (high = 2)) exponent w width left right

theorem inputIndex_value (exponent : Nat) (w : Word) :
    value (w.take exponent ++ [false, false, false]) = value (w.take exponent) := by
  rw [value_append, show value [false, false, false] = 0 from rfl, Nat.mul_zero, Nat.add_zero]

/-- Input to the right of an index register. Each consumed bit is replaced
by a blank; a delimiter marks the end, including for an empty input. -/
def inputTail (used : Nat) (todo : Word) (right : List (Cell 4)) : List (Cell 4) :=
  List.replicate used 0 ++ cells todo ++ 4 :: right

@[simp] theorem inputTail_length (used : Nat) (todo : Word) (right : List (Cell 4)) :
    (inputTail used todo right).length = used + todo.length + right.length + 1 := by
  simp only [inputTail, cells, List.length_append, List.length_replicate, List.length_map, List.length_cons]
  omega

def inputAdvance (consume : Bool) (used : Nat) (todo : Word) : Nat × Word :=
  match consume, todo with
  | true, _ :: rest => (used + 1, rest)
  | _, _ => (used, todo)

private def inputRewind (answer : Bool) : Fin 8 := if answer then 3 else 2
private def indexRewind (answer : Bool) : Fin 8 := if answer then 5 else 4
private def inputHalt (answer : Bool) : Fin 8 := if answer then 7 else 6

def inputReadMachine (consume : Bool) (test : Option Bool → Bool) : AlphabetMachine 4 where
  states := 8
  start := 0
  transition q a := match q.val with
    | 0 => if a = 4 then .step 1 a .right else .step 0 a .right
    | 1 =>
      if a = 0 then .step 1 a .right
      else if a = 4 then .step (inputRewind (test none)) a .left
      else .step (inputRewind (test (some (a == bitCell true)))) (if consume then 0 else a) .left
    | 2 => if a = 4 then .step 4 a .left else .step 2 a .left
    | 3 => if a = 4 then .step 5 a .left else .step 3 a .left
    | 4 => if a = 3 then .step 6 a .right else .step 4 a .left
    | 5 => if a = 3 then .step 7 a .right else .step 5 a .left
    | 6 => .halt false
    | _ => .halt true

private def readFront (consume : Bool) (todo : Word) (right : List (Cell 4)) :
    List (Cell 4) :=
  match todo with
  | [] => 4 :: right
  | b :: bs => (if consume then 0 else bitCell b) :: (cells bs ++ 4 :: right)

private theorem readFront_advance (consume : Bool) (used : Nat) (todo : Word) (right : List (Cell 4)) :
    List.replicate used 0 ++ readFront consume todo right =
      inputTail (inputAdvance consume used todo).1 (inputAdvance consume used todo).2 right := by
  cases consume <;> cases todo <;>
    simp [inputAdvance, readFront, inputTail, cells, List.replicate_succ', List.append_assoc]

private theorem readFront_step (consume : Bool) (test : Option Bool → Bool) (todo : Word)
    (left right : List (Cell 4)) :
    (inputReadMachine consume test).Steps 1 (1 : Fin 8)
      (AlphabetTape.pointRight left (cells todo ++ 4 :: right))
      (inputRewind (test todo.head?)) (AlphabetTape.pointLeft left (readFront consume todo right)) := by
  let program := inputReadMachine consume test
  cases todo with
  | nil =>
    exact AlphabetMachine.Steps.one (M := program)
      (t := AlphabetTape.pointRight left (4 :: right))
      (show program.transition (1 : Fin 8) 4 = .step (inputRewind (test none)) 4 .left from rfl)
  | cons b bs =>
    have read : program.transition (1 : Fin 8) (bitCell b) =
        .step (inputRewind (test (some b))) (if consume then 0 else bitCell b) .left := by
      cases b <;> rfl
    exact AlphabetMachine.Steps.one (M := program)
      (t := AlphabetTape.pointRight left (bitCell b :: (cells bs ++ 4 :: right))) read

theorem run_inputRead (consume : Bool) (test : Option Bool → Bool) (register : Word)
    (used : Nat) (todo : Word) (left right : List (Cell 4)) :
    let program := inputReadMachine consume test
    let next := inputAdvance consume used todo
    program.runFrom (2 * register.length + 2 * used + 5) program.start
        (layout left register (inputTail used todo right)) =
      some (test todo.head?, layout left register (inputTail next.1 next.2 right)) := by
  let program := inputReadMachine consume test
  let marks := List.replicate used (0 : Cell 4)
  let origin := cells register.reverse ++ 3 :: left
  let before := inputTail used todo right
  let next := inputAdvance consume used todo
  let after := inputTail next.1 next.2 right
  let answer := test todo.head?
  have forward := program.sweepRight program.start id (cells register) (3 :: left) (4 :: before) (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  have forward' : program.Steps register.length program.start (layout left register before)
      program.start (AlphabetTape.pointRight origin (4 :: before)) := by
    simpa only [origin, layout, cells, List.length_map, List.map_reverse, List.map_id_fun, id_eq] using forward
  have toInput := AlphabetMachine.Steps.one (M := program)
    (t := AlphabetTape.pointRight origin (4 :: before))
    (show program.transition (0 : Fin 8) 4 = .step (1 : Fin 8) 4 .right from rfl)
  have skip := program.sweepRight (1 : Fin 8) id marks (4 :: origin) (cells todo ++ 4 :: right) (by
    intro a ha
    have eq : a = 0 := (List.mem_replicate.mp ha).2
    subst a
    rfl)
  have skip' : program.Steps used (1 : Fin 8) (AlphabetTape.pointRight (4 :: origin) before)
      (1 : Fin 8) (AlphabetTape.pointRight (marks ++ 4 :: origin) (cells todo ++ 4 :: right)) := by
    simpa only [before, inputTail, marks, List.append_assoc, List.length_replicate, List.reverse_replicate,
      List.map_id_fun, id_eq] using skip
  have read := readFront_step consume test todo (marks ++ 4 :: origin) right
  have rewind := program.sweepLeft (inputRewind answer) id marks (4 :: origin) (readFront consume todo right) (by
    intro a ha
    have eq : a = 0 := (List.mem_replicate.mp ha).2
    subst a
    cases answer <;> rfl)
  have rewind' : program.Steps used (inputRewind answer)
      (AlphabetTape.pointLeft (marks ++ 4 :: origin) (readFront consume todo right))
      (inputRewind answer) (AlphabetTape.pointLeft (4 :: origin) after) := by
    simpa only [after, marks, next, List.length_replicate, List.reverse_replicate, List.map_id_fun, id_eq,
      readFront_advance] using rewind
  have border : program.transition (inputRewind answer) 4 = .step (indexRewind answer) 4 .left := by
    cases answer <;> rfl
  have toIndex := AlphabetMachine.Steps.one (M := program)
    (t := AlphabetTape.pointLeft (4 :: origin) after) border
  have back := program.sweepLeft (indexRewind answer) id (cells register.reverse) (3 :: left) (4 :: after) (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases answer <;> cases b <;> rfl)
  have back' : program.Steps register.length (indexRewind answer) (AlphabetTape.pointLeft origin (4 :: after))
      (indexRewind answer) (AlphabetTape.pointLeft (3 :: left) (cells register ++ 4 :: after)) := by
    simpa only [origin, cells, List.length_map, List.length_reverse, List.map_id_fun, id_eq, List.map_reverse,
      List.reverse_reverse] using back
  have originStep : program.transition (indexRewind answer) 3 = .step (inputHalt answer) 3 .right := by
    cases answer <;> rfl
  have finish := AlphabetMachine.Steps.one (M := program)
    (t := AlphabetTape.pointLeft (3 :: left) (cells register ++ 4 :: after)) originStep
  have halt : program.transition (inputHalt answer) (layout left register after).head = .halt answer := by
    cases answer <;> rfl
  exact ((((((forward'.trans toInput).trans skip').trans read).trans rewind').trans toIndex).trans back').trans
    finish |>.runFrom halt (by omega)

end FO2PO.Statements.TableauRegisterTape
