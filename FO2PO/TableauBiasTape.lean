import FO2PO.TableauRegisterTape

/-! Subtract the address bias from the index register. The bias affects
only the three most significant digits. The subroutine returns whether
there was no borrow out of the register. -/
namespace FO2PO.Statements.TableauRegisterTape

private def shiftedHigh (mid hi : Bool) : Bool := if mid then hi else !hi

private def shiftTop : Word → Word
  | [lo, mid, hi] => [lo, !mid, shiftedHigh mid hi]
  | bits => bits

def removeBias (exponent : Nat) (w : Word) : Word :=
  w.take exponent ++ shiftTop (w.drop exponent)

private theorem shiftTop_length (top : Word) : (shiftTop top).length = top.length := by
  match top with
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => rfl

theorem removeBias_length (exponent : Nat) (w : Word) :
    (removeBias exponent w).length = w.length := by
  rw [removeBias, List.length_append, shiftTop_length, ← List.length_append, List.take_append_drop]

private theorem shifted_top_value (lo mid hi : Bool) (inside : 2 ≤ value [lo, mid, hi]) :
    value (shiftTop [lo, mid, hi]) + 2 = value [lo, mid, hi] := by
  revert inside
  cases lo <;> cases mid <;> cases hi <;> decide

private theorem shifted_value (top : Word) (length : top.length = 3) (inside : 2 ≤ value top) :
    value (shiftTop top) + 2 = value top := by
  match top with
  | [lo, mid, hi] => exact shifted_top_value lo mid hi inside
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at length

private theorem partition_value (exponent : Nat) (w : Word) (fits : exponent ≤ w.length) :
    value w = value (w.take exponent) + 2 ^ exponent * value (w.drop exponent) := by
  have split := value_append (w.take exponent) (w.drop exponent)
  rwa [List.take_append_drop, List.length_take, Nat.min_eq_left fits] at split

theorem above_bias_iff (exponent : Nat) (w : Word) (fits : exponent ≤ w.length) :
    2 * 2 ^ exponent ≤ value w ↔ 2 ≤ value (w.drop exponent) := by
  let pow := 2 ^ exponent
  have parts := partition_value exponent w fits
  have low : value (w.take exponent) < pow := by
    have lower := value_lt (w.take exponent)
    rwa [List.length_take, Nat.min_eq_left fits] at lower
  change 2 * pow ≤ value w ↔ 2 ≤ value (w.drop exponent)
  change value w = value (w.take exponent) + pow * value (w.drop exponent) at parts
  constructor
  · intro a
    apply Nat.le_of_not_gt
    intro b
    have smaller := Nat.mul_le_mul_left pow (show value (w.drop exponent) ≤ 1 by omega)
    omega
  · intro b
    have larger := Nat.mul_le_mul_left pow b
    omega

theorem removeBias_value (exponent : Nat) (w : Word) (width : w.length = exponent + 3)
    (nonnegative : 2 * 2 ^ exponent ≤ value w) :
    value (removeBias exponent w) = value w - 2 * 2 ^ exponent := by
  have within : exponent ≤ w.length := by omega
  have highLength : (w.drop exponent).length = 3 := by rw [List.length_drop, width]; omega
  have high := (above_bias_iff exponent w within).mp nonnegative
  have newHigh := shifted_value (w.drop exponent) highLength high
  have shifted : value (removeBias exponent w) + 2 * 2 ^ exponent = value w := by
    rw [removeBias, value_append, List.length_take, Nat.min_eq_left within, partition_value exponent w within, ← newHigh,
      Nat.mul_add]
    have place : 2 ^ exponent * 2 = 2 * 2 ^ exponent := Nat.mul_comm ..
    rw [place, Nat.add_assoc]
  omega

private def borrowState (mid : Bool) : Fin 9 := if mid then 3 else 4
private def biasRewind (answer : Bool) : Fin 9 := if answer then 6 else 5
private def biasHalt (answer : Bool) : Fin 9 := if answer then 8 else 7

def biasMachine : AlphabetMachine 4 where
  states := 9
  start := 0
  transition q a :=
    let bit := a == bitCell true
    match q.val with
    | 0 => if a = 4 then .step 1 a .left else .step 0 a .right
    | 1 => .step 2 a .left
    | 2 => .step (borrowState bit) (bitCell (!bit)) .right
    | 3 => .step (biasRewind true) a .left
    | 4 => .step (biasRewind bit) (bitCell (!bit)) .left
    | 5 => if a = 3 then .step (biasHalt false) a .right else .step 5 a .left
    | 6 => if a = 3 then .step (biasHalt true) a .right else .step 6 a .left
    | 7 => .halt false
    | _ => .halt true

private theorem bias_back_bit (answer b : Bool) :
    biasMachine.transition (biasRewind answer) (bitCell b) = .step (biasRewind answer) (bitCell b) .left := by
  cases answer <;> cases b <;> rfl

private theorem bias_window (lo mid hi : Bool) (left right : List (Cell 4)) :
    biasMachine.Steps 5 (1 : Fin 9)
      (AlphabetTape.pointLeft (bitCell hi :: bitCell mid :: bitCell lo :: left) right)
      (biasRewind (hi || mid)) (AlphabetTape.pointLeft left (cells (shiftTop [lo, mid, hi]) ++ right)) := by
  have skip : biasMachine.transition (1 : Fin 9) (bitCell hi) =
      .step (2 : Fin 9) (bitCell hi) .left := rfl
  have middle : biasMachine.transition (2 : Fin 9) (bitCell mid) =
      .step (borrowState mid) (bitCell (!mid)) .right := by cases mid <;> rfl
  have highest : biasMachine.transition (borrowState mid) (bitCell hi) =
      .step (biasRewind (hi || mid)) (bitCell (shiftedHigh mid hi)) .left := by
    cases hi <;> cases mid <;> rfl
  exact .step skip (.step middle (.step highest
    (.step (bias_back_bit (hi || mid) (!mid)) (.step (bias_back_bit (hi || mid) lo) (.refl _ _)))))

private theorem run_bias_bits (lower : Word) (lo mid hi : Bool) (left right : List (Cell 4)) :
    let w := lower ++ [lo, mid, hi]
    biasMachine.runFrom (2 * w.length + 5) biasMachine.start (layout left w right) =
      some (hi || mid, layout left (lower ++ shiftTop [lo, mid, hi]) right) := by
  let w := lower ++ [lo, mid, hi]
  let top := shiftTop [lo, mid, hi]
  let out := lower ++ top
  let answer := hi || mid
  have forward := biasMachine.sweepRight biasMachine.start id (cells w) (3 :: left) (4 :: right) (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  have forward' : biasMachine.Steps w.length biasMachine.start (layout left w right) biasMachine.start
      (AlphabetTape.pointRight (cells w.reverse ++ 3 :: left) (4 :: right)) := by
    simpa only [layout, cells, List.length_map, List.map_reverse, List.map_id_fun, id_eq] using forward
  have enter : biasMachine.transition (0 : Fin 9) 4 = .step (1 : Fin 9) 4 .left := rfl
  have check := AlphabetMachine.Steps.step (M := biasMachine)
    (t := AlphabetTape.pointRight (cells w.reverse ++ 3 :: left) (4 :: right)) enter (by
      simpa only [w, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.append_assoc, cells, List.map_cons, List.map_nil, List.map_append,
        AlphabetTape.pointLeft, AlphabetTape.pointRight, AlphabetTape.move, AlphabetTape.readSide] using
        bias_window lo mid hi (cells lower.reverse ++ 3 :: left) (4 :: right))
  have back := biasMachine.sweepLeft (biasRewind answer) id (cells lower.reverse) (3 :: left)
    (cells top ++ 4 :: right) (by
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact bias_back_bit answer b)
  have back' : biasMachine.Steps lower.length (biasRewind answer)
      (AlphabetTape.pointLeft (cells lower.reverse ++ 3 :: left) (cells top ++ 4 :: right))
      (biasRewind answer) (AlphabetTape.pointLeft (3 :: left) (cells out ++ 4 :: right)) := by
    simpa only [out, cells, List.length_map, List.length_reverse, List.map_id_fun, id_eq,
      List.map_reverse, List.reverse_reverse, List.map_append, List.append_assoc] using back
  have leave : biasMachine.transition (biasRewind answer) 3 = .step (biasHalt answer) 3 .right := by
    cases answer <;> rfl
  have finish := AlphabetMachine.Steps.one (M := biasMachine)
    (t := AlphabetTape.pointLeft (3 :: left) (cells out ++ 4 :: right)) leave
  have halt : biasMachine.transition (biasHalt answer) (layout left out right).head = .halt answer := by
    cases answer <;> rfl
  exact (((forward'.trans check).trans back').trans finish).runFrom halt (by simp [w]; omega)

theorem run_bias (exponent : Nat) (w : Word) (width : w.length = exponent + 3)
    (left right : List (Cell 4)) :
    biasMachine.runFrom (2 * w.length + 5) biasMachine.start (layout left w right) =
      some (decide (2 * 2 ^ exponent ≤ value w), layout left (removeBias exponent w) right) := by
  have above := above_bias_iff exponent w (by omega)
  let lower := w.take exponent
  have decompose : lower ++ w.drop exponent = w := List.take_append_drop _ _
  unfold removeBias
  simp only [above]
  generalize suffixEq : w.drop exponent = suffix at decompose ⊢
  have suffixLength : suffix.length = 3 := by rw [← suffixEq, List.length_drop, width]; omega
  match suffix with
  | [lo, mid, hi] =>
    have test : decide (2 ≤ value [lo, mid, hi]) = (hi || mid) := by
      cases lo <;> cases mid <;> cases hi <;> rfl
    rw [test]
    have trace := run_bias_bits lower lo mid hi left right
    dsimp only at trace
    rw [decompose] at trace
    exact trace
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at suffixLength

end FO2PO.Statements.TableauRegisterTape
