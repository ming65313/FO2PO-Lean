import FO2PO.GuardedFormulaWidth
import FO2PO.GuardedFormulaInputStream

/-! Copy the retained input to the right of the width register.
The tape to the left of the output head now presents the bits in input order. -/
namespace FO2PO.Decoding.GuardedWord.FormulaInputReverse

open FO2PO.Statements
open FO2PO.Guarded.Alternation.TableauMachine

private abbrev C := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev bits (w : Word) : List C := w.map bit

private def marked (b : Bool) : C := if b then 6 else 5
private def isMarked (a : C) : Bool := a == 5 || a == 6
private def restore (a : C) : C := if a = 6 then 2 else 1

private def forward (b : Bool) : Fin 11 := if b then 4 else 3

/-- The current source cell is marked and its bit is carried in finite control
until it is written. The final pass restores the source. -/
private abbrev reverseField : AlphabetMachine 7 where
  states := 11
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 7 .left
    | 1 => if isMarked a then .step 1 a .left
        else if a = 3 ∨ a = 4 then .step 7 a .right
        else if a = 2 then .step 4 6 .right else .step 3 5 .right
    | 3 => if a = 0 then .step 5 1 .left else .step 3 a .right
    | 4 => if a = 0 then .step 5 2 .left else .step 4 a .right
    | 5 => if a = 7 then .step 1 a .left else .step 5 a .left
    | 7 => if a = 7 then .step 9 4 .right else .step 7 (restore a) .right
    | 9 => if a = 0 then .halt true else .step 9 a .right
    | _ => .halt false

private def roundTape (stop : C) (left bridge : List C) (seen todo : Word) : AlphabetTape 7 :=
  L (seen.map marked ++ bits todo ++ stop :: left)
    (7 :: (bridge ++ bits seen ++ List.replicate todo.length 0))

private theorem marked_forward (w : Word) (a : C) (mem : a ∈ w.map marked) :
    isMarked a = true ∧ a ≠ 0 ∧ a ≠ 7 := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
  cases b <;> decide

private theorem bit_forward (w : Word) (a : C) (mem : a ∈ bits w) : a ≠ 0 ∧ a ≠ 7 := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
  cases b <;> decide

private theorem forward_step (b : Bool) (a : C) (nonblank : a ≠ 0) :
    reverseField.transition (forward b) a = .step (forward b) a .right := by
  cases b
  · change (if a = 0 then _ else _) = _
    exact ite_eq_right nonblank
  · change (if a = 0 then _ else _) = _
    exact ite_eq_right nonblank

private theorem backward_step (a : C) (other : a ≠ 7) :
    reverseField.transition (5 : Fin 11) a = .step (5 : Fin 11) a .left := by
  change (if a = 7 then _ else _) = _
  exact ite_eq_right other

private theorem final_forward_step (a : C) (nonblank : a ≠ 0) :
    reverseField.transition (9 : Fin 11) a = .step (9 : Fin 11) a .right := by
  change (if a = 0 then _ else _) = _
  exact ite_eq_right nonblank

private theorem round_steps (stop : C) (left bridge : List C)
    (bridgeValid : ∀ a ∈ bridge, a ≠ 0 ∧ a ≠ 7) (seen todo : Word) (b : Bool) :
    ∃ steps, steps ≤ 4 * seen.length + 2 * bridge.length + 6 ∧
      reverseField.Steps steps (1 : Fin 11) (roundTape stop left bridge seen (b :: todo))
        (1 : Fin 11) (roundTape stop left bridge (seen ++ [b]) todo) := by
  let old := seen.map marked
  let dest := bridge ++ bits seen
  let source := bits todo ++ stop :: left
  let room := List.replicate todo.length (0 : C)
  have destValid (a : C) (mem : a ∈ dest) : a ≠ 0 ∧ a ≠ 7 := by
    rcases List.mem_append.mp mem with m | m
    · exact bridgeValid a m
    · exact bit_forward seen a m
  have shape : roundTape stop left bridge seen (b :: todo) =
      L (old ++ bit b :: source) (7 :: (dest ++ 0 :: room)) := by
    simp [roundTape, old, dest, source, room, List.append_assoc, List.replicate_succ]
  rw [shape]
  have findBit := reverseField.sweepLeft (1 : Fin 11) id old (bit b :: source)
    (7 :: (dest ++ 0 :: room)) (by
      intro a mem
      have marker := (marked_forward seen a mem).1
      change (if isMarked a then _ else _) = _
      exact ite_eq_left marker)
  simp only [List.map_id_fun, id_eq] at findBit
  have takeBit := AlphabetMachine.Steps.one (M := reverseField)
    (t := L (bit b :: source) (old.reverse ++ 7 :: (dest ++ 0 :: room)))
    (show reverseField.transition (1 : Fin 11) (bit b) = .step (forward b) (marked b) .right by
      cases b <;> rfl)
  let crossed := old.reverse ++ 7 :: dest
  have pass := reverseField.sweepRight (forward b) id crossed (marked b :: source) (0 :: room) (by
    intro a mem
    apply forward_step
    rcases List.mem_append.mp mem with m | m
    · exact (marked_forward seen a (List.mem_reverse.mp m)).2.1
    · rcases List.mem_cons.mp m with rfl | m
      · decide
      · exact (destValid a m).1)
  simp only [List.map_id_fun, id_eq] at pass
  have appendBit := AlphabetMachine.Steps.one (M := reverseField)
    (t := R (crossed.reverse ++ marked b :: source) (0 :: room))
    (show reverseField.transition (forward b) 0 = .step (5 : Fin 11) (bit b) .left by
      cases b <;> rfl)
  have crossedRev : crossed.reverse ++ marked b :: source =
      dest.reverse ++ 7 :: (old ++ marked b :: source) := by
    simp [crossed, List.reverse_append, List.append_assoc]
  have put : reverseField.Steps 1 (forward b) (R (crossed.reverse ++ marked b :: source) (0 :: room))
      (5 : Fin 11) (L (dest.reverse ++ 7 :: (old ++ marked b :: source)) (bit b :: room)) := by
    have same : (R (crossed.reverse ++ marked b :: source) (0 :: room)).move (bit b) .left =
        L (dest.reverse ++ 7 :: (old ++ marked b :: source)) (bit b :: room) := by
      rw [crossedRev]
      rfl
    exact same ▸ appendBit
  have back := reverseField.sweepLeft (5 : Fin 11) id dest.reverse
    (7 :: (old ++ marked b :: source)) (bit b :: room) (by
      intro a mem
      exact backward_step a (destValid a (List.mem_reverse.mp mem)).2)
  simp only [List.map_id_fun, id_eq, List.reverse_reverse] at back
  have restart := AlphabetMachine.Steps.one (M := reverseField)
    (t := L (7 :: (old ++ marked b :: source)) (dest ++ bit b :: room))
    (show reverseField.transition (5 : Fin 11) 7 = .step (1 : Fin 11) 7 .left from rfl)
  have passIn : reverseField.Steps crossed.length (forward b)
      (R (marked b :: source) (old.reverse ++ 7 :: (dest ++ 0 :: room)))
      (forward b) (R (crossed.reverse ++ marked b :: source) (0 :: room)) := by
    simpa only [crossed, List.append_assoc, List.cons_append] using pass
  have path := ((((findBit.trans takeBit).trans passIn).trans put).trans back).trans restart
  refine ⟨old.length + 1 + crossed.length + 1 + dest.reverse.length + 1, ?_, ?_⟩
  · simp only [crossed, old, dest, List.length_append, List.length_reverse, List.length_cons,
      List.length_map]
    omega
  · have layout : (L (7 :: (old ++ marked b :: source)) (dest ++ bit b :: room)).move 7 .left =
        roundTape stop left bridge (seen ++ [b]) todo := by
      change L (old ++ marked b :: source) (7 :: (dest ++ bit b :: room)) = _
      simp only [roundTape, old, source, dest, room, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append]
    exact layout ▸ path

private def copyTape (stop : C) (left bridge : List C) (source : Word) : AlphabetTape 7 :=
  R (bits source.reverse ++ bridge.reverse ++ 4 :: (bits source ++ stop :: left)) []

private theorem finish_run (stop : C) (left bridge : List C) (seen : Word)
    (validStop : stop = 3 ∨ stop = 4)
    (bridgeValid : ∀ a ∈ bridge, a ≠ 0 ∧ a ≠ 7) :
    reverseField.runFrom (3 * seen.length + bridge.length + 4) (1 : Fin 11)
      (roundTape stop left bridge seen []) = some (true, copyTape stop left bridge seen) := by
  let dest := bridge ++ bits seen
  have skip := reverseField.sweepLeft (1 : Fin 11) id (seen.map marked) (stop :: left)
    (7 :: dest) (by
      intro a mem
      have marker := (marked_forward seen a mem).1
      change (if isMarked a then _ else _) = _
      exact ite_eq_left marker)
  simp only [List.map_id_fun, id_eq] at skip
  have turn := AlphabetMachine.Steps.one (M := reverseField)
    (t := L (stop :: left) ((seen.map marked).reverse ++ 7 :: dest))
    (show reverseField.transition (1 : Fin 11) stop = .step (7 : Fin 11) stop .right by
      rcases validStop with rfl | rfl <;> rfl)
  have clean := reverseField.sweepRight (7 : Fin 11) restore (seen.map marked).reverse (stop :: left)
    (7 :: dest) (by
      intro a mem
      have other := (marked_forward seen a (List.mem_reverse.mp mem)).2.2
      change (if a = 7 then _ else _) = _
      exact ite_eq_right other)
  have restored : ((seen.map marked).reverse.reverse).map restore = bits seen := by
    rw [List.reverse_reverse, List.map_map]
    congr 1
    funext b
    cases b <;> rfl
  rw [restored] at clean
  have exit := AlphabetMachine.Steps.one (M := reverseField)
    (t := R (bits seen ++ stop :: left) (7 :: dest))
    (show reverseField.transition (7 : Fin 11) 7 = .step (9 : Fin 11) 4 .right from rfl)
  have done := reverseField.sweepRight (9 : Fin 11) id dest (4 :: (bits seen ++ stop :: left)) []
    (by
      intro a mem
      apply final_forward_step
      rcases List.mem_append.mp mem with m | m
      · exact (bridgeValid a m).1
      · exact (bit_forward seen a m).1)
  simp only [List.append_nil, List.map_id_fun, id_eq] at done
  have path := (((skip.trans turn).trans clean).trans exit).trans done
  have ran := path.runFrom
    (show reverseField.transition (9 : Fin 11) 0 = .halt true from rfl)
    (show (seen.map marked).length + 1 + (seen.map marked).reverse.length + 1 + dest.length + 1 ≤
        3 * seen.length + bridge.length + 4 by
      simp only [dest, List.length_map, List.length_reverse, List.length_append]
      omega)
  simpa only [roundTape, copyTape, dest, List.map_nil, List.nil_append, List.length_nil,
    List.replicate_zero, List.append_nil, List.reverse_append, List.map_reverse,
    List.append_assoc, List.cons_append] using ran

def reverseFuel (width inputLength : Nat) : Nat :=
  inputLength * (4 * inputLength + 2 * width + 6) + 3 * inputLength + width + 5

private theorem loop_run (stop : C) (left bridge : List C) (validStop : stop = 3 ∨ stop = 4)
    (bridgeValid : ∀ a ∈ bridge, a ≠ 0 ∧ a ≠ 7)
    (limit : Nat) (seen todo : Word) (size : seen.length + todo.length ≤ limit) :
    reverseField.runFrom
      (todo.length * (4 * limit + 2 * bridge.length + 6) + (3 * limit + bridge.length + 4))
      (1 : Fin 11) (roundTape stop left bridge seen todo) = some (true, copyTape stop left bridge (seen ++ todo)) := by
  induction todo generalizing seen with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, List.append_nil] at *
    exact reverseField.runFrom_le (finish_run stop left bridge seen validStop bridgeValid) (by omega)
  | cons b todo ih =>
    obtain ⟨steps, stepsBound, path⟩ := round_steps stop left bridge bridgeValid seen todo b
    have size' : (seen ++ [b]).length + todo.length ≤ limit := by
      simp only [List.length_append, List.length_cons, List.length_nil] at size ⊢
      omega
    have ran := path.runFrom_then (ih (seen ++ [b]) size')
    rw [List.append_assoc] at ran
    apply reverseField.runFrom_le ran
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    simp only [List.length_cons] at size
    omega

private theorem run_reverseField (stop : C) (left bridge : List C) (source : Word)
    (validStop : stop = 3 ∨ stop = 4)
    (bridgeValid : ∀ a ∈ bridge, a ≠ 0 ∧ a ≠ 7) :
    reverseField.runFrom (reverseFuel bridge.length source.length) reverseField.start
      (L (4 :: (bits source ++ stop :: left)) bridge) = some (true, copyTape stop left bridge source) := by
  let start := L (4 :: (bits source ++ stop :: left)) (bridge ++ List.replicate source.length 0)
  have enter := AlphabetMachine.Steps.one (M := reverseField) (t := start)
    (show reverseField.transition reverseField.start 4 = .step (1 : Fin 11) 7 .left from rfl)
  have loop := loop_run stop left bridge validStop bridgeValid source.length [] source (by simp)
  simp only [List.nil_append] at loop
  have positioned : start.move 7 .left = roundTape stop left bridge [] source := by
    simp only [start, roundTape, List.map_nil, List.nil_append, List.append_nil]
    rfl
  rw [← positioned] at loop
  have padded := enter.runFrom_then loop
  have sameFuel : 1 + (source.length * (4 * source.length + 2 * bridge.length + 6) +
      (3 * source.length + bridge.length + 4)) = reverseFuel bridge.length source.length := by
    unfold reverseFuel
    omega
  rw [sameFuel] at padded
  have startPad : start = (L (4 :: (bits source ++ stop :: left)) bridge).pad 0 source.length := by
    simp only [start, AlphabetTape.pad, AlphabetTape.pointLeft, List.replicate_zero, List.append_nil]
  rw [startPad] at padded
  obtain ⟨raw, rest, ran, relation⟩ := reverseField.runFrom_unpad_right source.length padded
  have empty : raw.right = [] := by
    have right := congrArg AlphabetTape.right relation
    change [] = raw.right ++ List.replicate rest 0 at right
    exact (List.append_eq_nil_iff.mp right.symm).1
  have noPad : rest = 0 := by
    have right := congrArg AlphabetTape.right relation
    change [] = raw.right ++ List.replicate rest 0 at right
    simpa [empty] using (congrArg List.length right).symm
  subst rest
  have identical : copyTape stop left bridge source = raw := by
    simpa [AlphabetTape.pad] using relation
  rw [identical]
  exact ran


private abbrev widenSize : 4 ≤ 7 := by decide
private abbrev widen := AlphabetTape.liftCell widenSize

private def originalRegisters : List C :=
  [1, 1, 1, 3, 4, 1, 1, 1, 3]

private def widthBridge (width : Nat) : List C :=
  [3, 1, 4, 3] ++ List.replicate width 1 ++ [4]

private theorem widthBridge_length (width : Nat) : (widthBridge width).length = width + 5 := by
  simp [widthBridge]

private theorem widthBridge_valid (width : Nat) (a : C) (mem : a ∈ widthBridge width) :
    a ≠ 0 ∧ a ≠ 7 := by
  simp only [widthBridge, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with (((rfl | rfl | rfl | rfl) | tally) | rfl)
  · decide
  · decide
  · decide
  · decide
  · obtain rfl := List.eq_of_mem_replicate tally
    decide
  · decide

/-- The head is in a blank immediately after the reversed copy. Looking
left, the machine sees the word in input order, its delimiter, and the
still available width register. -/
def copiedInputTape (width : Nat) (input : Word) : AlphabetTape 7 :=
  copyTape 4 originalRegisters (widthBridge width) input.reverse

theorem copiedInputTape_layout (width : Nat) (input : Word) :
    copiedInputTape width input = R
      (bits input ++ 4 :: (List.replicate width 1 ++
        3 :: 4 :: 1 :: 3 :: 4 :: (bits input.reverse ++ 4 :: originalRegisters))) [] := by
  simp [copiedInputTape, copyTape, widthBridge, List.reverse_append, List.append_assoc]

private theorem lifted_widthTape_layout (degree : Nat) (input : Word) :
    (FormulaWidth.widthTape degree input).lift widenSize =
      R (3 :: 4 :: (bits input.reverse ++ 4 :: originalRegisters))
        (1 :: 4 :: 3 :: (List.replicate (Complexity.poly degree input.length) 1 ++ [4])) := by
  have digit (b : Bool) : widen (TableauRegisterTape.bitCell b) = bit b := by
    cases b <;> rfl
  change (AlphabetTape.pointRight
    (3 :: 4 :: (TableauRegisterTape.cells input.reverse ++ 4 :: [1, 1, 1, 3, 4, 1, 1, 1, 3]))
    (1 :: 4 :: 3 :: (List.replicate (Complexity.poly degree input.length) 1 ++ [4]))).lift
      widenSize = _
  rw [AlphabetTape.lift_pointRight]
  simp only [TableauRegisterTape.cells, originalRegisters, List.map_cons, List.map_nil, List.map_append,
    List.map_map, List.map_replicate, Function.comp_def, digit]
  rfl

private def toInputFence : AlphabetMachine 7 where
  states := 3
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | _ => .halt true

private def copyFromWidth : AlphabetMachine 7 :=
  toInputFence.link reverseField (fun _ => some reverseField.start)

private theorem run_copy_from_width (degree : Nat) (input : Word) :
    let width := Complexity.poly degree input.length
    copyFromWidth.runFrom (3 + reverseFuel (width + 5) input.length) copyFromWidth.start
      ((FormulaWidth.widthTape degree input).lift widenSize) = some (true, copiedInputTape width input) := by
  let width := Complexity.poly degree input.length
  rw [lifted_widthTape_layout]
  let source := R (3 :: 4 :: (bits input.reverse ++ 4 :: originalRegisters))
    (1 :: 4 :: 3 :: (List.replicate width 1 ++ [4]))
  have path : toInputFence.Steps 2 toInputFence.start source (2 : Fin 3)
      (L (4 :: (bits input.reverse ++ 4 :: originalRegisters)) (widthBridge width)) :=
    .step (write := 1) (direction := .left) rfl
      (.step (write := 3) (direction := .left) rfl (.refl _ _))
  have atFence := path.runFrom (show toInputFence.transition (2 : Fin 3) 4 = .halt true from rfl)
    (Nat.le_refl (2 + 1))
  have copied := run_reverseField 4 originalRegisters (widthBridge width) input.reverse
    (Or.inr rfl) (widthBridge_valid width)
  rw [widthBridge_length, List.length_reverse] at copied
  exact toInputFence.link_continue reverseField (fun _ => some reverseField.start) atFence rfl copied

def prepareInput (degree : Nat) : AlphabetMachine 7 :=
  ((FormulaWidth.prepareWidth degree).liftAlphabet widenSize).link copyFromWidth
    (fun _ => some copyFromWidth.start)

def prepareInputFuel (degree inputLength : Nat) : Nat :=
  FormulaWidth.prepareWidthFuel degree inputLength +
    (3 + reverseFuel (Complexity.poly degree inputLength + 5) inputLength)

/-- Starting on a raw word, compute the width and arrange a left-facing
input field within one polynomially bounded finite-control computation. -/
theorem prepare_input_run (degree : Nat) (input : Word) :
    ∃ padding,
      (prepareInput degree).runFrom (prepareInputFuel degree input.length) (prepareInput degree).start
        (AlphabetTape.binaryInput 5 input) =
      some (true, (copiedInputTape (Complexity.poly degree input.length) input).pad 0 padding) := by
  obtain ⟨answer, actual, p, q, ran, equal⟩ := FormulaWidth.prepare_width_paddings degree input
  have width := (FormulaWidth.prepareWidth degree).liftAlphabet_run widenSize ran
  rw [AlphabetTape.lift_binaryInput widenSize] at width
  have aligned := congrArg (AlphabetTape.lift widenSize) equal
  simp only [AlphabetTape.lift_pad] at aligned
  obtain ⟨remaining, padded⟩ := copyFromWidth.runFrom_pad_right q (run_copy_from_width degree input)
  rw [← aligned] at padded
  obtain ⟨out, rest, unpadded, same⟩ := copyFromWidth.runFrom_unpad_right p padded
  have joined := ((FormulaWidth.prepareWidth degree).liftAlphabet widenSize).link_continue
    copyFromWidth (fun _ => some copyFromWidth.start) width rfl unpadded
  have tail := congrArg AlphabetTape.right same
  let target := copiedInputTape (Complexity.poly degree input.length) input
  change List.replicate remaining (0 : C) = out.right ++ List.replicate rest 0 at tail
  have blanks : out.right = List.replicate out.right.length 0 := by
    calc
      _ = (out.right ++ List.replicate rest 0).take out.right.length := by
        simp
      _ = (List.replicate remaining (0 : C)).take out.right.length := by rw [tail]
      _ = _ := by
        rw [List.take_replicate, Nat.min_eq_left]
        have count := congrArg List.length tail
        simp only [List.length_replicate, List.length_append] at count
        omega
  have left := congrArg AlphabetTape.left same
  have head := congrArg AlphabetTape.head same
  simp only [AlphabetTape.pad, List.replicate_zero, List.append_nil] at left head
  refine ⟨out.right.length, ?_⟩
  have equalOutput : out = target.pad 0 out.right.length := by
    simp only [AlphabetTape.pad, List.replicate_zero, List.append_nil]
    change (⟨out.left, out.head, out.right⟩ : AlphabetTape 7) =
      ⟨target.left, target.head, List.replicate out.right.length 0⟩
    rw [← left, ← head]
    exact congrArg (fun right => (⟨target.left, target.head, right⟩ : AlphabetTape 7)) blanks
  rw [equalOutput] at joined
  exact joined

theorem prepareInputFuel_polynomial (degree : Nat) :
    Complexity.HasPolyBound (prepareInputFuel degree) := by
  unfold prepareInputFuel reverseFuel
  repeat first
    | apply FormulaWidth.prepareWidthFuel_polynomial
    | exact Complexity.HasPolyBound.argument
    | apply Complexity.HasPolyBound.const
    | apply Complexity.HasPolyBound.add
    | apply Complexity.HasPolyBound.mul
    | exact ⟨degree, fun _ => Nat.le_refl _⟩

theorem prepare_input_polynomial (degree : Nat) :
    ∃ timeDegree, ∀ input : Word, ∃ padding,
      (prepareInput degree).runFrom (Complexity.poly timeDegree input.length) (prepareInput degree).start
        (AlphabetTape.binaryInput 5 input) =
      some (true, (copiedInputTape (Complexity.poly degree input.length) input).pad 0 padding) := by
  obtain ⟨timeDegree, bound⟩ := prepareInputFuel_polynomial degree
  refine ⟨timeDegree, fun input => ?_⟩
  obtain ⟨padding, ran⟩ := prepare_input_run degree input
  exact ⟨padding, (prepareInput degree).runFrom_le ran (bound input.length)⟩


private def widthSourceLeft (input : Word) : List C :=
  4 :: 1 :: 3 :: 4 :: (bits input.reverse ++ 4 :: originalRegisters)

private def inputBridge (input : Word) : List C := bits input.reverse ++ [4]

private def addressCopyEnd (width : Nat) (input : Word) : AlphabetTape 7 :=
  copyTape 3 (widthSourceLeft input) (inputBridge input) (List.replicate width false)

/-- The stream's left-hand layout has its zero address and input bits in
place. The width count is retained beyond the input delimiter. -/
def addressInputTape (width : Nat) (input : Word) : AlphabetTape 7 :=
  (addressCopyEnd width input).move 3 .right

private theorem zero_digits (width : Nat) :
    FormulaComparison.addressDigits width 0 = List.replicate width false := by
  induction width with
  | zero => rfl
  | succ width ih => simpa [FormulaComparison.addressDigits, List.replicate_succ] using ih

theorem addressInputTape_layout (width : Nat) (input : Word) :
    addressInputTape width input = R (3 :: (bits (FormulaComparison.addressDigits width 0) ++
      4 :: (bits input ++ 4 :: (List.replicate width 1 ++ 3 :: widthSourceLeft input)))) [] := by
  rw [zero_digits]
  have bitZero : bit false = 1 := rfl
  simp [addressInputTape, addressCopyEnd, copyTape, AlphabetTape.move, AlphabetTape.pointRight,
    AlphabetTape.readSide, inputBridge, List.map_replicate, List.reverse_append, List.append_assoc, bitZero]


/-- Scratch cells retained beyond the input delimiter, including the tally. -/
def inputWorkTail (width : Nat) (input : Word) : List (Cell 6) :=
  List.replicate width 1 ++ 3 :: 4 :: 1 :: 3 :: 4 ::
    (input.reverse.map (AlphabetTape.binaryCell 4) ++ [4, 1, 1, 1, 3, 4, 1, 1, 1, 3])

theorem inputWorkTail_length (width : Nat) (input : Word) :
    (inputWorkTail width input).length = width + input.length + 15 := by
  simp only [inputWorkTail, List.length_append, List.length_cons, List.length_replicate, List.length_map,
    List.length_reverse, List.length_nil]
  omega

theorem inputWorkTail_nonblank (width : Nat) (input : Word) :
    ∀ a ∈ inputWorkTail width input, a ≠ 0 := by
  intro a mem
  let fixed : List (Cell 6) := [3, 4, 1, 3, 4]
  let old : List (Cell 6) := [4, 1, 1, 1, 3, 4, 1, 1, 1, 3]
  change a ∈ List.replicate width 1 ++ (fixed ++ (input.reverse.map (AlphabetTape.binaryCell 4) ++ old)) at mem
  rcases List.mem_append.mp mem with count | more
  · obtain rfl := List.eq_of_mem_replicate count
    decide
  rcases List.mem_append.mp more with frame | data
  · exact (show ∀ b ∈ fixed, b ≠ 0 by decide) a frame
  rcases List.mem_append.mp data with raw | base
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp raw
    cases b <;> decide
  · exact (show ∀ b ∈ old, b ≠ 0 by decide) a base

theorem addressInputTape_stream_left (width : Nat) (input out : Word) (gap : Nat) :
    (addressInputTape width input).left =
      (FormulaInputStream.inputTape width 0 [] input (inputWorkTail width input) gap out []).left := by
  have emptyHigh : FormulaComparison.highAddress width 0 = 0 := by
    induction width with
    | zero => rfl
    | succ width ih => exact ih
  have bitEq : AlphabetTape.liftCell (show 6 ≤ 7 by decide) ∘ AlphabetTape.binaryCell 4 = bit := by
    funext b
    cases b <;> rfl
  rw [addressInputTape_layout]
  unfold FormulaInputStream.inputTape FormulaComparison.comparisonTape
  rw [FormulaIndex.indexTape_eq]
  simp only [emptyHigh, decide_true, FormulaComparison.addressField, FormulaInputStream.inputField,
    inputWorkTail, widthSourceLeft, originalRegisters, AlphabetTape.pointRight, List.map_nil,
    List.nil_append, List.map_append, List.map_cons, List.map_replicate, List.map_map, bitEq]
  rfl

private def markAndReturn : AlphabetMachine 7 where
  states := 2
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 4 .left
    | _ => if a = 4 then .halt true else .step 1 a .left

private theorem mark_and_return_run (width : Nat) (input : Word) :
    markAndReturn.runFrom (input.length + 2) markAndReturn.start (copiedInputTape width input) =
      some (true, L (4 :: (bits (List.replicate width false) ++ 3 :: widthSourceLeft input))
        (inputBridge input)) := by
  let tally := List.replicate width (1 : C)
  have shape : copiedInputTape width input = R (bits input ++ 4 :: (tally ++ 3 :: widthSourceLeft input)) [] := by
    rw [copiedInputTape_layout]
    rfl
  rw [shape]
  have enter := AlphabetMachine.Steps.one (M := markAndReturn)
    (t := R (bits input ++ 4 :: (tally ++ 3 :: widthSourceLeft input)) [])
    (show markAndReturn.transition markAndReturn.start 0 = .step (1 : Fin 2) 4 .left from rfl)
  have back := markAndReturn.sweepLeft (1 : Fin 2) id (bits input)
    (4 :: (tally ++ 3 :: widthSourceLeft input)) [4] (by
      intro a mem
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
      cases b <;> rfl)
  simp only [List.length_map, List.map_id_fun, id_eq, List.map_reverse] at back
  have path := enter.trans back
  have ran := path.runFrom
    (show markAndReturn.transition (1 : Fin 2) 4 = .halt true from rfl)
    (show 1 + input.length + 1 ≤ input.length + 2 by omega)
  have bitZero : bit false = 1 := rfl
  simpa [tally, inputBridge, List.map_replicate, bitZero] using ran

private def closeAddress : AlphabetMachine 7 where
  states := 2
  start := 0
  transition q _ := match q.val with
    | 0 => .step 1 3 .right
    | _ => .halt true

private def buildAddress : AlphabetMachine 7 :=
  (markAndReturn.link reverseField (fun _ => some reverseField.start)).link closeAddress
    (fun _ => some closeAddress.start)

private def buildAddressFuel (width inputLength : Nat) : Nat :=
  (inputLength + 2) + reverseFuel (inputLength + 1) width + 2

private theorem run_build_address (width : Nat) (input : Word) :
    buildAddress.runFrom (buildAddressFuel width input.length) buildAddress.start
      (copiedInputTape width input) = some (true, addressInputTape width input) := by
  have valid (a : C) (mem : a ∈ inputBridge input) : a ≠ 0 ∧ a ≠ 7 := by
    rcases List.mem_append.mp mem with h | h
    · exact bit_forward input.reverse a h
    · obtain rfl := List.mem_singleton.mp h
      decide
  have copy := run_reverseField 3 (widthSourceLeft input) (inputBridge input)
    (List.replicate width false) (Or.inl rfl) valid
  rw [List.length_replicate, show (inputBridge input).length = input.length + 1 by simp [inputBridge]] at copy
  have last : closeAddress.runFrom 2 closeAddress.start (addressCopyEnd width input) =
      some (true, addressInputTape width input) := rfl
  exact (markAndReturn.link reverseField (fun _ => some reverseField.start)).link_continue
    closeAddress (fun _ => some closeAddress.start)
    (markAndReturn.link_continue reverseField (fun _ => some reverseField.start)
      (mark_and_return_run width input) rfl copy) rfl last

def prepareAddress (degree : Nat) : AlphabetMachine 7 :=
  (prepareInput degree).link buildAddress (fun _ => some buildAddress.start)

theorem prepare_address_polynomial (degree : Nat) :
    ∃ timeDegree, ∀ input : Word, ∃ padding,
      (prepareAddress degree).runFrom (Complexity.poly timeDegree input.length) (prepareAddress degree).start
        (AlphabetTape.binaryInput 5 input) =
      some (true, (addressInputTape (Complexity.poly degree input.length) input).pad 0 padding) := by
  have polynomial : Complexity.HasPolyBound
      (fun n => prepareInputFuel degree n + buildAddressFuel (Complexity.poly degree n) n) := by
    unfold buildAddressFuel reverseFuel
    repeat first
      | apply prepareInputFuel_polynomial
      | exact Complexity.HasPolyBound.argument
      | apply Complexity.HasPolyBound.const
      | apply Complexity.HasPolyBound.add
      | apply Complexity.HasPolyBound.mul
      | exact ⟨degree, fun _ => Nat.le_refl _⟩
  obtain ⟨timeDegree, bound⟩ := polynomial
  refine ⟨timeDegree, fun input => ?_⟩
  obtain ⟨p, ran⟩ := prepare_input_run degree input
  obtain ⟨padding, addressed⟩ := buildAddress.runFrom_pad_right p
    (run_build_address (Complexity.poly degree input.length) input)
  have joined := (prepareInput degree).link_continue buildAddress (fun _ => some buildAddress.start)
    ran rfl addressed
  exact ⟨padding, (prepareAddress degree).runFrom_le joined (bound input.length)⟩

end FO2PO.Decoding.GuardedWord.FormulaInputReverse
