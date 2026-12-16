import FO2PO.GuardedTableauMultiplyFuel
import FO2PO.AlphabetComplexity

/-! The guarded-formula generator starts by computing the address width
as a unary count. Its input is an ordinary binary word on the tape.
The framed tableau proofs supply the execution and cost estimates. -/
namespace FO2PO.Decoding.GuardedWord.FormulaWidth

open FO2PO.Statements
open FO2PO.Guarded.Alternation
open TableauFrame TableauMachine TableauRegisterTape

/-- The input and the pre-existing fixed registers remain on the tape.
The final work count is the address width used by the formula generator. -/
def widthTape (degree : Nat) (input : Word) : AlphabetTape 4 :=
  atWorkRegister (baseFrame 0 input) [false] (workCount 0 0 (Complexity.poly degree input.length) [])

def prepareWidth (degree : Nat) : AlphabetMachine 4 :=
  let writer := polynomialFuelWriter multiplyFuel degree
  baseAllocator.link writer (fun _ => some writer.start)

def prepareWidthFuel (degree inputLength : Nat) : Nat :=
  baseAllocatorFuel inputLength +
    (unitFuelCost inputLength + inputLengthCountFuel 3 inputLength +
      (1 + degree * multiplyFuelBudget 3 inputLength (Complexity.poly degree inputLength)))

private theorem repeat_width_run (rounds width : Nat) (input : Word) (count limit : Nat)
    (bound : count * (input.length + 2) ^ rounds ≤ limit)
    (space : 2 * limit + input.length + 20 ≤ 2 ^ width) :
    ∃ fuel answer, fuel ≤ 1 + rounds * multiplyFuelBudget 3 input.length limit ∧
      (repeatMultiply multiplyFuel rounds).runFrom fuel (repeatMultiply multiplyFuel rounds).start
        (fuelTapeAt width input count) =
        some (answer, fuelTapeAt width input (count * (input.length + 2) ^ rounds)) := by
  induction rounds with
  | zero =>
    exact ⟨1, true, by simp, by simp only [repeatMultiply, AlphabetMachine.runFrom, Nat.pow_zero, Nat.mul_one]⟩
  | succ prev ih =>
    let mid := count * (input.length + 2) ^ prev
    let next := mid * (input.length + 2)
    have nextCount : count * (input.length + 2) ^ (prev + 1) = next := by
      unfold next mid
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [nextCount] at bound
    have below : mid ≤ next := Nat.le_mul_of_pos_right _ (by omega)
    obtain ⟨first, answer, firstBound, before⟩ := ih (Nat.le_trans below bound)
    obtain ⟨last, lastBound, after⟩ := multiply_fuel_bounded width input mid limit bound (by omega)
    have joined := (repeatMultiply multiplyFuel prev).link_continue multiplyFuel (fun _ => some multiplyFuel.start)
      before rfl after
    refine ⟨first + last, true, ?_, ?_⟩
    · rw [Nat.succ_mul]
      omega
    · rw [nextCount]
      exact joined

private theorem multiplication_space (degree n : Nat) (positive : 0 < degree) :
    2 * Complexity.poly degree n + n + 20 ≤ 2 ^ Complexity.poly (degree + 3) n := by
  let p := Complexity.poly degree n
  have pTwo : 2 ≤ p := by
    change 2 ≤ (n + 2) ^ degree
    calc
      2 ≤ (n + 2) ^ 1 := by simp
      _ ≤ (n + 2) ^ degree := Nat.pow_le_pow_right (by omega) positive
  have bound : p + 2 ≤ 2 ^ p := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    rw [hr, Nat.pow_succ]
    have lower : r < 2 ^ r := Nat.lt_two_pow_self
    omega
  have room := counted_capacity degree n
  change 3 * 2 ^ p + n + 13 ≤ 2 ^ Complexity.poly (degree + 3) n at room
  change 2 * p + n + 20 ≤ 2 ^ Complexity.poly (degree + 3) n
  omega

private theorem write_width_run (degree : Nat) (input : Word) :
    let writer := polynomialFuelWriter multiplyFuel degree
    ∃ fuel answer, fuel ≤ unitFuelCost input.length + inputLengthCountFuel 3 input.length +
          (1 + degree * multiplyFuelBudget 3 input.length (Complexity.poly degree input.length)) ∧
      writer.runFrom fuel writer.start (baseFrame (Complexity.poly (degree + 3) input.length) input).atAddress =
        some (answer, polynomialFuelTape degree input) := by
  cases degree with
  | zero =>
    have space := input_count_capacity 0 input.length
    obtain ⟨fuel, bound, ran⟩ := unit_fuel_at_bounded (Complexity.poly (0 + 3) input.length) input (by omega)
    refine ⟨fuel, true, by omega, ?_⟩
    simpa only [polynomialFuelWriter, polynomialFuelTape, Complexity.poly, Nat.pow_zero] using ran
  | succ rounds =>
    let n := input.length
    let degree := rounds + 1
    let width := Complexity.poly (degree + 3) n
    let count := Complexity.poly degree n
    have product : (n + 2) * (n + 2) ^ rounds = count := by
      change (n + 2) * (n + 2) ^ rounds = (n + 2) ^ (rounds + 1)
      rw [Nat.pow_succ, Nat.mul_comm]
    obtain ⟨first, firstBound, firstRun⟩ := input_length_fuel_at_bounded width input (input_count_capacity degree n)
    have enough : (input.length + 2) * (input.length + 2) ^ rounds ≤ count := Nat.le_of_eq product
    obtain ⟨last, answer, lastBound, lastRun⟩ := repeat_width_run rounds width input (n + 2) count enough
      (multiplication_space degree n (Nat.zero_lt_succ rounds))
    rw [product] at lastRun
    let tail := repeatMultiply multiplyFuel rounds
    have joined := inputLengthCount.link_continue tail (fun _ => some tail.start) firstRun rfl lastRun
    refine ⟨first + last, answer, ?_, joined⟩
    change first + last ≤ unitFuelCost n + inputLengthCountFuel 3 n +
      (1 + (rounds + 1) * multiplyFuelBudget 3 n count)
    rw [Nat.succ_mul]
    change first ≤ inputLengthCountFuel 3 n at firstBound
    change last ≤ 1 + rounds * multiplyFuelBudget 3 n count at lastBound
    omega

private theorem rawTape_is_padded (width : Nat) (input : Word) :
    ∃ padding, rawTape width input = (AlphabetTape.binaryInput 2 input).pad 0 padding := by
  cases input with
  | nil =>
    have positive : 0 < 2 ^ width := Nat.two_pow_pos width
    refine ⟨2 ^ width - 1, ?_⟩
    change AlphabetTape.pointRight [] (List.replicate (2 ^ width - 0) 0) = _
    rw [Nat.sub_zero]
    have length : 2 ^ width - 1 + 1 = 2 ^ width := by omega
    calc
      _ = AlphabetTape.pointRight [] (List.replicate (2 ^ width - 1 + 1) 0) := by rw [length]
      _ = _ := rfl
  | cons b rest =>
    exact ⟨2 ^ width - (b :: rest).length, rfl⟩

private theorem result_is_padded (degree : Nat) (input : Word) :
    ∃ pad, polynomialFuelTape degree input = (widthTape degree input).pad 0 pad := by
  let width := Complexity.poly (degree + 3) input.length
  let count := Complexity.poly degree input.length
  let pad := 2 ^ width - (count + input.length + 16)
  refine ⟨pad, ?_⟩
  unfold polynomialFuelTape fuelTapeAt widthTape atWorkRegister
  change layout (beforeWorkRegister (baseFrame width input)) [false] (workCount 0 0 count (List.replicate pad 0)) =
    (layout (beforeWorkRegister (baseFrame 0 input)) [false] (workCount 0 0 count [])).pad 0 pad
  rw [show beforeWorkRegister (baseFrame width input) = beforeWorkRegister (baseFrame 0 input) from rfl,
    count_append]
  simp only [layout, AlphabetTape.pad, AlphabetTape.pointRight, AlphabetTape.readSide, cells,
    List.map_cons, List.map_nil, List.replicate_zero, List.append_nil, List.nil_append, List.cons_append]

/-- The actual tape and the canonical width frame agree after extending
their right edges by blank cells. -/
theorem prepare_width_paddings (degree : Nat) (input : Word) :
    ∃ answer out actualPadding canonicalPadding,
      (prepareWidth degree).runFrom (prepareWidthFuel degree input.length) (prepareWidth degree).start
        (AlphabetTape.binaryInput 2 input) = some (answer, out) ∧
      out.pad 0 actualPadding = (widthTape degree input).pad 0 canonicalPadding := by
  let width := Complexity.poly (degree + 3) input.length
  let writer := polynomialFuelWriter multiplyFuel degree
  have room := input_count_capacity degree input.length
  change 2 * input.length + 18 ≤ 2 ^ width at room
  obtain ⟨setup, setupBound, layout⟩ := run_baseAllocator_bounded width input (by omega)
  obtain ⟨work, answer, workBound, wrote⟩ := write_width_run degree input
  have padded : (prepareWidth degree).runFrom (prepareWidthFuel degree input.length) (prepareWidth degree).start
      (rawTape width input) = some (answer, polynomialFuelTape degree input) :=
    (prepareWidth degree).runFrom_le (baseAllocator.link_continue writer (fun _ => some writer.start) layout rfl wrote)
      (by exact Nat.add_le_add setupBound workBound)
  obtain ⟨padding, raw⟩ := rawTape_is_padded width input
  rw [raw] at padded
  obtain ⟨out, rest, ran, relation⟩ := (prepareWidth degree).runFrom_unpad_right padding padded
  obtain ⟨pad, canonical⟩ := result_is_padded degree input
  exact ⟨answer, out, rest, pad, ran, relation.symm.trans canonical⟩

theorem prepare_width_run (degree : Nat) (input : Word) :
    ∃ answer out, (prepareWidth degree).runFrom (prepareWidthFuel degree input.length) (prepareWidth degree).start
        (AlphabetTape.binaryInput 2 input) = some (answer, out) ∧
      out.encoded.SameContents (widthTape degree input).encoded := by
  obtain ⟨answer, out, actualPadding, canonicalPadding, ran, same⟩ :=
    prepare_width_paddings degree input
  refine ⟨answer, out, ran, (AlphabetTape.encoded_pad out 0 actualPadding).symm.trans ?_⟩
  rw [same]
  exact AlphabetTape.encoded_pad (widthTape degree input) 0 canonicalPadding

theorem prepareWidthFuel_polynomial (degree : Nat) : Complexity.HasPolyBound (prepareWidthFuel degree) := by
  unfold prepareWidthFuel baseAllocatorFuel unitFuelCost inputLengthCountFuel inputCountSetupFuel
    multiplyFuelBudget fromWorkRegisterFuel countScanFuel tallyCopyFuel Complexity.poly
  repeat first
  | exact Complexity.HasPolyBound.argument
  | apply Complexity.HasPolyBound.const
  | apply Complexity.HasPolyBound.add
  | apply Complexity.HasPolyBound.mul
  | apply Complexity.HasPolyBound.pow

theorem prepare_width_polynomial (degree : Nat) :
    ∃ budget, ∀ input : Word, ∃ answer out,
      (prepareWidth degree).runFrom (Complexity.poly budget input.length) (prepareWidth degree).start
        (AlphabetTape.binaryInput 2 input) = some (answer, out) ∧
      out.encoded.SameContents (widthTape degree input).encoded := by
  obtain ⟨budget, time⟩ := prepareWidthFuel_polynomial degree
  refine ⟨budget, fun input => ?_⟩
  obtain ⟨answer, out, ran, contents⟩ := prepare_width_run degree input
  exact ⟨answer, out, (prepareWidth degree).runFrom_le ran (time input.length), contents⟩

/-- The same preprocessing stage in the three-symbol model of the
complexity statements. Its result is a work tape for the formula writer. -/
theorem prepare_width_binary (degree : Nat) :
    ∃ budget, ∀ input : Word, ∃ answer out,
      (prepareWidth degree).fromBinary.run (Complexity.poly budget input.length) input = some (answer, out) ∧
      out.SameContents (widthTape degree input).encoded := by
  have packerBound : Complexity.HasPolyBound (AlphabetMachine.packer 2).time :=
    ⟨_, (AlphabetMachine.packer 2).time_le_poly⟩
  have bound := packerBound.add ((prepareWidthFuel_polynomial degree).mul
    (Complexity.HasPolyBound.const (AlphabetMachine.instructionBound 4)))
  obtain ⟨budget, time⟩ := bound
  refine ⟨budget, fun input => ?_⟩
  obtain ⟨answer, out, ran, contents⟩ := prepare_width_run degree input
  obtain ⟨result, binary, same⟩ := (prepareWidth degree).fromBinary_run ran
  exact ⟨answer, result, (prepareWidth degree).fromBinary.run_mono (time input.length) binary,
    same.trans contents⟩

end FO2PO.Decoding.GuardedWord.FormulaWidth
