import FO2PO.GuardedTableauInputCount

/-! Assemble the polynomial count from the input-length counter and a
single reusable multiplication on the fuel tape. The constant case
writes its unit count directly. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open TableauFrame
open TableauTapeInsert (insertMany insertMany_run)

private def unitCounts : List (Cell 4) := [3, 1, 4, 3, 1, 4]

private def enterOutput : AlphabetMachine 4 where
  states := 2
  start := 0
  transition q a := if q.val = 0 then .step 1 a .right else .halt true

private def placeUnitBlock :=
  (scanInputBoundaries 4).link (insertMany unitCounts) (fun _ => some (insertMany unitCounts).start)

def unitFuelWriter : AlphabetMachine 4 := placeUnitBlock.link enterOutput (fun _ => some enterOutput.start)

def unitFuelCost (inputLength : Nat) : Nat := inputLength + 99

theorem unit_fuel_at_bounded (width : Nat) (input : Word) (enough : input.length + 17 ≤ 2 ^ width) :
    ∃ fuel, fuel ≤ unitFuelCost input.length ∧
      unitFuelWriter.runFrom fuel unitFuelWriter.start (baseFrame width input).atAddress =
      some (true, fuelTapeAt width input 1) := by
  let f := baseFrame width input
  let padding := List.replicate (2 ^ width - (input.length + 17)) (0 : Cell 4)
  let left := scannedInputLeft f 4
  have blanks : 2 ^ width - (input.length + 11) =
      unitCounts.length + (2 ^ width - (input.length + 17)) := by
    change 2 ^ width - (input.length + 11) = 6 + (2 ^ width - (input.length + 17))
    omega
  have scanned := run_scanInputBoundaries f 4
  have positioned : (scanInputBoundaries 4).runFrom (f.address.length + f.input.length + 3)
      (scanInputBoundaries 4).start f.atAddress =
      some (true, AlphabetTape.pointRight left (List.replicate unitCounts.length 0 ++ padding)) := by
    simpa only [left, f, baseFrame, padding, List.replicate_append_replicate, blanks] using scanned
  have nonblank (a : Cell 4) (mem : a ∈ unitCounts) : a ≠ 0 := by
    rintro rfl
    exact (by decide : (0 : Cell 4) ∉ unitCounts) mem
  obtain ⟨steps, bound, written⟩ := TableauTapeInsert.insertMany_run_bounded unitCounts [] left padding nonblank (by simp)
  simp only [List.nil_append, List.append_nil] at written
  have block := (scanInputBoundaries 4).link_continue (insertMany unitCounts)
    (fun _ => some (insertMany unitCounts).start) positioned rfl written
  have entered : enterOutput.runFrom 2 enterOutput.start (AlphabetTape.pointRight left (unitCounts ++ padding)) =
      some (true, fuelTapeAt width input 1) := by
    have step : enterOutput.transition enterOutput.start 3 = .step (1 : Fin 2) 3 .right := rfl
    have destination : (AlphabetTape.pointRight left (unitCounts ++ padding)).move 3 .right =
        fuelTapeAt width input 1 := by
      unfold fuelTapeAt
      rw [show 1 + input.length + 16 = input.length + 17 by omega]
      rfl
    rw [← destination]
    exact (AlphabetMachine.Steps.one (M := enterOutput)
      (t := AlphabetTape.pointRight left (unitCounts ++ padding)) step).runFrom
      (show enterOutput.transition (1 : Fin 2) _ = .halt true from rfl) (Nat.le_refl _)
  refine ⟨_, ?_, placeUnitBlock.link_continue enterOutput (fun _ => some enterOutput.start) block rfl entered⟩
  have cost : TableauTapeInsert.insertManyFuel unitCounts.length 0 = 91 := by decide
  rw [List.length_nil, cost] at bound
  have address : f.address.length = 3 := rfl
  have length : f.input.length = input.length := rfl
  rw [address, length]
  unfold unitFuelCost
  omega

theorem unit_fuel_at (width : Nat) (input : Word) (enough : input.length + 17 ≤ 2 ^ width) :
    ∃ fuel, unitFuelWriter.runFrom fuel unitFuelWriter.start (baseFrame width input).atAddress =
      some (true, fuelTapeAt width input 1) := by
  obtain ⟨fuel, _, ran⟩ := unit_fuel_at_bounded width input enough
  exact ⟨fuel, ran⟩

theorem writes_polynomial_fuel_zero : WritesPolynomialFuel 0 unitFuelWriter := by
  intro input
  have fits := input_count_capacity 0 input.length
  obtain ⟨steps, ran⟩ := unit_fuel_at (Complexity.poly (0 + 3) input.length) input (by omega)
  exact ⟨steps, true, by simpa only [polynomialFuelTape, Complexity.poly, Nat.pow_zero] using ran⟩

/-- The space allowance includes the source count and an additional
copy of the product during construction. -/
def MultipliesFuel (multiplier : AlphabetMachine 4) : Prop :=
  ∀ width (input : Word) count,
    2 ≤ count →
    2 * (count * (input.length + 2)) + input.length + 20 ≤ 2 ^ width →
      ∃ fuel answer, multiplier.runFrom fuel multiplier.start (fuelTapeAt width input count) =
        some (answer, fuelTapeAt width input (count * (input.length + 2)))

def repeatMultiply (multiplier : AlphabetMachine 4) : Nat → AlphabetMachine 4
  | 0 => ⟨1, 0, fun _ _ => .halt true⟩
  | rounds + 1 => (repeatMultiply multiplier rounds).link multiplier (fun _ => some multiplier.start)

private theorem run_repeatMultiply (multiplier : AlphabetMachine 4) (multiplies : MultipliesFuel multiplier)
    (rounds width : Nat) (input : Word) (count : Nat) (positive : 2 ≤ count)
    (fits : 2 * (count * (input.length + 2) ^ rounds) + input.length + 20 ≤ 2 ^ width) :
    ∃ fuel answer, (repeatMultiply multiplier rounds).runFrom fuel (repeatMultiply multiplier rounds).start
      (fuelTapeAt width input count) = some (answer, fuelTapeAt width input (count * (input.length + 2) ^ rounds)) := by
  induction rounds with
  | zero =>
    refine ⟨1, true, ?_⟩
    simp only [repeatMultiply, AlphabetMachine.runFrom, Nat.pow_zero, Nat.mul_one]
  | succ r ih =>
    let factor := input.length + 2
    let mid := count * factor ^ r
    have next : count * factor ^ (r + 1) = mid * factor := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    change 2 * (count * factor ^ (r + 1)) + input.length + 20 ≤ 2 ^ width at fits
    rw [next] at fits
    have leMid : count ≤ mid := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by unfold factor; omega))
    have below : mid ≤ mid * factor := Nat.le_mul_of_pos_right _ (by unfold factor; omega)
    obtain ⟨preFuel, preBit, pre⟩ := ih (by change 2 * mid + input.length + 20 ≤ 2 ^ width; omega)
    obtain ⟨postFuel, postBit, post⟩ := multiplies width input mid (by omega) fits
    change ∃ fuel answer, (repeatMultiply multiplier (r + 1)).runFrom fuel
      (repeatMultiply multiplier (r + 1)).start (fuelTapeAt width input count) =
      some (answer, fuelTapeAt width input (count * factor ^ (r + 1)))
    rw [next]
    exact ⟨preFuel + postFuel, postBit, (repeatMultiply multiplier r).link_continue multiplier
      (fun _ => some multiplier.start) pre rfl post⟩

def polynomialFuelWriter (multiplier : AlphabetMachine 4) : Nat → AlphabetMachine 4
  | 0 => unitFuelWriter
  | rounds + 1 =>
    let tail := repeatMultiply multiplier rounds
    inputLengthCount.link tail (fun _ => some tail.start)

theorem polynomial_fuel_of_multiplier (multiplier : AlphabetMachine 4) (multiplies : MultipliesFuel multiplier)
    (degree : Nat) : WritesPolynomialFuel degree (polynomialFuelWriter multiplier degree) := by
  cases degree with
  | zero => exact writes_polynomial_fuel_zero
  | succ rounds =>
    intro input
    let n := input.length
    let degree := rounds + 1
    let p := Complexity.poly degree n
    let e := Complexity.single degree n
    let width := Complexity.poly (degree + 3) n
    have space := counted_capacity degree n
    change 3 * e + n + 13 ≤ 2 ^ width at space
    have atLeast : 2 ≤ p := by
      change 2 ≤ (n + 2) ^ (rounds + 1)
      rw [Nat.pow_succ]
      have positive : 0 < (n + 2) ^ rounds := Nat.pow_pos (by omega)
      calc
        2 ≤ n + 2 := by omega
        _ ≤ (n + 2) ^ rounds * (n + 2) := Nat.le_mul_of_pos_left _ positive
    have eBound : p + 2 ≤ e := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
      change p + 2 ≤ 2 ^ p
      rw [hr, Nat.pow_succ]
      have lower : r < 2 ^ r := Nat.lt_two_pow_self
      omega
    have plenty : 2 * p + n + 20 ≤ 2 ^ width := by omega
    have product : (n + 2) * (n + 2) ^ rounds = p := by
      change (n + 2) * (n + 2) ^ rounds = (n + 2) ^ (rounds + 1)
      rw [Nat.pow_succ, Nat.mul_comm]
    obtain ⟨firstFuel, first⟩ := input_length_fuel_at width input (input_count_capacity degree n)
    obtain ⟨countFuel, answer, made⟩ := run_repeatMultiply multiplier multiplies rounds width input (n + 2)
      (by omega) (by rw [product]; exact plenty)
    rw [product] at made
    let tail := repeatMultiply multiplier rounds
    exact ⟨firstFuel + countFuel, answer, inputLengthCount.link_continue tail (fun _ => some tail.start)
      first rfl made⟩

end FO2PO.Guarded.Alternation.TableauMachine
