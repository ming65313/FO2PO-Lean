import FO2PO.GuardedTableauCountedLayout
import FO2PO.GuardedTableauPowerCount

/-! Reduce writing the exponential work count to writing a polynomial
unary count. The two scans following the writer perform the exponential
expansion and return to the address register. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open TableauFrame

def fuelTapeAt (width : Nat) (input : Word) (count : Nat) : AlphabetTape 4 :=
  atWorkRegister (baseFrame width input) [false]
    (workCount 0 0 count (List.replicate (2 ^ width - (count + input.length + 16)) 0))

def polynomialFuelTape (degree : Nat) (input : Word) : AlphabetTape 4 :=
  fuelTapeAt (Complexity.poly (degree + 3) input.length) input (Complexity.poly degree input.length)

theorem polynomial_fuel_span (degree : Nat) (input : Word) :
    Subroutine.span (polynomialFuelTape degree input) = 2 ^ Complexity.poly (degree + 3) input.length := by
  have space := counted_capacity degree input.length
  have small : Complexity.poly degree input.length < Complexity.single degree input.length := Nat.lt_two_pow_self
  simp only [polynomialFuelTape, fuelTapeAt, atWorkRegister, InputLookup.span_layout, before_work_length, baseFrame,
    emptyRegister_length, List.length_nil, List.length_cons, workCount, List.length_replicate, List.length_append]
  omega

def WritesPolynomialFuel (degree : Nat) (writer : AlphabetMachine 4) : Prop :=
  ∀ input : Word, ∃ fuel answer,
    writer.runFrom fuel writer.start (baseFrame (Complexity.poly (degree + 3) input.length) input).atAddress =
      some (answer, polynomialFuelTape degree input)

def expandPolynomialFuel : AlphabetMachine 4 :=
  powerCount.link fromWorkRegister (fun _ => some fromWorkRegister.start)

theorem expands_polynomial_fuel (degree : Nat) (input : Word) :
    ∃ fuel, expandPolynomialFuel.runFrom fuel expandPolynomialFuel.start (polynomialFuelTape degree input) =
      some (true, (countedFrame degree input).atAddress) := by
  let n := input.length
  let p := Complexity.poly degree n
  let e := Complexity.single degree n
  let width := Complexity.poly (degree + 3) n
  let base := baseFrame width input
  let prefixCells := beforeWorkRegister base
  let padding := List.replicate (2 ^ width - (e + p + n + 15)) (0 : Cell 4)
  have big := counted_capacity degree n
  have bound : p < e := Nat.lt_two_pow_self (n := p)
  have room : e + p + n + 15 ≤ 2 ^ width := by
    change 3 * e + n + 13 ≤ 2 ^ width at big
    omega
  have padIn : e - 1 + (2 ^ width - (e + p + n + 15)) = 2 ^ width - (p + n + 16) := by omega
  have padOut : p + 2 + (2 ^ width - (e + p + n + 15)) = 2 ^ width - (e + n + 13) := by omega
  obtain ⟨firstFuel, first⟩ := power_count_run prefixCells padding 1 0 p
  let expanded := atWorkRegister base (List.replicate e false) (List.replicate (2 ^ width - (e + n + 13)) 0)
  have expansion : powerCount.runFrom firstFuel powerCount.start (polynomialFuelTape degree input) =
      some (false, expanded) := by
    change powerCount.runFrom firstFuel powerCount.start
        (atWorkRegister base [false] (workCount 0 0 p (List.replicate (2 ^ width - (p + n + 16)) 0))) =
      some (false, expanded)
    have power : 2 ^ p = e := rfl
    simpa only [expanded, atWorkRegister, prefixCells, padding, Nat.one_mul, Nat.zero_add,
      List.replicate_append_replicate, power, padIn, padOut,
      show List.replicate 1 false = [false] from rfl] using first
  obtain ⟨lastFuel, moved⟩ := run_fromWorkRegister base (List.replicate e false)
    (List.replicate (2 ^ width - (e + n + 13)) 0)
  have finish : fromWorkRegister.runFrom lastFuel fromWorkRegister.start expanded =
      some (true, (countedFrame degree input).atAddress) := by
    have ones : cells (List.replicate e false) = List.replicate e (1 : Cell 4) := by
      simp only [cells, List.map_replicate]
      rfl
    simpa only [expanded, countedFrame, workCount, List.replicate_zero, List.nil_append, ones] using moved
  exact ⟨firstFuel + lastFuel, powerCount.link_continue fromWorkRegister
    (fun _ => some fromWorkRegister.start) expansion rfl finish⟩

def countWriterOfFuel (writer : AlphabetMachine 4) : AlphabetMachine 4 :=
  writer.link expandPolynomialFuel (fun _ => some expandPolynomialFuel.start)

theorem writes_count_of_polynomial_fuel (degree : Nat) (writer : AlphabetMachine 4)
    (writes : WritesPolynomialFuel degree writer) : WritesWorkCount degree (countWriterOfFuel writer) := by
  intro input
  obtain ⟨first, answer, staged⟩ := writes input
  obtain ⟨last, expanded⟩ := expands_polynomial_fuel degree input
  exact ⟨first + last, true, writer.link_continue expandPolynomialFuel (fun _ => some expandPolynomialFuel.start)
    staged rfl expanded⟩

end FO2PO.Guarded.Alternation.TableauMachine
