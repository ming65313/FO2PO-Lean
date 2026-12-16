import FO2PO.GuardedTableauPolynomialFuel

/-! Prepare input-length counting. The input's delimiters become blanks
while counting, so both spare nonblank symbols can mark input bits.
The work area begins with a unit output count and a count of two. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open TableauFrame
open TableauTapeInsert (insertMany insertMany_run)

def scanInputBoundaries (marker : Cell 4) : AlphabetMachine 4 where
  states := 3
  start := 0
  transition q a := match q.val with
    | 0 => if a = 4 then .step 1 marker .right else .step 0 a .right
    | 1 => if a = 4 then .step 2 marker .right else .step 1 a .right
    | _ => .halt true

def scannedInputLeft (f : Frame) (marker : Cell 4) : List (Cell 4) :=
  marker :: (cells f.input.reverse ++ marker :: (cells f.address.reverse ++ 3 ::
    (4 :: cells f.time.reverse ++ 3 :: f.left)))

def maskedLeft (f : Frame) : List (Cell 4) := scannedInputLeft f 0
private def maskInputBoundaries : AlphabetMachine 4 := scanInputBoundaries 0

theorem run_scanInputBoundaries (f : Frame) (marker : Cell 4) :
    let scan := scanInputBoundaries marker
    scan.runFrom (f.address.length + f.input.length + 3) scan.start f.atAddress =
      some (true, AlphabetTape.pointRight (scannedInputLeft f marker) f.right) := by
  let machine := scanInputBoundaries marker
  let left := 4 :: cells f.time.reverse ++ 3 :: f.left
  let scannedAddress := cells f.address.reverse ++ 3 :: left
  let scannedInput := cells f.input.reverse ++ marker :: scannedAddress
  let inputCells := cells f.input ++ 4 :: f.right
  have addr := machine.sweepRight machine.start id (cells f.address) (3 :: left)
    (4 :: inputCells) (by
      intro a mem
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
      cases b <;> rfl)
  have first : machine.Steps f.address.length machine.start f.atAddress
      machine.start (AlphabetTape.pointRight scannedAddress (4 :: inputCells)) := by
    simpa only [Frame.atAddress, InputLookup.tape, layout, inputTail, cells, left, scannedAddress, inputCells,
      List.replicate_zero, List.nil_append, List.length_map, List.map_reverse, List.map_id_fun, id_eq] using addr
  have atInput : machine.transition machine.start 4 = .step (1 : Fin 3) marker .right := rfl
  have markLeft := AlphabetMachine.Steps.one (M := machine)
    (t := AlphabetTape.pointRight scannedAddress (4 :: inputCells)) atInput
  have readInput := machine.sweepRight (1 : Fin 3) id (cells f.input) (marker :: scannedAddress)
    (4 :: f.right) (by
      intro a mem
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
      cases b <;> rfl)
  have read : machine.Steps f.input.length (1 : Fin 3)
      (AlphabetTape.pointRight (marker :: scannedAddress) inputCells) (1 : Fin 3)
      (AlphabetTape.pointRight scannedInput (4 :: f.right)) := by
    simpa only [inputCells, scannedInput, cells, List.length_map, List.map_reverse, List.map_id_fun, id_eq] using readInput
  have markRight := AlphabetMachine.Steps.one (M := machine)
    (t := AlphabetTape.pointRight scannedInput (4 :: f.right))
    (show machine.transition (1 : Fin 3) 4 = .step (2 : Fin 3) marker .right from rfl)
  exact (((first.trans markLeft).trans read).trans markRight).runFrom
    (show machine.transition (2 : Fin 3) _ = .halt true from rfl) (by omega)

theorem run_maskInputBoundaries (f : Frame) :
    maskInputBoundaries.runFrom (f.address.length + f.input.length + 3) maskInputBoundaries.start f.atAddress =
      some (true, AlphabetTape.pointRight (maskedLeft f) f.right) :=
  run_scanInputBoundaries f 0

def initialCounts : List (Cell 4) := [3, 1, 4, 3, 1, 1, 4]

def setupInputCount : AlphabetMachine 4 :=
  maskInputBoundaries.link (insertMany initialCounts) (fun _ => some (insertMany initialCounts).start)

def inputCountSetupFuel (addressLength inputLength : Nat) : Nat := addressLength + inputLength + 123

theorem run_setupInputCount_bounded (f : Frame) (padding : List (Cell 4))
    (space : f.right = List.replicate initialCounts.length 0 ++ padding) :
    ∃ fuel, fuel ≤ inputCountSetupFuel f.address.length f.input.length ∧
      setupInputCount.runFrom fuel setupInputCount.start f.atAddress =
        some (true, AlphabetTape.pointRight (maskedLeft f) (initialCounts ++ padding)) := by
  have masked := run_maskInputBoundaries f
  rw [space] at masked
  have nonblank (a : Cell 4) (mem : a ∈ initialCounts) : a ≠ 0 := by
    rintro rfl
    exact (by decide : (0 : Cell 4) ∉ initialCounts) mem
  obtain ⟨fuel, bound, written⟩ := TableauTapeInsert.insertMany_run_bounded initialCounts [] (maskedLeft f) padding nonblank (by simp)
  simp only [List.nil_append, List.append_nil] at written
  refine ⟨_, ?_, maskInputBoundaries.link_continue (insertMany initialCounts)
    (fun _ => some (insertMany initialCounts).start) masked rfl written⟩
  have count : TableauTapeInsert.insertManyFuel initialCounts.length 0 = 120 := by decide
  rw [List.length_nil, count] at bound
  unfold inputCountSetupFuel
  omega

theorem run_setupInputCount (f : Frame) (padding : List (Cell 4))
    (space : f.right = List.replicate initialCounts.length 0 ++ padding) :
    ∃ fuel, setupInputCount.runFrom fuel setupInputCount.start f.atAddress =
      some (true, AlphabetTape.pointRight (maskedLeft f) (initialCounts ++ padding)) := by
  obtain ⟨fuel, _, ran⟩ := run_setupInputCount_bounded f padding space
  exact ⟨fuel, ran⟩

theorem setup_base_input_count (degree : Nat) (input : Word) :
    let width := Complexity.poly (degree + 3) input.length
    let f := baseFrame width input
    ∃ fuel, setupInputCount.runFrom fuel setupInputCount.start f.atAddress =
      some (true, AlphabetTape.pointRight (maskedLeft f)
        (initialCounts ++ List.replicate (2 ^ width - (input.length + 18)) 0)) := by
  let width := Complexity.poly (degree + 3) input.length
  have capacity := counted_capacity degree input.length
  have base : 2 ≤ Complexity.single degree input.length := by
    have positive : 0 < Complexity.poly degree input.length := Nat.pow_pos (by omega)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) positive
  have room : input.length + 18 ≤ 2 ^ width := by
    change 3 * Complexity.single degree input.length + input.length + 13 ≤ 2 ^ width at capacity
    omega
  have blanks : 2 ^ width - (input.length + 11) = 7 + (2 ^ width - (input.length + 18)) := by omega
  apply run_setupInputCount
  change List.replicate (2 ^ width - (input.length + 11)) (0 : Cell 4) = _
  rw [List.replicate_append_replicate]
  rw [blanks]
  rfl

end FO2PO.Guarded.Alternation.TableauMachine
