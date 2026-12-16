import FO2PO.GuardedTableauPolynomialCount
import FO2PO.GuardedTableauCopyCount

/-! Multiply a unary work count by the input length plus two. Keep the
source while scanning the input, then erase it once the product is complete. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open TableauFrame
open TableauTapeInsert (insertMany insertMany_run)

private abbrev C := Cell 4
private abbrev R := @AlphabetTape.pointRight 4
private abbrev L := @AlphabetTape.pointLeft 4

private def tallyTail (count dest : Nat) (padding : List C) : List C :=
  3 :: (List.replicate dest 1 ++ 4 :: workCount 0 0 count padding)

private theorem tally_area (dest count : Nat) (padding : List C) :
    tallyArea dest count padding = inputCountArea (tallyTail count dest padding) := by
  change inputCountArea (3 :: (cells (List.replicate dest false) ++ 4 :: workCount 0 0 count padding)) = _
  simp only [tallyTail, cells, List.map_replicate]
  rfl

private def threeMoves (direction : Direction) : AlphabetMachine 4 where
  states := 4
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a direction
    | 1 => .step 2 a direction
    | 2 => .step 3 a direction
    | _ => .halt true

private theorem pass_unit (left right : List C) :
    (threeMoves .right).runFrom 4 (threeMoves .right).start (R left (inputCountArea right)) =
      some (true, R (4 :: 1 :: 3 :: left) right) := rfl

private theorem rewind_unit (left right : List C) (a : C) :
    (threeMoves .left).runFrom 4 (threeMoves .left).start (R (4 :: 1 :: 3 :: left) (a :: right)) =
      some (true, R left (inputCountArea (a :: right))) := rfl

private def tallyDelimiters : List C := [3, 4]

private def crossAndInsert : AlphabetMachine 4 :=
  (threeMoves .right).link (insertMany tallyDelimiters) (fun _ => some (insertMany tallyDelimiters).start)

private def makeTally : AlphabetMachine 4 :=
  crossAndInsert.link (threeMoves .left) (fun _ => some (threeMoves .left).start)

private theorem make_tally_run (left padding : List C) (count : Nat) :
    ∃ fuel, fuel ≤ 4 * count + 31 ∧ makeTally.runFrom fuel makeTally.start
      (R left (inputCountArea (workCount 0 0 count (0 :: 0 :: padding)))) =
      some (true, R left (inputCountArea (tallyTail count 0 padding))) := by
  let old := workCount 0 0 count []
  have occupied (a : C) (mem : a ∈ old) : a ≠ 0 := count_nonblank 0 count a mem
  have delimiters (a : C) (mem : a ∈ tallyDelimiters) : a ≠ 0 := by
    rintro rfl
    exact (by decide : (0 : C) ∉ tallyDelimiters) mem
  obtain ⟨fuel, insertBound, inserted⟩ := TableauTapeInsert.insertMany_run_bounded tallyDelimiters old (4 :: 1 :: 3 :: left) padding delimiters occupied
  have first := (threeMoves .right).link_continue (insertMany tallyDelimiters)
    (fun _ => some (insertMany tallyDelimiters).start)
    (pass_unit left (old ++ List.replicate tallyDelimiters.length 0 ++ padding)) rfl inserted
  have last := rewind_unit left (4 :: workCount 0 0 count padding) 3
  refine ⟨4 + fuel + 4, ?_, ?_⟩
  · have length : old.length = count + 2 := by simp [old, workCount]
    have delimitersLength : tallyDelimiters.length = 2 := rfl
    rw [delimitersLength, length] at insertBound
    unfold TableauTapeInsert.insertManyFuel at insertBound
    omega
  · have phase : crossAndInsert.runFrom (4 + fuel) crossAndInsert.start
        (R left (inputCountArea (workCount 0 0 count (0 :: 0 :: padding)))) =
        some (true, R (4 :: 1 :: 3 :: left) (3 :: 4 :: workCount 0 0 count padding)) := by
      have inTape : old ++ List.replicate tallyDelimiters.length 0 ++ padding =
          workCount 0 0 count (0 :: 0 :: padding) := by
        rw [List.append_assoc, count_append]
        rfl
      rw [inTape] at first
      rw [count_append 0 count padding]
      simpa only [crossAndInsert, AlphabetMachine.link, tallyDelimiters, old, List.cons_append, List.nil_append] using first
    exact crossAndInsert.link_continue (threeMoves .left) (fun _ => some (threeMoves .left).start)
      phase rfl last

private def copyTwice : AlphabetMachine 4 :=
  appendAtTally.link appendAtTally (fun _ => some appendAtTally.start)

private theorem copy_twice_run (left padding : List C) (count : Nat) :
    ∃ fuel, fuel ≤ tallyCopyFuel 0 count + tallyCopyFuel count count ∧ copyTwice.runFrom fuel copyTwice.start
      (R left (inputCountArea (tallyTail count 0 (List.replicate (2 * count) 0 ++ padding)))) =
      some (true, R left (inputCountArea (tallyTail count (2 * count) padding))) := by
  let spare := List.replicate count (0 : C) ++ padding
  obtain ⟨f, fBound, first⟩ := append_at_tally_run_bounded left spare 0 count
  obtain ⟨g, gBound, second⟩ := append_at_tally_run_bounded left padding count count
  rw [Nat.zero_add] at first
  have both := appendAtTally.link_continue appendAtTally (fun _ => some appendAtTally.start) first rfl second
  refine ⟨f + g, Nat.add_le_add fBound gBound, ?_⟩
  simpa only [copyTwice, AlphabetMachine.link, tally_area, spare, ← List.append_assoc,
    List.replicate_append_replicate, ← Nat.two_mul] using both

private def eraseSource : AlphabetMachine 4 where
  states := 10
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .right
    | 1 => .step 2 a .right
    | 2 => .step 3 a .right
    | 3 => if a = 4 then .step 4 a .right else .step 3 a .right
    | 4 => .step 5 0 .right
    | 5 => if a = 4 then .step 6 0 .left else .step 5 0 .right
    | 6 => if a = 4 then .step 7 a .left else .step 6 a .left
    | 7 => if a = 3 then .step 8 a .left else .step 7 a .left
    | 8 => .step 9 a .left
    | _ => .halt true

private theorem erase_source_run (left padding : List C) (dest count : Nat) :
    eraseSource.runFrom (2 * dest + 2 * count + 11) eraseSource.start (layout left [false] (tallyTail count dest padding)) =
      some (true, layout left [false] (workCount 0 0 dest (List.replicate (count + 2) 0 ++ padding))) := by
  let lead : List C := 3 :: 4 :: 1 :: 3 :: left
  let product := List.replicate dest (1 : C)
  let source := List.replicate count (1 : C)
  let erased := List.replicate (count + 2) (0 : C) ++ padding
  have enter : eraseSource.Steps 3 eraseSource.start (layout left [false] (tallyTail count dest padding))
      (3 : Fin 10) (R lead (product ++ 4 :: 3 :: (source ++ 4 :: padding))) := by
    have a : eraseSource.transition eraseSource.start 1 = .step (1 : Fin 10) 1 .right := rfl
    have b : eraseSource.transition (1 : Fin 10) 4 = .step (2 : Fin 10) 4 .right := rfl
    have c : eraseSource.transition (2 : Fin 10) 3 = .step (3 : Fin 10) 3 .right := rfl
    exact .step a (.step b (.step c (.refl _ _)))
  have scan := eraseSource.sweepRight (3 : Fin 10) id product lead (4 :: 3 :: (source ++ 4 :: padding)) (by
    intro a h
    obtain rfl := List.eq_of_mem_replicate h
    rfl)
  have across : eraseSource.Steps dest (3 : Fin 10) (R lead (product ++ 4 :: 3 :: (source ++ 4 :: padding)))
      (3 : Fin 10) (R (product ++ lead) (4 :: 3 :: (source ++ 4 :: padding))) := by
    simpa only [product, List.length_replicate, List.reverse_replicate, List.map_id_fun, id_eq] using scan
  have startErase : eraseSource.Steps 2 (3 : Fin 10) (R (product ++ lead) (4 :: 3 :: (source ++ 4 :: padding)))
      (5 : Fin 10) (R (0 :: 4 :: (product ++ lead)) (source ++ 4 :: padding)) := by
    have a : eraseSource.transition (3 : Fin 10) 4 = .step (4 : Fin 10) 4 .right := rfl
    have b : eraseSource.transition (4 : Fin 10) 3 = .step (5 : Fin 10) 0 .right := rfl
    exact .step a (.step b (.refl _ _))
  let blanks := List.replicate count (0 : C)
  have wipe := eraseSource.sweepRight (5 : Fin 10) (fun _ => 0) source (0 :: 4 :: (product ++ lead))
    (4 :: padding) (by
      intro a h
      obtain rfl := List.eq_of_mem_replicate h
      rfl)
  have wiped : eraseSource.Steps count (5 : Fin 10) (R (0 :: 4 :: (product ++ lead)) (source ++ 4 :: padding))
      (5 : Fin 10) (R (blanks ++ (0 :: 4 :: (product ++ lead))) (4 :: padding)) := by
    simpa only [source, blanks, List.length_replicate, List.reverse_replicate, List.map_replicate] using wipe
  have turn := AlphabetMachine.Steps.one (M := eraseSource) (t := R (blanks ++ (0 :: 4 :: (product ++ lead))) (4 :: padding))
    (show eraseSource.transition (5 : Fin 10) 4 = .step (6 : Fin 10) 0 .left from rfl)
  let gap := List.replicate (count + 1) (0 : C)
  have back := eraseSource.sweepLeft (6 : Fin 10) id gap (4 :: (product ++ lead)) (0 :: padding) (by
    intro a h
    obtain rfl := List.eq_of_mem_replicate h
    rfl)
  have unwipe : eraseSource.Steps (count + 1) (6 : Fin 10) (L (blanks ++ (0 :: 4 :: (product ++ lead))) (0 :: padding))
      (6 : Fin 10) (L (4 :: (product ++ lead)) erased) := by
    have before : gap ++ 4 :: (product ++ lead) = blanks ++ (0 :: 4 :: (product ++ lead)) := by
      simp only [gap, blanks, List.replicate_succ' (n := count), List.append_assoc, List.singleton_append]
    have after : gap ++ 0 :: padding = erased := by
      simp only [gap, erased, List.replicate_succ' (n := count + 1), List.append_assoc, List.singleton_append]
    have size : gap.length = count + 1 := List.length_replicate
    have reversed : gap.reverse = gap := List.reverse_replicate
    simpa only [List.map_id_fun, id_eq, size, reversed, before, after] using back
  have over := AlphabetMachine.Steps.one (M := eraseSource) (t := L (4 :: (product ++ lead)) erased)
    (show eraseSource.transition (6 : Fin 10) 4 = .step (7 : Fin 10) 4 .left from rfl)
  have rewind := eraseSource.sweepLeft (7 : Fin 10) id product lead (4 :: erased) (by
    intro a h
    obtain rfl := List.eq_of_mem_replicate h
    rfl)
  have rewindProduct : eraseSource.Steps dest (7 : Fin 10) (L (product ++ lead) (4 :: erased))
      (7 : Fin 10) (L lead (product ++ 4 :: erased)) := by
    simpa only [product, List.length_replicate, List.reverse_replicate, List.map_id_fun, id_eq] using rewind
  have home : eraseSource.Steps 2 (7 : Fin 10) (L lead (product ++ 4 :: erased)) (9 : Fin 10)
      (layout left [false] (workCount 0 0 dest erased)) := by
    have a : eraseSource.transition (7 : Fin 10) 3 = .step (8 : Fin 10) 3 .left := rfl
    have b : eraseSource.transition (8 : Fin 10) 4 = .step (9 : Fin 10) 4 .left := rfl
    exact .step a (.step b (.refl _ _))
  have reachedSource := ((enter.trans across).trans startErase)
  have erasedSource := ((reachedSource.trans wiped).trans turn)
  have returned := ((erasedSource.trans unwipe).trans over)
  exact ((returned.trans rewindProduct).trans home).runFrom
    (show eraseSource.transition (9 : Fin 10) _ = .halt true from rfl) (by omega)

private def goToTally : AlphabetMachine 4 :=
  fromWorkRegister.link (scanInputBoundaries 0) (fun _ => some (scanInputBoundaries 0).start)

private def prepareProduct : AlphabetMachine 4 :=
  (goToTally.link makeTally (fun _ => some makeTally.start)).link copyTwice (fun _ => some copyTwice.start)

private def scanProduct : AlphabetMachine 4 :=
  rewindCountInput.link (countingLoop appendAtTally) (fun _ => some (countingLoop appendAtTally).start)

def multiplyFuel : AlphabetMachine 4 :=
  (prepareProduct.link scanProduct (fun _ => some scanProduct.start)).link eraseSource (fun _ => some eraseSource.start)

def multiplyFuelBudget (addressLength inputLength limit : Nat) : Nat :=
  fromWorkRegisterFuel addressLength inputLength + (addressLength + inputLength + 3) +
    (4 * limit + 31) + (tallyCopyFuel limit limit + tallyCopyFuel limit limit) +
    ((inputLength + 4) + countScanFuel inputLength inputLength (tallyCopyFuel limit limit)) +
    (4 * limit + 11)

private theorem run_multiplyFuel (f : Frame) (count : Nat) (padding : List C) (limit : Nat)
    (fits : 2 * count + f.input.length * count ≤ limit) :
    ∃ fuel, fuel ≤ multiplyFuelBudget f.address.length f.input.length limit ∧
      multiplyFuel.runFrom fuel multiplyFuel.start
      (atWorkRegister f [false] (workCount 0 0 count
        (0 :: 0 :: (List.replicate (2 * count) 0 ++ List.replicate (f.input.length * count) 0 ++ padding)))) =
      some (true, atWorkRegister f [false] (workCount 0 0 (2 * count + f.input.length * count)
        (List.replicate (count + 2) 0 ++ padding))) := by
  let spare := List.replicate (f.input.length * count) (0 : C) ++ padding
  let initial := workCount 0 0 count (0 :: 0 :: (List.replicate (2 * count) 0 ++ spare))
  let unitFrame := { f with right := inputCountArea initial }
  let left := cells f.address.reverse ++ 3 :: (4 :: cells f.time.reverse ++ 3 :: f.left)
  let masked := 0 :: (cells f.input.reverse ++ 0 :: left)
  let fRewind := fromWorkRegisterFuel f.address.length f.input.length
  have back : fromWorkRegister.runFrom fRewind fromWorkRegister.start (atWorkRegister f [false] initial) =
      some (true, unitFrame.atAddress) := run_fromWorkRegister_bounded f [false] initial
  have mark := run_scanInputBoundaries unitFrame 0
  have positioned := fromWorkRegister.link_continue (scanInputBoundaries 0)
    (fun _ => some (scanInputBoundaries 0).start) back rfl mark
  obtain ⟨fTally, tallyBound, tally⟩ := make_tally_run masked (List.replicate (2 * count) 0 ++ spare) count
  obtain ⟨fCopies, copiesBound, copied⟩ := copy_twice_run masked spare count
  have prepared := (goToTally.link makeTally (fun _ => some makeTally.start)).link_continue
    copyTwice (fun _ => some copyTwice.start)
    (goToTally.link_continue makeTally (fun _ => some makeTally.start) positioned rfl tally) rfl copied
  let tail := tallyTail count
  have countFits : count ≤ limit := by omega
  have update (l pad : List C) (dest : Nat) (destFits : dest ≤ limit) :
      ∃ fuel, fuel ≤ tallyCopyFuel limit limit ∧
      appendAtTally.runFrom fuel appendAtTally.start
        (R l (inputCountArea (tail dest (List.replicate count 0 ++ pad)))) =
      some (true, R l (inputCountArea (tail (dest + count) pad))) := by
    obtain ⟨fuel, bound, ran⟩ := append_at_tally_run_bounded l pad dest count
    exact ⟨fuel, Nat.le_trans bound (tallyCopyFuel_mono destFits countFits),
      by simpa only [tail, tally_area] using ran⟩
  have read := run_rewind_count_input left (1 :: 4 :: tail (2 * count) spare) (cells f.input)
    (cells_nonblank f.input)
  have atInput : rewindCountInput.runFrom ((cells f.input).length + 4) rewindCountInput.start
      (R masked (inputCountArea (tail (2 * count) spare))) =
      some (true, countingTape left [] f.input (tail (2 * count) spare)) := by
    change _ = some (true, R (0 :: left) (cells f.input ++ 0 :: inputCountArea (tail (2 * count) spare)))
    simpa only [masked, cells, List.map_reverse, inputCountArea] using read
  obtain ⟨fScan, scanBound, scanned⟩ := count_remaining appendAtTally tail count
    (tallyCopyFuel limit limit) limit update left padding [] f.input (2 * count) fits
  have restored : (countingLoop appendAtTally).runFrom fScan (countingLoop appendAtTally).start
      (countingTape left [] f.input (tail (2 * count) spare)) =
      some (false, atWorkRegister f [false] (tail (2 * count + f.input.length * count) padding)) := by
    change _ = some (false, layout (4 :: (cells f.input.reverse ++ 4 :: left)) [false]
      (tail (2 * count + f.input.length * count) padding))
    simpa only [spare, List.nil_append] using scanned
  have product := rewindCountInput.link_continue (countingLoop appendAtTally)
    (fun _ => some (countingLoop appendAtTally).start) atInput rfl restored
  have erased := erase_source_run (beforeWorkRegister f) padding (2 * count + f.input.length * count) count
  have calculated := prepareProduct.link_continue scanProduct (fun _ => some scanProduct.start)
    prepared rfl product
  have finished := (prepareProduct.link scanProduct (fun _ => some scanProduct.start)).link_continue
    eraseSource (fun _ => some eraseSource.start) calculated rfl erased
  change multiplyFuel.runFrom _ multiplyFuel.start (atWorkRegister f [false] initial) =
    some (true, atWorkRegister f [false] (workCount 0 0 (2 * count + f.input.length * count)
      (List.replicate (count + 2) 0 ++ padding))) at finished
  refine ⟨_, ?_, by simpa only [initial, spare, List.append_assoc] using finished⟩
  have copyLimit := Nat.add_le_add (tallyCopyFuel_mono (Nat.zero_le limit) countFits) (tallyCopyFuel_mono countFits countFits)
  simp only [List.length_nil, Nat.zero_add] at scanBound
  change fRewind + (f.address.length + f.input.length + 3) + fTally + fCopies +
      ((cells f.input).length + 4 + fScan) + (2 * (2 * count + f.input.length * count) + 2 * count + 11) ≤ _
  simp only [multiplyFuelBudget, fRewind, cells, List.length_map]
  omega

theorem multiply_fuel_bounded (width : Nat) (input : Word) (count limit : Nat) (bound : count * (input.length + 2) ≤ limit)
    (fits : 2 * (count * (input.length + 2)) + input.length + 20 ≤ 2 ^ width) :
    ∃ fuel, fuel ≤ multiplyFuelBudget 3 input.length limit ∧
      multiplyFuel.runFrom fuel multiplyFuel.start (fuelTapeAt width input count) =
        some (true, fuelTapeAt width input (count * (input.length + 2))) := by
  let product := count * (input.length + 2)
  let padding := List.replicate (2 ^ width - (product + count + input.length + 18)) (0 : C)
  have productEq : 2 * count + input.length * count = product := by
    unfold product
    rw [Nat.mul_add, Nat.mul_comm count input.length, Nat.mul_comm count 2, Nat.add_comm]
  change 2 * product + input.length + 20 ≤ 2 ^ width at fits
  have growth : count ≤ product := Nat.le_mul_of_pos_right _ (by omega)
  have inSpace : 2 + product + (2 ^ width - (product + count + input.length + 18)) =
      2 ^ width - (count + input.length + 16) := by omega
  have outSpace : count + 2 + (2 ^ width - (product + count + input.length + 18)) =
      2 ^ width - (product + input.length + 16) := by omega
  have productFits : 2 * count + (baseFrame width input).input.length * count ≤ limit := by
    change 2 * count + input.length * count ≤ limit
    rwa [productEq]
  obtain ⟨fuel, time, ran⟩ := run_multiplyFuel (baseFrame width input) count padding limit productFits
  have length : (baseFrame width input).input.length = input.length := rfl
  have padIn : (0 : C) :: 0 :: (List.replicate (2 * count) 0 ++ List.replicate (input.length * count) 0 ++ padding) =
      List.replicate (2 ^ width - (count + input.length + 16)) 0 := by
    change List.replicate 2 0 ++ (List.replicate (2 * count) 0 ++ List.replicate (input.length * count) 0 ++ padding) = _
    simp only [padding, List.replicate_append_replicate]
    rw [productEq, ← Nat.add_assoc 2, inSpace]
  have padOut : List.replicate (count + 2) (0 : C) ++ padding =
      List.replicate (2 ^ width - (product + input.length + 16)) 0 := by
    simp only [padding, List.replicate_append_replicate, outSpace]
  exact ⟨fuel, time, by simpa only [fuelTapeAt, length, padIn, productEq, padOut] using ran⟩

theorem multiply_fuel_correct : MultipliesFuel multiplyFuel := by
  intro width input count _ fits
  obtain ⟨fuel, _, ran⟩ := multiply_fuel_bounded width input count (count * (input.length + 2)) (Nat.le_refl _) fits
  exact ⟨fuel, true, ran⟩

theorem writes_polynomial_fuel (degree : Nat) :
    WritesPolynomialFuel degree (polynomialFuelWriter multiplyFuel degree) :=
  polynomial_fuel_of_multiplier multiplyFuel multiply_fuel_correct degree

end FO2PO.Guarded.Alternation.TableauMachine
