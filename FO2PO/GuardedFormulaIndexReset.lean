import FO2PO.GuardedFormulaIndex

/-! Reset the current predicate number to zero without shifting the output
or changing the cursor position. Removed digits become extra reserve. -/
namespace FO2PO.Decoding.GuardedWord.FormulaIndex

open FO2PO.Statements

private abbrev C := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev bits (w : Word) : List C := w.map bit

def resetIndex : AlphabetMachine 7 where
  states := 7
  start := 0
  transition q a :=
    match q.val with
    | 0 => .step 1 (bit true) .right
    | 1 => .step 2 (bit false) .right
    | 2 => .step 3 5 .right
    | 3 => if a = 0 ∨ a = 4 then .step 4 a .left else .step 3 0 .right
    | 4 => if a = 5 then .step 5 (bit false) .left else .step 4 a .left
    | 5 => .step 6 a .left
    | _ => .halt true

def resetFuel (index : Nat) : Nat := 2 * (encodeNat index).length + 1

private theorem reset_field_run (left right : List C) (a b c : Bool) (remaining : Word) (gap : Nat) :
    resetIndex.runFrom (2 * remaining.length + 7) resetIndex.start
      (R left (bit a :: bit b :: bit c :: (bits remaining ++ (List.replicate gap 0 ++ 4 :: right)))) =
    some (true, R left (bits (encodeNat 0) ++
      (List.replicate (remaining.length + gap) 0 ++ 4 :: right))) := by
  let stop := List.replicate gap (0 : C) ++ 4 :: right
  let markedLeft := (5 : C) :: bit false :: bit true :: left
  have head : resetIndex.Steps 3 resetIndex.start
      (R left (bit a :: bit b :: bit c :: (bits remaining ++ stop))) (3 : Fin 7)
      (R markedLeft (bits remaining ++ stop)) := by
    exact .step (write := bit true) (direction := .right) rfl
      (.step (write := bit false) (direction := .right) rfl
        (.step (write := 5) (direction := .right) rfl (.refl _ _)))
  have sweep := resetIndex.sweepRight (3 : Fin 7) (fun _ => 0) (bits remaining) markedLeft stop (by
    intro cell mem
    obtain ⟨digit, _, rfl⟩ := List.mem_map.mp mem
    cases digit <;> rfl)
  have erased : resetIndex.Steps remaining.length (3 : Fin 7)
      (R markedLeft (bits remaining ++ stop)) (3 : Fin 7)
      (R (List.replicate remaining.length 0 ++ markedLeft) stop) := by
    simpa only [bits, List.length_map, List.map_const', List.length_reverse] using sweep
  have turn : resetIndex.Steps 1 (3 : Fin 7)
      (R (List.replicate remaining.length 0 ++ markedLeft) stop) (4 : Fin 7)
      (L (List.replicate remaining.length 0 ++ markedLeft) stop) := by
    cases gap with
    | zero =>
      exact .one (a := 4) (d := .left) rfl
    | succ n =>
      exact .one (a := 0) (d := .left) rfl
  have scan := resetIndex.sweepLeft (4 : Fin 7) id
    (List.replicate remaining.length 0) markedLeft stop (by
      intro cell mem
      obtain rfl := List.eq_of_mem_replicate mem
      rfl)
  have returned : resetIndex.Steps remaining.length (4 : Fin 7)
      (L (List.replicate remaining.length 0 ++ markedLeft) stop) (4 : Fin 7)
      (L markedLeft (List.replicate remaining.length 0 ++ stop)) := by
    simpa only [List.length_replicate, List.reverse_replicate, List.map_id_fun, id_eq] using scan
  have tail : resetIndex.Steps 2 (4 : Fin 7) (L markedLeft (List.replicate remaining.length 0 ++ stop))
      (6 : Fin 7) (R left (bits (encodeNat 0) ++ (List.replicate remaining.length 0 ++ stop))) := by
    exact .step (write := bit false) (direction := .left) rfl
      (.step (write := bit false) (direction := .left) rfl (.refl _ _))
  have ran := ((((head.trans erased).trans turn).trans returned).trans tail).runFrom
    (fuel := 2 * remaining.length + 7)
    (show resetIndex.transition (6 : Fin 7) _ = .halt true from rfl) (by omega)
  simpa only [stop, ← List.append_assoc, List.replicate_append_replicate] using ran

private theorem first_three_bits (index : Nat) :
    ∃ a b c rest, encodeNat index = a :: b :: c :: rest := by
  have h := EncodingBounds.encodeNat_length_ge index
  cases shape : encodeNat index with
  | nil => simp [shape] at h
  | cons a as =>
    cases as with
    | nil => simp [shape] at h
    | cons b bs =>
      cases bs with
      | nil => simp [shape] at h
      | cons c rest => exact ⟨a, b, c, rest, rfl⟩

theorem reset_index_run (left padding : List (Cell 6)) (index gap : Nat) (out : Word) :
    resetIndex.runFrom (resetFuel index) resetIndex.start (indexTape left index gap out padding) =
      some (true, indexTape left 0 ((encodeNat index).length - 3 + gap) out padding) := by
  obtain ⟨a, b, c, remaining, shape⟩ := first_three_bits index
  rw [indexTape_eq, indexTape_eq]
  unfold resetFuel
  rw [shape]
  have fuel : 2 * (a :: b :: c :: remaining).length + 1 = 2 * remaining.length + 7 := by
    simp only [List.length_cons]
    omega
  have extent : (a :: b :: c :: remaining).length - 3 + gap = remaining.length + gap := by
    simp only [List.length_cons]
    omega
  rw [fuel, extent]
  exact reset_field_run _ _ _ _ _ _ _


/-- Apply a compile-time vocabulary offset to the current predicate number. -/
def offsetIndex : Nat → AlphabetMachine 7
  | 0 => ⟨1, 0, fun _ _ => .halt true⟩
  | offset + 1 =>
    let rest := offsetIndex offset
    advanceIndex.link rest (fun _ => some rest.start)

def offsetFuel (offset indexBound : Nat) : Nat := 1 + offset * (3 + 5 * (2 * indexBound + 3) + 18 + 3)

theorem offset_index_run (left padding : List (Cell 6)) (out : Word)
    (offset index gap bound : Nat) (room : 2 * offset ≤ gap) (hi : index + offset ≤ bound) :
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 * offset ∧
      (offsetIndex offset).runFrom (offsetFuel offset bound) (offsetIndex offset).start
        (indexTape left index gap out padding) =
      some (true, indexTape left (index + offset) spare out padding) := by
  induction offset generalizing index gap with
  | zero => exact ⟨gap, Nat.le_refl _, by simp, by simp [offsetIndex, offsetFuel, AlphabetMachine.runFrom]⟩
  | succ offset ih =>
    obtain ⟨mid, smaller, spent, step⟩ := advance_index_run left padding index gap out (by omega)
    obtain ⟨spare, sm, sp, rest⟩ := ih (index + 1) mid (by omega) (by omega)
    have linked := advanceIndex.link_continue (offsetIndex offset) (fun _ => some (offsetIndex offset).start)
      step rfl rest
    have same : index + 1 + offset = index + (offset + 1) := by omega
    rw [same] at linked
    have hsize := EncodingBounds.encodeNat_length_le index
    have first : advanceFuel index ≤ 3 + 5 * (2 * bound + 3) + 18 + 3 := by
      unfold advanceFuel HeaderCount.incrementFuel
      omega
    have time : advanceFuel index + offsetFuel offset bound ≤ offsetFuel (offset + 1) bound := by
      unfold offsetFuel
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact ⟨spare, Nat.le_trans sm smaller, by omega, (offsetIndex (offset + 1)).runFrom_le linked time⟩

end FO2PO.Decoding.GuardedWord.FormulaIndex
