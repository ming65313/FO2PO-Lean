import FO2PO.GuardedOutputPrefix

/-! Convert the source signature count to the length field of the target
signature. Increment the counter between the source header and the output. -/
namespace FO2PO.Decoding.GuardedWord.HeaderCount

open Statements EncodedSuccessor

private abbrev WorkCell := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev cells (w : Word) := w.map bit

abbrev increment : AlphabetMachine 7 := numeralMachine.withAlphabet 5

private abbrev q (i : Fin 10) : Fin increment.states := i
private abbrev check (seen : Bool) : Fin increment.states := if seen then q 3 else q 2

private def hasZero (w : Word) : Bool := w.any (!·)
private def beforeCarry (front : Word) (count : Nat) : Word := front ++ false :: List.replicate count true
private def afterCarry (front : Word) (count : Nat) : Word := front ++ true :: List.replicate count false

private theorem checkLeft (w : Word) (seen : Bool) (left right : List WorkCell) :
    increment.Steps w.length (check seen) (L (cells w ++ left) right)
      (check (hasZero w || seen)) (L left (cells w.reverse ++ right)) := by
  induction w generalizing seen right with
  | nil => exact .refl _ _
  | cons b w ih =>
    have edge : increment.transition (check seen) (bit b) =
        .step (check (!b || seen)) (bit b) .left := by cases b <;> cases seen <;> rfl
    have trace := AlphabetMachine.Steps.step (M := increment) (t := L (bit b :: (cells w ++ left)) right)
      edge (ih (!b || seen) (bit b :: right))
    simpa [hasZero, List.reverse_cons, List.map_append, List.append_assoc, Bool.or_comm, Bool.or_left_comm,
      Bool.or_assoc] using trace

private theorem carry (front : Word) (count : Nat) (left right : List WorkCell) :
    increment.Steps ((beforeCarry front count).length + 2 + count + front.length) (q 0)
      (R (0 :: left) (cells (beforeCarry front count) ++ 0 :: right))
      (check (hasZero front)) (L (0 :: left) (cells (afterCarry front count) ++ 0 :: right)) := by
  let past := bit false :: (cells front.reverse ++ 0 :: left)
  have scan := increment.sweepRight (q 0) id (cells (beforeCarry front count)) (0 :: left) (0 :: right) (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  have scanned : (cells (beforeCarry front count)).reverse ++ 0 :: left =
      List.replicate count (bit true) ++ past := by
    simp [beforeCarry, past, List.reverse_append, List.map_append, List.map_replicate, List.append_assoc]
  simp only [List.map_id, List.length_map] at scan
  rw [scanned] at scan
  have back : increment.Steps 1 (q 0) (R (List.replicate count (bit true) ++ past) (0 :: right))
      (q 1) (L (List.replicate count (bit true) ++ past) (0 :: right)) := .one (a := 0) (d := .left) rfl
  have flip := increment.sweepLeft (q 1) (fun _ => bit false) (List.replicate count (bit true)) past (0 :: right) (by
    intro a ha
    obtain rfl := List.eq_of_mem_replicate ha
    rfl)
  simp only [List.length_replicate, List.map_const', List.length_reverse] at flip
  have zero : increment.Steps 1 (q 1) (L past (List.replicate count (bit false) ++ 0 :: right))
      (check false) (L (cells front.reverse ++ 0 :: left) (bit true :: (List.replicate count (bit false) ++ 0 :: right))) :=
    .one (a := bit true) (d := .left) rfl
  have sweep := checkLeft front.reverse false (0 :: left) (bit true :: (List.replicate count (bit false) ++ 0 :: right))
  have reverse : hasZero front.reverse = hasZero front := by simp [hasZero, List.any_reverse]
  simp only [List.length_reverse, List.reverse_reverse, reverse, Bool.or_false] at sweep
  have trace := scan.trans (back.trans (flip.trans (zero.trans sweep)))
  have time : (beforeCarry front count).length + (1 + (count + (1 + front.length))) =
      (beforeCarry front count).length + 2 + count + front.length := by omega
  rw [time] at trace
  simpa [afterCarry, List.map_append, List.map_replicate, List.append_assoc] using trace

private theorem rewindCounter (written : Word) (left right : List WorkCell) :
    increment.Steps (written.length + 1) (q 8) (L (cells written.reverse ++ 0 :: left) right)
      (q 9) (R (0 :: left) (cells written ++ right)) := by
  have sweep := increment.sweepLeft (q 8) id (cells written.reverse) (0 :: left) right (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  simp only [List.length_map, List.length_reverse, List.map_id, ← List.map_reverse, List.reverse_reverse] at sweep
  exact sweep.trans (.one (a := 0) (d := .right) rfl)

private theorem appendZero (written : Word) (left right : List WorkCell) :
    increment.Steps (1 + (written.length + 1)) (q 7)
      (R (cells written.reverse ++ 0 :: left) (0 :: right))
      (q 9) (R (0 :: left) (cells written ++ bit false :: right)) := by
  have write : increment.Steps 1 (q 7) (R (cells written.reverse ++ 0 :: left) (0 :: right))
      (q 8) (L (cells written.reverse ++ 0 :: left) (bit false :: right)) := .one (a := bit false) (d := .left) rfl
  exact write.trans (rewindCounter written left (bit false :: right))

private theorem appendTwoZeros (written : Word) (left right : List WorkCell) :
    increment.Steps (1 + (1 + ((written ++ [false]).length + 1))) (q 6)
      (R (cells written.reverse ++ 0 :: left) (0 :: 0 :: right))
      (q 9) (R (0 :: left) (cells written ++ bit false :: bit false :: right)) := by
  have write : increment.Steps 1 (q 6) (R (cells written.reverse ++ 0 :: left) (0 :: 0 :: right))
      (q 7) (R (bit false :: (cells written.reverse ++ 0 :: left)) (0 :: right)) := .one (a := bit false) (d := .right) rfl
  have tail := appendZero (written ++ [false]) left right
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
    List.map_append, List.append_assoc, List.cons_append] at tail
  exact write.trans tail

private theorem grow (width count : Nat) (left right : List WorkCell) (positive : 0 < count) :
    ∃ steps, steps ≤ 2 * width + 2 * count + 8 ∧
      increment.Steps steps (q 4) (R (0 :: left)
        (List.replicate width (bit true) ++ (List.replicate count (bit false) ++ 0 :: 0 :: right)))
        (q 9) (R (0 :: left) (List.replicate width (bit true) ++ bit false :: bit true ::
          (List.replicate count (bit false) ++ right))) := by
  cases count with
  | zero => omega
  | succ count =>
    let leading := List.replicate width (bit true)
    have seek := increment.sweepRight (q 4) id leading (0 :: left)
      (List.replicate (count + 1) (bit false) ++ 0 :: 0 :: right) (by
        intro a ha
        obtain rfl := List.eq_of_mem_replicate ha
        rfl)
    simp only [leading, List.length_replicate, List.reverse_replicate, List.map_id] at seek
    have skip : increment.Steps 1 (q 4) (R (leading ++ 0 :: left) (List.replicate (count + 1) (bit false) ++ 0 :: 0 :: right))
        (q 5) (R (bit false :: (leading ++ 0 :: left)) (List.replicate count (bit false) ++ 0 :: 0 :: right)) :=
      .one (a := bit false) (d := .right) rfl
    let mid := List.replicate width true ++ [false, true]
    have midLeft : cells mid.reverse ++ 0 :: left = bit true :: bit false :: (leading ++ 0 :: left) := by
      simp [mid, leading, List.reverse_append, List.map_replicate]
    cases count with
    | zero =>
      have put : increment.Steps 1 (q 5) (R (bit false :: (leading ++ 0 :: left)) (0 :: 0 :: right))
          (q 7) (R (bit true :: bit false :: (leading ++ 0 :: left)) (0 :: right)) := .one (a := bit true) (d := .right) rfl
      have tail := appendZero mid left right
      rw [midLeft] at tail
      refine ⟨width + (1 + (1 + (1 + (mid.length + 1)))), ?_, ?_⟩
      · simp [mid]; omega
      · simpa [mid, leading, List.map_append, List.map_replicate, List.append_assoc] using
          seek.trans (skip.trans (put.trans tail))
    | succ rem =>
      let fill := List.replicate rem false
      have put : increment.Steps 1 (q 5)
          (R (bit false :: (leading ++ 0 :: left)) (List.replicate (rem + 1) (bit false) ++ 0 :: 0 :: right))
          (q 6) (R (cells mid.reverse ++ 0 :: left) (cells fill ++ 0 :: 0 :: right)) := by
        rw [midLeft, List.replicate_succ]
        simp only [fill, List.map_replicate]
        exact .one (a := bit true) (d := .right) rfl
      have scan := increment.sweepRight (q 6) id (cells fill) (cells mid.reverse ++ 0 :: left) (0 :: 0 :: right) (by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        obtain rfl := List.eq_of_mem_replicate hb
        rfl)
      simp only [List.length_map, List.map_id, ← List.map_reverse] at scan
      have rearrange : cells fill.reverse ++ (cells mid.reverse ++ 0 :: left) = cells (mid ++ fill).reverse ++ 0 :: left := by
        simp [List.reverse_append, List.map_append, List.append_assoc]
      rw [rearrange] at scan
      have tail := appendTwoZeros (mid ++ fill) left right
      have layout : cells (mid ++ fill) ++ bit false :: bit false :: right =
          leading ++ bit false :: bit true :: (List.replicate (rem + 1 + 1) (bit false) ++ right) := by
        simp [mid, fill, leading, List.map_append, List.map_replicate, List.replicate_succ' (n := rem + 1),
          List.replicate_succ' (n := rem), List.append_assoc]
      rw [layout] at tail
      refine ⟨_, ?_, seek.trans (skip.trans (put.trans (scan.trans tail)))⟩
      show width + (1 + (1 + (fill.length + (1 + (1 + (((mid ++ fill) ++ [false]).length + 1)))))) ≤ _
      simp [mid, fill]; omega

private theorem splitTrailing (w : Word) :
    (∃ front count, w = beforeCarry front count) ∨ (∃ count, w = List.replicate count true) := by
  induction w with
  | nil => exact Or.inr ⟨0, rfl⟩
  | cons b w ih =>
    rcases ih with ⟨front, count, rfl⟩ | ⟨count, rfl⟩
    · exact Or.inl ⟨b :: front, count, rfl⟩
    · cases b
      · exact Or.inl ⟨[], count, rfl⟩
      · exact Or.inr ⟨count + 1, rfl⟩

def incrementFuel (k : Nat) : Nat := 5 * (encodeNat k).length + 18

/-- The existing numeral incrementer needs one blank on its left and two
on its right. It returns to the same starting cell and uses at most two
cells of the right reserve, even when the width of the numeral grows. -/
theorem increment_run (k space : Nat) (left right : List (Cell 7)) (room : 2 ≤ space) :
    ∃ spare, space ≤ spare + 2 ∧ spare ≤ space ∧
      increment.runFrom (incrementFuel k) increment.start
        (R (0 :: left) (cells (encodeNat k) ++ (List.replicate space 0 ++ right))) =
      some (true, R (0 :: left) (cells (encodeNat (k + 1)) ++ (List.replicate spare 0 ++ right))) := by
  obtain ⟨padding, rfl⟩ := Nat.exists_eq_add_of_le room
  have pads : List.replicate (2 + padding) (0 : WorkCell) ++ right = 0 :: 0 :: (List.replicate padding 0 ++ right) := by
    rw [← List.replicate_append_replicate, List.append_assoc]
    rfl
  rcases splitTrailing (payload k) with ⟨front, count, shape⟩ | ⟨count, shape⟩
  · let initial := List.replicate (payload k).length true ++ false :: front
    have has : hasZero initial = true := by simp [initial, hasZero]
    have before : encodeNat k = beforeCarry initial count := by
      simp [encodeNat_eq, pack, beforeCarry, initial, List.append_assoc, shape]
    have after : encodeNat (k + 1) = afterCarry initial count := by
      simp only [encodeNat_eq, pack, payload_succ_of_zero shape, afterCarry, initial, List.append_assoc,
        List.cons_append, List.nil_append]
      have len : (front ++ true :: List.replicate count false).length = (payload k).length := by rw [shape]; simp [beforeCarry]
      rw [len]
    have turned := carry initial count left (0 :: (List.replicate padding 0 ++ right))
    rw [← before, ← after, has, ← pads] at turned
    have finish : increment.Steps 1 (check true) (L (0 :: left) (cells (encodeNat (k + 1)) ++ (List.replicate (2 + padding) 0 ++ right)))
        (q 9) (R (0 :: left) (cells (encodeNat (k + 1)) ++ (List.replicate (2 + padding) 0 ++ right))) :=
      .one (a := 0) (d := .right) rfl
    refine ⟨2 + padding, by omega, Nat.le_refl _, (turned.trans finish).runFrom rfl ?_⟩
    unfold incrementFuel
    simp [before, beforeCarry]
    omega
  · let initial := List.replicate count true
    have countEq : (payload k).length = count := by rw [shape]; simp
    have positive : 0 < count := by rw [← countEq, payload_length]; omega
    have has : hasZero initial = false := by simp [initial, hasZero]
    have before : encodeNat k = beforeCarry initial count := by simp [encodeNat_eq, pack, shape, beforeCarry, initial]
    have middle : afterCarry initial count = List.replicate (count + 1) true ++ List.replicate count false := by
      simp [afterCarry, initial, List.replicate_succ', List.append_assoc]
    have after : encodeNat (k + 1) = List.replicate (count + 1) true ++ false :: true :: List.replicate count false := by
      simp [encodeNat_eq, pack, payload_succ_of_ones shape]
    have turned := carry initial count left (0 :: (List.replicate padding 0 ++ right))
    rw [← before, middle, has] at turned
    let current := List.replicate (count + 1) (bit true) ++ (List.replicate count (bit false) ++ 0 :: 0 :: (List.replicate padding 0 ++ right))
    have finish : increment.Steps 1 (check false) (L (0 :: left) current) (q 4) (R (0 :: left) current) :=
      .one (a := 0) (d := .right) rfl
    obtain ⟨steps, cost, grown⟩ := grow (count + 1) count left (List.replicate padding 0 ++ right) positive
    have normalized : cells (List.replicate (count + 1) true ++ List.replicate count false) ++ 0 :: 0 :: (List.replicate padding 0 ++ right) = current := by
      simp [current, List.map_append, List.map_replicate, List.append_assoc]
    rw [normalized, ← pads] at turned
    have trace := turned.trans (finish.trans grown)
    have result : cells (encodeNat (k + 1)) ++ (List.replicate padding 0 ++ right) =
        List.replicate (count + 1) (bit true) ++ bit false :: bit true :: (List.replicate count (bit false) ++ (List.replicate padding 0 ++ right)) := by
      simp [after, List.map_append, List.map_replicate, List.append_assoc]
    rw [← result] at trace
    refine ⟨padding, by omega, by omega, trace.runFrom rfl ?_⟩
    unfold incrementFuel
    simp [before, beforeCarry, initial]
    omega

abbrev consumed : Cell 7 := 3

private abbrev consume : AlphabetMachine 7 where
  states := 9
  start := 0
  transition s a := match s.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | 2 => .step 3 a .left
    | 3 => if a = consumed then .step 3 a .left
           else if a = OutputPrefix.counted then .step 4 consumed .right
           else if a = 0 then .step 5 a .right else .halt false
    | 4 => if a = consumed then .step 4 a .right
           else if a = bodyStart then .step 6 a .right else .halt false
    | 5 => if a = consumed then .step 5 a .right
           else if a = bodyStart then .step 8 a .right else .halt false
    | 6 => if a = 0 then .step 7 a .right else .halt false
    | 7 => .halt true
    | _ => .halt false

private theorem enter (left : List WorkCell) (first : WorkCell) (right : List WorkCell) :
    consume.Steps 3 0 (R (0 :: bodyStart :: left) (first :: right)) 3 (L left (bodyStart :: 0 :: first :: right)) := by
  have firstStep : consume.Steps 1 0 (R (0 :: bodyStart :: left) (first :: right))
      1 (L (0 :: bodyStart :: left) (first :: right)) := .one (a := first) (d := .left) rfl
  have middle : consume.Steps 1 1 (L (0 :: bodyStart :: left) (first :: right))
      2 (L (bodyStart :: left) (0 :: first :: right)) := .one (a := 0) (d := .left) rfl
  have last : consume.Steps 1 2 (L (bodyStart :: left) (0 :: first :: right))
      3 (L left (bodyStart :: 0 :: first :: right)) := .one (a := bodyStart) (d := .left) rfl
  exact firstStep.trans (middle.trans last)

private theorem seekMark (done : Nat) (left : List WorkCell) (first : WorkCell) (right : List WorkCell) :
    consume.Steps (3 + done) 0 (R (0 :: bodyStart :: (List.replicate done consumed ++ left)) (first :: right))
      3 (L left (List.replicate done consumed ++ bodyStart :: 0 :: first :: right)) := by
  have read := consume.sweepLeft 3 id (List.replicate done consumed) left (bodyStart :: 0 :: first :: right) (by
    intro a ha
    obtain rfl := List.eq_of_mem_replicate ha
    rfl)
  simp only [List.length_replicate, List.reverse_replicate, List.map_id] at read
  exact (enter (List.replicate done consumed ++ left) first right).trans read

private theorem returnMark (s : Fin 9) (done : Nat) (left right : List WorkCell)
    (edge : consume.transition s consumed = .step s consumed .right) :
    consume.Steps done s (R left (List.replicate done consumed ++ right))
      s (R (List.replicate done consumed ++ left) right) := by
  simpa only [List.length_replicate, List.reverse_replicate, List.map_id] using
    (consume.sweepRight s id (List.replicate done consumed) left right (fun a h => List.eq_of_mem_replicate h ▸ edge))

private theorem consume_take (done pending : Nat) (first : WorkCell) (right : List WorkCell) :
    consume.runFrom (2 * done + 7) consume.start
      (R (0 :: bodyStart :: (List.replicate done consumed ++ (List.replicate (pending + 1) OutputPrefix.counted ++ [0])))
        (first :: right)) =
      some (true, R (0 :: bodyStart :: (List.replicate (done + 1) consumed ++ (List.replicate pending OutputPrefix.counted ++ [0])))
        (first :: right)) := by
  let tail := List.replicate pending OutputPrefix.counted ++ [0]
  let data := first :: right
  have seek := seekMark done (OutputPrefix.counted :: tail) first right
  have take : consume.Steps 1 3 (L (OutputPrefix.counted :: tail) (List.replicate done consumed ++ bodyStart :: 0 :: data))
      4 (R (consumed :: tail) (List.replicate done consumed ++ bodyStart :: 0 :: data)) := .one (a := consumed) (d := .right) rfl
  have back := returnMark 4 done (consumed :: tail) (bodyStart :: 0 :: data) rfl
  have shape : List.replicate done consumed ++ consumed :: tail = List.replicate (done + 1) consumed ++ tail := by
    rw [List.replicate_succ', List.append_assoc]
    rfl
  rw [shape] at back
  let left := List.replicate (done + 1) consumed ++ tail
  have cross : consume.Steps 1 4 (R left (bodyStart :: 0 :: data)) 6 (R (bodyStart :: left) (0 :: data)) :=
    .one (a := bodyStart) (d := .right) rfl
  have reach : consume.Steps 1 6 (R (bodyStart :: left) (0 :: data)) 7 (R (0 :: bodyStart :: left) data) :=
    .one (a := 0) (d := .right) rfl
  exact (seek.trans (take.trans (back.trans (cross.trans reach)))).runFrom rfl (by omega)

private theorem consume_stop (done : Nat) (first : WorkCell) (right : List WorkCell) :
    consume.runFrom (2 * done + 7) consume.start
      (R (0 :: bodyStart :: (List.replicate done consumed ++ [0])) (first :: right)) =
      some (false, R (bodyStart :: (List.replicate done consumed ++ [0])) (0 :: first :: right)) := by
  have seek := seekMark done [0] first right
  have finish : consume.Steps 1 3 (L [0] (List.replicate done consumed ++ bodyStart :: 0 :: first :: right))
      5 (R [0] (List.replicate done consumed ++ bodyStart :: 0 :: first :: right)) := .one (a := 0) (d := .right) rfl
  have back := returnMark 5 done [0] (bodyStart :: 0 :: first :: right) rfl
  have leave : consume.Steps 1 5 (R (List.replicate done consumed ++ [0]) (bodyStart :: 0 :: first :: right))
      8 (R (bodyStart :: (List.replicate done consumed ++ [0])) (0 :: first :: right)) :=
    .one (a := bodyStart) (d := .right) rfl
  exact (seek.trans (finish.trans (back.trans leave))).runFrom rfl (by omega)

private def countStep : AlphabetMachine 7 := consume.link increment fun b => if b then some increment.start else none

def counter : AlphabetMachine 7 := countStep.repeatWhen fun b _ => b

def roundFuel (count : Nat) : Nat := 2 * count + 7 + (10 * count + 43)

def counterFuel (count : Nat) : Nat := (count + 1) * roundFuel count

private theorem counter_runFrom (done pending count k space : Nat) (right : List WorkCell)
    (bound : done + pending ≤ count) (value : k + pending ≤ count + 1) (room : 2 * pending + 2 ≤ space) :
    ∃ spare, 2 ≤ spare ∧ spare ≤ space ∧
      counter.runFrom ((pending + 1) * roundFuel count) counter.start
        (R (0 :: bodyStart :: (List.replicate done consumed ++ (List.replicate pending OutputPrefix.counted ++ [0])))
          (cells (encodeNat k) ++ (List.replicate space 0 ++ right))) =
        some (false, R (bodyStart :: (List.replicate (done + pending) consumed ++ [0]))
          (0 :: (cells (encodeNat (k + pending)) ++ (List.replicate spare 0 ++ right)))) := by
  induction pending generalizing done k space with
  | zero =>
    have halted : consume.runFrom (2 * done + 7) consume.start
        (R (0 :: bodyStart :: (List.replicate done consumed ++ [0])) (cells (encodeNat k) ++ (List.replicate space 0 ++ right))) =
        some (false, R (bodyStart :: (List.replicate done consumed ++ [0])) (0 :: (cells (encodeNat k) ++ (List.replicate space 0 ++ right)))) := by
      cases shape : encodeNat k with
      | nil => have atLeast := EncodingBounds.encodeNat_length_ge k; simp [shape] at atLeast
      | cons b tail => exact consume_stop done (bit b) (cells tail ++ (List.replicate space 0 ++ right))
    have once := consume.link_stop increment (fun b => if b then some increment.start else none) halted rfl
    have ran := countStep.repeat_stop (fun b _ => b) once rfl
    have enough : 2 * done + 7 ≤ roundFuel count := by unfold roundFuel; omega
    obtain ⟨more, enlarge⟩ := Nat.exists_eq_add_of_le enough
    refine ⟨space, by omega, Nat.le_refl _, ?_⟩
    simp only [Nat.zero_add, Nat.one_mul, List.replicate_zero, List.nil_append, Nat.add_zero]
    rw [enlarge]
    exact counter.runFrom_add ran more
  | succ pending ih =>
    have took : consume.runFrom (2 * done + 7) consume.start
        (R (0 :: bodyStart :: (List.replicate done consumed ++ (List.replicate (pending + 1) OutputPrefix.counted ++ [0])))
          (cells (encodeNat k) ++ (List.replicate space 0 ++ right))) =
        some (true, R (0 :: bodyStart :: (List.replicate (done + 1) consumed ++ (List.replicate pending OutputPrefix.counted ++ [0])))
          (cells (encodeNat k) ++ (List.replicate space 0 ++ right))) := by
      cases shape : encodeNat k with
      | nil => have atLeast := EncodingBounds.encodeNat_length_ge k; simp [shape] at atLeast
      | cons b tail => exact consume_take done pending (bit b) (cells tail ++ (List.replicate space 0 ++ right))
    obtain ⟨spare, enoughSpace, noGrowth, inc⟩ := increment_run k space
      (bodyStart :: (List.replicate (done + 1) consumed ++ (List.replicate pending OutputPrefix.counted ++ [0]))) right (by omega)
    have once := consume.link_continue increment (fun b => if b then some increment.start else none) took rfl inc
    have length := EncodingBounds.encodeNat_length_le k
    have enough : 2 * done + 7 + incrementFuel k ≤ roundFuel count := by unfold incrementFuel roundFuel; omega
    obtain ⟨more, enlarge⟩ := Nat.exists_eq_add_of_le enough
    have firstRun := countStep.runFrom_add once more
    rw [← enlarge] at firstRun
    obtain ⟨remaining, minimum, smaller, rest⟩ := ih (done + 1) (k + 1) spare (by omega) (by omega) (by omega)
    have ran := countStep.repeat_continue (fun b _ => b) firstRun rfl rest
    change counter.runFrom _ counter.start _ = _ at ran
    have total : done + 1 + pending = done + (pending + 1) := by omega
    have totalValue : k + 1 + pending = k + (pending + 1) := by omega
    rw [total, totalValue] at ran
    refine ⟨remaining, minimum, Nat.le_trans smaller noGrowth, ?_⟩
    rw [Nat.succ_mul (pending + 1), Nat.add_comm ((pending + 1) * roundFuel count)]
    exact ran

theorem counter_run (count space : Nat) (right : List (Cell 7)) (room : 2 * count + 2 ≤ space) :
    ∃ spare, 2 ≤ spare ∧ spare ≤ space ∧
      counter.runFrom (counterFuel count) counter.start
        (R (0 :: bodyStart :: (List.replicate count OutputPrefix.counted ++ [0]))
          (cells (encodeNat 1) ++ (List.replicate space 0 ++ right))) =
        some (false, R (bodyStart :: (List.replicate count consumed ++ [0]))
          (0 :: (cells (encodeNat (count + 1)) ++ (List.replicate spare 0 ++ right)))) := by
  have ran := counter_runFrom 0 count count 1 space right (by omega) (by omega) room
  simpa only [counterFuel, List.replicate_zero, List.nil_append, Nat.zero_add, Nat.add_comm 1 count] using ran

private abbrev seed : AlphabetMachine 7 where
  states := 7
  start := 0
  transition q a := match q.val with
    | 0 => if a = bodyStart then .step 1 a .right else .halt false
    | 1 => if a = 0 then .step 2 0 .right else .halt false
    | 2 => if a = 0 then .step 3 (bit true) .right else .halt false
    | 3 => if a = 0 then .step 4 (bit false) .right else .halt false
    | 4 => if a = 0 then .step 5 (bit true) .left else .halt false
    | 5 => .step 6 a .left
    | _ => .halt true

private theorem seed_run (space : Nat) (left right : List WorkCell) :
    seed.runFrom 7 seed.start
      (R left (bodyStart :: (List.replicate (space + 4) 0 ++ right))) =
      some (true, R (0 :: bodyStart :: left) (cells (encodeNat 1) ++ (List.replicate space 0 ++ right))) := rfl

private def seedAndCount := seed.link counter fun b => if b then some counter.start else none

def writeLength : AlphabetMachine 7 :=
  seedAndCount.link OutputJoin.machine fun b => if b then none else some OutputJoin.machine.start

def lengthFuel (count space : Nat) : Nat :=
  7 + counterFuel count + OutputJoin.fuel 1 (2 * count + 5) space

private theorem lengthFuel_mono {count largerCount space capacity : Nat}
    (countBound : count ≤ largerCount) (spaceBound : space ≤ capacity) :
    lengthFuel count space ≤ lengthFuel largerCount capacity := by
  have oneRound : roundFuel count ≤ roundFuel largerCount := by unfold roundFuel; omega
  have allRounds := Nat.mul_le_mul (Nat.add_le_add_right countBound 1) oneRound
  have join := OutputJoin.fuel_le (Nat.le_refl 1) (show 2 * count + 5 ≤ 2 * largerCount + 5 by omega) spaceBound
  unfold lengthFuel counterFuel
  omega

/-- Seed the counter at one, consume the source marks, and place the resulting
canonical numeral flush against the existing suffix. -/
theorem writeLength_run (count space : Nat) (suffix : Word) (right : List (Cell 7))
    (room : 2 * count + 2 ≤ space) (nonempty : 0 < suffix.length) :
    ∃ spare, 0 < spare ∧ spare ≤ space + 1 ∧
      writeLength.runFrom (lengthFuel count space) writeLength.start
        (R (List.replicate count OutputPrefix.counted ++ [0])
          (bodyStart :: (List.replicate (space + 4) 0 ++ (cells suffix ++ right)))) =
        some (true, R (bodyStart :: (List.replicate count consumed ++ [0]))
          (List.replicate spare 0 ++ (cells (encodeNat (count + 1) ++ suffix) ++ right))) := by
  cases suffix with
  | nil => simp at nonempty
  | cons b tail =>
    let last := bit b :: (cells tail ++ right)
    have seeded := seed_run space (List.replicate count OutputPrefix.counted ++ [0]) last
    obtain ⟨spare, positive, bounded, counted⟩ := counter_run count space last room
    have first := seed.link_continue counter (fun b => if b then some counter.start else none) seeded rfl counted
    obtain ⟨gap, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : spare ≠ 0)
    have length := EncodingBounds.encodeNat_length_le (count + 1)
    have numeral : 0 < (encodeNat (count + 1)).length :=
      Nat.lt_of_lt_of_le (by decide) (EncodingBounds.encodeNat_length_ge (count + 1))
    have occupied : bit b ≠ 0 := by cases b <;> decide
    have joined := OutputJoin.run (encodeNat (count + 1)) 1 gap bodyStart (bit b)
      (List.replicate count consumed ++ [0]) (cells tail ++ right) (by decide) numeral occupied
    have budget := OutputJoin.fuel_le (Nat.le_refl 1) (show (encodeNat (count + 1)).length ≤ 2 * count + 5 by omega)
      (show gap ≤ space by omega)
    obtain ⟨more, enlarge⟩ := Nat.exists_eq_add_of_le budget
    have final := OutputJoin.machine.runFrom_add joined more
    rw [← enlarge] at final
    have ran := seedAndCount.link_continue OutputJoin.machine (fun b => if b then none else some OutputJoin.machine.start)
      first rfl final
    refine ⟨gap + 1 + 1, by omega, by omega, ?_⟩
    simp only [lengthFuel, cells, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact ran

def machine : AlphabetMachine 7 := OutputPrefix.machine.link writeLength fun good => if good then none else some writeLength.start

def fuel (size : Nat) : Nat := OutputPrefix.fuel size + lengthFuel size (OutputPrefix.workspace size)

/-- Starting with the binary source word, write the complete target encoding
as a contiguous work-tape word followed by a sentinel. -/
theorem machine_run (p : Guarded.Guarded n) :
    let input := encode n p
    let target := encodeInput ⟨Guarded.signature n, Guarded.sentence p⟩
    ∃ spare, spare ≤ OutputPrefix.workspace input.length + 1 ∧
      machine.runFrom (fuel input.length) machine.start (AlphabetTape.binaryInput 5 input) =
        some (true, R (bodyStart :: (List.replicate n consumed ++ [0]))
          (List.replicate spare 0 ++ (cells target ++ [Reserve.sentinel]))) := by
  dsimp only
  let input := encode n p
  let size := input.length
  let payload := OutputPrefix.arityEntries (n + 1) ++ (closureWord ++ encodeFormula (Guarded.translate p))
  obtain ⟨reserve, minimum, maximum, prefixed⟩ := OutputPrefix.machine_run p
  have countBound : n ≤ size := by simp [size, input, encode]
  change 16 * (size + 1) ≤ reserve at minimum
  change reserve ≤ OutputPrefix.workspace size at maximum
  obtain ⟨space, shape⟩ := Nat.exists_eq_add_of_le (show 4 ≤ reserve by omega)
  have length : reserve = space + 4 := by omega
  rw [length] at prefixed
  have positive : 0 < payload.length := by
    have arity : (OutputPrefix.arityEntries (n + 1)).length = 3 * (n + 1) := by
      unfold OutputPrefix.arityEntries
      simp [List.flatMap_replicate, show (encodeNat 1).length = 3 by decide, Nat.mul_comm]
    simp only [payload, List.length_append, arity]
    omega
  obtain ⟨spare, _, upper, lengthWritten⟩ := writeLength_run n space payload [Reserve.sentinel] (by omega) positive
  have joined := OutputPrefix.machine.link_continue writeLength (fun good => if good then none else some writeLength.start)
    prefixed rfl lengthWritten
  have enough := Nat.add_le_add_left (lengthFuel_mono countBound (show space ≤ OutputPrefix.workspace size by omega))
    (OutputPrefix.fuel size)
  obtain ⟨extra, time⟩ := Nat.exists_eq_add_of_le enough
  have format : encodeInput ⟨Guarded.signature n, Guarded.sentence p⟩ = encodeNat (n + 1) ++ payload :=
    OutputPrefix.payload_format p
  rw [← format] at joined
  refine ⟨spare, ?_, ?_⟩
  · change spare ≤ OutputPrefix.workspace size + 1
    omega
  · change machine.runFrom (fuel size) machine.start (AlphabetTape.binaryInput 5 input) = _
    unfold fuel
    rw [time]
    exact machine.runFrom_add joined extra

end FO2PO.Decoding.GuardedWord.HeaderCount
