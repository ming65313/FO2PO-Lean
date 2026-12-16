import FO2PO.GuardedTableauGrowthLoop

/-! Add a copy of a unary source count to the previous unary register.
The source is marked while it is copied, then restored. The output
occupies the former padding, and the final head is at the destination. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open TableauTapeInsert (insert_run)

private abbrev C := Cell 4
private abbrev R := @AlphabetTape.pointRight 4
private abbrev L := @AlphabetTape.pointLeft 4
private def unary (n : Nat) : Word := List.replicate n false

private def selectSource : AlphabetMachine 4 where
  states := 9
  start := 0
  transition q a := match q.val with
    | 0 => if a = 4 then .step 1 a .right else .step 0 a .right
    | 1 => .step 2 a .right
    | 2 => if a = 2 then .step 2 a .right else
      if a = 1 then .step 3 2 .left else .step 4 a .left
    | 3 => if a = 3 then .step 5 a .left else .step 3 a .left
    | 4 => if a = 3 then .step 6 a .left else .step 4 1 .left
    | 5 => .halt true
    | 6 => .step 7 a .left
    | 7 => if a = 3 then .step 8 a .right else .step 7 a .left
    | _ => .halt false

private theorem choose_next (left right : List C) (dest done pending : Nat) :
    ∃ fuel, fuel ≤ 2 * dest + 2 * done + 7 ∧
      selectSource.runFrom fuel selectSource.start (layout left (unary dest) (workCount 0 done pending right)) =
      match pending with
      | 0 => some (false, layout left (unary dest) (workCount 0 0 done right))
      | n + 1 => some (true,
          R (cells (unary dest).reverse ++ 3 :: left) (4 :: workCount 0 (done + 1) n right)) := by
  let lead := cells (unary dest).reverse ++ 3 :: left
  let seen := List.replicate done (2 : C)
  let tail := List.replicate pending (1 : C) ++ 4 :: right
  have scanDest := selectSource.sweepRight selectSource.start id (cells (unary dest)) (3 :: left)
    (4 :: 3 :: (seen ++ tail)) (by
      intro a mem
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
      cases b <;> rfl)
  have first : selectSource.Steps dest selectSource.start (layout left (unary dest) (workCount 0 done pending right))
      selectSource.start (R lead (4 :: 3 :: (seen ++ tail))) := by
    simpa only [layout, workCount, seen, tail, lead, unary, cells, List.replicate_zero, List.nil_append,
      List.append_assoc, List.length_map, List.length_replicate, List.map_reverse, List.map_id_fun, id_eq] using scanDest
  have enter : selectSource.Steps 2 selectSource.start (R lead (4 :: 3 :: (seen ++ tail)))
      (2 : Fin 9) (R (3 :: 4 :: lead) (seen ++ tail)) := by
    have a : selectSource.transition selectSource.start 4 = .step (1 : Fin 9) 4 .right := rfl
    have b : selectSource.transition (1 : Fin 9) 3 = .step (2 : Fin 9) 3 .right := rfl
    exact .step a (.step b (.refl _ _))
  have prefixScan := selectSource.sweepRight (2 : Fin 9) id seen (3 :: 4 :: lead) tail (by
    intro a mem
    obtain rfl := List.eq_of_mem_replicate mem
    rfl)
  have skip : selectSource.Steps done (2 : Fin 9) (R (3 :: 4 :: lead) (seen ++ tail))
      (2 : Fin 9) (R (seen ++ 3 :: 4 :: lead) tail) := by
    simpa only [seen, List.length_replicate, List.reverse_replicate, List.map_id_fun, id_eq] using prefixScan
  have start := (first.trans enter).trans skip
  cases pending with
  | succ n =>
    let rest := List.replicate n (1 : C) ++ 4 :: right
    have mark := AlphabetMachine.Steps.one (M := selectSource) (t := R (seen ++ 3 :: 4 :: lead) (1 :: rest))
      (show selectSource.transition (2 : Fin 9) 1 = .step (3 : Fin 9) 2 .left from rfl)
    have back := selectSource.sweepLeft (3 : Fin 9) id seen (3 :: 4 :: lead) (2 :: rest) (by
      intro a mem
      obtain rfl := List.eq_of_mem_replicate mem
      rfl)
    have rewind : selectSource.Steps done (3 : Fin 9) (L (seen ++ 3 :: 4 :: lead) (2 :: rest))
        (3 : Fin 9) (L (3 :: 4 :: lead) (seen ++ 2 :: rest)) := by
      simpa only [seen, List.length_replicate, List.reverse_replicate, List.map_id_fun, id_eq] using back
    have endSource := AlphabetMachine.Steps.one (M := selectSource)
      (t := L (3 :: 4 :: lead) (seen ++ 2 :: rest))
      (show selectSource.transition (3 : Fin 9) 3 = .step (5 : Fin 9) 3 .left from rfl)
    have ran := (((start.trans mark).trans rewind).trans endSource).runFrom
      (show selectSource.transition (5 : Fin 9) _ = .halt true from rfl) (Nat.le_refl _)
    refine ⟨dest + 2 + done + 1 + done + 1 + 1, by omega, ?_⟩
    simpa only [workCount, seen, rest, lead, List.replicate_zero, List.nil_append,
      List.replicate_succ' (n := done), List.append_assoc, List.singleton_append,
      List.cons_append, AlphabetTape.pointRight, AlphabetTape.pointLeft, AlphabetTape.move, AlphabetTape.readSide] using ran
  | zero =>
    have turn := AlphabetMachine.Steps.one (M := selectSource) (t := R (seen ++ 3 :: 4 :: lead) (4 :: right))
      (show selectSource.transition (2 : Fin 9) 4 = .step (4 : Fin 9) 4 .left from rfl)
    have back := selectSource.sweepLeft (4 : Fin 9) (fun _ => 1) seen (3 :: 4 :: lead) (4 :: right) (by
      intro a mem
      obtain rfl := List.eq_of_mem_replicate mem
      rfl)
    let restored := List.replicate done (1 : C) ++ 4 :: right
    have rewind : selectSource.Steps done (4 : Fin 9) (L (seen ++ 3 :: 4 :: lead) (4 :: right))
        (4 : Fin 9) (L (3 :: 4 :: lead) restored) := by
      simpa only [seen, restored, List.length_replicate, List.reverse_replicate, List.map_replicate] using back
    have enterDest : selectSource.Steps 2 (4 : Fin 9) (L (3 :: 4 :: lead) restored)
        (7 : Fin 9) (L lead (4 :: 3 :: restored)) := by
      have a : selectSource.transition (4 : Fin 9) 3 = .step (6 : Fin 9) 3 .left := rfl
      have b : selectSource.transition (6 : Fin 9) 4 = .step (7 : Fin 9) 4 .left := rfl
      exact .step a (.step b (.refl _ _))
    have leftSweep := selectSource.sweepLeft (7 : Fin 9) id (cells (unary dest).reverse) (3 :: left)
      (4 :: 3 :: restored) (by
        intro a mem
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
        cases b <;> rfl)
    have backDest : selectSource.Steps dest (7 : Fin 9) (L lead (4 :: 3 :: restored))
        (7 : Fin 9) (L (3 :: left) (cells (unary dest) ++ 4 :: 3 :: restored)) := by
      simpa only [lead, unary, cells, List.length_map, List.length_reverse, List.length_replicate,
        List.map_reverse, List.reverse_reverse, List.map_id_fun, id_eq] using leftSweep
    have backHome := AlphabetMachine.Steps.one (M := selectSource) (t := L (3 :: left)
      (cells (unary dest) ++ 4 :: 3 :: restored))
      (show selectSource.transition (7 : Fin 9) 3 = .step (8 : Fin 9) 3 .right from rfl)
    have ran := (((((start.trans turn).trans rewind).trans enterDest).trans backDest).trans backHome).runFrom
      (show selectSource.transition (8 : Fin 9) _ = .halt false from rfl) (Nat.le_refl _)
    refine ⟨dest + 2 + done + 1 + done + 2 + dest + 1 + 1, by omega, ?_⟩
    simpa only [layout, workCount, restored, List.replicate_zero, List.nil_append,
      AlphabetTape.pointRight, AlphabetTape.pointLeft, AlphabetTape.move, AlphabetTape.readSide] using ran

private def copyDigit : AlphabetMachine 4 :=
  (TableauTapeInsert.insert 1).link returnFront (fun _ => some returnFront.start)

private def afterSource (more : Bool) : Option (Fin copyDigit.states) :=
  if more then some copyDigit.start else none

private def copyingRound : AlphabetMachine 4 := selectSource.link copyDigit afterSource
private def repeatCopying (more : Bool) (_ : C) : Bool := more

def appendUnaryCopy : AlphabetMachine 4 := copyingRound.repeatWhen repeatCopying

private theorem copy_start : (copyingRound.repeatWhen repeatCopying).start = selectSource.start.castAdd copyDigit.states := rfl

private def unaryCopyFuel (dest done pending : Nat) : Nat :=
  (pending + 1) * (3 * (dest + pending) + 4 * (done + pending) + 22)

private theorem run_with_marked_source (left padding : List C) (dest done pending : Nat) :
    ∃ fuel, fuel ≤ unaryCopyFuel dest done pending ∧ appendUnaryCopy.runFrom fuel appendUnaryCopy.start
      (layout left (unary dest) (workCount 0 done pending (List.replicate pending 0 ++ padding))) =
      some (false, layout left (unary (dest + pending)) (workCount 0 0 (done + pending) padding)) := by
  induction pending generalizing dest done with
  | zero =>
    obtain ⟨fuel, bounded, stopped⟩ := choose_next left padding dest done 0
    have doneRound := selectSource.link_stop copyDigit afterSource stopped rfl
    have ran := copyingRound.repeat_stop repeatCopying doneRound rfl
    exact ⟨fuel, by simp only [unaryCopyFuel, Nat.add_zero, Nat.zero_add, Nat.one_mul]; omega, by simpa only [appendUnaryCopy, copy_start, Nat.add_zero, List.replicate_zero, List.nil_append] using ran⟩
  | succ n ih =>
    let spare := List.replicate n (0 : C) ++ padding
    let block := workCount 0 (done + 1) n []
    let lead := cells (unary dest).reverse ++ 3 :: left
    obtain ⟨firstFuel, firstBound, selected⟩ := choose_next left (0 :: spare) dest done (n + 1)
    have legal (a : C) (mem : a ∈ 4 :: block) : a ≠ 0 := by
      rcases List.mem_cons.mp mem with rfl | inside
      · decide
      · exact count_nonblank _ _ a inside
    have inserted := insert_run 1 (4 :: block) lead spare legal
    have chosen : selectSource.runFrom firstFuel selectSource.start
        (layout left (unary dest) (workCount 0 done (n + 1) (0 :: spare))) =
        some (true, R lead ((4 :: block) ++ 0 :: spare)) := by
      change _ = some (true, R lead (4 :: (block ++ 0 :: spare)))
      rw [← count_append (done + 1) n (0 :: spare)]
      exact selected
    have copied := (TableauTapeInsert.insert 1).link_continue returnFront (fun _ => some returnFront.start)
      inserted rfl (run_returnFront (unary dest) false left (block ++ spare))
    have step := selectSource.link_continue copyDigit afterSource chosen rfl copied
    have destination : unary dest ++ [false] = unary (dest + 1) := (List.replicate_succ' (n := dest)).symm
    rw [destination, ← count_append] at step
    obtain ⟨lastFuel, lastBound, last⟩ := ih (dest + 1) (done + 1)
    have ran := copyingRound.repeat_continue repeatCopying step rfl last
    have dEq : dest + 1 + n = dest + (n + 1) := by omega
    have sEq : done + 1 + n = done + (n + 1) := by omega
    refine ⟨firstFuel + (2 * (4 :: block).length + 3 + ((unary dest).length + 3)) + lastFuel, ?_, ?_⟩
    · have size : (4 :: block).length = done + 1 + n + 3 := by simp [block, workCount]; omega
      simp only [unary, List.length_replicate, size, unaryCopyFuel]
      simp only [unaryCopyFuel, dEq, sEq] at lastBound
      rw [Nat.succ_mul (n + 1)]
      omega
    · simpa only [appendUnaryCopy, copy_start, dEq, sEq, spare, List.replicate_succ (n := n), List.cons_append] using ran

private theorem append_unary_copy_run_bounded (left padding : List (Cell 4)) (dest count : Nat) :
    ∃ fuel, fuel ≤ unaryCopyFuel dest 0 count ∧ appendUnaryCopy.runFrom fuel appendUnaryCopy.start
      (layout left (List.replicate dest false) (workCount 0 0 count (List.replicate count 0 ++ padding))) =
      some (false, layout left (List.replicate (dest + count) false) (workCount 0 0 count padding)) := by
  simpa only [unary, Nat.zero_add] using run_with_marked_source left padding dest 0 count

theorem append_unary_copy_run (left padding : List (Cell 4)) (dest count : Nat) :
    ∃ fuel, appendUnaryCopy.runFrom fuel appendUnaryCopy.start
      (layout left (List.replicate dest false) (workCount 0 0 count (List.replicate count 0 ++ padding))) =
      some (false, layout left (List.replicate (dest + count) false) (workCount 0 0 count padding)) := by
  obtain ⟨fuel, _, ran⟩ := append_unary_copy_run_bounded left padding dest count
  exact ⟨fuel, ran⟩

def tallyArea (dest count : Nat) (padding : List (Cell 4)) : List (Cell 4) :=
  3 :: 1 :: 4 :: 3 :: (cells (unary dest) ++ 4 :: workCount 0 0 count padding)

private def fourMoves (direction : Direction) : AlphabetMachine 4 where
  states := 5
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a direction
    | 1 => .step 2 a direction
    | 2 => .step 3 a direction
    | 3 => .step 4 a direction
    | _ => .halt true

private theorem enterTally_run (left right : List C) :
    (fourMoves .right).runFrom 5 (fourMoves .right).start (R left (3 :: 1 :: 4 :: 3 :: right)) =
      some (true, R (3 :: 4 :: 1 :: 3 :: left) right) := by
  let mover := fourMoves .right
  have a : mover.transition mover.start 3 = .step (1 : Fin 5) 3 .right := rfl
  have b : mover.transition (1 : Fin 5) 1 = .step (2 : Fin 5) 1 .right := rfl
  have c : mover.transition (2 : Fin 5) 4 = .step (3 : Fin 5) 4 .right := rfl
  have d : mover.transition (3 : Fin 5) 3 = .step (4 : Fin 5) 3 .right := rfl
  have path : mover.Steps 4 mover.start (R left (3 :: 1 :: 4 :: 3 :: right))
      (4 : Fin 5) (R (3 :: 4 :: 1 :: 3 :: left) right) := .step a (.step b (.step c (.step d (.refl _ _))))
  exact path.runFrom (by rfl) (Nat.le_refl _)

private theorem leaveTally_run (left right : List C) (a : C) :
    (fourMoves .left).runFrom 5 (fourMoves .left).start (R (3 :: 4 :: 1 :: 3 :: left) (a :: right)) =
      some (true, R left (3 :: 1 :: 4 :: 3 :: a :: right)) := by
  let mover := fourMoves .left
  have first : mover.transition mover.start a = .step (1 : Fin 5) a .left := rfl
  have second : mover.transition (1 : Fin 5) 3 = .step (2 : Fin 5) 3 .left := rfl
  have third : mover.transition (2 : Fin 5) 4 = .step (3 : Fin 5) 4 .left := rfl
  have fourth : mover.transition (3 : Fin 5) 1 = .step (4 : Fin 5) 1 .left := rfl
  have path : mover.Steps 4 mover.start (R (3 :: 4 :: 1 :: 3 :: left) (a :: right))
      (4 : Fin 5) (R left (3 :: 1 :: 4 :: 3 :: a :: right)) :=
    .step first (.step second (.step third (.step fourth (.refl _ _))))
  exact path.runFrom (by rfl) (Nat.le_refl _)

private def copyFromTally := (fourMoves .right).link appendUnaryCopy (fun _ => some appendUnaryCopy.start)

def appendAtTally : AlphabetMachine 4 :=
  copyFromTally.link (fourMoves .left) (fun _ => some (fourMoves .left).start)

def tallyCopyFuel (dest count : Nat) : Nat :=
  10 + (count + 1) * (3 * (dest + count) + 4 * count + 22)

theorem tallyCopyFuel_mono {dest largerDest count largerCount : Nat}
    (hd : dest ≤ largerDest) (hc : count ≤ largerCount) :
    tallyCopyFuel dest count ≤ tallyCopyFuel largerDest largerCount := by
  unfold tallyCopyFuel
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul <;> omega

theorem append_at_tally_run_bounded (left padding : List (Cell 4)) (dest count : Nat) :
    ∃ fuel, fuel ≤ tallyCopyFuel dest count ∧ appendAtTally.runFrom fuel appendAtTally.start
      (AlphabetTape.pointRight left (tallyArea dest count (List.replicate count 0 ++ padding))) =
      some (true, AlphabetTape.pointRight left (tallyArea (dest + count) count padding)) := by
  obtain ⟨copyFuel, bound, copied⟩ := append_unary_copy_run_bounded (4 :: 1 :: 3 :: left) padding dest count
  have enter := enterTally_run left (cells (unary dest) ++ 4 :: workCount 0 0 count (List.replicate count 0 ++ padding))
  have staged := (fourMoves .right).link_continue appendUnaryCopy (fun _ => some appendUnaryCopy.start)
    enter rfl copied
  have leave : (fourMoves .left).runFrom 5 (fourMoves .left).start
      (layout (4 :: 1 :: 3 :: left) (unary (dest + count)) (workCount 0 0 count padding)) =
      some (true, R left (tallyArea (dest + count) count padding)) := by
    unfold layout tallyArea
    cases h : cells (unary (dest + count)) with
    | nil => exact leaveTally_run left (workCount 0 0 count padding) 4
    | cons a rest => exact leaveTally_run left (rest ++ 4 :: workCount 0 0 count padding) a
  refine ⟨5 + copyFuel + 5, ?_, copyFromTally.link_continue (fourMoves .left)
    (fun _ => some (fourMoves .left).start) staged rfl leave⟩
  simp only [unaryCopyFuel, Nat.zero_add] at bound
  unfold tallyCopyFuel
  omega

theorem append_at_tally_run (left padding : List (Cell 4)) (dest count : Nat) :
    ∃ fuel, appendAtTally.runFrom fuel appendAtTally.start
      (AlphabetTape.pointRight left (tallyArea dest count (List.replicate count 0 ++ padding))) =
      some (true, AlphabetTape.pointRight left (tallyArea (dest + count) count padding)) := by
  obtain ⟨fuel, _, ran⟩ := append_at_tally_run_bounded left padding dest count
  exact ⟨fuel, ran⟩

end FO2PO.Guarded.Alternation.TableauMachine
