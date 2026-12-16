import FO2PO.GuardedFormulaThresholdDescent

/-! Select the rightmost pending threshold flag. A zero delimiter marks
the selected position while the equality suffix is being generated. -/
namespace FO2PO.Decoding.GuardedWord.FormulaThresholdCursor

open FO2PO.Statements
open FormulaComparison FormulaIndex

private abbrev C := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev widen := AlphabetTape.liftCell (show 6 ≤ 7 by decide)
private abbrev bits (w : Word) : List C := w.map (AlphabetTape.binaryCell 5)
private abbrev mark' (b : Bool) : C := widen (mark b)
private abbrev fence (fits : Bool) : C := widen (endCell fits)

def suffixField (suffix : Word) (fits : Bool) (tail : List (Cell 6)) : List (Cell 6) :=
  suffix.map (AlphabetTape.binaryCell 4) ++ endCell fits :: tail

def boundaryField (pending done todo : Word) (fits : Bool) (tail : List (Cell 6)) : List (Cell 6) :=
  pending.map mark ++ 0 :: addressField done todo fits tail

def boundaryTape (pending done todo : Word) (fits : Bool) (tail : List (Cell 6))
    (index gap : Nat) (out : Word) (padding : List (Cell 6)) : AlphabetTape 7 :=
  indexTape (boundaryField pending done todo fits tail) index gap out padding

theorem boundaryTape_eq (pending done todo : Word) (fits : Bool) (tail : List (Cell 6))
    (index gap : Nat) (out : Word) (padding : List (Cell 6)) :
    boundaryTape pending done todo fits tail index gap out padding =
      R (3 :: (marks pending ++ 0 :: (marks done ++ bits todo ++ fence fits :: tail.map widen)))
        (numeralSide index gap out padding) := by
  have bitEq : widen ∘ AlphabetTape.binaryCell 4 = AlphabetTape.binaryCell 5 := by
    funext b
    cases b <;> rfl
  rw [boundaryTape, indexTape_eq]
  simp only [boundaryField, addressField, marks, numeralSide, List.map_append, List.map_cons, List.map_map,
    bitEq, AlphabetTape.liftCell_zero]

private abbrev findLast : AlphabetMachine 7 where
  states := 4
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | 2 => if isMark a then .step 2 a .left else .step 3 a .right
    | _ => .halt (isMark a)

private theorem find_span (pending : Word) (border : C) (older right : List C)
    (clear : isMark border = false) (nonempty : right ≠ []) :
    findLast.Steps (2 + pending.length + 1) findLast.start
      (R (3 :: (marks pending ++ border :: older)) right) (3 : Fin 4)
      (R (border :: older) ((marks pending).reverse ++ 3 :: right)) := by
  have enter : findLast.Steps 2 findLast.start (R (3 :: (marks pending ++ border :: older)) right)
      (2 : Fin 4) (L (marks pending ++ border :: older) (3 :: right)) := by
    cases right with
    | nil => exact (nonempty rfl).elim
    | cons a as =>
      exact .step (write := a) (direction := .left) rfl
        (.step (write := 3) (direction := .left) rfl (.refl _ _))
  have scan := findLast.sweepLeft (2 : Fin 4) id (marks pending) (border :: older) (3 :: right) (by
    intro a ha
    change (if isMark a then _ else _) = _
    exact ite_eq_left (marks_valid pending a ha).1)
  simp only [List.map_id_fun, id_eq, marks, List.length_map] at scan
  have turn : findLast.Steps 1 (2 : Fin 4) (L (border :: older) ((marks pending).reverse ++ 3 :: right))
      (3 : Fin 4) (R (border :: older) ((marks pending).reverse ++ 3 :: right)) := by
    exact AlphabetMachine.Steps.one (M := findLast) (a := border) (d := .right)
      (t := L (border :: older) ((marks pending).reverse ++ 3 :: right))
      (show (if isMark border then _ else _) = _ by
        simp only [clear, Bool.false_eq_true, ite_false]
        rfl)
  exact (enter.trans scan).trans turn

private def suffixCells (suffix : Word) (fits : Bool) (tail : List (Cell 6)) : List C :=
  bits suffix ++ fence fits :: tail.map widen

private theorem suffix_head (suffix : Word) (fits : Bool) (tail : List (Cell 6)) :
    ∃ border older, suffixCells suffix fits tail = border :: older ∧ isMark border = false := by
  cases suffix with
  | nil => exact ⟨fence fits, tail.map widen, rfl, by cases fits <;> rfl⟩
  | cons b suffix =>
    exact ⟨AlphabetTape.binaryCell 5 b, suffixCells suffix fits tail, rfl, by cases b <;> rfl⟩

private theorem find_last_run (pending suffix : Word) (b fits : Bool) (tail : List (Cell 6)) (index gap : Nat) (out : Word) :
    findLast.runFrom ((pending ++ [b]).length + 4) findLast.start
      (comparisonTape (pending ++ [b]) suffix fits tail index gap out []) =
    some (true, L (mark' b :: suffixCells suffix fits tail)
      ((marks pending).reverse ++ 3 :: numeralSide index gap out [])) := by
  let right := numeralSide index gap out []
  obtain ⟨border, older, shape, clear⟩ := suffix_head suffix fits tail
  have scanned := find_span (pending ++ [b]) border older right clear (numeralSide_ne_nil index gap out [])
  have source : comparisonTape (pending ++ [b]) suffix fits tail index gap out [] =
      R (3 :: (marks (pending ++ [b]) ++ border :: older)) right := by
    rw [comparisonTape_eq, ← shape]
    simp only [suffixCells, List.append_assoc]
    rfl
  have cursor : R (border :: older) ((marks (pending ++ [b])).reverse ++ 3 :: right) =
      L (mark' b :: suffixCells suffix fits tail) ((marks pending).reverse ++ 3 :: right) := by
    simp only [shape, marks, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.cons_append, List.append_assoc]
    rfl
  rw [← source, cursor] at scanned
  apply scanned.runFrom
  · cases b <;> rfl
  · omega

private theorem find_last_end (suffix : Word) (fits : Bool) (tail : List (Cell 6)) (index gap : Nat) (out : Word) :
    findLast.runFrom 4 findLast.start (comparisonTape [] suffix fits tail index gap out []) =
      some (false, L (3 :: suffixCells suffix fits tail) (numeralSide index gap out [])) := by
  obtain ⟨border, older, shape, clear⟩ := suffix_head suffix fits tail
  have scanned := find_span [] border older (numeralSide index gap out []) clear (numeralSide_ne_nil index gap out [])
  have source : comparisonTape [] suffix fits tail index gap out [] =
      R (3 :: (marks [] ++ border :: older)) (numeralSide index gap out []) := by
    rw [comparisonTape_eq, ← shape]
    simp only [suffixCells, List.append_assoc]
  rw [← source] at scanned
  have ran := scanned.runFrom
    (show findLast.transition (3 : Fin 4) 3 = .halt false from rfl) (Nat.le_refl 4)
  rw [shape]
  exact ran

private abbrev isOdd : AlphabetMachine 7 where
  states := 1
  start := 0
  transition _ a := .halt (a == 6)

private abbrev stopReturn : AlphabetMachine 7 where
  states := 2
  start := 0
  transition q a := if q.val = 0 then .step 1 a .right else .halt false

private def newSelected (odd : Bool) : C := if odd then 0 else 1
private def restorePrefix (odd : Bool) (a : C) : C :=
  if odd then (if a = 6 then 2 else 1) else a

private abbrev leaveFlag (odd : Bool) : AlphabetMachine 7 where
  states := 3
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 (newSelected odd) .right
    | 1 => if a = 3 then .step 2 a .right else .step 1 (restorePrefix odd a) .right
    | _ => .halt true

private theorem leave_flag_run (pending : Word) (odd : Bool) (left right : List C) :
    (leaveFlag odd).runFrom (pending.length + 3) (leaveFlag odd).start
      (L (mark' odd :: left) ((marks pending).reverse ++ 3 :: right)) =
    some (true, R (3 :: ((if odd then bits pending else marks pending) ++ newSelected odd :: left)) right) := by
  let M := leaveFlag odd
  have leave := AlphabetMachine.Steps.one (M := M)
    (t := L (mark' odd :: left) ((marks pending).reverse ++ 3 :: right))
    (show M.transition M.start _ = .step (1 : Fin 3) (newSelected odd) .right from rfl)
  have back := M.sweepRight (1 : Fin 3) (restorePrefix odd) (marks pending).reverse
    (newSelected odd :: left) (3 :: right) (by
      intro a ha
      change (if a = 3 then _ else _) = _
      exact ite_eq_right (marks_valid pending a (List.mem_reverse.mp ha)).2)
  have mapped : (marks pending).map (restorePrefix odd) = if odd then bits pending else marks pending := by
    cases odd with
    | false =>
      have eq : restorePrefix false = id := by funext a; rfl
      rw [eq, List.map_id_fun]
      rfl
    | true =>
      have digits : restorePrefix true ∘ (widen ∘ mark) = AlphabetTape.binaryCell 5 := by
        funext b
        cases b <;> rfl
      simp only [marks, ite_true, List.map_map, digits]
  have rewound : M.Steps pending.length (1 : Fin 3) (R (newSelected odd :: left) ((marks pending).reverse ++ 3 :: right))
      (1 : Fin 3) (R ((if odd then bits pending else marks pending) ++ newSelected odd :: left) (3 :: right)) := by
    rw [List.reverse_reverse, mapped] at back
    simpa only [marks, List.length_reverse, List.length_map] using back
  have exit := AlphabetMachine.Steps.one (M := M)
    (t := R ((if odd then bits pending else marks pending) ++ newSelected odd :: left) (3 :: right))
    (show M.transition (1 : Fin 3) 3 = .step (2 : Fin 3) 3 .right from rfl)
  exact ((leave.trans rewound).trans exit).runFrom (by rfl) (by omega)

private def oddCase (body : AlphabetMachine 7) : AlphabetMachine 7 :=
  (leaveFlag true).link body (fun _ => some body.start)

def returnRound (body : AlphabetMachine 7) : AlphabetMachine 7 :=
  chooseAfter findLast stopReturn (chooseAfter isOdd (leaveFlag false) (oddCase body))

private theorem isolate_odd_run (pending suffix : Word) (fits : Bool) (tail : List (Cell 6))
    (index gap : Nat) (out : Word) :
    (leaveFlag true).runFrom (pending.length + 3) (leaveFlag true).start
      (L (mark' true :: suffixCells suffix fits tail) ((marks pending).reverse ++ 3 :: numeralSide index gap out [])) =
    some (true, comparisonTape [] pending false (suffixField suffix fits tail) index gap out []) := by
  have bitEq : widen ∘ AlphabetTape.binaryCell 4 = AlphabetTape.binaryCell 5 := by
    funext b
    cases b <;> rfl
  rw [comparisonTape_eq]
  simp only [marks, List.map_nil, List.nil_append, suffixField, List.map_append, List.map_map,
    List.map_cons, bitEq]
  exact leave_flag_run pending true (suffixCells suffix fits tail) (numeralSide index gap out [])

theorem return_round_odd (body : AlphabetMachine 7) (pending suffix : Word) (fits : Bool) (tail : List (Cell 6))
    (index gap fuel : Nat) (out : Word) {answer : Bool} {result : AlphabetTape 7}
    (ran : body.runFrom fuel body.start (comparisonTape [] pending false (suffixField suffix fits tail) index gap out []) =
      some (answer, result)) :
    (returnRound body).runFrom (2 * pending.length + 9 + fuel) (returnRound body).start
      (comparisonTape (pending ++ [true]) suffix fits tail index gap out []) = some (answer, result) := by
  have found := find_last_run pending suffix true fits tail index gap out
  have take := isolate_odd_run pending suffix fits tail index gap out
  have visited := (leaveFlag true).link_continue body (fun _ => some body.start) take rfl ran
  let picked := L (mark' true :: suffixCells suffix fits tail) ((marks pending).reverse ++ 3 :: numeralSide index gap out [])
  have pickedRun : isOdd.runFrom 1 isOdd.start picked = some (true, picked) := rfl
  have selected := choose_true isOdd (leaveFlag false) (oddCase body) pickedRun visited
  have result := choose_true findLast stopReturn (chooseAfter isOdd (leaveFlag false) (oddCase body)) found selected
  have time : (pending ++ [true]).length + 4 + (1 + (pending.length + 3 + fuel)) =
      2 * pending.length + 9 + fuel := by simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rwa [time] at result

theorem return_round_even (body : AlphabetMachine 7) (pending suffix : Word) (fits : Bool) (tail : List (Cell 6))
    (index gap : Nat) (out : Word) :
    (returnRound body).runFrom (2 * pending.length + 9) (returnRound body).start
      (comparisonTape (pending ++ [false]) suffix fits tail index gap out []) =
    some (true, comparisonTape pending (false :: suffix) fits tail index gap out []) := by
  have found := find_last_run pending suffix false fits tail index gap out
  have leave := leave_flag_run pending false (suffixCells suffix fits tail) (numeralSide index gap out [])
  let picked := L (mark' false :: suffixCells suffix fits tail) ((marks pending).reverse ++ 3 :: numeralSide index gap out [])
  have pickedRun : isOdd.runFrom 1 isOdd.start picked = some (false, picked) := rfl
  have selected := choose_false isOdd (leaveFlag false) (oddCase body) pickedRun leave
  have ran := choose_true findLast stopReturn (chooseAfter isOdd (leaveFlag false) (oddCase body)) found selected
  have time : (pending ++ [false]).length + 4 + (1 + (pending.length + 3)) =
      2 * pending.length + 9 := by simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [time] at ran
  have target : R (3 :: (marks pending ++ newSelected false :: suffixCells suffix fits tail))
       (numeralSide index gap out []) = comparisonTape pending (false :: suffix) fits tail index gap out [] := by
    rw [comparisonTape_eq]
    simp only [suffixCells, List.map_cons, List.append_assoc, List.cons_append]
    rfl
  simp only [Bool.false_eq_true, ite_false, target] at ran
  exact ran

theorem return_round_end (body : AlphabetMachine 7) (suffix : Word) (fits : Bool) (tail : List (Cell 6))
    (index gap : Nat) (out : Word) :
    (returnRound body).runFrom 6 (returnRound body).start (comparisonTape [] suffix fits tail index gap out []) =
    some (false, comparisonTape [] suffix fits tail index gap out []) := by
  have found := find_last_end suffix fits tail index gap out
  have stop : stopReturn.runFrom 2 stopReturn.start (L (3 :: suffixCells suffix fits tail) (numeralSide index gap out [])) =
      some (false, comparisonTape [] suffix fits tail index gap out []) := by
    rw [comparisonTape_eq]
    rfl
  exact choose_false findLast stopReturn (chooseAfter isOdd (leaveFlag false) (oddCase body)) found stop


/-- Leave the selected odd flag and its processed suffix as ordinary bits.
The unvisited lower-address flags remain marked. -/
abbrev unmarkBoundary : AlphabetMachine 7 where
  states := 6
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | 2 => if a = 0 then .step 3 2 .left else .step 2 a .left
    | 3 => if isMark a then .step 3 (restorePrefix true a) .left else .step 4 a .right
    | 4 => if a = 3 then .step 5 a .right else .step 4 a .right
    | _ => .halt true

def unmarkBoundaryFuel (prefixLength suffixLength : Nat) : Nat :=
  2 * (prefixLength + suffixLength) + 7

private theorem unmark_boundary_span (pending suffix : Word) (fits : Bool) (left right : List C) (nonempty : right ≠ []) :
    unmarkBoundary.runFrom (unmarkBoundaryFuel pending.length suffix.length) unmarkBoundary.start
      (R (3 :: (marks pending ++ 0 :: (marks suffix ++ fence fits :: left))) right) =
    some (true, R (3 :: (marks pending ++ 2 :: (bits suffix ++ fence fits :: left))) right) := by
  let before := marks pending
  let after := marks suffix
  let rest := fence fits :: left
  have enter : unmarkBoundary.Steps 2 unmarkBoundary.start
      (R (3 :: (before ++ 0 :: (after ++ rest))) right)
      (2 : Fin 6) (L (before ++ 0 :: (after ++ rest)) (3 :: right)) := by
    cases right with
    | nil => exact (nonempty rfl).elim
    | cons a as =>
      exact .step (write := a) (direction := .left) rfl
        (.step (write := 3) (direction := .left) rfl (.refl _ _))
  have skip := unmarkBoundary.sweepLeft (2 : Fin 6) id before (0 :: (after ++ rest)) (3 :: right) (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  simp only [List.map_id_fun, id_eq] at skip
  have boundary := AlphabetMachine.Steps.one (M := unmarkBoundary)
    (t := L (0 :: (after ++ rest)) (before.reverse ++ 3 :: right))
    (show unmarkBoundary.transition (2 : Fin 6) 0 = .step (3 : Fin 6) 2 .left from rfl)
  have erase := unmarkBoundary.sweepLeft (3 : Fin 6) (restorePrefix true) after rest
    (2 :: (before.reverse ++ 3 :: right)) (by
      intro a ha
      change (if isMark a then _ else _) = _
      exact ite_eq_left (marks_valid suffix a ha).1)
  have mapEq : restorePrefix true ∘ (widen ∘ mark) = AlphabetTape.binaryCell 5 := by
    funext b
    cases b <;> rfl
  have restore : after.reverse.map (restorePrefix true) = (bits suffix).reverse := by
    simp only [after, marks, List.map_reverse, List.map_map, mapEq]
  rw [restore] at erase
  have turn := AlphabetMachine.Steps.one (M := unmarkBoundary)
    (t := L rest ((bits suffix).reverse ++ 2 :: (before.reverse ++ 3 :: right)))
    (show unmarkBoundary.transition (3 : Fin 6) (fence fits) = .step (4 : Fin 6) (fence fits) .right by
      cases fits <;> rfl)
  let crossed := (bits suffix).reverse ++ 2 :: before.reverse
  have back := unmarkBoundary.sweepRight (4 : Fin 6) id crossed rest (3 :: right) (by
    intro a ha
    change (if a = 3 then _ else _) = _
    apply ite_eq_right
    rcases List.mem_append.mp ha with raw | next
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp raw)
      cases b <;> decide
    · rcases List.mem_cons.mp next with rfl | marked
      · decide
      · exact (marks_valid pending a (List.mem_reverse.mp marked)).2)
  have shape : crossed.reverse ++ rest = before ++ 2 :: (bits suffix ++ rest) := by
    simp [crossed, List.reverse_append, List.append_assoc]
  have rewound : unmarkBoundary.Steps crossed.length (4 : Fin 6)
      (R rest ((bits suffix).reverse ++ 2 :: (before.reverse ++ 3 :: right)))
      (4 : Fin 6) (R (before ++ 2 :: (bits suffix ++ rest)) (3 :: right)) := by
    simp only [List.map_id_fun, id_eq, shape] at back
    simpa only [crossed, List.append_assoc, List.cons_append] using back
  have finish := AlphabetMachine.Steps.one (M := unmarkBoundary)
    (t := R (before ++ 2 :: (bits suffix ++ rest)) (3 :: right))
    (show unmarkBoundary.transition (4 : Fin 6) 3 = .step (5 : Fin 6) 3 .right from rfl)
  exact ((((((enter.trans skip).trans boundary).trans erase).trans turn).trans rewound).trans finish).runFrom
    (show unmarkBoundary.transition (5 : Fin 6) _ = .halt true from rfl) (by
      simp only [unmarkBoundaryFuel, crossed, before, after, marks, List.length_reverse, List.length_map,
        List.length_append, List.length_cons]
      omega)

theorem unmark_boundary_run (pending suffix : Word) (fits : Bool) (tail : List (Cell 6))
    (index gap : Nat) (out : Word) :
    unmarkBoundary.runFrom (unmarkBoundaryFuel pending.length suffix.length) unmarkBoundary.start
      (boundaryTape pending suffix [] fits tail index gap out []) =
    some (true, comparisonTape pending (true :: suffix) fits tail index gap out []) := by
  rw [boundaryTape_eq, comparisonTape_eq]
  simp only [List.map_nil, List.append_nil, List.map_cons, List.append_assoc, List.cons_append]
  exact unmark_boundary_span pending suffix fits (tail.map widen) (numeralSide index gap out [])
    (numeralSide_ne_nil index gap out [])

end FO2PO.Decoding.GuardedWord.FormulaThresholdCursor
