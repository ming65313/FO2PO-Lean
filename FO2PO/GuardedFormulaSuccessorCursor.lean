import FO2PO.GuardedFormulaAddressNext

/-! The successor writer stores a boundary in the address marks. False marks
are the carry branches still to revisit, and true marks belong to the
equality suffix of the current branch. -/
namespace FO2PO.Decoding.GuardedWord.FormulaSuccessorCursor

open FO2PO.Statements
open FormulaComparison

private abbrev C := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev widen := AlphabetTape.liftCell (show 6 ≤ 7 by decide)
private abbrev bits (w : Word) : List C := w.map (AlphabetTape.binaryCell 5)

def returnAddress (pending suffix : Nat) : Word :=
  List.replicate pending false ++ List.replicate suffix true

def branchTail (suffix : Nat) (tail : List (Cell 6)) : List (Cell 6) :=
  List.replicate suffix 6 ++ 4 :: tail

private def workspace (index gap : Nat) (out : Word) : List C :=
  bits (encodeNat index) ++ (List.replicate gap 0 ++ 4 :: bits out)

private theorem workspace_nonempty (index gap : Nat) (out : Word) : workspace index gap out ≠ [] := by
  simp [workspace]

private def flag (b : Bool) : C := if b then 6 else 5

private theorem tape_view (done todo : Word) (fits : Bool) (index gap : Nat) (out : Word)
    (tail : List (Cell 6)) :
    comparisonTape done todo fits tail index gap out [] =
      R (3 :: (done.map flag ++ bits todo ++ (if fits then 4 else 0) :: tail.map widen))
        (workspace index gap out) := by
  have markedEq : widen ∘ (fun b : Bool => (if b then 6 else 5 : Cell 6)) = flag := by
    funext b
    cases b <;> rfl
  have bitEq : widen ∘ AlphabetTape.binaryCell 4 = AlphabetTape.binaryCell 5 := by
    funext b
    cases b <;> rfl
  have delimiterEq : widen (if fits then 4 else 0 : Cell 6) = (if fits then 4 else 0 : C) := by
    cases fits <;> rfl
  unfold comparisonTape
  rw [FormulaIndex.indexTape_eq]
  change R (3 :: List.map widen ((done.map (fun b : Bool => (if b then 6 else 5 : Cell 6))) ++
    todo.map (AlphabetTape.binaryCell 4) ++ (if fits then 4 else 0) :: tail))
    (bits (encodeNat index) ++ (List.replicate gap 0 ++ 4 :: (bits out ++ []))) = _
  simp only [List.map_append, List.map_map, List.map_cons, markedEq, bitEq, delimiterEq,
    List.append_nil, workspace]

private theorem return_address_view (pending suffix index gap : Nat) (out : Word) (tail : List (Cell 6)) :
    comparisonTape (returnAddress pending suffix) [] true tail index gap out [] =
      R (3 :: (List.replicate pending 5 ++ List.replicate suffix 6 ++ 4 :: tail.map widen))
        (workspace index gap out) := by
  rw [tape_view]
  simp [returnAddress, flag, List.append_assoc]

private theorem branch_address_view (i j index gap : Nat) (out : Word) (tail : List (Cell 6)) :
    comparisonTape [] (List.replicate i false) false (branchTail j tail) index gap out [] =
      R (3 :: (List.replicate i 1 ++ 0 :: (List.replicate j 6 ++ 4 :: tail.map widen)))
        (workspace index gap out) := by
  rw [tape_view]
  simp only [branchTail, List.map_append, List.map_replicate, List.map_nil, List.nil_append, List.map_cons]
  rfl

/-- Temporarily turn the last false mark into a delimiter. The false
digits before it become available to the ordinary address counter. -/
def isolateReturnBranch : AlphabetMachine 7 where
  states := 7
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | 2 => if a = 5 then .step 2 1 .left else .step 3 a .right
    | 3 => if a = 3 then .step 6 a .right else .step 4 0 .right
    | 4 => if a = 3 then .step 5 a .right else .step 4 a .right
    | 5 => .halt true
    | _ => .halt false

def isolateFuel (pending : Nat) : Nat := 2 * pending + 6

private theorem isolate_span (i : Nat) (border : C) (notMark : border ≠ 5) (tail right : List C)
    (nonempty : right ≠ []) :
    isolateReturnBranch.runFrom (isolateFuel (i + 1)) isolateReturnBranch.start
      (R (3 :: (List.replicate (i + 1) 5 ++ border :: tail)) right) =
    some (true, R (3 :: (List.replicate i 1 ++ 0 :: border :: tail)) right) := by
  let old := List.replicate (i + 1) (5 : C)
  let first := List.replicate i (1 : C)
  let fence := border :: tail
  let M := isolateReturnBranch
  have enter : M.Steps 2 M.start (R (3 :: (old ++ fence)) right) (2 : Fin 7)
      (L (old ++ fence) (3 :: right)) := by
    cases right with
    | nil => exact (nonempty rfl).elim
    | cons a more =>
      exact .step (write := a) (direction := .left) rfl
        (.step (write := 3) (direction := .left) rfl (.refl _ _))
  have forward := M.sweepLeft (2 : Fin 7) (fun _ => 1) old fence (3 :: right) (by
    intro a ha
    obtain rfl := List.eq_of_mem_replicate ha
    rfl)
  have crossed : M.Steps (i + 1) (2 : Fin 7) (L (old ++ fence) (3 :: right))
      (2 : Fin 7) (L fence (1 :: (first ++ 3 :: right))) := by
    simp only [old, List.map_const', List.length_reverse, List.length_replicate] at forward
    simpa only [old, first, List.replicate_succ, List.cons_append] using forward
  have turn : M.Steps 1 (2 : Fin 7) (L fence (1 :: (first ++ 3 :: right)))
      (3 : Fin 7) (R fence (1 :: (first ++ 3 :: right))) := by
    apply AlphabetMachine.Steps.one (M := M) (a := border) (d := .right)
    change (if border = 5 then _ else _) = _
    exact ite_eq_right notMark
  have mark := AlphabetMachine.Steps.one (M := M) (t := R fence (1 :: (first ++ 3 :: right)))
    (show M.transition (3 : Fin 7) 1 = .step (4 : Fin 7) 0 .right from rfl)
  have backward := M.sweepRight (4 : Fin 7) id first (0 :: fence) (3 :: right) (by
    intro a ha
    obtain rfl := List.eq_of_mem_replicate ha
    rfl)
  have rev : first.reverse = first := by simp [first]
  simp only [List.map_id_fun, id_eq, rev] at backward
  have finish := AlphabetMachine.Steps.one (M := M) (t := R (first ++ 0 :: fence) (3 :: right))
    (show M.transition (4 : Fin 7) 3 = .step (5 : Fin 7) 3 .right from rfl)
  have path := ((((enter.trans crossed).trans turn).trans mark).trans backward).trans finish
  exact path.runFrom
    (show M.transition (5 : Fin 7) _ = .halt true from rfl)
    (by simp only [first, List.length_replicate, isolateFuel]; omega)

theorem isolate_return_branch_run (i j index gap : Nat) (out : Word) (tail : List (Cell 6)) :
    isolateReturnBranch.runFrom (isolateFuel (i + 1)) isolateReturnBranch.start
      (comparisonTape (returnAddress (i + 1) j) [] true tail index gap out []) =
    some (true, comparisonTape [] (List.replicate i false) false (branchTail j tail) index gap out []) := by
  rw [return_address_view, branch_address_view]
  cases j with
  | zero =>
    simpa only [List.replicate_zero, List.nil_append, List.append_nil] using isolate_span i 4 (by decide) (tail.map widen) (workspace index gap out)
      (workspace_nonempty index gap out)
  | succ j =>
    simpa only [List.replicate_succ, List.cons_append, List.append_assoc] using
      isolate_span i 6 (by decide) (List.replicate j 6 ++ 4 :: tail.map widen)
        (workspace index gap out) (workspace_nonempty index gap out)

theorem isolate_return_end (j index gap : Nat) (out : Word) (tail : List (Cell 6)) :
    isolateReturnBranch.runFrom (isolateFuel 0) isolateReturnBranch.start
      (comparisonTape (returnAddress 0 j) [] true tail index gap out []) =
    some (false, comparisonTape (returnAddress 0 j) [] true tail index gap out []) := by
  rw [return_address_view]
  have someCell := workspace_nonempty index gap out
  generalize workspace index gap out = right at *
  cases right with
  | nil => contradiction
  | cons a as => cases j <;> rfl

/-- Recover the selected digit as a true mark and clear the marks of the
equality suffix, leaving just that suffix to be visited. -/
def reopenEqualitySuffix : AlphabetMachine 7 where
  states := 6
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | 2 => if a = 0 then .step 3 6 .left else .step 2 a .left
    | 3 => if a = 4 then .step 4 a .right else .step 3 2 .left
    | 4 => if a = 3 then .step 5 a .right else .step 4 a .right
    | _ => .halt true

def reopenFuel (before suffix : Nat) : Nat := 2 * (before + suffix) + 7

private theorem reopen_span (i j : Nat) (left right : List C) (nonempty : right ≠ []) :
    reopenEqualitySuffix.runFrom (reopenFuel i j) reopenEqualitySuffix.start
      (R (3 :: (List.replicate i 5 ++ 0 :: (List.replicate j 6 ++ 4 :: left))) right) =
    some (true, R (3 :: (List.replicate i 5 ++ 6 :: (List.replicate j 2 ++ 4 :: left))) right) := by
  let first := List.replicate i (5 : C)
  let visited := List.replicate j (6 : C)
  let suffix := List.replicate j (2 : C)
  let fence := 4 :: left
  let M := reopenEqualitySuffix
  have enter : M.Steps 2 M.start (R (3 :: (first ++ 0 :: (visited ++ fence))) right) (2 : Fin 6)
      (L (first ++ 0 :: (visited ++ fence)) (3 :: right)) := by
    cases right with
    | nil => exact (nonempty rfl).elim
    | cons a as =>
      exact .step (write := a) (direction := .left) rfl
        (.step (write := 3) (direction := .left) rfl (.refl _ _))
  have skip := M.sweepLeft (2 : Fin 6) id first (0 :: (visited ++ fence)) (3 :: right) (by
    intro a ha
    obtain rfl := List.eq_of_mem_replicate ha
    rfl)
  have firstRev : first.reverse = first := by simp [first]
  simp only [List.map_id_fun, id_eq, firstRev] at skip
  have border := AlphabetMachine.Steps.one (M := M) (t := L (0 :: (visited ++ fence)) (first ++ 3 :: right))
    (show M.transition (2 : Fin 6) 0 = .step (3 : Fin 6) 6 .left from rfl)
  have clean := M.sweepLeft (3 : Fin 6) (fun _ => 2) visited fence (6 :: (first ++ 3 :: right)) (by
    intro a ha
    obtain rfl := List.eq_of_mem_replicate ha
    rfl)
  simp only [List.map_const', List.length_reverse, visited, List.length_replicate] at clean
  have turn := AlphabetMachine.Steps.one (M := M) (t := L fence (suffix ++ 6 :: (first ++ 3 :: right)))
    (show M.transition (3 : Fin 6) 4 = .step (4 : Fin 6) 4 .right from rfl)
  let back := suffix ++ 6 :: first
  have rewind := M.sweepRight (4 : Fin 6) id back fence (3 :: right) (by
    intro a ha
    rcases List.mem_append.mp ha with hs | ho
    · obtain rfl := List.eq_of_mem_replicate hs
      rfl
    · rcases List.mem_cons.mp ho with rfl | hf
      · rfl
      · obtain rfl := List.eq_of_mem_replicate hf
        rfl)
  have reverseBack : back.reverse = first ++ 6 :: suffix := by
    simp [back, firstRev, suffix, List.reverse_append, List.append_assoc]
  simp only [List.map_id_fun, id_eq, reverseBack] at rewind
  have rejoined : M.Steps back.length (4 : Fin 6) (R fence (suffix ++ 6 :: (first ++ 3 :: right)))
      (4 : Fin 6) (R (first ++ 6 :: (suffix ++ fence)) (3 :: right)) := by
    simpa only [back, List.append_assoc, List.cons_append] using rewind
  have finish := AlphabetMachine.Steps.one (M := M) (t := R (first ++ 6 :: (suffix ++ fence)) (3 :: right))
    (show M.transition (4 : Fin 6) 3 = .step (5 : Fin 6) 3 .right from rfl)
  have path := (((((enter.trans skip).trans border).trans clean).trans turn).trans rejoined).trans finish
  exact path.runFrom (show M.transition (5 : Fin 6) _ = .halt true from rfl)
    (by simp only [reopenFuel, back, first, suffix, List.length_append, List.length_cons, List.length_replicate]; omega)

theorem reopen_equality_suffix_run (i j index gap : Nat) (out : Word) (tail : List (Cell 6)) :
    reopenEqualitySuffix.runFrom (reopenFuel i j) reopenEqualitySuffix.start
      (comparisonTape (List.replicate i false) [] false (branchTail j tail) index gap out []) =
    some (true, comparisonTape (List.replicate i false ++ [true]) (List.replicate j true)
      true tail index gap out []) := by
  rw [tape_view, tape_view]
  have bitTrue : AlphabetTape.binaryCell 5 true = (2 : C) := rfl
  have oldTail : List.map widen (branchTail j tail) = List.replicate j 6 ++ 4 :: tail.map widen := by
    simp only [branchTail, List.map_append, List.map_cons, List.map_replicate]
    rfl
  rw [oldTail]
  simpa only [flag, List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.append_nil,
    List.nil_append, List.append_assoc, List.singleton_append, List.cons_append, bitTrue,
    Bool.false_eq_true, ite_false, ite_true] using
    reopen_span i j (tail.map widen) (workspace index gap out) (workspace_nonempty index gap out)

end FO2PO.Decoding.GuardedWord.FormulaSuccessorCursor
