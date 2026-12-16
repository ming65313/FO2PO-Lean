import FO2PO.GuardedTokenMove

/-! Join a newly translated word to the suffix on its right. Copy from the
rightmost bit first, using one movable divider inside the blank gap. -/
namespace FO2PO.Decoding.GuardedWord.OutputJoin

open Statements

private abbrev WorkCell := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev cells (w : Word) := w.map bit
private abbrev divider : WorkCell := 5
private def isBit (a : WorkCell) : Bool := a == bit false || a == bit true

abbrev machine : AlphabetMachine 7 where
  states := 11
  start := 7
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => if a = 0 then .step 1 0 .left
           else if a = bit false then .step 2 0 .right
           else if a = bit true then .step 3 0 .right
           else if isBoundary a then .step 5 a .right else .halt false
    | 2 => if a = 0 then .step 2 a .right
           else if a = divider then .step 4 (bit false) .left else .halt false
    | 3 => if a = 0 then .step 3 a .right
           else if a = divider then .step 4 (bit true) .left else .halt false
    | 4 => if a = 0 then .step 0 divider .stay else .halt false
    | 5 => if a = 0 then .step 5 a .right
           else if a = divider then .step 6 0 .left else .halt false
    | 6 => if a = 0 then .step 6 a .left
           else if isBoundary a then .step 10 a .right else .halt false
    | 7 => if a = 0 then .step 7 a .right
           else if isBit a then .step 8 a .stay else .halt false
    | 8 => if isBit a then .step 8 a .right
           else if a = 0 then .step 9 a .stay else .halt false
    | 9 => if a = 0 then .step 9 a .right else .step 4 a .left
    | _ => .halt true

private def carry (b : Bool) : Fin 11 := if b then 3 else 2

private theorem sweepBlanksRight (q : Fin 11) (count : Nat) (left right : List WorkCell)
    (command : machine.transition q 0 = .step q 0 .right) :
    machine.Steps count q (R left (List.replicate count 0 ++ right))
      q (R (List.replicate count 0 ++ left) right) := by
  simpa only [List.length_replicate, List.reverse_replicate, List.map_id] using
    (machine.sweepRight q id (List.replicate count 0) left right (fun a h => List.eq_of_mem_replicate h ▸ command))

private theorem sweepBlanksLeft (q : Fin 11) (count : Nat) (left right : List WorkCell)
    (command : machine.transition q 0 = .step q 0 .left) :
    machine.Steps count q (L (List.replicate count 0 ++ left) right)
      q (L left (List.replicate count 0 ++ right)) := by
  simpa only [List.length_replicate, List.reverse_replicate, List.map_id] using
    (machine.sweepLeft q id (List.replicate count 0) left right (fun a h => List.eq_of_mem_replicate h ▸ command))

private theorem copyBit (b : Bool) (rest : Word) (gap : Nat) (left right : List WorkCell) :
    machine.Steps (2 * gap + 4) 0 (R (List.replicate gap 0 ++ cells (b :: rest) ++ left) (divider :: right))
      0 (R (List.replicate gap 0 ++ cells rest ++ left) (divider :: bit b :: right)) := by
  let before := cells rest ++ left
  let blanks := List.replicate gap (0 : WorkCell)
  have begin : machine.Steps 1 0 (R (blanks ++ bit b :: before) (divider :: right))
      1 (L (blanks ++ bit b :: before) (divider :: right)) :=
    .one (a := divider) (d := .left) rfl
  have find := sweepBlanksLeft 1 gap (bit b :: before) (divider :: right) rfl
  have read : machine.Steps 1 1 (L (bit b :: before) (blanks ++ divider :: right))
      (carry b) (R (0 :: before) (blanks ++ divider :: right)) := by
    apply AlphabetMachine.Steps.one (a := 0) (d := .right)
    cases b <;> rfl
  have cross := sweepBlanksRight (carry b) gap (0 :: before) (divider :: right) (by cases b <;> rfl)
  have write : machine.Steps 1 (carry b) (R (blanks ++ 0 :: before) (divider :: right))
      4 (L (blanks ++ 0 :: before) (bit b :: right)) := by
    apply AlphabetMachine.Steps.one (a := bit b) (d := .left)
    cases b <;> rfl
  have moveBlank : blanks ++ 0 :: before = 0 :: (blanks ++ before) := by
    change List.replicate gap 0 ++ 0 :: before = _
    rw [show (0 : WorkCell) :: before = [0] ++ before from rfl, ← List.append_assoc, ← List.replicate_succ']
    rfl
  have place : machine.Steps 1 4 (L (blanks ++ 0 :: before) (bit b :: right))
      0 (R (blanks ++ before) (divider :: bit b :: right)) := by
    rw [moveBlank]
    exact .one (a := divider) (d := .stay) rfl
  have trace := begin.trans (find.trans (read.trans (cross.trans (write.trans place))))
  have time : 1 + (gap + (1 + (gap + (1 + 1)))) = 2 * gap + 4 := by omega
  rw [time] at trace
  simp only [blanks, before, List.append_assoc, List.map_cons, List.cons_append] at trace ⊢
  exact trace

private theorem copyAll (rest : Word) (gap : Nat) (left right : List WorkCell) :
    machine.Steps (rest.length * (2 * gap + 4)) 0
      (R (List.replicate gap 0 ++ cells rest ++ left) (divider :: right))
      0 (R (List.replicate gap 0 ++ left) (divider :: (cells rest.reverse ++ right))) := by
  induction rest generalizing right with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, List.map_nil, List.append_nil, List.nil_append, List.reverse_nil]
    exact .refl _ _
  | cons b rest ih =>
    have time : (rest.length + 1) * (2 * gap + 4) = (2 * gap + 4) + rest.length * (2 * gap + 4) := by
      rw [Nat.succ_mul]
      exact Nat.add_comm _ _
    simp only [List.length_cons, time, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append]
    have trace := (copyBit b rest gap left right).trans (ih (bit b :: right))
    simp only [List.map_cons, List.cons_append, List.append_assoc] at trace
    exact trace

private theorem prepare (w : Word) (leftGap gap : Nat) (left : List WorkCell) (first : WorkCell)
    (right : List WorkCell) (nonempty : 0 < w.length) (occupied : first ≠ 0) :
    machine.Steps (leftGap + w.length + (gap + 1) + 4) 7
      (R left (List.replicate leftGap 0 ++ (cells w ++ (List.replicate (gap + 1) 0 ++ first :: right))))
      0 (R (List.replicate gap 0 ++ cells w.reverse ++ (List.replicate leftGap 0 ++ left)) (divider :: first :: right)) := by
  let past := List.replicate leftGap (0 : WorkCell) ++ left
  let tail := List.replicate (gap + 1) (0 : WorkCell) ++ first :: right
  let unwritten := cells w
  have seek := sweepBlanksRight 7 leftGap left (unwritten ++ tail) rfl
  have enter : machine.Steps 1 7 (R past (unwritten ++ tail)) 8 (R past (unwritten ++ tail)) := by
    apply AlphabetMachine.Steps.one (a := (R past (unwritten ++ tail)).head) (d := .stay)
    cases w with
    | nil => simp at nonempty
    | cons b rest => cases b <;> rfl
  have cross := machine.sweepRight 8 id unwritten past tail (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  simp only [List.map_id] at cross
  have gapEntry : machine.Steps 1 8 (R (unwritten.reverse ++ past) tail) 9 (R (unwritten.reverse ++ past) tail) :=
    .one (a := 0) (d := .stay) rfl
  have find := sweepBlanksRight 9 (gap + 1) (unwritten.reverse ++ past) (first :: right) rfl
  have back : machine.Steps 1 9
      (R (List.replicate (gap + 1) 0 ++ (unwritten.reverse ++ past)) (first :: right)) 4
      (L (List.replicate (gap + 1) 0 ++ (unwritten.reverse ++ past)) (first :: right)) := by
    apply AlphabetMachine.Steps.one (a := first) (d := .left)
    change (if first = 0 then AlphabetAction.step (9 : Fin 11) first .right else .step 4 first .left) = _
    simp [occupied]
  have place : machine.Steps 1 4
      (L (List.replicate (gap + 1) 0 ++ (unwritten.reverse ++ past)) (first :: right))
      0 (R (List.replicate gap 0 ++ cells w.reverse ++ past) (divider :: first :: right)) := by
    have written : unwritten.reverse = cells w.reverse := by simp [unwritten, List.map_reverse]
    rw [← written, List.append_assoc]
    exact .one (a := divider) (d := .stay) rfl
  have trace := seek.trans (enter.trans (cross.trans (gapEntry.trans (find.trans (back.trans place)))))
  have time : leftGap + (1 + (w.length + (1 + (gap + 1 + (1 + 1))))) = leftGap + w.length + (gap + 1) + 4 := by omega
  simp only [unwritten, List.length_map, time] at trace
  exact trace

private theorem finish (space : Nat) (wall : WorkCell) (left right : List WorkCell)
    (boundary : isBoundary wall = true) :
    machine.Steps (3 * space + 4) 0 (R (List.replicate space 0 ++ wall :: left) (divider :: right))
      10 (R (wall :: left) (List.replicate (space + 1) 0 ++ right)) := by
  let blanks := List.replicate space (0 : WorkCell)
  have occupied : wall ≠ 0 := by
    intro eq
    subst wall
    contradiction
  have begin : machine.Steps 1 0 (R (blanks ++ wall :: left) (divider :: right))
      1 (L (blanks ++ wall :: left) (divider :: right)) := .one (a := divider) (d := .left) rfl
  have first := sweepBlanksLeft 1 space (wall :: left) (divider :: right) rfl
  have turn : machine.Steps 1 1 (L (wall :: left) (blanks ++ divider :: right))
      5 (R (wall :: left) (blanks ++ divider :: right)) := by
    have wallType : wall ≠ bit false ∧ wall ≠ bit true := by
      have valid : ∀ a : WorkCell, isBoundary a = true → a ≠ bit false ∧ a ≠ bit true := by decide
      exact valid wall boundary
    apply AlphabetMachine.Steps.one (a := wall) (d := .right)
    change (if wall = 0 then AlphabetAction.step (1 : Fin 11) 0 .left
      else if wall = bit false then .step 2 0 .right else if wall = bit true then .step 3 0 .right
      else if isBoundary wall then .step 5 wall .right else .halt false) = _
    simp [occupied, wallType.1, wallType.2, boundary]
  have advance := sweepBlanksRight 5 space (wall :: left) (divider :: right) rfl
  have erase : machine.Steps 1 5 (R (blanks ++ wall :: left) (divider :: right))
      6 (L (blanks ++ wall :: left) (0 :: right)) := .one (a := 0) (d := .left) rfl
  have back := sweepBlanksLeft 6 space (wall :: left) (0 :: right) rfl
  have stop : machine.Steps 1 6 (L (wall :: left) (blanks ++ 0 :: right))
      10 (R (wall :: left) (List.replicate (space + 1) 0 ++ right)) := by
    rw [List.replicate_succ', List.append_assoc]
    apply AlphabetMachine.Steps.one (a := wall) (d := .right)
    change (if wall = 0 then AlphabetAction.step (6 : Fin 11) wall .left
      else if isBoundary wall then .step 10 wall .right else .halt false) = _
    simp [occupied, boundary]
  have trace := begin.trans (first.trans (turn.trans (advance.trans (erase.trans (back.trans stop)))))
  have time : 1 + (space + (1 + (space + (1 + (space + 1))))) = 3 * space + 4 := by omega
  rw [time] at trace
  exact trace

def fuel (left size gap : Nat) : Nat := left + size + (gap + 1) + 4 + size * (2 * gap + 4) + (3 * (gap + left) + 5)

/-- For a nonempty new word and a suffix that starts on a nonblank cell,
close the intervening positive blank gap and return to the left boundary. -/
theorem run (w : Word) (leftGap gap : Nat) (wall first : Cell 7) (left right : List (Cell 7))
    (boundary : isBoundary wall = true) (nonempty : 0 < w.length) (occupied : first ≠ 0) :
    machine.runFrom (fuel leftGap w.length gap) machine.start
      (R (wall :: left) (List.replicate leftGap 0 ++ (cells w ++ (List.replicate (gap + 1) 0 ++ first :: right)))) =
      some (true, R (wall :: left) (List.replicate (gap + leftGap + 1) 0 ++ (cells w ++ first :: right))) := by
  have copy := copyAll w.reverse gap (List.replicate leftGap 0 ++ wall :: left) (first :: right)
  simp only [List.reverse_reverse, List.length_reverse] at copy
  have ends := finish (gap + leftGap) wall left (cells w ++ first :: right) boundary
  rw [← List.replicate_append_replicate, List.append_assoc] at ends
  have trace := (prepare w leftGap gap (wall :: left) first right nonempty occupied).trans (copy.trans ends)
  exact trace.runFrom rfl (by unfold fuel; omega)

theorem fuel_le {left size gap leftBound sizeBound gapBound : Nat}
    (l : left ≤ leftBound) (s : size ≤ sizeBound) (g : gap ≤ gapBound) :
    fuel left size gap ≤ fuel leftBound sizeBound gapBound := by
  have copy := Nat.mul_le_mul s (show 2 * gap + 4 ≤ 2 * gapBound + 4 by omega)
  unfold fuel
  omega

private theorem rightLength (left xs : List WorkCell) (nonempty : 0 < xs.length) :
    (R left xs).right.length + 1 = xs.length := by
  cases xs with
  | nil => simp at nonempty
  | cons a rest => rfl

def translateAppend : AlphabetMachine 7 :=
  TokenMove.moveTranslateAndReturn.link machine fun b => if b then some machine.start else none

def translationSpace (size space : Nat) : Nat := size + space + (2 * TokenMove.translateFuel size + 3)

def appendFuel (size space : Nat) : Nat :=
  2 * TokenMove.translateFuel size + 3 + fuel (translationSpace size space) (80 * size) (translationSpace size space)

theorem appendFuel_mono {size space capacity : Nat} (bound : space ≤ capacity) :
    appendFuel size space ≤ appendFuel size capacity := by
  have extent : translationSpace size space ≤ translationSpace size capacity := by unfold translationSpace; omega
  exact Nat.add_le_add_left (fuel_le extent (Nat.le_refl _) extent) _

theorem appendFuel_bound {size space extent : Nat} (bound : translationSpace size space ≤ extent) :
    size + 3 + appendFuel size space ≤ extent + 3 + (extent + fuel extent (80 * extent) extent) := by
  have sizeBound : size ≤ extent := by unfold translationSpace at bound; omega
  have translateBound : 2 * TokenMove.translateFuel size + 3 ≤ extent := by unfold translationSpace at bound; omega
  have join := fuel_le bound (Nat.mul_le_mul_left 80 sizeBound) bound
  unfold appendFuel
  omega

/-- Translate a restored token and prepend the result to the written suffix.
The new blank gap loses at most twice the local translation budget. -/
theorem translateAppend_run (token : Token n) (space : Nat) (wall first : Cell 7) (left right : List (Cell 7))
    (boundary : isBoundary wall = true) (occupied : first ≠ 0) (room : TokenMove.requiredGap token.source.length ≤ space) :
    ∃ spare, 0 < spare ∧ space ≤ spare + 2 * Token.time token.source.length ∧
      spare ≤ translationSpace token.source.length space ∧
      translateAppend.runFrom (appendFuel token.source.length space) translateAppend.start
        (R (wall :: left) (cells token.source ++ (List.replicate space 0 ++ first :: right))) =
        some (true, R (wall :: left) (List.replicate spare 0 ++ (cells token.target ++ first :: right))) := by
  obtain ⟨l, r, out, leftPositive, rightPositive, roomLeft, content, translated⟩ :=
    TokenMove.moveTranslateAndReturn_framed_run token wall left (first :: right) space boundary room
  obtain ⟨padding, padBound, form⟩ := TokenMove.translatedCells_eq out token.target r content token.target_nonempty
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : padding ≠ 0)
  rw [form] at translated
  simp only [List.append_assoc] at translated
  let input := cells token.source ++ (List.replicate space 0 ++ first :: right)
  let joinedInput := List.replicate l 0 ++ (cells token.target ++ (List.replicate (gap + 1) 0 ++ first :: right))
  have inputLength := rightLength (wall :: left) input (by simp [input]; omega)
  have intermediateLength := rightLength (wall :: left) joinedInput (by simp [joinedInput]; omega)
  have motion := TokenMove.moveTranslateAndReturn.runFrom_side_lengths_le translated
  change (wall :: left).length + (R (wall :: left) joinedInput).right.length ≤
    (wall :: left).length + (R (wall :: left) input).right.length + (2 * TokenMove.translateFuel token.source.length + 3) at motion
  dsimp only [input, joinedInput] at motion
  simp only [input, joinedInput, List.length_append, List.length_map, List.length_replicate, List.length_cons] at inputLength intermediateLength
  have extent : l + (gap + 1) ≤ translationSpace token.source.length space := by unfold translationSpace; omega
  have joined := run token.target l gap wall first left right boundary token.target_nonempty occupied
  have joinBound := fuel_le (show l ≤ translationSpace token.source.length space by omega)
    token.target_length_le (show gap ≤ translationSpace token.source.length space by omega)
  obtain ⟨extra, time⟩ := Nat.exists_eq_add_of_le joinBound
  have enough : machine.runFrom
      (fuel (translationSpace token.source.length space) (80 * token.source.length) (translationSpace token.source.length space))
      machine.start (R (wall :: left) joinedInput) =
      some (true, R (wall :: left) (List.replicate (gap + l + 1) 0 ++ (cells token.target ++ first :: right))) := by
    rw [time]
    exact machine.runFrom_add joined extra
  exact ⟨gap + l + 1, by omega, by omega, by omega,
    TokenMove.moveTranslateAndReturn.link_continue machine (fun b => if b then some machine.start else none)
      translated rfl enough⟩

end FO2PO.Decoding.GuardedWord.OutputJoin
