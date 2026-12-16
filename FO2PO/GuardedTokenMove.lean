import FO2PO.GuardedTokenScan

/-! Move a binary token through blank cells, keeping the data on either side
of its work space. Repetition makes room for the token translator. -/
namespace FO2PO.Decoding.GuardedWord.TokenMove

open Statements

private abbrev WorkCell := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev cells (w : Word) := w.map bit
private def mark (b : Bool) : WorkCell := if b then 4 else 3
private abbrev divider : WorkCell := 5
private def isBit (a : WorkCell) : Bool := a == bit false || a == bit true
private def isMarked (a : WorkCell) : Bool := a == mark false || a == mark true
private def canCross (a : WorkCell) : Bool := isBit a || a == divider

private theorem bit_valid (b : Bool) : isBit (bit b) = true := by cases b <;> rfl

private def blanks (count : Nat) (frame : Option (List WorkCell)) : List WorkCell :=
  match frame with
  | none => []
  | some right => List.replicate count 0 ++ right

private theorem readSide_blanks (count : Nat) (frame : Option (List WorkCell)) :
    AlphabetTape.readSide (blanks (count + 1) frame) = (0, blanks count frame) := by
  cases frame <;> rfl

/-- Each pass inserts one blank per input bit, plus the erased divider. -/
private abbrev pass : AlphabetMachine 7 where
  states := 10
  start := 5
  transition q a := match q.val with
    | 0 => if a = bit false then .step 1 (mark false) .right
           else if a = bit true then .step 2 (mark true) .right
           else if a = divider then .step 7 a .left else .halt false
    | 1 => if canCross a then .step 1 a .right
           else if a = 0 then .step 3 (bit false) .left else .halt false
    | 2 => if canCross a then .step 2 a .right
           else if a = 0 then .step 3 (bit true) .left else .halt false
    | 3 => if canCross a then .step 3 a .left
           else if isMarked a then .step 0 a .right else .halt false
    | 5 => if isBit a then .step 5 a .right
           else if a = 0 then .step 6 divider .left else .halt false
    | 6 => if isBit a then .step 6 a .left else .step 0 a .right
    | 7 => if isMarked a then .step 7 0 .left else .step 8 a .right
    | 8 => if a = 0 then .step 8 a .right
           else if a = divider then .step 9 0 .right else .halt false
    | 9 => .halt true
    | _ => .halt false

private def carry (b : Bool) : Fin 10 := if b then 2 else 1

private theorem copyBit (b : Bool) (done rest : Word) (left next right : List WorkCell)
    (blank : AlphabetTape.readSide next = (0, right)) :
    pass.Steps (2 * (rest.length + done.length + 1) + 3) 0
      (R (done.reverse.map mark ++ left) (cells (b :: rest) ++ divider :: (cells done ++ next)))
      0 (R ((done ++ [b]).reverse.map mark ++ left) (cells rest ++ divider :: (cells (done ++ [b]) ++ right))) := by
  let crossed := cells rest ++ divider :: cells done
  let past := mark b :: (done.reverse.map mark ++ left)
  have readable : ∀ a ∈ crossed, canCross a = true := by
    intro a h
    simp only [crossed, List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      simp [canCross, bit_valid]
    · rfl
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      simp [canCross, bit_valid]
  have start : pass.Steps 1 0 (R (done.reverse.map mark ++ left)
      (cells (b :: rest) ++ divider :: (cells done ++ next))) (carry b) (R past (crossed ++ next)) := by
    rw [show crossed ++ next = cells rest ++ divider :: (cells done ++ next) by simp [crossed, List.append_assoc]]
    apply AlphabetMachine.Steps.one (a := mark b) (d := .right)
    cases b <;> rfl
  have forward := pass.sweepRight (carry b) id crossed past next (by
    intro a ha
    have valid := readable a ha
    cases b <;> change (if canCross a then AlphabetAction.step _ a .right else _) = _ <;> simp [valid, carry])
  simp only [List.map_id] at forward
  have atBlank : AlphabetTape.pointRight (crossed.reverse ++ past) next = R (crossed.reverse ++ past) (0 :: right) := by
    simp only [R, AlphabetTape.pointRight, blank]
    rfl
  rw [atBlank] at forward
  have write : pass.Steps 1 (carry b) (R (crossed.reverse ++ past) (0 :: right))
      3 (L (crossed.reverse ++ past) (bit b :: right)) := by
    apply AlphabetMachine.Steps.one (a := bit b) (d := .left)
    cases b <;> rfl
  have back := pass.sweepLeft 3 id crossed.reverse past (bit b :: right) (by
    intro a ha
    have valid := readable a (List.mem_reverse.mp ha)
    change (if canCross a then AlphabetAction.step (3 : Fin 10) a .left else _) = _
    simp [valid])
  simp only [List.reverse_reverse, List.map_id] at back
  have advance : pass.Steps 1 3 (L past (crossed ++ bit b :: right))
      0 (R ((done ++ [b]).reverse.map mark ++ left) (cells rest ++ divider :: (cells (done ++ [b]) ++ right))) := by
    have word : crossed ++ bit b :: right = cells rest ++ divider :: (cells (done ++ [b]) ++ right) := by
      simp [crossed, List.append_assoc]
    rw [← word]
    simp only [List.reverse_append, List.reverse_singleton, List.map_cons, List.cons_append,
      List.nil_append]
    apply AlphabetMachine.Steps.one (a := mark b) (d := .right)
    cases b <;> rfl
  have size : crossed.length = rest.length + done.length + 1 := by simp [crossed]; omega
  simpa only [List.length_reverse, size, Nat.two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    using start.trans (forward.trans (write.trans (back.trans advance)))

private theorem copyAll (done rest : Word) (left : List WorkCell) (extra : Nat) (frame : Option (List WorkCell)) :
    pass.Steps (rest.length * (2 * (rest.length + done.length) + 3)) 0
      (R (done.reverse.map mark ++ left) (cells rest ++ divider :: (cells done ++ blanks (rest.length + extra) frame)))
      0 (R ((done ++ rest).reverse.map mark ++ left) (divider :: (cells (done ++ rest) ++ blanks extra frame))) := by
  induction rest generalizing done with
  | nil =>
    simpa using (AlphabetMachine.Steps.refl (M := pass) 0
      (R (done.reverse.map mark ++ left) (divider :: (cells done ++ blanks extra frame))))
  | cons b rest ih =>
    have more := ih (done ++ [b])
    simp only [List.length_cons, List.length_append, List.append_assoc,
      List.singleton_append] at more ⊢
    have count : (rest.length + 1) * (2 * (rest.length + 1 + done.length) + 3) =
        (2 * (rest.length + done.length + 1) + 3) + rest.length * (2 * (rest.length + (done.length + 1)) + 3) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have same₁ : rest.length + 1 + done.length = rest.length + done.length + 1 := by omega
      have same₂ : rest.length + (done.length + 1) = rest.length + done.length + 1 := by omega
      rw [same₁, same₂]
    rw [count]
    have room : rest.length + 1 + extra = rest.length + extra + 1 := by omega
    rw [room]
    exact (copyBit b done rest left _ _ (readSide_blanks (rest.length + extra) frame)).trans more

private theorem prepare (w : Word) (wall : WorkCell) (left tail right : List WorkCell)
    (safe : isBit wall = false) (endBlank : AlphabetTape.readSide tail = (0, right)) :
    pass.Steps (2 * w.length + 2) 5 (R (wall :: left) (cells w ++ tail))
      0 (R (wall :: left) (cells w ++ divider :: right)) := by
  have forward := pass.sweepRight 5 id (cells w) (wall :: left) tail (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  simp only [List.map_id, List.length_map] at forward
  have atBlank : AlphabetTape.pointRight ((cells w).reverse ++ wall :: left) tail =
      R ((cells w).reverse ++ wall :: left) (0 :: right) := by
    simp only [R, AlphabetTape.pointRight]
    rw [endBlank]
    rfl
  rw [atBlank] at forward
  have place : pass.Steps 1 5 (R ((cells w).reverse ++ wall :: left) (0 :: right))
      6 (L ((cells w).reverse ++ wall :: left) (divider :: right)) :=
    .one (a := divider) (d := .left) rfl
  have back := pass.sweepLeft 6 id (cells w).reverse (wall :: left) (divider :: right) (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at back
  have turn : pass.Steps 1 6 (L (wall :: left) (cells w ++ divider :: right))
      0 (R (wall :: left) (cells w ++ divider :: right)) := by
    apply AlphabetMachine.Steps.one (a := wall) (d := .right)
    change (if isBit wall then AlphabetAction.step (6 : Fin 10) wall .left else .step 0 wall .right) = _
    simp [safe]
  simpa only [Nat.two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.reduceAdd] using
    forward.trans (place.trans (back.trans turn))

private theorem finish (w : Word) (wall : WorkCell) (left right : List WorkCell) (safe : isMarked wall = false) :
    pass.Steps (2 * w.length + 3) 0 (R (w.reverse.map mark ++ wall :: left) (divider :: (cells w ++ right)))
      9 (R (List.replicate (w.length + 1) 0 ++ wall :: left) (cells w ++ right)) := by
  have begin : pass.Steps 1 0 (R (w.reverse.map mark ++ wall :: left) (divider :: (cells w ++ right)))
      7 (L (w.reverse.map mark ++ wall :: left) (divider :: (cells w ++ right))) :=
    .one (a := divider) (d := .left) rfl
  have erase := pass.sweepLeft 7 (fun _ => 0) (w.reverse.map mark) (wall :: left) (divider :: (cells w ++ right)) (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  simp only [List.map_const', List.length_map, List.length_reverse] at erase
  have turn : pass.Steps 1 7 (L (wall :: left) (List.replicate w.length 0 ++ divider :: (cells w ++ right)))
      8 (R (wall :: left) (List.replicate w.length 0 ++ divider :: (cells w ++ right))) := by
    apply AlphabetMachine.Steps.one (a := wall) (d := .right)
    change (if isMarked wall then AlphabetAction.step (7 : Fin 10) 0 .left else .step 8 wall .right) = _
    simp [safe]
  have advance := pass.sweepRight 8 id (List.replicate w.length 0) (wall :: left) (divider :: (cells w ++ right)) (by
    intro a ha
    have eq := List.eq_of_mem_replicate ha
    subst a
    rfl)
  simp only [List.length_replicate, List.reverse_replicate, List.map_id] at advance
  have clear : pass.Steps 1 8 (R (List.replicate w.length 0 ++ wall :: left) (divider :: (cells w ++ right)))
      9 (R (List.replicate (w.length + 1) 0 ++ wall :: left) (cells w ++ right)) :=
    .one (a := 0) (d := .right) rfl
  simpa only [Nat.two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.reduceAdd] using
    begin.trans (erase.trans (turn.trans (advance.trans clear)))

private def passFuel (size : Nat) : Nat := size * (2 * size + 3) + 4 * size + 6

private theorem pass_run (w : Word) (wall : WorkCell) (left tail : List WorkCell)
    (extra : Nat) (frame : Option (List WorkCell))
    (wallBit : isBit wall = false) (wallMarked : isMarked wall = false)
    (endBlank : AlphabetTape.readSide tail = (0, blanks (w.length + extra) frame)) :
    pass.runFrom (passFuel w.length) pass.start (R (wall :: left) (cells w ++ tail)) =
      some (true, R (List.replicate (w.length + 1) 0 ++ wall :: left) (cells w ++ blanks extra frame)) := by
  have copied := copyAll [] w (wall :: left) extra frame
  simp only [List.reverse_nil, List.map_nil, List.nil_append, List.length_nil, Nat.add_zero] at copied
  have trace := (prepare w wall left tail _ wallBit endBlank).trans (copied.trans (finish w wall left _ wallMarked))
  exact trace.runFrom rfl (by unfold passFuel; omega)

private def passes : Nat → AlphabetMachine 7
  | 0 => pass
  | more + 1 => pass.link (passes more) fun accepted => if accepted then some (passes more).start else none

private theorem passes_run (more : Nat) (w : Word) (wall : WorkCell) (left tail : List WorkCell)
    (extra : Nat) (frame : Option (List WorkCell))
    (wallBit : isBit wall = false) (wallMarked : isMarked wall = false)
    (endBlank : AlphabetTape.readSide tail = (0, blanks (w.length + more * (w.length + 1) + extra) frame)) :
    (passes more).runFrom ((more + 1) * passFuel w.length) (passes more).start (R (wall :: left) (cells w ++ tail)) =
      some (true, R (List.replicate ((more + 1) * (w.length + 1)) 0 ++ wall :: left) (cells w ++ blanks extra frame)) := by
  induction more generalizing wall left tail with
  | zero =>
    simpa only [passes, Nat.zero_add, Nat.one_mul] using
      pass_run w wall left tail extra frame wallBit wallMarked (by simpa only [Nat.zero_mul, Nat.add_zero] using endBlank)
  | succ more ih =>
    let nextCount := w.length + more * (w.length + 1) + extra
    have count : (more + 1) * (w.length + 1) + extra = nextCount + 1 := by
      rw [Nat.succ_mul]
      dsimp only [nextCount]
      omega
    have first := pass_run w wall left tail (nextCount + 1) frame wallBit wallMarked
      (by rw [← count]; simpa only [Nat.add_assoc] using endBlank)
    have startNext : List.replicate (w.length + 1) 0 ++ wall :: left =
        0 :: (List.replicate w.length 0 ++ wall :: left) := rfl
    rw [startNext] at first
    have next := ih 0 (List.replicate w.length 0 ++ wall :: left) (blanks (nextCount + 1) frame) rfl rfl
      (readSide_blanks nextCount frame)
    have joined := pass.link_continue (passes more) (fun b => if b then some (passes more).start else none)
      first rfl next
    have gap : List.replicate ((more + 1) * (w.length + 1)) 0 ++ 0 :: (List.replicate w.length 0 ++ wall :: left) =
        List.replicate ((more + 2) * (w.length + 1)) 0 ++ wall :: left := by
      rw [← startNext, ← List.append_assoc, List.replicate_append_replicate, Nat.succ_mul (more + 1)]
    rw [gap] at joined
    have budget : (more + 1 + 1) * passFuel w.length = passFuel w.length + (more + 1) * passFuel w.length := by
      rw [Nat.succ_mul (more + 1)]
      exact Nat.add_comm _ _
    rw [budget]
    exact joined

private def extraPasses : Nat := Operator.time + 74

def gap (size : Nat) : Nat := (extraPasses + 1) * (size + 1)

def moveFuel (size : Nat) : Nat := (extraPasses + 1) * passFuel size

def move : AlphabetMachine 7 := passes extraPasses

theorem gap_sufficient {size : Nat} (positive : 0 < size) : Token.time size + 1 ≤ gap size := by
  have linear := Token.time_le_linear positive
  change Token.time size ≤ extraPasses * size at linear
  unfold gap
  rw [Nat.add_mul, Nat.mul_succ, Nat.one_mul]
  omega

private theorem boundarySafe : ∀ a : WorkCell, isBoundary a = true → isBit a = false ∧ isMarked a = false := by
  decide

/-- Start immediately to the right of a preserved token boundary, with an empty
right tail. The machine makes the entire left gap from that blank tape. -/
theorem move_run (w : Word) (wall : Cell 7) (left : List (Cell 7)) (boundary : isBoundary wall = true) :
    move.runFrom (moveFuel w.length) move.start (R (wall :: left) (cells w ++ [0])) =
      some (true, R (List.replicate (gap w.length) 0 ++ wall :: left) (cells w)) :=
  by
    have ran := passes_run extraPasses w wall left [0] 0 none (boundarySafe wall boundary).1 (boundarySafe wall boundary).2 rfl
    simp only [blanks, List.append_nil] at ran
    exact ran

/-- Move a token across blank cells immediately before a protected right frame.
The left gap grows by exactly the number of blanks removed from the right. -/
theorem move_framed_run (w : Word) (wall : Cell 7) (left right : List (Cell 7)) (extra : Nat)
    (boundary : isBoundary wall = true) :
    move.runFrom (moveFuel w.length) move.start
        (R (wall :: left) (cells w ++ (List.replicate (gap w.length + extra) 0 ++ right))) =
      some (true, R (List.replicate (gap w.length) 0 ++ wall :: left) (cells w ++ (List.replicate extra 0 ++ right))) := by
  have count : gap w.length + extra = w.length + extraPasses * (w.length + 1) + extra + 1 := by
    unfold gap
    rw [Nat.succ_mul]
    omega
  have ran := passes_run extraPasses w wall left (List.replicate (gap w.length + extra) 0 ++ right) extra (some right)
    (boundarySafe wall boundary).1 (boundarySafe wall boundary).2 (by
      rw [count]
      rfl)
  exact ran

def moveAndTranslate : AlphabetMachine 7 :=
  move.link Token.workMachine fun b => if b then some Token.workMachine.start else none

def translateFuel (size : Nat) : Nat := moveFuel size + Token.time size

private theorem tokenInput_framed (token : Token n) (l r : Nat) (left right : List WorkCell) :
    (AlphabetTape.binaryInput 5 token.source).withFrame l r left right =
      R (List.replicate l 0 ++ left) (cells token.source ++ (List.replicate r 0 ++ right)) := by
  cases shape : token.source with
  | nil => have positive := token.source_nonempty; simp [shape] at positive
  | cons b rest => simp [AlphabetTape.binaryInput, AlphabetTape.withFrame, R, AlphabetTape.pointRight, AlphabetTape.readSide]

/-- Execute the existing token translator with an already written suffix past
the right gap. The same finite machine is used for empty and occupied tails. -/
theorem moveAndTranslate_framed_run (token : Token n) (wall : Cell 7) (left right : List (Cell 7))
    (extra : Nat) (boundary : isBoundary wall = true) (room : Token.time token.source.length < extra) :
    ∃ (l r : Nat) (out : Tape), 0 < l ∧ 0 < r ∧ gap token.source.length ≤ l + Token.time token.source.length ∧
      extra ≤ r + Token.time token.source.length ∧
      out.SameContents (Tape.input token.target) ∧
      moveAndTranslate.runFrom (translateFuel token.source.length) moveAndTranslate.start
        (R (wall :: left) (cells token.source ++ (List.replicate (gap token.source.length + extra) 0 ++ right))) =
        some (true, (AlphabetTape.fromTape 5 out).withFrame l r (wall :: left) right) := by
  have enough := gap_sufficient token.source_nonempty
  obtain ⟨out, ran, content⟩ := Token.machine_run token
  obtain ⟨l, r, leftBound, rightBound, translated⟩ := Token.machine.withAlphabet_run_framed 5 ran
    (gap token.source.length) extra (wall :: left) right (by omega) (by omega)
  rw [AlphabetTape.fromTape_input, tokenInput_framed] at translated
  exact ⟨l, r, out, by omega, by omega, leftBound, rightBound, content,
    move.link_continue Token.workMachine (fun b => if b then some Token.workMachine.start else none)
      (move_framed_run token.source wall left right extra boundary) rfl translated⟩

theorem translateFuel_quadratic {size : Nat} (positive : 0 < size) :
    translateFuel size ≤ 7 * (Operator.time + 75) * (size + 1) ^ 2 := by
  have perPass : passFuel size ≤ 6 * (size + 1) ^ 2 := by
    have work : size * (2 * size + 3) ≤ size * (6 * (size + 1)) := Nat.mul_le_mul_left size (by omega)
    calc
      passFuel size ≤ size * (6 * (size + 1)) + 6 * (size + 1) := by unfold passFuel; omega
      _ = _ := by
        rw [← Nat.succ_mul]
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        change (size + 1) * (6 * (size + 1)) = _
        ac_rfl
  have linear := Token.time_le_linear positive
  have sizeBound : size ≤ (size + 1) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
  have translator : Token.time size ≤ (extraPasses + 1) * (size + 1) ^ 2 :=
    Nat.le_trans linear (Nat.mul_le_mul (by unfold extraPasses; omega) sizeBound)
  have mover := Nat.mul_le_mul_left (extraPasses + 1) perPass
  calc
    translateFuel size ≤ (extraPasses + 1) * (6 * (size + 1) ^ 2) +
        (extraPasses + 1) * (size + 1) ^ 2 := Nat.add_le_add mover translator
    _ = 7 * (Operator.time + 75) * (size + 1) ^ 2 := by
      rw [← Nat.mul_assoc (extraPasses + 1) 6, ← Nat.add_mul]
      have constant : (extraPasses + 1) * 6 + (extraPasses + 1) = 7 * (Operator.time + 75) := by
        rw [← Nat.mul_succ, Nat.mul_comm]
        rfl
      rw [constant]

/-- The restored token is moved and translated on the same tape. A blank still
separates the rewritten token from the preserved boundary on the left. -/
theorem moveAndTranslate_run (token : Token n) (wall : Cell 7) (left : List (Cell 7))
    (boundary : isBoundary wall = true) :
    ∃ (leftGap rightGap : Nat) (out : Tape), 0 < leftGap ∧ out.SameContents (Tape.input token.target) ∧
      moveAndTranslate.runFrom (translateFuel token.source.length) moveAndTranslate.start
        (R (wall :: left) (cells token.source ++ [0])) =
        some (true, (AlphabetTape.fromTape 5 out).withFrame leftGap rightGap (wall :: left) []) := by
  have enough := gap_sufficient token.source_nonempty
  obtain ⟨out, ran, content⟩ := Token.machine_run token
  obtain ⟨l, r, leftBound, _, translated⟩ := Token.machine.withAlphabet_run_framed_or_empty 5 ran
    (gap token.source.length) 0 (wall :: left) [] (by omega) (.inr rfl)
  rw [AlphabetTape.fromTape_input] at translated
  rw [tokenInput_framed] at translated
  simp only [List.replicate_zero, List.append_nil] at translated
  exact ⟨l, r, out, by omega, content,
    move.link_continue Token.workMachine (fun b => if b then some Token.workMachine.start else none)
      (move_run token.source wall left boundary) rfl translated⟩

def scanAndTranslateLast : AlphabetMachine 7 :=
  scanAndRewindLast.link moveAndTranslate fun b => if b then some moveAndTranslate.start else none

/-- On a binary input with a nonempty sequence of legal tokens, scan the
boundaries and translate the last token. The preceding marked tokens and the
source header are still on the tape. -/
theorem scanAndTranslateLast_binary_run (count : Nat) (earlier : List (Token n)) (last : Token n) :
    let body := (earlier ++ [last]).flatMap Token.source
    let input := List.replicate count true ++ false :: body
    let logical := count + 2 + boundaryFuel body.length + (last.source.length + 3) + translateFuel last.source.length
    let fuel := (AlphabetMachine.packer 5).time input.length + logical * AlphabetMachine.instructionBound 7
    ∃ (leftGap rightGap : Nat) (out actual : Tape), 0 < leftGap ∧ out.output = last.target ∧
      scanAndTranslateLast.fromBinary.run fuel input = some (true, actual) ∧
      actual.SameContents ((AlphabetTape.fromTape 5 out).withFrame leftGap rightGap
        (earlier.reverse.flatMap Token.crossed ++ bodyStart :: List.replicate count (bit true)) []).encoded := by
  dsimp only
  obtain ⟨wall, left, separator, boundary⟩ :=
    markedToken_preceding_boundary earlier.reverse (List.replicate count (bit true))
  have scanned := scanAndRewindLast_run count earlier last
  dsimp only at scanned
  rw [separator] at scanned
  obtain ⟨l, r, out, positive, output, translated⟩ := moveAndTranslate_run last wall left boundary
  have joined := scanAndRewindLast.link_continue moveAndTranslate
    (fun b => if b then some moveAndTranslate.start else none) scanned rfl translated
  obtain ⟨actual, run, contents⟩ := scanAndTranslateLast.fromBinary_run joined
  rw [← separator] at contents
  exact ⟨l, r, out, actual, positive, output.output_eq.trans (Tape.input_output _), run, contents⟩

/-- The scan and final-token translation use a single three-symbol tape, with
a cubic step bound in the length of the binary input. -/
theorem scanAndTranslateLast_cubic (count : Nat) (earlier : List (Token n)) (last : Token n) :
    let input := List.replicate count true ++ false :: (earlier ++ [last]).flatMap Token.source
    let budget := (56 + 28 * (6 + 7 * (Operator.time + 75))) * (input.length + 2) ^ 3
    ∃ (leftGap rightGap : Nat) (out actual : Tape), 0 < leftGap ∧ out.output = last.target ∧
      scanAndTranslateLast.fromBinary.run budget input = some (true, actual) ∧
      actual.SameContents ((AlphabetTape.fromTape 5 out).withFrame leftGap rightGap
        (earlier.reverse.flatMap Token.crossed ++ bodyStart :: List.replicate count (bit true)) []).encoded := by
  dsimp only
  let body := (earlier ++ [last]).flatMap Token.source
  let size := (List.replicate count true ++ false :: body).length
  let cube := (size + 2) ^ 3
  let factor := 7 * (Operator.time + 75)
  have shape : size = count + 1 + body.length := by simp [size, Nat.add_assoc, Nat.add_comm]
  have lastLe : last.source.length ≤ body.length := by
    simp [body, List.flatMap_append]
  have cubeBound : (body.length + 2) ^ 3 ≤ cube := Nat.pow_le_pow_left (by omega) 3
  have scan := Nat.le_trans (boundaryFuel_cubic body.length) (Nat.mul_le_mul_left 4 cubeBound)
  have squareBound : (size + 2) ^ 2 ≤ cube := Nat.pow_le_pow_right (by omega) (by decide)
  have linearBound : size + 2 ≤ cube := by
    simpa [cube] using (Nat.pow_le_pow_right (n := size + 2) (by omega) (show 1 ≤ 3 by decide))
  have endpoints : count + 2 + (last.source.length + 3) ≤ 2 * cube := by omega
  have translateSquare : (last.source.length + 1) ^ 2 ≤ (size + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have translate := Nat.le_trans (translateFuel_quadratic last.source_nonempty)
    (Nat.mul_le_mul_left factor (Nat.le_trans translateSquare squareBound))
  have logical : count + 2 + boundaryFuel body.length + (last.source.length + 3) + translateFuel last.source.length ≤
      (6 + factor) * cube := by
    rw [Nat.add_mul]
    omega
  have packing := Nat.le_trans ((AlphabetMachine.packer 5).time_quadratic size) (Nat.mul_le_mul_left 56 squareBound)
  have physical := Nat.mul_le_mul_left 28 logical
  have bound : (AlphabetMachine.packer 5).time size +
      (count + 2 + boundaryFuel body.length + (last.source.length + 3) + translateFuel last.source.length) *
        AlphabetMachine.instructionBound 7 ≤ (56 + 28 * (6 + factor)) * cube := by
    change _ + _ * 28 ≤ _
    rw [Nat.mul_comm _ 28, Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add packing physical
  obtain ⟨l, r, out, actual, positive, output, run, contents⟩ := scanAndTranslateLast_binary_run count earlier last
  exact ⟨l, r, out, actual, positive, output, scanAndTranslateLast.fromBinary.run_mono bound run, contents⟩

private abbrev returnToBoundary : AlphabetMachine 7 where
  states := 3
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => if a = 0 then .step 1 0 .left else if isBoundary a then .step 2 a .right else .halt false
    | _ => .halt true

private theorem returnToBoundary_run (spare : Nat) (wall first : WorkCell) (left right : List WorkCell)
    (boundary : isBoundary wall = true) :
    returnToBoundary.runFrom (spare + 3) returnToBoundary.start
      (R (List.replicate spare 0 ++ wall :: left) (first :: right)) =
      some (true, R (wall :: left) (List.replicate spare 0 ++ first :: right)) := by
  have begin : returnToBoundary.Steps 1 0 (R (List.replicate spare 0 ++ wall :: left) (first :: right))
      1 (L (List.replicate spare 0 ++ wall :: left) (first :: right)) :=
    .one (a := first) (d := .left) rfl
  have sweep := returnToBoundary.sweepLeft 1 (fun _ => 0) (List.replicate spare 0) (wall :: left) (first :: right) (by
    intro a ha
    have eq := List.eq_of_mem_replicate ha
    subst a
    rfl)
  simp only [List.length_replicate, List.map_const', List.length_reverse] at sweep
  have stop : returnToBoundary.Steps 1 1
      (L (wall :: left) (List.replicate spare 0 ++ first :: right))
      2 (R (wall :: left) (List.replicate spare 0 ++ first :: right)) := by
    have nonblank : wall ≠ 0 := by
      intro eq
      subst wall
      contradiction
    apply AlphabetMachine.Steps.one (a := wall) (d := .right)
    change (if wall = 0 then AlphabetAction.step (1 : Fin 3) 0 .left
      else if isBoundary wall then .step 2 wall .right else .halt false) = _
    simp [nonblank, boundary]
  exact (begin.trans (sweep.trans stop)).runFrom rfl (by omega)

def translatedCells (out : Tape) (rightGap : Nat) : List (Cell 7) :=
  let tape := AlphabetTape.fromTape 5 out
  tape.head :: (tape.right ++ List.replicate rightGap 0)

theorem translatedCells_eq (out : Tape) (w : Word) (rightGap : Nat)
    (content : out.SameContents (Tape.input w)) (nonempty : 0 < w.length) :
    ∃ padding, rightGap ≤ padding ∧ translatedCells out rightGap = cells w ++ List.replicate padding 0 := by
  obtain ⟨extra, form⟩ := content.input_cells nonempty
  have bits : (w.map Symbol.ofBit).map (AlphabetTape.symbolCell 5) = cells w := by
    rw [List.map_map]
    congr 1
    funext b
    cases b <;> rfl
  refine ⟨extra + rightGap, by omega, ?_⟩
  change (out.head :: out.right).map (AlphabetTape.symbolCell 5) ++ List.replicate rightGap 0 = _
  rw [form, List.map_append, bits, List.map_replicate, show AlphabetTape.symbolCell 5 .blank = 0 from rfl,
    List.append_assoc, List.replicate_append_replicate]

def moveTranslateAndReturn : AlphabetMachine 7 :=
  moveAndTranslate.link returnToBoundary fun b => if b then some returnToBoundary.start else none

private theorem returnTranslation_run (wall : WorkCell) (left initial right : List WorkCell)
    (base l r : Nat) (out : Tape) (target : Word) (boundary : isBoundary wall = true)
    (content : out.SameContents (Tape.input target))
    (ran : moveAndTranslate.runFrom base moveAndTranslate.start (R (wall :: left) initial) =
      some (true, (AlphabetTape.fromTape 5 out).withFrame l r (wall :: left) right)) :
    moveTranslateAndReturn.runFrom (2 * base + 3) moveTranslateAndReturn.start (R (wall :: left) initial) =
      some (true, R (wall :: left) (List.replicate (out.left.length + l) 0 ++ (translatedCells out r ++ right))) := by
  let spare := out.left.length + l
  have mapped : out.left.map (AlphabetTape.symbolCell 5) = List.replicate out.left.length 0 := by
    rw [content.input_left]
    simp [AlphabetTape.symbolCell]
  have laidOut : (AlphabetTape.fromTape 5 out).withFrame l r (wall :: left) right =
      R (List.replicate spare 0 ++ wall :: left) (translatedCells out r ++ right) := by
    simp only [AlphabetTape.withFrame, AlphabetTape.fromTape, mapped, R, AlphabetTape.pointRight, List.cons_append,
      translatedCells, AlphabetTape.readSide, spare, List.replicate_append_replicate, List.append_assoc]
  rw [laidOut] at ran
  have leftLength := moveAndTranslate.runFrom_left_length_le ran
  change (List.replicate spare (0 : WorkCell) ++ wall :: left).length ≤ (wall :: left).length + base at leftLength
  simp only [List.length_append, List.length_replicate] at leftLength
  have returned := returnToBoundary_run spare wall (AlphabetTape.fromTape 5 out).head left
    ((AlphabetTape.fromTape 5 out).right ++ List.replicate r 0 ++ right) boundary
  have joined := moveAndTranslate.link_continue returnToBoundary
    (fun b => if b then some returnToBoundary.start else none) ran rfl returned
  have bound : base + (spare + 3) ≤ 2 * base + 3 := by omega
  obtain ⟨extra, time⟩ := Nat.exists_eq_add_of_le bound
  rw [time]
  exact moveTranslateAndReturn.runFrom_add joined extra

/-- After translating a token at the blank end of the input, return to the
adjacent marked boundary and leave the translation beyond the blank gap. -/
theorem moveTranslateAndReturn_run (token : Token n) (wall : Cell 7) (left : List (Cell 7))
    (boundary : isBoundary wall = true) :
    ∃ (spare rightGap : Nat) (out : Tape), 0 < spare ∧ out.SameContents (Tape.input token.target) ∧
      moveTranslateAndReturn.runFrom (2 * translateFuel token.source.length + 3) moveTranslateAndReturn.start
        (R (wall :: left) (cells token.source ++ [0])) =
        some (true, R (wall :: left) (List.replicate spare 0 ++ translatedCells out rightGap)) := by
  obtain ⟨l, r, out, positive, content, ran⟩ := moveAndTranslate_run token wall left boundary
  have returned := returnTranslation_run wall left _ [] _ l r out _ boundary content ran
  simp only [List.append_nil] at returned
  exact ⟨out.left.length + l, r, out, by omega, content, returned⟩

def requiredGap (size : Nat) : Nat := gap size + Token.time size + 1

theorem requiredGap_addBudget_le {size : Nat} (positive : 0 < size) :
    requiredGap size + 2 * Token.time size ≤ 5 * (Operator.time + 75) * size := by
  have linear := Token.time_le_linear positive
  change Token.time size ≤ extraPasses * size at linear
  have fixed := Nat.le_mul_of_pos_right (extraPasses + 1) positive
  have gapBound : gap size ≤ 2 * ((extraPasses + 1) * size) := by
    unfold gap
    rw [Nat.mul_succ]
    omega
  have scaled : extraPasses * size ≤ (extraPasses + 1) * size := Nat.mul_le_mul_right size (by omega)
  have slack : extraPasses * size + 1 ≤ (extraPasses + 1) * size := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  change requiredGap size + 2 * Token.time size ≤ 5 * (extraPasses + 1) * size
  rw [Nat.mul_assoc]
  unfold requiredGap
  omega

/-- Translate before an existing suffix, then return to the boundary of the
still marked source. The suffix itself is independent of the token being run. -/
theorem moveTranslateAndReturn_framed_run (token : Token n) (wall : Cell 7) (left right : List (Cell 7))
    (space : Nat) (boundary : isBoundary wall = true) (room : requiredGap token.source.length ≤ space) :
    ∃ (spare rightGap : Nat) (out : Tape), 0 < spare ∧ 0 < rightGap ∧
      space ≤ spare + rightGap + 2 * Token.time token.source.length ∧ out.SameContents (Tape.input token.target) ∧
      moveTranslateAndReturn.runFrom (2 * translateFuel token.source.length + 3) moveTranslateAndReturn.start
        (R (wall :: left) (cells token.source ++ (List.replicate space 0 ++ right))) =
        some (true, R (wall :: left) (List.replicate spare 0 ++ (translatedCells out rightGap ++ right))) := by
  unfold requiredGap at room
  have nonnegative : gap token.source.length ≤ space := by omega
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le nonnegative
  obtain ⟨l, r, out, positive, rightPositive, leftBound, rightBound, content, ran⟩ :=
    moveAndTranslate_framed_run token wall left right extra boundary (by omega)
  exact ⟨out.left.length + l, r, out, by omega, rightPositive, by omega, content,
    returnTranslation_run wall left _ right _ l r out _ boundary content ran⟩

def translateAndRewindPrevious : AlphabetMachine 7 :=
  moveTranslateAndReturn.link rewindMarkedToken fun b => if b then some rewindMarkedToken.start else none

/-- Translate the restored last token and recover its predecessor in place.
The translation remains intact to the right of the newly restored token. -/
theorem translateAndRewindPrevious_run (previous last : Token n) (wall : Cell 7) (left : List (Cell 7))
    (boundary : isBoundary wall = true) :
    ∃ (spare rightGap : Nat) (out : Tape), out.SameContents (Tape.input last.target) ∧
      translateAndRewindPrevious.runFrom
        (2 * translateFuel last.source.length + 3 + (previous.source.length + 3)) translateAndRewindPrevious.start
        (R (previous.crossed ++ wall :: left) (cells last.source ++ [0])) =
        some (true, R (wall :: left) (cells previous.source ++ 0 ::
          (List.replicate spare 0 ++ translatedCells out rightGap))) := by
  obtain ⟨edge, rest, form, marked⟩ := previous.crossed_boundary (wall :: left)
  obtain ⟨space, r, out, positive, written, translated⟩ := moveTranslateAndReturn_run last edge rest marked
  obtain ⟨spare, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : space ≠ 0)
  rw [← form] at translated
  have recovered := rewindMarkedToken_run previous wall 0 (left := left)
    (List.replicate spare 0 ++ translatedCells out r) boundary
  exact ⟨spare, r, out, written,
    moveTranslateAndReturn.link_continue rewindMarkedToken (fun b => if b then some rewindMarkedToken.start else none)
      translated rfl recovered⟩

/-- The same rewind works when the newly translated token has an existing
suffix on its right. All cells of that suffix are retained. -/
theorem translateAndRewindPrevious_framed_run (previous last : Token n) (wall : Cell 7)
    (left right : List (Cell 7)) (space : Nat) (boundary : isBoundary wall = true)
    (room : requiredGap last.source.length ≤ space) :
    ∃ (spare rightGap : Nat) (out : Tape), out.SameContents (Tape.input last.target) ∧
      translateAndRewindPrevious.runFrom
        (2 * translateFuel last.source.length + 3 + (previous.source.length + 3)) translateAndRewindPrevious.start
        (R (previous.crossed ++ wall :: left) (cells last.source ++ (List.replicate space 0 ++ right))) =
        some (true, R (wall :: left) (cells previous.source ++ 0 ::
          (List.replicate spare 0 ++ (translatedCells out rightGap ++ right)))) := by
  obtain ⟨edge, rest, form, marked⟩ := previous.crossed_boundary (wall :: left)
  obtain ⟨spaceLeft, r, out, positive, _, _, written, translated⟩ :=
    moveTranslateAndReturn_framed_run last edge rest right space marked room
  obtain ⟨spare, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : spaceLeft ≠ 0)
  rw [← form] at translated
  have recovered := rewindMarkedToken_run previous wall 0 left
    (List.replicate spare 0 ++ (translatedCells out r ++ right)) boundary
  exact ⟨spare, r, out, written,
    moveTranslateAndReturn.link_continue rewindMarkedToken (fun b => if b then some rewindMarkedToken.start else none)
      translated rfl recovered⟩

def scanTranslateAndRewindPrevious : AlphabetMachine 7 :=
  scanAndRewindLast.link translateAndRewindPrevious fun b => if b then some translateAndRewindPrevious.start else none

/-- Start with ordinary binary input and finish at the restored penultimate
token, keeping both the translation to its right and the marked prefix to its left. -/
theorem scanTranslateAndRewindPrevious_binary_run (count : Nat) (earlier : List (Token n)) (previous last : Token n) :
    let body := ((earlier ++ [previous]) ++ [last]).flatMap Token.source
    let input := List.replicate count true ++ false :: body
    let logical := count + 2 + boundaryFuel body.length + (last.source.length + 3) +
      (2 * translateFuel last.source.length + 3 + (previous.source.length + 3))
    let fuel := (AlphabetMachine.packer 5).time input.length + logical * AlphabetMachine.instructionBound 7
    ∃ (spare rightGap : Nat) (out actual : Tape), out.output = last.target ∧
      scanTranslateAndRewindPrevious.fromBinary.run fuel input = some (true, actual) ∧
      actual.SameContents (R (earlier.reverse.flatMap Token.crossed ++ bodyStart :: List.replicate count (bit true))
        (cells previous.source ++ 0 :: (List.replicate spare 0 ++ translatedCells out rightGap))).encoded := by
  dsimp only
  let leftCells := earlier.reverse.flatMap Token.crossed ++ bodyStart :: List.replicate count (bit true)
  obtain ⟨edge, rest, form, boundary⟩ := markedToken_preceding_boundary earlier.reverse (List.replicate count (bit true))
  change leftCells = edge :: rest at form
  have scanned := scanAndRewindLast_run count (earlier ++ [previous]) last
  dsimp only at scanned
  have order : (earlier ++ [previous]).reverse.flatMap Token.crossed ++ bodyStart :: List.replicate count (bit true) =
      previous.crossed ++ leftCells := by simp [leftCells, List.reverse_append, List.append_assoc]
  rw [order, form] at scanned
  obtain ⟨spare, rightGap, out, content, translated⟩ := translateAndRewindPrevious_run previous last edge rest boundary
  have joined := scanAndRewindLast.link_continue translateAndRewindPrevious
    (fun b => if b then some translateAndRewindPrevious.start else none) scanned rfl translated
  obtain ⟨actual, run, same⟩ := scanTranslateAndRewindPrevious.fromBinary_run joined
  rw [← form] at same
  exact ⟨spare, rightGap, out, actual, content.output_eq.trans (Tape.input_output _), run, same⟩

end FO2PO.Decoding.GuardedWord.TokenMove
