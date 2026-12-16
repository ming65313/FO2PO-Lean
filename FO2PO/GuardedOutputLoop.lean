import FO2PO.GuardedOutputJoin

/-! Translate marked tokens from right to left. The partial target is kept
as one contiguous word ending at a preserved sentinel. -/
namespace FO2PO.Decoding.GuardedWord.OutputLoop

open Statements

private abbrev R := @AlphabetTape.pointRight 7
private abbrev cells (w : Word) := w.map (AlphabetTape.binaryCell 5)

def requiredSpace : List (Token n) → Nat
  | [] => 0
  | token :: rest => TokenMove.requiredGap token.source.length + 2 * Token.time token.source.length + requiredSpace rest

theorem requiredSpace_linear (tokens : List (Token n)) :
    requiredSpace tokens ≤ 5 * (Operator.time + 75) * (tokens.flatMap Token.source).length := by
  induction tokens with
  | nil => simp [requiredSpace]
  | cons tok rest ih =>
    simp only [requiredSpace, List.flatMap_cons, List.length_append, Nat.mul_add]
    exact Nat.add_le_add (TokenMove.requiredGap_addBudget_le tok.source_nonempty) ih

def spentSpace : List (Token n) → Nat
  | [] => 0
  | token :: rest => 2 * Token.time token.source.length + spentSpace rest

theorem spentSpace_linear (tokens : List (Token n)) :
    spentSpace tokens ≤ 2 * (Operator.time + 74) * (tokens.flatMap Token.source).length := by
  induction tokens with
  | nil => simp [spentSpace]
  | cons tok rest ih =>
    have per := Nat.mul_le_mul_left 2 (Token.time_le_linear tok.source_nonempty)
    rw [← Nat.mul_assoc] at per
    simp only [spentSpace, List.flatMap_cons, List.length_append, Nat.mul_add]
    exact Nat.add_le_add per ih

private def translateNext : AlphabetMachine 7 :=
  rewindMarkedToken.link OutputJoin.translateAppend fun b => if b then some OutputJoin.translateAppend.start else none

def machine : AlphabetMachine 7 := translateNext.repeatWhen fun accepted _ => accepted

def fuel (tokens : List (Token n)) (capacity : Nat) : Nat := match tokens with
  | [] => 2
  | token :: rest =>
    token.source.length + 3 + OutputJoin.appendFuel token.source.length capacity +
      fuel rest (OutputJoin.translationSpace token.source.length capacity)

def capacityGrowth : Nat := 56 * (Operator.time + 75) + 4

private theorem translationSpace_le {size capacity : Nat} (positive : 0 < size) :
    OutputJoin.translationSpace size capacity ≤ capacity + capacityGrowth * size ^ 2 := by
  let factor := Operator.time + 75
  have smallSquare : (size + 1) ^ 2 ≤ 4 * size ^ 2 := by
    simpa only [Nat.mul_pow, show 2 ^ 2 = 4 by decide] using
      (Nat.pow_le_pow_left (show size + 1 ≤ 2 * size by omega) 2)
  have time := Nat.mul_le_mul_left 2 (Nat.le_trans (TokenMove.translateFuel_quadratic positive)
    (Nat.mul_le_mul_left (7 * factor) smallSquare))
  have product : 2 * (7 * factor * (4 * size ^ 2)) = (56 * factor) * size ^ 2 := by
    calc
      _ = (2 * 7 * 4 * factor) * size ^ 2 := by ac_rfl
      _ = _ := rfl
  rw [product] at time
  have sizeSquare : size ≤ size ^ 2 := by
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using Nat.le_mul_of_pos_right size positive
  change size + capacity + (2 * TokenMove.translateFuel size + 3) ≤ capacity + (56 * factor + 4) * size ^ 2
  rw [Nat.add_mul]
  omega

def iterationBound (extent : Nat) : Nat := extent + 3 + (extent + OutputJoin.fuel extent (80 * extent) extent)

private theorem capacityStep {size remaining capacity : Nat} (positive : 0 < size) :
    OutputJoin.translationSpace size capacity + capacityGrowth * remaining ^ 2 ≤
      capacity + capacityGrowth * (size + remaining) ^ 2 := by
  have square : size ^ 2 + remaining ^ 2 ≤ (size + remaining) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
    omega
  have charge := Nat.mul_le_mul_left capacityGrowth square
  rw [Nat.mul_add] at charge
  have growth := translationSpace_le (capacity := capacity) positive
  omega

private theorem fuel_bound (tokens : List (Token n)) (capacity extent : Nat)
    (reserved : capacity + capacityGrowth * (tokens.flatMap Token.source).length ^ 2 ≤ extent) :
    fuel tokens capacity ≤ tokens.length * iterationBound extent + 2 := by
  induction tokens generalizing capacity with
  | nil => simp [fuel]
  | cons token rest ih =>
    let size := token.source.length
    let remaining := (rest.flatMap Token.source).length
    simp only [List.flatMap_cons, List.length_append] at reserved
    change capacity + capacityGrowth * (size + remaining) ^ 2 ≤ extent at reserved
    have growth : OutputJoin.translationSpace size capacity + capacityGrowth * remaining ^ 2 ≤
        capacity + capacityGrowth * (size + remaining) ^ 2 := capacityStep token.source_nonempty
    have nextRoom := Nat.le_trans growth reserved
    have single := OutputJoin.appendFuel_bound (show OutputJoin.translationSpace size capacity ≤ extent by omega)
    have remainingTime := ih (OutputJoin.translationSpace size capacity) nextRoom
    simp only [fuel, List.length_cons]
    rw [Nat.succ_mul]
    change size + 3 + OutputJoin.appendFuel size capacity + fuel rest (OutputJoin.translationSpace size capacity) ≤
      (rest.length * iterationBound extent + iterationBound extent) + 2
    change size + 3 + OutputJoin.appendFuel size capacity ≤ iterationBound extent at single
    omega

/-- The loop has a polynomial budget in the source length and the prepared gap.
At most one iteration is charged per token. -/
theorem fuel_polynomial (tokens : List (Token n)) (capacity : Nat) :
    let extent := capacity + capacityGrowth * (tokens.flatMap Token.source).length ^ 2
    fuel tokens capacity ≤ tokens.length * iterationBound extent + 2 :=
  fuel_bound tokens capacity _ (Nat.le_refl _)

private theorem appendWord (token : Token n) (space : Nat) (wall sentinel : Cell 7) (left right : List (Cell 7))
    (suffix : Word) (boundary : isBoundary wall = true) (occupied : sentinel ≠ 0)
    (room : TokenMove.requiredGap token.source.length ≤ space) :
    ∃ spare, space ≤ spare + 2 * Token.time token.source.length ∧
      spare ≤ OutputJoin.translationSpace token.source.length space ∧
      OutputJoin.translateAppend.runFrom (OutputJoin.appendFuel token.source.length space) OutputJoin.translateAppend.start
        (R (wall :: left) (cells token.source ++ (List.replicate space 0 ++ (cells suffix ++ sentinel :: right)))) =
        some (true, R (wall :: left) (List.replicate spare 0 ++ (cells (token.target ++ suffix) ++ sentinel :: right))) := by
  cases suffix with
  | nil =>
    obtain ⟨spare, _, used, bound, ran⟩ := OutputJoin.translateAppend_run token space wall sentinel left right boundary occupied room
    rw [List.append_nil]
    exact ⟨spare, used, bound, ran⟩
  | cons b suffix =>
    have first : AlphabetTape.binaryCell 5 b ≠ 0 := by cases b <;> decide
    obtain ⟨spare, _, used, bound, ran⟩ := OutputJoin.translateAppend_run token space wall
      (AlphabetTape.binaryCell 5 b) left (cells suffix ++ sentinel :: right) boundary first room
    refine ⟨spare, used, bound, ?_⟩
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact ran

/-- Given a long enough blank gap, translate every marked token, prepend the
result to the existing suffix, and stop on the source header separator. The
false halt bit is the rewind subroutine's stop signal at that separator. -/
theorem run_bounds (tokens : List (Token n)) (suffix : Word) (space capacity : Nat) (sentinel : Cell 7)
    (header right : List (Cell 7)) (occupied : sentinel ≠ 0)
    (room : requiredSpace tokens ≤ space) (bounded : space ≤ capacity) :
    ∃ spare, space ≤ spare + spentSpace tokens ∧
      spare ≤ capacity + capacityGrowth * (tokens.flatMap Token.source).length ^ 2 ∧
      machine.runFrom (fuel tokens capacity) machine.start
      (R (tokens.flatMap Token.crossed ++ bodyStart :: header)
        (List.replicate space 0 ++ (cells suffix ++ sentinel :: right))) =
      some (false, R header (bodyStart :: (List.replicate spare 0 ++
        (cells (tokens.reverse.flatMap Token.target ++ suffix) ++ sentinel :: right)))) := by
  induction tokens generalizing suffix space capacity with
  | nil =>
    let data := List.replicate space (0 : Cell 7) ++ (cells suffix ++ sentinel :: right)
    have stop : rewindMarkedToken.runFrom 2 rewindMarkedToken.start (R (bodyStart :: header) data) =
        some (false, R header (bodyStart :: data)) := by
      cases form : data with
      | nil =>
        have length := congrArg List.length form
        simp [data] at length
      | cons first tail => rfl
    have once := rewindMarkedToken.link_stop OutputJoin.translateAppend
      (fun b => if b then some OutputJoin.translateAppend.start else none) stop rfl
    exact ⟨space, Nat.le_refl _, by simpa using bounded, translateNext.repeat_stop (fun b _ => b) once rfl⟩
  | cons token rest ih =>
    simp only [requiredSpace] at room
    have roomNow : TokenMove.requiredGap token.source.length ≤ space := by omega
    have positive : 0 < space := by unfold TokenMove.requiredGap at roomNow; omega
    obtain ⟨gap, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : space ≠ 0)
    obtain ⟨wall, left, form, boundary⟩ := markedToken_preceding_boundary rest header
    have rewind := rewindMarkedToken_run token wall 0 left
      (List.replicate gap 0 ++ (cells suffix ++ sentinel :: right)) boundary
    obtain ⟨spare, used, extent, translated⟩ := appendWord token (gap + 1) wall sentinel left right suffix boundary occupied roomNow
    have time := OutputJoin.appendFuel_mono (size := token.source.length) bounded
    obtain ⟨extra, increase⟩ := Nat.exists_eq_add_of_le time
    have next := OutputJoin.translateAppend.runFrom_add translated extra
    rw [← increase, List.replicate_succ, List.cons_append] at next
    have once := rewindMarkedToken.link_continue OutputJoin.translateAppend
      (fun b => if b then some OutputJoin.translateAppend.start else none) rewind rfl next
    rw [← form] at once
    have remainingRoom : requiredSpace rest ≤ spare := by omega
    have monotone : OutputJoin.translationSpace token.source.length (gap + 1) ≤
        OutputJoin.translationSpace token.source.length capacity := by unfold OutputJoin.translationSpace; omega
    obtain ⟨finished, remainingSpace, finalBound, ran⟩ :=
      ih (token.target ++ suffix) spare _ remainingRoom (Nat.le_trans extent monotone)
    have joined := translateNext.repeat_continue (fun b _ => b) once rfl ran
    change machine.runFrom _ machine.start _ = _ at joined
    refine ⟨finished, ?_, ?_, ?_⟩
    · simp only [spentSpace]
      omega
    · simp only [List.flatMap_cons, List.length_append]
      exact Nat.le_trans finalBound (capacityStep token.source_nonempty)
    · simp only [fuel, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.reverse_cons, List.flatMap_append,
        List.append_assoc, List.replicate_succ, List.cons_append]
      exact joined

theorem run (tokens : List (Token n)) (suffix : Word) (space capacity : Nat) (sentinel : Cell 7)
    (header right : List (Cell 7)) (occupied : sentinel ≠ 0)
    (room : requiredSpace tokens ≤ space) (bounded : space ≤ capacity) :
    ∃ spare, machine.runFrom (fuel tokens capacity) machine.start
      (R (tokens.flatMap Token.crossed ++ bodyStart :: header)
        (List.replicate space 0 ++ (cells suffix ++ sentinel :: right))) =
      some (false, R header (bodyStart :: (List.replicate spare 0 ++
        (cells (tokens.reverse.flatMap Token.target ++ suffix) ++ sentinel :: right)))) := by
  obtain ⟨spare, _, _, ran⟩ := run_bounds tokens suffix space capacity sentinel header right occupied room bounded
  exact ⟨spare, ran⟩

/-- The loop on the three-symbol tape, starting with a linear reserve and a
nonblank sentinel immediately following the accumulated output. -/
theorem compiled_run (tokens : List (Token n)) (suffix : Word) (sentinel : Cell 7)
    (header right : List (Cell 7)) (occupied : sentinel ≠ 0) :
    let size := (tokens.flatMap Token.source).length
    let capacity := 5 * (Operator.time + 75) * size
    let extent := capacity + capacityGrowth * size ^ 2
    let bound := (tokens.length * iterationBound extent + 2) * AlphabetMachine.instructionBound 7
    ∃ spare actual, machine.compile.runFrom bound machine.compile.start
      (R (tokens.flatMap Token.crossed ++ bodyStart :: header)
        (List.replicate capacity 0 ++ (cells suffix ++ sentinel :: right))).encoded = some (false, actual) ∧
      actual.SameContents (R header (bodyStart :: (List.replicate spare 0 ++
        (cells (tokens.reverse.flatMap Token.target ++ suffix) ++ sentinel :: right)))).encoded := by
  dsimp only
  obtain ⟨spare, ran⟩ := run tokens suffix _ _ sentinel header right occupied (requiredSpace_linear tokens) (Nat.le_refl _)
  obtain ⟨actual, compiled, contents⟩ := machine.compile_run ran
  have bound := Nat.mul_le_mul_right (AlphabetMachine.instructionBound 7)
    (fuel_polynomial tokens (5 * (Operator.time + 75) * (tokens.flatMap Token.source).length))
  obtain ⟨extra, time⟩ := Nat.exists_eq_add_of_le bound
  refine ⟨spare, actual, ?_, contents⟩
  rw [time]
  exact machine.compile.runFrom_add compiled extra

private theorem reversedSourceLength (tokens : List (Token n)) :
    (tokens.reverse.flatMap Token.source).length = (tokens.flatMap Token.source).length := by
  induction tokens with
  | nil => rfl
  | cons token rest ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.length_append, ih]
    exact Nat.add_comm _ _

def scanAndTranslate : AlphabetMachine 7 :=
  scanInputBoundaries.link machine fun b => if b then some machine.start else none

/-- Scan the unmarked source and translate its entire body, with the blank
reserve and sentinel already installed after the source word. -/
theorem scanAndTranslate_bounds (count : Nat) (tokens : List (Token n)) (space : Nat) (sentinel : Cell 7)
    (occupied : sentinel ≠ 0) (nonempty : 0 < space) (room : requiredSpace tokens.reverse ≤ space) :
    let body := tokens.flatMap Token.source
    let header := List.replicate count (AlphabetTape.binaryCell 5 true)
    let steps := count + 2 + boundaryFuel body.length + fuel tokens.reverse space
    ∃ spare, space ≤ spare + spentSpace tokens.reverse ∧ spare ≤ space + capacityGrowth * body.length ^ 2 ∧
      scanAndTranslate.runFrom steps scanAndTranslate.start
      (R [] (header ++ AlphabetTape.binaryCell 5 false :: (cells body ++ (List.replicate space 0 ++ [sentinel])))) =
      some (false, R header (bodyStart :: (List.replicate spare 0 ++ (cells (tokens.flatMap Token.target) ++ [sentinel])))) := by
  dsimp only
  let reserve := List.replicate space (0 : Cell 7) ++ [sentinel]
  have blank : (R [] reserve).head = 0 := by
    cases space with
    | zero => simp at nonempty
    | succ rest => rfl
  have marked := scanInputBoundaries_framed_run count tokens reserve blank
  obtain ⟨spare, remaining, bound, translated⟩ := run_bounds tokens.reverse [] space space sentinel
    (List.replicate count (AlphabetTape.binaryCell 5 true)) [] occupied room (Nat.le_refl _)
  simp only [List.map_nil, List.nil_append, List.reverse_reverse, List.append_nil] at translated
  rw [reversedSourceLength] at bound
  exact ⟨spare, remaining, bound,
    scanInputBoundaries.link_continue machine (fun b => if b then some machine.start else none) marked rfl translated⟩

theorem scanAndTranslate_run (count : Nat) (tokens : List (Token n)) (space : Nat) (sentinel : Cell 7)
    (occupied : sentinel ≠ 0) (nonempty : 0 < space) (room : requiredSpace tokens.reverse ≤ space) :
    let body := tokens.flatMap Token.source
    let header := List.replicate count (AlphabetTape.binaryCell 5 true)
    let steps := count + 2 + boundaryFuel body.length + fuel tokens.reverse space
    ∃ spare, scanAndTranslate.runFrom steps scanAndTranslate.start
      (R [] (header ++ AlphabetTape.binaryCell 5 false :: (cells body ++ (List.replicate space 0 ++ [sentinel])))) =
      some (false, R header (bodyStart :: (List.replicate spare 0 ++ (cells (tokens.flatMap Token.target) ++ [sentinel])))) := by
  obtain ⟨spare, _, _, ran⟩ := scanAndTranslate_bounds count tokens space sentinel occupied nonempty room
  exact ⟨spare, ran⟩

def preparedFuel (count size space : Nat) : Nat :=
  count + 2 + 4 * (size + 2) ^ 3 + (size * iterationBound (space + capacityGrowth * size ^ 2) + 2)

theorem preparedFuel_mono {count largerCount size largerSize room : Nat}
    (countBound : count ≤ largerCount) (sizeBound : size ≤ largerSize) :
    preparedFuel count size room ≤ preparedFuel largerCount largerSize room := by
  let extent := room + capacityGrowth * size ^ 2
  let largerExtent := room + capacityGrowth * largerSize ^ 2
  have cubic : (size + 2) ^ 3 ≤ (largerSize + 2) ^ 3 := Nat.pow_le_pow_left (Nat.add_le_add_right sizeBound 2) 3
  have square : size ^ 2 ≤ largerSize ^ 2 := Nat.pow_le_pow_left sizeBound 2
  have width : extent ≤ largerExtent := Nat.add_le_add_left (Nat.mul_le_mul_left capacityGrowth square) room
  have join := OutputJoin.fuel_le width (Nat.mul_le_mul_left 80 width) width
  have iteration : iterationBound extent ≤ iterationBound largerExtent := by unfold iterationBound; omega
  have work := Nat.mul_le_mul sizeBound iteration
  change count + 2 + 4 * (size + 2) ^ 3 + (size * iterationBound extent + 2) ≤
    largerCount + 2 + 4 * (largerSize + 2) ^ 3 + (largerSize * iterationBound largerExtent + 2)
  omega

/-- Scan and translate the body with any reserve at least as large as the
linear requirement for the source. -/
theorem scanPreparedFormula_bounds (p : Guarded.Guarded n) (space : Nat) (sentinel : Cell 7) (occupied : sentinel ≠ 0)
    (room : 5 * (Operator.time + 75) * (encodeSyntax p).length + 1 ≤ space) :
    let source := encodeSyntax p
    let size := source.length
    let header := List.replicate n (AlphabetTape.binaryCell 5 true)
    ∃ spare, space ≤ spare + 2 * (Operator.time + 74) * size ∧ spare ≤ space + capacityGrowth * size ^ 2 ∧
      scanAndTranslate.runFrom (preparedFuel n size space) scanAndTranslate.start
      (R [] (header ++ AlphabetTape.binaryCell 5 false :: (cells source ++ (List.replicate space 0 ++ [sentinel])))) =
        some (false, R header (bodyStart :: (List.replicate spare 0 ++
          (cells (encodeFormula (Guarded.translate p)) ++ [sentinel])))) := by
  dsimp only
  let size := (encodeSyntax p).length
  let extent := space + capacityGrowth * size ^ 2
  have scanned := (scan_iff_formula (input := encodeSyntax p)).mpr ⟨p, rfl, rfl⟩
  obtain ⟨tokens, _, source, target, _, _⟩ := scan_plan scanned
  have reserve := requiredSpace_linear tokens.reverse
  rw [reversedSourceLength, source] at reserve
  obtain ⟨spare, remaining, upper, ran⟩ := scanAndTranslate_bounds n tokens space sentinel occupied (by omega) (by omega)
  rw [source, target] at ran
  rw [source] at upper
  have used := spentSpace_linear tokens.reverse
  rw [reversedSourceLength, source] at used
  have loop := fuel_polynomial tokens.reverse space
  simp only [reversedSourceLength, source, List.length_reverse] at loop
  change fuel tokens.reverse space ≤ tokens.length * iterationBound extent + 2 at loop
  have tokenCount : tokens.length ≤ size := by
    have each : ∀ ts : List (Token n), ts.length ≤ (ts.flatMap Token.source).length := by
      intro ts
      induction ts with
      | nil => simp
      | cons token rest ih =>
        have positive := token.source_nonempty
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        omega
    change tokens.length ≤ (encodeSyntax p).length
    rw [← source]
    exact each tokens
  have finishBound := Nat.le_trans loop (Nat.add_le_add_right (Nat.mul_le_mul_right (iterationBound extent) tokenCount) 2)
  have scanBound := boundaryFuel_cubic size
  have logical : n + 2 + boundaryFuel size + fuel tokens.reverse space ≤
      n + 2 + 4 * (size + 2) ^ 3 + (size * iterationBound extent + 2) := by omega
  obtain ⟨extra, enlarge⟩ := Nat.exists_eq_add_of_le logical
  refine ⟨spare, Nat.le_trans remaining (Nat.add_le_add_left used spare), upper, ?_⟩
  change scanAndTranslate.runFrom (n + 2 + 4 * (size + 2) ^ 3 + (size * iterationBound extent + 2)) _ _ = _
  rw [enlarge]
  exact scanAndTranslate.runFrom_add ran extra

theorem scanPreparedFormula_run (p : Guarded.Guarded n) (space : Nat) (sentinel : Cell 7) (occupied : sentinel ≠ 0)
    (room : 5 * (Operator.time + 75) * (encodeSyntax p).length + 1 ≤ space) :
    let source := encodeSyntax p
    let size := source.length
    let header := List.replicate n (AlphabetTape.binaryCell 5 true)
    ∃ spare, scanAndTranslate.runFrom (preparedFuel n size space) scanAndTranslate.start
      (R [] (header ++ AlphabetTape.binaryCell 5 false :: (cells source ++ (List.replicate space 0 ++ [sentinel])))) =
        some (false, R header (bodyStart :: (List.replicate spare 0 ++
          (cells (encodeFormula (Guarded.translate p)) ++ [sentinel])))) := by
  obtain ⟨spare, _, _, ran⟩ := scanPreparedFormula_bounds p space sentinel occupied room
  exact ⟨spare, ran⟩

/-- The scan and full body translator on a prepared binary guarded formula
take polynomial time on the ordinary three-symbol tape. -/
theorem scanPreparedFormula_compiled (p : Guarded.Guarded n) (sentinel : Cell 7) (occupied : sentinel ≠ 0) :
    let source := encodeSyntax p
    let size := source.length
    let space := 5 * (Operator.time + 75) * size + 1
    let extent := space + capacityGrowth * size ^ 2
    let header := List.replicate n (AlphabetTape.binaryCell 5 true)
    let steps := (n + 2 + 4 * (size + 2) ^ 3 + (size * iterationBound extent + 2)) * AlphabetMachine.instructionBound 7
    ∃ spare actual, scanAndTranslate.compile.runFrom steps scanAndTranslate.compile.start
      (R [] (header ++ AlphabetTape.binaryCell 5 false :: (cells source ++ (List.replicate space 0 ++ [sentinel])))).encoded =
        some (false, actual) ∧
      actual.SameContents (R header (bodyStart :: (List.replicate spare 0 ++
        (cells (encodeFormula (Guarded.translate p)) ++ [sentinel])))).encoded := by
  obtain ⟨spare, ran⟩ := scanPreparedFormula_run p _ sentinel occupied (Nat.le_refl _)
  obtain ⟨actual, compiled, same⟩ := scanAndTranslate.compile_run ran
  exact ⟨spare, actual, compiled, same⟩

/-- On the marked body of a guarded formula, produce the exact binary body
of its translation, with capacity linear in the original body length. -/
theorem compiled_formula_body_run (p : Guarded.Guarded n) (sentinel : Cell 7) (occupied : sentinel ≠ 0) :
    let size := (encodeSyntax p).length
    let capacity := 5 * (Operator.time + 75) * size
    let extent := capacity + capacityGrowth * size ^ 2
    let header := List.replicate n (AlphabetTape.binaryCell 5 true)
    ∃ (tokens : List (Token n)) (spare : Nat) (actual : Tape), tokens.flatMap Token.source = encodeSyntax p ∧
      machine.compile.runFrom ((tokens.length * iterationBound extent + 2) * AlphabetMachine.instructionBound 7)
        machine.compile.start (R (tokens.reverse.flatMap Token.crossed ++ bodyStart :: header)
          (List.replicate capacity 0 ++ [sentinel])).encoded = some (false, actual) ∧
      actual.SameContents (R header (bodyStart :: (List.replicate spare 0 ++
        (cells (encodeFormula (Guarded.translate p)) ++ [sentinel])))).encoded := by
  dsimp only
  have scanned := (scan_iff_formula (input := encodeSyntax p)).mpr ⟨p, rfl, rfl⟩
  obtain ⟨tokens, _, source, target, _, _⟩ := scan_plan scanned
  obtain ⟨spare, actual, ran, same⟩ := compiled_run tokens.reverse [] sentinel
    (List.replicate n (AlphabetTape.binaryCell 5 true)) [] occupied
  simp only [reversedSourceLength, source, List.length_reverse, List.map_nil, List.nil_append] at ran
  simp only [List.reverse_reverse, target, List.append_nil] at same
  exact ⟨tokens, spare, actual, source, ran, same⟩

end FO2PO.Decoding.GuardedWord.OutputLoop
