import FO2PO.GuardedTableauInputCountSetup

/-! Count an input word without losing its bits. During the scan, bits one
and two are marked as three and four. The blank boundaries distinguish
the marked input from the adjacent work blocks. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open TableauFrame

private abbrev C := Cell 4
private abbrev R := @AlphabetTape.pointRight 4
private abbrev L := @AlphabetTape.pointLeft 4

private def mark (b : Bool) : C := if b then 4 else 3
private def marked (w : Word) : List C := w.map mark
private def unmark (a : C) : C := if a = 3 then 1 else 2

private theorem unmark_word (w : Word) : (marked w).map unmark = cells w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change unmark (mark b) :: (marked w).map unmark = bitCell b :: cells w
    rw [ih]
    cases b <;> rfl

def inputCountArea (tail : List (Cell 4)) : List (Cell 4) := 3 :: 1 :: 4 :: tail

def countingTape (left : List (Cell 4)) (done remaining : Word) (tail : List (Cell 4)) : AlphabetTape 4 :=
  R (0 :: left) (marked done ++ cells remaining ++ 0 :: inputCountArea tail)

private def countedTape (left : List C) (input : Word) (tail : List C) : AlphabetTape 4 :=
  layout (4 :: (cells input.reverse ++ 4 :: left)) [false] tail

def rewindCountInput : AlphabetMachine 4 where
  states := 4
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | 2 => if a = 0 then .step 3 a .right else .step 2 a .left
    | _ => .halt true

theorem run_rewind_count_input (left right bytes : List C) (nonblank : ∀ a ∈ bytes, a ≠ 0) :
    rewindCountInput.runFrom (bytes.length + 4) rewindCountInput.start (R (0 :: (bytes.reverse ++ 0 :: left)) (3 :: right)) =
      some (true, R (0 :: left) (bytes ++ 0 :: 3 :: right)) := by
  let before := 0 :: (bytes.reverse ++ 0 :: left)
  have cross : rewindCountInput.Steps 2 rewindCountInput.start (R before (3 :: right))
      (2 : Fin 4) (L (bytes.reverse ++ 0 :: left) (0 :: 3 :: right)) := by
    have one : rewindCountInput.transition rewindCountInput.start 3 = .step (1 : Fin 4) 3 .left := rfl
    have two : rewindCountInput.transition (1 : Fin 4) 0 = .step (2 : Fin 4) 0 .left := rfl
    exact .step one (.step two (.refl _ _))
  have scan := rewindCountInput.sweepLeft (2 : Fin 4) id bytes.reverse (0 :: left) (0 :: 3 :: right) (by
    intro a mem
    have nonzero := nonblank a (List.mem_reverse.mp mem)
    change (if a = 0 then AlphabetAction.step (3 : Fin 4) a .right else .step (2 : Fin 4) a .left) = _
    rw [ite_eq_right nonzero, id_eq] <;> rfl)
  have back : rewindCountInput.Steps bytes.length (2 : Fin 4)
      (L (bytes.reverse ++ 0 :: left) (0 :: 3 :: right)) (2 : Fin 4) (L (0 :: left) (bytes ++ 0 :: 3 :: right)) := by
    simpa only [List.length_reverse, List.reverse_reverse, List.map_id_fun, id_eq] using scan
  have finish := AlphabetMachine.Steps.one (M := rewindCountInput) (t := L (0 :: left) (bytes ++ 0 :: 3 :: right))
    (show rewindCountInput.transition (2 : Fin 4) 0 = .step (3 : Fin 4) 0 .right from rfl)
  exact ((cross.trans back).trans finish).runFrom
    (show rewindCountInput.transition (3 : Fin 4) _ = .halt true from rfl) (by omega)

private def extendTally : AlphabetMachine 4 where
  states := 10
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .right
    | 1 => .step 2 a .right
    | 2 => .step 3 a .right
    | 3 => .step 4 a .right
    | 4 => if a = 4 then .step 5 1 .right else .step 4 a .right
    | 5 => .step 6 4 .left
    | 6 => if a = 3 then .step 7 a .left else .step 6 a .left
    | 7 => .step 8 a .left
    | 8 => .step 9 a .left
    | _ => .halt true

private theorem run_extendTally (left padding : List C) (count : Nat) :
    extendTally.runFrom (2 * count + 11) extendTally.start (R left (inputCountArea (workCount 0 0 count (0 :: padding)))) =
      some (true, R left (inputCountArea (workCount 0 0 (count + 1) padding))) := by
  let before := 3 :: 4 :: 1 :: 3 :: left
  let digits := List.replicate count (1 : C)
  let afterDigits := 4 :: 0 :: padding
  have enter : extendTally.Steps 4 extendTally.start (R left (inputCountArea (workCount 0 0 count (0 :: padding))))
      (4 : Fin 10) (R before (digits ++ afterDigits)) := by
    have a : extendTally.transition extendTally.start 3 = .step (1 : Fin 10) 3 .right := rfl
    have b : extendTally.transition (1 : Fin 10) 1 = .step (2 : Fin 10) 1 .right := rfl
    have c : extendTally.transition (2 : Fin 10) 4 = .step (3 : Fin 10) 4 .right := rfl
    have d : extendTally.transition (3 : Fin 10) 3 = .step (4 : Fin 10) 3 .right := rfl
    exact .step a (.step b (.step c (.step d (.refl _ _))))
  have go := extendTally.sweepRight (4 : Fin 10) id digits before afterDigits (by
    intro a mem
    obtain rfl := List.eq_of_mem_replicate mem
    rfl)
  have scan : extendTally.Steps count (4 : Fin 10) (R before (digits ++ afterDigits))
      (4 : Fin 10) (R (digits ++ before) afterDigits) := by
    simpa only [digits, List.length_replicate, List.reverse_replicate, List.map_id_fun, id_eq] using go
  have extension : extendTally.Steps 2 (4 : Fin 10) (R (digits ++ before) afterDigits)
      (6 : Fin 10) (L (1 :: (digits ++ before)) (4 :: padding)) := by
    have a : extendTally.transition (4 : Fin 10) 4 = .step (5 : Fin 10) 1 .right := rfl
    have b : extendTally.transition (5 : Fin 10) 0 = .step (6 : Fin 10) 4 .left := rfl
    exact .step a (.step b (.refl _ _))
  let grown := List.replicate (count + 1) (1 : C)
  have rewind := extendTally.sweepLeft (6 : Fin 10) id grown before (4 :: padding) (by
    intro a mem
    obtain rfl := List.eq_of_mem_replicate mem
    rfl)
  have back : extendTally.Steps (count + 1) (6 : Fin 10) (L (1 :: (digits ++ before)) (4 :: padding))
      (6 : Fin 10) (L before (grown ++ 4 :: padding)) := by
    have written : grown ++ before = 1 :: (digits ++ before) := rfl
    rw [← written]
    simpa only [grown, List.length_replicate, List.reverse_replicate, List.map_id_fun, id_eq] using rewind
  have exit : extendTally.Steps 3 (6 : Fin 10) (L before (grown ++ 4 :: padding))
      (9 : Fin 10) (R left (inputCountArea (workCount 0 0 (count + 1) padding))) := by
    have a : extendTally.transition (6 : Fin 10) 3 = .step (7 : Fin 10) 3 .left := rfl
    have b : extendTally.transition (7 : Fin 10) 4 = .step (8 : Fin 10) 4 .left := rfl
    have c : extendTally.transition (8 : Fin 10) 1 = .step (9 : Fin 10) 1 .left := rfl
    exact .step a (.step b (.step c (.refl _ _)))
  exact ((((enter.trans scan).trans extension).trans back).trans exit).runFrom
    (show extendTally.transition (9 : Fin 10) _ = .halt true from rfl) (by omega)

private def selectInput : AlphabetMachine 4 where
  states := 7
  start := 0
  transition q a := match q.val with
    | 0 => if a = 3 ∨ a = 4 then .step 0 a .right else
      if a = 0 then .step 2 a .left else .step 1 (mark (a == 2)) .right
    | 1 => if a = 0 then .step 3 a .right else .step 1 a .right
    | 2 => if a = 0 then .step 4 4 .right else .step 2 (unmark a) .left
    | 3 => .halt true
    | 4 => if a = 0 then .step 5 4 .right else .step 4 a .right
    | 5 => .step 6 a .right
    | _ => .halt false

private theorem skip_marked (left right : List C) (done : Word) :
    selectInput.Steps done.length selectInput.start (R (0 :: left) (marked done ++ right))
      (0 : Fin 7) (R ((marked done).reverse ++ 0 :: left) right) := by
  have skip := selectInput.sweepRight selectInput.start id (marked done) (0 :: left) right (by
    intro a mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl)
  change selectInput.Steps done.length selectInput.start _ selectInput.start _
  simpa only [marked, List.length_map, List.map_id_fun, id_eq] using skip

private theorem select_some (left tailCells : List C) (done rest : Word) (b : Bool) :
    let bytes := marked (done ++ [b]) ++ cells rest
    selectInput.runFrom (done.length + rest.length + 3) selectInput.start (countingTape left done (b :: rest) tailCells) =
      some (true, R (0 :: (bytes.reverse ++ 0 :: left)) (inputCountArea tailCells)) := by
  let doneRev := (marked done).reverse ++ 0 :: left
  let tail := cells rest ++ 0 :: inputCountArea tailCells
  let bytes := marked (done ++ [b]) ++ cells rest
  have skipped : selectInput.Steps done.length selectInput.start (countingTape left done (b :: rest) tailCells)
      (0 : Fin 7) (R doneRev (bitCell b :: tail)) := by
    simpa only [countingTape, cells, List.map_cons, List.cons_append, List.append_assoc, tail, doneRev] using
      skip_marked left (bitCell b :: tail) done
  have visit : selectInput.transition (0 : Fin 7) (bitCell b) = .step (1 : Fin 7) (mark b) .right := by
    cases b <;> rfl
  have step := AlphabetMachine.Steps.one (M := selectInput) (t := R doneRev (bitCell b :: tail)) visit
  have forward := selectInput.sweepRight (1 : Fin 7) id (cells rest) (mark b :: doneRev) (0 :: inputCountArea tailCells) (by
    intro a mem
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp mem
    cases c <;> rfl)
  have scan : selectInput.Steps rest.length (1 : Fin 7) (R (mark b :: doneRev) tail)
      (1 : Fin 7) (R (bytes.reverse ++ 0 :: left) (0 :: inputCountArea tailCells)) := by
    simpa only [bytes, tail, doneRev, marked, cells, List.length_map, List.map_reverse, List.map_id_fun,
      id_eq, List.reverse_append, List.map_append, List.map_singleton, List.reverse_singleton,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append,
      List.cons_append] using forward
  have exit := AlphabetMachine.Steps.one (M := selectInput)
    (t := R (bytes.reverse ++ 0 :: left) (0 :: inputCountArea tailCells))
    (show selectInput.transition (1 : Fin 7) 0 = .step (3 : Fin 7) 0 .right from rfl)
  exact (((skipped.trans step).trans scan).trans exit).runFrom
    (show selectInput.transition (3 : Fin 7) _ = .halt true from rfl) (by omega)

private theorem select_finished (left tailCells : List C) (done : Word) :
    selectInput.runFrom (3 * done.length + 5) selectInput.start (countingTape left done [] tailCells) =
      some (false, countedTape left done tailCells) := by
  let boundary := 0 :: inputCountArea tailCells
  have skip : selectInput.Steps done.length selectInput.start (countingTape left done [] tailCells)
      (0 : Fin 7) (R ((marked done).reverse ++ 0 :: left) boundary) := by
    simpa only [countingTape, cells, List.map_nil, List.append_nil, boundary] using skip_marked left boundary done
  have turn := AlphabetMachine.Steps.one (M := selectInput)
    (t := R ((marked done).reverse ++ 0 :: left) boundary)
    (show selectInput.transition (0 : Fin 7) 0 = .step (2 : Fin 7) 0 .left from rfl)
  have unmarks := selectInput.sweepLeft (2 : Fin 7) unmark (marked done).reverse (0 :: left) boundary (by
    intro a mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
    cases b <;> rfl)
  have restored : selectInput.Steps done.length (2 : Fin 7) (L ((marked done).reverse ++ 0 :: left) boundary)
      (2 : Fin 7) (L (0 :: left) (cells done ++ boundary)) := by
    have size : (marked done).length = done.length := List.length_map _
    simpa only [List.length_reverse, List.reverse_reverse, unmark_word, size] using unmarks
  have markLeft := AlphabetMachine.Steps.one (M := selectInput) (t := L (0 :: left) (cells done ++ boundary))
    (show selectInput.transition (2 : Fin 7) 0 = .step (4 : Fin 7) 4 .right from rfl)
  have forward := selectInput.sweepRight (4 : Fin 7) id (cells done) (4 :: left) boundary (by
    intro a mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl)
  have scan : selectInput.Steps done.length (4 : Fin 7) (R (4 :: left) (cells done ++ boundary))
      (4 : Fin 7) (R (cells done.reverse ++ 4 :: left) boundary) := by
    simpa only [cells, List.length_map, List.map_reverse, List.map_id_fun, id_eq] using forward
  have finish : selectInput.Steps 2 (4 : Fin 7) (R (cells done.reverse ++ 4 :: left) boundary)
      (6 : Fin 7) (countedTape left done tailCells) := by
    have endMark : selectInput.transition (4 : Fin 7) 0 = .step (5 : Fin 7) 4 .right := rfl
    have enter : selectInput.transition (5 : Fin 7) 3 = .step (6 : Fin 7) 3 .right := rfl
    exact .step endMark (.step enter (.refl _ _))
  exact (((((skip.trans turn).trans restored).trans markLeft).trans scan).trans finish).runFrom
    (show selectInput.transition (6 : Fin 7) _ = .halt false from rfl) (by omega)

private def updateAndRewind (update : AlphabetMachine 4) : AlphabetMachine 4 :=
  update.link rewindCountInput (fun _ => some rewindCountInput.start)

private def afterSelect (update : AlphabetMachine 4) (more : Bool) :
    Option (Fin (updateAndRewind update).states) :=
  if more then some (updateAndRewind update).start else none

private def countingRound (update : AlphabetMachine 4) : AlphabetMachine 4 :=
  selectInput.link (updateAndRewind update) (afterSelect update)

private def repeatCounting (more : Bool) (_ : C) : Bool := more

def countingLoop (update : AlphabetMachine 4) : AlphabetMachine 4 :=
  (countingRound update).repeatWhen repeatCounting

private theorem loop_start (update : AlphabetMachine 4) :
    ((countingRound update).repeatWhen repeatCounting).start =
      selectInput.start.castAdd (updateAndRewind update).states := rfl

private theorem marked_nonblank (w : Word) (a : C) (mem : a ∈ marked w) : a ≠ 0 := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
  cases b <;> decide

def countScanFuel (inputLength remaining updateFuel : Nat) : Nat :=
  (remaining + 1) * (3 * inputLength + 12 + updateFuel)

/-- Update the work area once per input bit, then restore the word and its delimiters. -/
theorem count_remaining (update : AlphabetMachine 4) (tail : Nat → List (Cell 4) → List (Cell 4))
    (increment updateFuel limit : Nat)
    (update_run : ∀ left padding count, count ≤ limit → ∃ fuel, fuel ≤ updateFuel ∧
      update.runFrom fuel update.start
          (R left (inputCountArea (tail count (List.replicate increment 0 ++ padding)))) =
        some (true, R left (inputCountArea (tail (count + increment) padding))))
    (left padding : List (Cell 4)) (done remaining : Word) (count : Nat)
    (fits : count + remaining.length * increment ≤ limit) :
    ∃ fuel, fuel ≤ countScanFuel (done.length + remaining.length) remaining.length updateFuel ∧
      (countingLoop update).runFrom fuel (countingLoop update).start
      (countingTape left done remaining (tail count (List.replicate (remaining.length * increment) 0 ++ padding))) =
      some (false, layout (4 :: (cells (done ++ remaining).reverse ++ 4 :: left)) [false]
        (tail (count + remaining.length * increment) padding)) := by
  induction remaining generalizing done count with
  | nil =>
    have finished := select_finished left (tail count padding) done
    have noMore := selectInput.link_stop (updateAndRewind update) (afterSelect update) finished rfl
    have ran := (countingRound update).repeat_stop repeatCounting noMore rfl
    refine ⟨3 * done.length + 5, ?_, ?_⟩
    · simp only [countScanFuel, List.length_nil, Nat.zero_add, Nat.one_mul, Nat.add_zero]
      omega
    · simpa only [countingLoop, loop_start, countedTape, List.length_nil, List.append_nil,
        Nat.zero_mul, List.replicate_zero, List.nil_append, Nat.add_zero] using ran
  | cons b rest ih =>
    let spare := List.replicate (rest.length * increment) (0 : C) ++ padding
    let bytes := marked (done ++ [b]) ++ cells rest
    let workLeft := 0 :: (bytes.reverse ++ 0 :: left)
    let initial := tail count (List.replicate increment 0 ++ spare)
    let enlarged := tail (count + increment) spare
    have selected := select_some left initial done rest b
    obtain ⟨fUpdate, updateBound, grown⟩ := update_run workLeft spare count (by omega)
    have legal (a : C) (mem : a ∈ bytes) : a ≠ 0 := by
      rcases List.mem_append.mp mem with inMarked | inTail
      · exact marked_nonblank _ a inMarked
      · exact cells_nonblank rest a inTail
    have read := run_rewind_count_input left (1 :: 4 :: enlarged) bytes legal
    have rewind : rewindCountInput.runFrom (bytes.length + 4) rewindCountInput.start
        (R workLeft (inputCountArea enlarged)) =
        some (true, countingTape left (done ++ [b]) rest enlarged) := by
      simpa only [workLeft, bytes, inputCountArea, countingTape, List.append_assoc] using read
    have counted := update.link_continue rewindCountInput (fun _ => some rewindCountInput.start) grown rfl rewind
    have round := selectInput.link_continue (updateAndRewind update) (afterSelect update) selected rfl counted
    have fitsNext : count + increment + rest.length * increment ≤ limit := by
      simp only [List.length_cons, Nat.succ_mul] at fits
      omega
    obtain ⟨fuel, nextBound, next⟩ := ih (done ++ [b]) (count + increment) fitsNext
    have ran := (countingRound update).repeat_continue repeatCounting round rfl next
    have blanks : (b :: rest).length * increment = increment + rest.length * increment := by
      simp only [List.length_cons, Nat.succ_mul, Nat.add_comm]
    have sum : count + increment + rest.length * increment = count + (b :: rest).length * increment := by
      rw [blanks, Nat.add_assoc]
    have reserved : List.replicate ((b :: rest).length * increment) (0 : C) ++ padding =
        List.replicate increment 0 ++ spare := by
      rw [blanks, ← List.replicate_append_replicate, List.append_assoc]
    rw [reserved, ← sum]
    refine ⟨(done.length + rest.length + 3) + (fUpdate + (bytes.length + 4)) + fuel, ?_, ?_⟩
    · have total : (done ++ [b]).length + rest.length = done.length + (b :: rest).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [total] at nextBound
      have length : bytes.length = done.length + (b :: rest).length := by
        simp only [bytes, marked, cells, List.length_append, List.length_map, List.length_cons, List.length_nil]
        omega
      rw [length, countScanFuel, List.length_cons, Nat.succ_mul (rest.length + 1)]
      unfold countScanFuel at nextBound
      simp only [List.length_cons] at nextBound
      omega
    · simpa only [countingLoop, loop_start, initial, List.append_assoc, List.singleton_append] using ran

private def rewindThenCount : AlphabetMachine 4 :=
  rewindCountInput.link (countingLoop extendTally) (fun _ => some (countingLoop extendTally).start)
def inputLengthCount : AlphabetMachine 4 := setupInputCount.link rewindThenCount (fun _ => some rewindThenCount.start)

def inputLengthCountFuel (addressLength inputLength : Nat) : Nat :=
  inputCountSetupFuel addressLength inputLength + (inputLength + 4) +
    countScanFuel inputLength inputLength (2 * (inputLength + 2) + 11)

theorem run_inputLengthCount_bounded (f : Frame) (padding : List (Cell 4))
    (space : f.right = List.replicate (f.input.length + initialCounts.length) 0 ++ padding) :
    ∃ fuel, fuel ≤ inputLengthCountFuel f.address.length f.input.length ∧
      inputLengthCount.runFrom fuel inputLengthCount.start f.atAddress =
      some (false, atWorkRegister f [false] (workCount 0 0 (f.input.length + 2) padding)) := by
  let left := cells f.address.reverse ++ 3 :: (4 :: cells f.time.reverse ++ 3 :: f.left)
  let spare := List.replicate f.input.length (0 : C) ++ padding
  have room : f.right = List.replicate initialCounts.length 0 ++ spare := by
    change f.right = List.replicate initialCounts.length 0 ++ (List.replicate f.input.length 0 ++ padding)
    rw [space, ← List.append_assoc, List.replicate_append_replicate, Nat.add_comm initialCounts.length]
  obtain ⟨setupFuel, setupBound, positioned⟩ := run_setupInputCount_bounded f spare room
  have rightCells : inputCountArea (workCount 0 0 2 spare) = initialCounts ++ spare := rfl
  have start := run_rewind_count_input left (1 :: 4 :: workCount 0 0 2 spare) (cells f.input) (cells_nonblank f.input)
  have atInput : rewindCountInput.runFrom ((cells f.input).length + 4) rewindCountInput.start
      (R (maskedLeft f) (initialCounts ++ spare)) =
      some (true, countingTape left [] f.input (workCount 0 0 2 spare)) := by
    rw [← rightCells]
    simpa only [left, maskedLeft, scannedInputLeft, countingTape, inputCountArea, marked, List.map_nil, List.nil_append,
      cells, List.map_reverse] using start
  let limit := f.input.length + 2
  obtain ⟨fuel, tallyBound, tally⟩ := count_remaining extendTally (workCount 0 0) 1 (2 * limit + 11) limit
    (fun l pad count small => ⟨_, by omega, run_extendTally l pad count⟩)
    left padding [] f.input 2 (by simp only [limit, Nat.mul_one]; omega)
  have final : (countingLoop extendTally).runFrom fuel (countingLoop extendTally).start
      (countingTape left [] f.input (workCount 0 0 2 spare)) =
      some (false, atWorkRegister f [false] (workCount 0 0 (f.input.length + 2) padding)) := by
    change _ = some (false, layout (4 :: (cells f.input.reverse ++ 4 :: left)) [false]
      (workCount 0 0 (f.input.length + 2) padding))
    simpa only [spare, List.nil_append, Nat.mul_one, Nat.add_comm 2 f.input.length] using tally
  have counted := rewindCountInput.link_continue (countingLoop extendTally)
    (fun _ => some (countingLoop extendTally).start) atInput rfl final
  refine ⟨_, ?_, setupInputCount.link_continue rewindThenCount
    (fun _ => some rewindThenCount.start) positioned rfl counted⟩
  simp only [List.length_nil, Nat.zero_add] at tallyBound
  simpa only [inputLengthCountFuel, cells, List.length_map, limit, Nat.add_assoc] using
    Nat.add_le_add setupBound (Nat.add_le_add_left tallyBound (f.input.length + 4))

theorem run_inputLengthCount (f : Frame) (padding : List (Cell 4))
    (space : f.right = List.replicate (f.input.length + initialCounts.length) 0 ++ padding) :
    ∃ fuel, inputLengthCount.runFrom fuel inputLengthCount.start f.atAddress =
      some (false, atWorkRegister f [false] (workCount 0 0 (f.input.length + 2) padding)) := by
  obtain ⟨fuel, _, ran⟩ := run_inputLengthCount_bounded f padding space
  exact ⟨fuel, ran⟩

theorem input_length_fuel_at_bounded (width : Nat) (input : Word) (enough : 2 * input.length + 18 ≤ 2 ^ width) :
    ∃ fuel, fuel ≤ inputLengthCountFuel 3 input.length ∧
      inputLengthCount.runFrom fuel inputLengthCount.start (baseFrame width input).atAddress =
      some (false, fuelTapeAt width input (input.length + 2)) := by
  let n := input.length
  let f := baseFrame width input
  let padding := List.replicate (2 ^ width - (2 * n + 18)) (0 : Cell 4)
  change 2 * n + 18 ≤ 2 ^ width at enough
  have blanks : 2 ^ width - (n + 11) = n + 7 + (2 ^ width - (2 * n + 18)) := by omega
  have room : f.right = List.replicate (f.input.length + initialCounts.length) 0 ++ padding := by
    change List.replicate (2 ^ width - (n + 11)) (0 : Cell 4) =
      List.replicate (n + 7) 0 ++ List.replicate (2 ^ width - (2 * n + 18)) 0
    rw [List.replicate_append_replicate, blanks]
  obtain ⟨fuel, bound, ran⟩ := run_inputLengthCount_bounded f padding room
  refine ⟨fuel, bound, ?_⟩
  have padEq : 2 * n + 18 = (n + 2) + n + 16 := by omega
  change inputLengthCount.runFrom fuel inputLengthCount.start f.atAddress =
    some (false, atWorkRegister f [false]
      (workCount 0 0 (n + 2) (List.replicate (2 ^ width - ((n + 2) + n + 16)) 0)))
  simpa only [f, baseFrame, padding, padEq] using ran

theorem input_length_fuel_at (width : Nat) (input : Word) (enough : 2 * input.length + 18 ≤ 2 ^ width) :
    ∃ fuel, inputLengthCount.runFrom fuel inputLengthCount.start (baseFrame width input).atAddress =
      some (false, fuelTapeAt width input (input.length + 2)) := by
  obtain ⟨fuel, _, ran⟩ := input_length_fuel_at_bounded width input enough
  exact ⟨fuel, ran⟩

theorem input_count_capacity (degree n : Nat) : 2 * n + 18 ≤ 2 ^ Complexity.poly (degree + 3) n := by
  have minWidth : 2 * n + 18 ≤ 2 ^ Complexity.poly 3 n := by
    have square : 4 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2
    have cube := Nat.mul_le_mul_right (n + 2) square
    rw [← Nat.pow_succ] at cube
    have bigger : n + 5 ≤ Complexity.poly 3 n := by
      change 4 * (n + 2) ≤ Complexity.poly 3 n at cube
      omega
    have lower : 2 * n + 18 ≤ 2 ^ (n + 5) := by
      have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      have scaled := Nat.mul_le_mul_right 32 h
      rw [Nat.pow_add]
      change 2 * n + 18 ≤ 2 ^ n * 32
      omega
    exact Nat.le_trans lower (Nat.pow_le_pow_right (by decide) bigger)
  apply Nat.le_trans minWidth
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.pow_le_pow_right (by omega : 0 < n + 2) (by omega)

theorem writes_polynomial_fuel_one : WritesPolynomialFuel 1 inputLengthCount := by
  intro input
  obtain ⟨fuel, ran⟩ := input_length_fuel_at (Complexity.poly (1 + 3) input.length) input
    (input_count_capacity 1 input.length)
  exact ⟨fuel, false, by simpa only [polynomialFuelTape, Complexity.poly, Nat.pow_one] using ran⟩

end FO2PO.Guarded.Alternation.TableauMachine
