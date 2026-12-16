import FO2PO.GuardedOutputLoop

/-! Reserve blank cells beyond the source word before translating it. The
first bit acts as a left fence. Each counted bit moves the right sentinel by
a fixed distance, and a final sweep restores the source word. -/
namespace FO2PO.Decoding.GuardedWord.Reserve

open Statements

private abbrev WorkCell := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev cells (w : Word) := w.map bit
private def marked (b : Bool) : WorkCell := if b then 4 else 3
private def fence (b : Bool) : WorkCell := if b then 6 else 5
private def isBit (a : WorkCell) : Bool := a == bit false || a == bit true
private def isMarked (a : WorkCell) : Bool := a == marked false || a == marked true
private def isFence (a : WorkCell) : Bool := a == fence false || a == fence true
private def restore (a : WorkCell) : WorkCell := if a = marked true || a = fence true then bit true else bit false

abbrev sentinel : Cell 7 := 7

private abbrev state (extra : Nat) (q : Fin 12) : Fin (extra + 12) := q.castLE (by omega)
private abbrev advancing (extra count : Nat) (bound : count ≤ extra) : Fin (extra + 12) := ⟨count + 11, by omega⟩

private abbrev reserve (extra : Nat) : AlphabetMachine 7 where
  states := extra + 12
  start := state extra 0
  transition q a :=
    let s := state extra
    match q.val with
    | 0 => if a = bit false then .step (s 2) (fence false) .right
           else if a = bit true then .step (s 2) (fence true) .right
           else if a = 0 then .step (s 1) 0 .right else .halt false
    | 1 => if a = 0 then .step (s 10) sentinel .left else .halt false
    | 2 => if isBit a then .step (s 2) a .right
           else if a = 0 then .step (s 3) 0 .right else .halt false
    | 3 => if a = 0 then .step (advancing extra extra (Nat.le_refl _)) 0 .right else .halt false
    | 4 => .step (s 5) a .left
    | 5 => if a = 0 then .step (s 5) 0 .left else .step (s 6) a .stay
    | 6 => if isMarked a then .step (s 6) a .left
           else if a = bit false then .step (s 7) (marked false) .right
           else if a = bit true then .step (s 7) (marked true) .right
           else if isFence a then .step (s 8) a .right else .halt false
    | 7 => if a = 0 || isMarked a then .step (s 7) a .right
           else if a = sentinel then .step (advancing extra extra (Nat.le_refl _)) 0 .right else .halt false
    | 8 => if isMarked a then .step (s 8) (restore a) .right
           else if a = 0 then .step (s 9) 0 .left else .halt false
    | 9 => if isBit a then .step (s 9) a .left
           else if isFence a then .step (s 10) (restore a) .stay else .halt false
    | 10 => .halt true
    | 11 => if a = 0 then .step (s 4) sentinel .stay else .halt false
    | _ => if a = 0 then .step ⟨q.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) q.isLt⟩ 0 .right else .halt false

private theorem extend (extra count : Nat) (bound : count ≤ extra) (left : List WorkCell) :
    (reserve extra).Steps (count + 1) (advancing extra count bound) (R left [])
      (state extra 4) (R (List.replicate count 0 ++ left) [sentinel]) := by
  induction count generalizing left with
  | zero => exact .one (a := sentinel) (d := .stay) rfl
  | succ count ih =>
    have previous : count ≤ extra := by omega
    have advance : (reserve extra).transition (advancing extra (count + 1) bound) 0 =
        .step (advancing extra count previous) 0 .right := by
      rfl
    have blanks : List.replicate count (0 : WorkCell) ++ 0 :: left = List.replicate (count + 1) 0 ++ left := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    have rest := ih previous (0 :: left)
    rw [blanks] at rest
    exact .step (write := 0) (direction := .right) advance rest

private theorem setup (extra : Nat) (b : Bool) (w : Word) :
    (reserve extra).Steps (w.length + extra + 4) (state extra 0) (AlphabetTape.binaryInput 5 (b :: w))
      (state extra 4) (R (List.replicate (extra + 2) 0 ++ cells w.reverse ++ [fence b]) [sentinel]) := by
  let left := cells w.reverse ++ [fence b]
  have begin : (reserve extra).Steps 1 (state extra 0) (AlphabetTape.binaryInput 5 (b :: w))
      (state extra 2) (R [fence b] (cells w)) := by
    apply AlphabetMachine.Steps.one (a := fence b) (d := .right)
    cases b <;> rfl
  have scan := (reserve extra).sweepRight (state extra 2) id (cells w) [fence b] [] (by
    intro a ha
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp ha
    cases d <;> rfl)
  simp only [List.append_nil, List.map_id, List.length_map, ← List.map_reverse] at scan
  have space : (reserve extra).Steps 1 (state extra 2) (R left []) (state extra 3) (R (0 :: left) []) :=
    .one (a := 0) (d := .right) rfl
  have start : (reserve extra).Steps 1 (state extra 3) (R (0 :: left) [])
      (advancing extra extra (Nat.le_refl _)) (R (0 :: 0 :: left) []) :=
    .one (a := 0) (d := .right) rfl
  have write := extend extra extra (Nat.le_refl _) (0 :: 0 :: left)
  have blanks : List.replicate extra (0 : WorkCell) ++ 0 :: 0 :: left = List.replicate (extra + 2) 0 ++ left := by
    rw [List.replicate_succ' (n := extra + 1), List.replicate_succ' (n := extra)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [blanks] at write
  have trace := begin.trans (scan.trans (space.trans (start.trans write)))
  have time : 1 + (w.length + (1 + (1 + (extra + 1)))) = w.length + extra + 4 := by omega
  rw [time] at trace
  simpa only [left, List.append_assoc] using trace

private theorem startRound (extra space : Nat) (a : WorkCell) (left : List WorkCell) (occupied : a ≠ 0) :
    (reserve extra).Steps (space + 2) (state extra 4) (R (List.replicate space 0 ++ a :: left) [sentinel])
      (state extra 6) (L (a :: left) (List.replicate space 0 ++ [sentinel])) := by
  have first : (reserve extra).Steps 1 (state extra 4) (R (List.replicate space 0 ++ a :: left) [sentinel])
      (state extra 5) (L (List.replicate space 0 ++ a :: left) [sentinel]) := .one (a := sentinel) (d := .left) rfl
  have seek := (reserve extra).sweepLeft (state extra 5) id (List.replicate space 0) (a :: left) [sentinel] (by
    intro d hd
    obtain rfl := List.eq_of_mem_replicate hd
    rfl)
  simp only [List.length_replicate, List.reverse_replicate, List.map_id] at seek
  have turn : (reserve extra).Steps 1 (state extra 5) (L (a :: left) (List.replicate space 0 ++ [sentinel]))
      (state extra 6) (L (a :: left) (List.replicate space 0 ++ [sentinel])) := by
    apply AlphabetMachine.Steps.one (a := a) (d := .stay)
    change (if a = 0 then AlphabetAction.step (state extra 5) 0 .left else .step (state extra 6) a .stay) = _
    simp [occupied]
  have trace := first.trans (seek.trans turn)
  have time : 1 + (space + 1) = space + 2 := by omega
  rwa [time] at trace

private theorem sourceRound (extra space : Nat) (done : Word) (a : WorkCell) (left : List WorkCell) (occupied : a ≠ 0) :
    (reserve extra).Steps (space + 2 + done.length) (state extra 4)
      (R (List.replicate space 0 ++ (done.map marked ++ a :: left)) [sentinel])
      (state extra 6) (L (a :: left) (done.reverse.map marked ++ (List.replicate space 0 ++ [sentinel]))) := by
  have scan := (reserve extra).sweepLeft (state extra 6) id (done.map marked) (a :: left)
    (List.replicate space 0 ++ [sentinel]) (by
      intro d hd
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hd
      cases b <;> rfl)
  simp only [List.length_map, List.map_id, ← List.map_reverse] at scan
  cases done with
  | nil => exact (startRound extra space a left occupied).trans scan
  | cons b done =>
    have present : marked b ≠ 0 := by cases b <;> decide
    exact (startRound extra space (marked b) (done.map marked ++ a :: left) present).trans scan

private theorem countBit (extra space : Nat) (first next : Bool) (done rest : Word) :
    (reserve extra).Steps (2 * space + 2 * done.length + extra + 5) (state extra 4)
      (R (List.replicate space 0 ++ (done.map marked ++ (cells (next :: rest) ++ [fence first]))) [sentinel])
      (state extra 4) (R (List.replicate (space + (extra + 1)) 0 ++
        ((done ++ [next]).map marked ++ (cells rest ++ [fence first]))) [sentinel]) := by
  let pending := cells rest ++ [fence first]
  let blanks := List.replicate space (0 : WorkCell)
  let after := done.reverse.map marked ++ (blanks ++ [sentinel])
  have valid : bit next ≠ 0 := by cases next <;> decide
  have find := sourceRound extra space done (bit next) pending valid
  have mark : (reserve extra).Steps 1 (state extra 6) (L (bit next :: pending) after)
      (state extra 7) (R (marked next :: pending) after) := by
    apply AlphabetMachine.Steps.one (a := marked next) (d := .right)
    cases next <;> rfl
  have through := (reserve extra).sweepRight (state extra 7) id (done.reverse.map marked) (marked next :: pending)
    (blanks ++ [sentinel]) (by
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      cases b <;> rfl)
  simp only [List.map_id, List.length_map, List.length_reverse, ← List.map_reverse, List.reverse_reverse] at through
  let past := done.map marked ++ marked next :: pending
  have cross := (reserve extra).sweepRight (state extra 7) id blanks past [sentinel] (by
    intro a ha
    obtain rfl := List.eq_of_mem_replicate ha
    rfl)
  simp only [blanks, List.length_replicate, List.reverse_replicate, List.map_id] at cross
  have clear : (reserve extra).Steps 1 (state extra 7) (R (List.replicate space 0 ++ past) [sentinel])
      (advancing extra extra (Nat.le_refl _)) (R (0 :: (List.replicate space 0 ++ past)) []) := .one (a := 0) (d := .right) rfl
  have write := extend extra extra (Nat.le_refl _) (0 :: (List.replicate space 0 ++ past))
  have blanksGrown : List.replicate extra (0 : WorkCell) ++ 0 :: (List.replicate space 0 ++ past) =
      List.replicate (space + (extra + 1)) 0 ++ past := by
    rw [show (0 : WorkCell) :: (List.replicate space 0 ++ past) = [0] ++ (List.replicate space 0 ++ past) from rfl,
      ← List.append_assoc, ← List.replicate_succ', ← List.append_assoc, List.replicate_append_replicate,
      Nat.add_comm (extra + 1) space]
  rw [blanksGrown] at write
  have trace := find.trans (mark.trans (through.trans (cross.trans (clear.trans write))))
  have time : space + 2 + done.length + (1 + (done.length + (space + (1 + (extra + 1))))) =
      2 * space + 2 * done.length + extra + 5 := by omega
  rw [time] at trace
  simpa only [past, pending, List.map_cons, List.map_append, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append] using trace

def reserveSize (extra size : Nat) : Nat := (extra + 1) * size + 1

private def roundBudget (extra size : Nat) : Nat := 2 * reserveSize extra size + 2 * size + extra + 5

private theorem countAll (extra size space : Nat) (first : Bool) (done rest : Word)
    (room : space + (extra + 1) * rest.length ≤ reserveSize extra size)
    (bounded : done.length + rest.length ≤ size) :
    ∃ steps, steps ≤ rest.length * roundBudget extra size ∧
      (reserve extra).Steps steps (state extra 4)
        (R (List.replicate space 0 ++ (done.map marked ++ (cells rest ++ [fence first]))) [sentinel])
        (state extra 4) (R (List.replicate (space + (extra + 1) * rest.length) 0 ++
          ((done ++ rest).map marked ++ [fence first])) [sentinel]) := by
  induction rest generalizing space done with
  | nil =>
    refine ⟨0, Nat.zero_le _, ?_⟩
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.append_nil, List.map_nil, List.nil_append]
    exact .refl _ _
  | cons b rest ih =>
    have step := countBit extra space first b done rest
    have same : space + (extra + 1) * (b :: rest).length = space + (extra + 1) + (extra + 1) * rest.length := by
      rw [List.length_cons, Nat.mul_succ]
      omega
    rw [same] at room
    have left : (done ++ [b]).length + rest.length ≤ size := by
      simp only [List.length_append, List.length_cons, List.length_nil] at bounded ⊢
      omega
    obtain ⟨steps, cost, next⟩ := ih (space + (extra + 1)) (done ++ [b]) room left
    have perBit : 2 * space + 2 * done.length + extra + 5 ≤ roundBudget extra size := by
      unfold roundBudget
      omega
    refine ⟨_, Nat.le_trans (Nat.add_le_add perBit cost) ?_, ?_⟩
    · rw [List.length_cons, Nat.succ_mul]
      exact Nat.le_of_eq (Nat.add_comm ..)
    · rw [same]
      simpa only [List.append_assoc, List.singleton_append] using step.trans next

private theorem finish (extra space : Nat) (first : Bool) (done : Word) (positive : 0 < space) :
    (reserve extra).Steps (space + 3 * done.length + 5) (state extra 4)
      (R (List.replicate space 0 ++ (done.map marked ++ [fence first])) [sentinel]) (state extra 10)
      (R [] (bit first :: (cells done.reverse ++ (List.replicate space 0 ++ [sentinel])))) := by
  let after := List.replicate space (0 : WorkCell) ++ [sentinel]
  let saved := done.reverse.map marked
  have valid : fence first ≠ 0 := by cases first <;> decide
  have back := sourceRound extra space done (fence first) [] valid
  have turn : (reserve extra).Steps 1 (state extra 6) (L [fence first] (saved ++ after))
      (state extra 8) (R [fence first] (saved ++ after)) := by
    apply AlphabetMachine.Steps.one (a := fence first) (d := .right)
    cases first <;> rfl
  have cleared := (reserve extra).sweepRight (state extra 8) restore saved [fence first] after (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  have restores : saved.reverse.map restore = cells done := by
    simp only [saved, ← List.map_reverse, List.reverse_reverse, List.map_map]
    congr 1
    funext b
    cases b <;> rfl
  have count : saved.length = done.length := by simp [saved]
  rw [restores, count] at cleared
  have turnBack : (reserve extra).Steps 1 (state extra 8) (R (cells done ++ [fence first]) after)
      (state extra 9) (L (cells done ++ [fence first]) after) := by
    obtain ⟨spare, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : space ≠ 0)
    exact .one (a := 0) (d := .left) rfl
  have rewind := (reserve extra).sweepLeft (state extra 9) id (cells done) [fence first] after (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  simp only [List.length_map, List.map_id, ← List.map_reverse] at rewind
  have last : (reserve extra).Steps 1 (state extra 9) (L [fence first] (cells done.reverse ++ after))
      (state extra 10) (R [] (bit first :: (cells done.reverse ++ after))) := by
    apply AlphabetMachine.Steps.one (a := bit first) (d := .stay)
    cases first <;> rfl
  have trace := back.trans (turn.trans (cleared.trans (turnBack.trans (rewind.trans last))))
  have time : space + 2 + done.length + (1 + (done.length + (1 + (done.length + 1)))) =
      space + 3 * done.length + 5 := by omega
  rw [time] at trace
  exact trace

def fuel (extra size : Nat) : Nat :=
  size + extra + 4 + size * roundBudget extra size + (reserveSize extra size + 3 * size + 7)

/-- Supply one initial blank plus a fixed number of blanks per source bit.
The sentinel follows the reserve and the head returns to the unchanged input. -/
theorem reserve_run (extra : Nat) (w : Word) :
    (reserve extra).runFrom (fuel extra w.length) (reserve extra).start (AlphabetTape.binaryInput 5 w) =
      some (true, R [] (cells w ++ (List.replicate (reserveSize extra w.length) 0 ++ [sentinel]))) := by
  cases w with
  | nil =>
    have run : (reserve extra).runFrom 3 (reserve extra).start (AlphabetTape.binaryInput 5 []) =
        some (true, R [] [0, sentinel]) := rfl
    have enough : 3 ≤ fuel extra 0 := by unfold fuel; omega
    obtain ⟨extraFuel, eq⟩ := Nat.exists_eq_add_of_le enough
    change (reserve extra).runFrom (fuel extra 0) _ _ = some (true, R [] [0, sentinel])
    rw [eq]
    exact (reserve extra).runFrom_add run extraFuel
  | cons first rest =>
    let size := rest.length + 1
    let space := reserveSize extra size
    have exactSpace : extra + 2 + (extra + 1) * rest.reverse.length = space := by
      simp only [List.length_reverse, space, size, reserveSize, Nat.mul_succ]
      omega
    obtain ⟨steps, cost, filled⟩ := countAll extra size (extra + 2) first [] rest.reverse
      (by rw [exactSpace]; exact Nat.le_refl _) (by simp [size])
    simp only [List.map_nil, List.nil_append, exactSpace] at filled
    have ready := setup extra first rest
    simp only [List.append_assoc] at ready
    have restored := finish extra space first rest.reverse (by unfold space reserveSize; omega)
    simp only [List.reverse_reverse, List.length_reverse] at restored cost
    have trace := ready.trans (filled.trans restored)
    refine trace.runFrom rfl ?_
    change (rest.length + extra + 4) + (steps + (space + 3 * rest.length + 5)) + 1 ≤ fuel extra size
    unfold fuel
    have work := Nat.le_trans cost (Nat.mul_le_mul_right (roundBudget extra size) (show rest.length ≤ size by unfold size; omega))
    change _ ≤ size + extra + 4 + size * roundBudget extra size + (space + 3 * size + 7)
    unfold size at work ⊢
    omega

theorem fuel_quadratic (extra size : Nat) : fuel extra size ≤ 24 * (extra + 2) * (size + 1) ^ 2 := by
  let factor := extra + 2
  let extent := factor * (size + 1)
  have fixed : factor ≤ extent := Nat.le_mul_of_pos_right factor (by omega)
  have sizeBound : size + 1 ≤ extent := by
    unfold extent
    rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right _ (by unfold factor; omega)
  have width := Nat.mul_le_mul_right size (show extra + 1 ≤ factor by unfold factor; omega)
  have gapBound : reserveSize extra size ≤ extent := by
    unfold reserveSize extent
    rw [Nat.mul_succ]
    unfold factor at fixed width ⊢
    omega
  have roundBound : roundBudget extra size ≤ 7 * extent := by
    unfold roundBudget
    unfold factor at fixed
    omega
  have work := Nat.mul_le_mul (show size ≤ size + 1 by omega) roundBound
  have product : (size + 1) * (7 * extent) = (7 * factor) * (size + 1) ^ 2 := by
    unfold extent
    rw [Nat.pow_two]
    ac_rfl
  rw [product] at work
  have extentBound : extent ≤ factor * (size + 1) ^ 2 := by
    unfold extent
    rw [Nat.pow_two, ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by omega)
  change fuel extra size ≤ 24 * factor * (size + 1) ^ 2
  simp only [Nat.mul_assoc] at work ⊢
  unfold fuel
  unfold factor at fixed
  omega

def extraPerBit : Nat := 5 * (Operator.time + 75)

def machine : AlphabetMachine 7 := reserve extraPerBit

theorem machine_run (w : Word) :
    machine.runFrom (fuel extraPerBit w.length) machine.start (AlphabetTape.binaryInput 5 w) =
      some (true, R [] (cells w ++ (List.replicate (reserveSize extraPerBit w.length) 0 ++ [sentinel]))) :=
  reserve_run extraPerBit w

/-- On any ordinary binary word, install the reserve in quadratic time. -/
theorem machine_binary_run (w : Word) :
    let budget := (56 + 28 * (24 * (extraPerBit + 2))) * (w.length + 2) ^ 2
    ∃ actual, machine.fromBinary.run budget w = some (true, actual) ∧
      actual.SameContents (R [] (cells w ++ (List.replicate (reserveSize extraPerBit w.length) 0 ++ [sentinel]))).encoded := by
  dsimp only
  let factor := 24 * (extraPerBit + 2)
  let square := (w.length + 2) ^ 2
  have packed := (AlphabetMachine.packer 5).time_quadratic w.length
  have spare := Nat.le_trans (fuel_quadratic extraPerBit w.length)
    (Nat.mul_le_mul_left factor (Nat.pow_le_pow_left (by omega : w.length + 1 ≤ w.length + 2) 2))
  have simulated := Nat.mul_le_mul_left 28 spare
  have bound : (AlphabetMachine.packer 5).time w.length + fuel extraPerBit w.length * AlphabetMachine.instructionBound 7 ≤
      (56 + 28 * factor) * square := by
    change _ + _ * 28 ≤ _
    rw [Nat.mul_comm (fuel extraPerBit w.length) 28, Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add packed simulated
  obtain ⟨actual, executed, same⟩ := machine.fromBinary_run (machine_run w)
  exact ⟨actual, machine.fromBinary.run_mono bound executed, same⟩

def bodyMachine : AlphabetMachine 7 :=
  machine.link OutputLoop.scanAndTranslate fun b => if b then some OutputLoop.scanAndTranslate.start else none

def bodyFuel (size : Nat) : Nat :=
  24 * (extraPerBit + 2) * (size + 1) ^ 2 + OutputLoop.preparedFuel size size (reserveSize extraPerBit size)

/-- Allocate the reserve, scan the source and translate the complete body in a
single run starting from an ordinary binary formula encoding. -/
theorem bodyMachine_run (p : Guarded.Guarded n) :
    let input := encode n p
    let header := List.replicate n (bit true)
    ∃ spare, 64 * (input.length + 1) ≤ spare ∧
      spare ≤ reserveSize extraPerBit input.length + OutputLoop.capacityGrowth * input.length ^ 2 ∧
      bodyMachine.runFrom (bodyFuel input.length) bodyMachine.start (AlphabetTape.binaryInput 5 input) =
      some (false, R header (bodyStart ::
        (List.replicate spare 0 ++ (cells (encodeFormula (Guarded.translate p)) ++ [sentinel])))) := by
  dsimp only
  let input := encode n p
  let size := input.length
  let bodySize := (encodeSyntax p).length
  let space := reserveSize extraPerBit size
  have shape : size = n + 1 + bodySize := by simp [size, input, encode, bodySize, Nat.add_assoc, Nat.add_comm]
  have bodyBound : bodySize ≤ size := by omega
  have headerBound : n ≤ size := by omega
  have enough : 5 * (Operator.time + 75) * bodySize + 1 ≤ space := by
    unfold space reserveSize
    change extraPerBit * bodySize + 1 ≤ (extraPerBit + 1) * size + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_succ _) bodyBound) 1
  have initialized := machine_run input
  have layout : cells input = List.replicate n (bit true) ++ bit false :: cells (encodeSyntax p) := by
    simp [input, encode, List.map_append, List.map_replicate]
  rw [layout, List.append_assoc, List.cons_append] at initialized
  obtain ⟨spare, remaining, upper, translated⟩ := OutputLoop.scanPreparedFormula_bounds p space sentinel (by decide) enough
  have joined := machine.link_continue OutputLoop.scanAndTranslate
    (fun b => if b then some OutputLoop.scanAndTranslate.start else none) initialized rfl translated
  have enoughFuel : fuel extraPerBit size + OutputLoop.preparedFuel n bodySize space ≤ bodyFuel size :=
    Nat.add_le_add (fuel_quadratic extraPerBit size) (OutputLoop.preparedFuel_mono headerBound bodyBound)
  obtain ⟨extra, enlarge⟩ := Nat.exists_eq_add_of_le enoughFuel
  have used := Nat.mul_le_mul_left (2 * (Operator.time + 74)) bodyBound
  have coefficient : 128 + 2 * (Operator.time + 74) ≤ extraPerBit + 1 := by unfold extraPerBit; omega
  have allocated := Nat.mul_le_mul_right size coefficient
  rw [Nat.add_mul] at allocated
  have total : space = (extraPerBit + 1) * size + 1 := rfl
  change space ≤ spare + 2 * (Operator.time + 74) * bodySize at remaining
  have lower : 64 * (size + 1) ≤ spare := by omega
  have square : bodySize ^ 2 ≤ size ^ 2 := Nat.pow_le_pow_left bodyBound 2
  have capacity : spare ≤ space + OutputLoop.capacityGrowth * size ^ 2 :=
    Nat.le_trans upper (Nat.add_le_add_left (Nat.mul_le_mul_left OutputLoop.capacityGrowth square) space)
  refine ⟨spare, lower, capacity, ?_⟩
  change bodyMachine.runFrom (bodyFuel size) bodyMachine.start (AlphabetTape.binaryInput 5 input) = _
  rw [enlarge]
  exact bodyMachine.runFrom_add joined extra

def bodyBinaryFuel (size : Nat) : Nat := 56 * (size + 2) ^ 2 + 28 * bodyFuel size

/-- The ordinary three-symbol single-tape machine reads a guarded formula
without prior preparation and writes its translated body within a polynomial
step budget. -/
theorem bodyMachine_binary_run (p : Guarded.Guarded n) :
    let input := encode n p
    let header := List.replicate n (bit true)
    ∃ spare actual, 64 * (input.length + 1) ≤ spare ∧
      spare ≤ reserveSize extraPerBit input.length + OutputLoop.capacityGrowth * input.length ^ 2 ∧
      bodyMachine.fromBinary.run (bodyBinaryFuel input.length) input = some (false, actual) ∧
      actual.SameContents (R header (bodyStart ::
        (List.replicate spare 0 ++ (cells (encodeFormula (Guarded.translate p)) ++ [sentinel])))).encoded := by
  obtain ⟨spare, lower, upper, logical⟩ := bodyMachine_run p
  obtain ⟨actual, ran, same⟩ := bodyMachine.fromBinary_run logical
  have bound : (AlphabetMachine.packer 5).time (encode n p).length +
      bodyFuel (encode n p).length * AlphabetMachine.instructionBound 7 ≤ bodyBinaryFuel (encode n p).length := by
    unfold bodyBinaryFuel
    change _ + bodyFuel (encode n p).length * 28 ≤ _
    rw [Nat.mul_comm (bodyFuel (encode n p).length) 28]
    exact Nat.add_le_add_right ((AlphabetMachine.packer 5).time_quadratic (encode n p).length) _
  exact ⟨spare, actual, lower, upper, bodyMachine.fromBinary.run_mono bound ran, same⟩

end FO2PO.Decoding.GuardedWord.Reserve
