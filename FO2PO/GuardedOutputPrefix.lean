import FO2PO.GuardedReserve

/-! Write the universal closure and the unary arity entries immediately before
the target body. The head returns to the source header separator. -/
namespace FO2PO.Decoding.GuardedWord.OutputPrefix

open Statements

private abbrev WorkCell := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev cells (w : Word) := w.map bit

private abbrev emit (b : Bool) : AlphabetMachine 7 where
  states := 3
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => if a = 0 then .step 2 (bit b) .stay else .halt false
    | _ => .halt true

private theorem emit_run (b : Bool) (left right : List WorkCell) (occupied : right ≠ []) :
    (emit b).runFrom 3 (emit b).start (R (0 :: left) right) = some (true, R left (bit b :: right)) := by
  cases right with
  | nil => contradiction
  | cons a rest => rfl

private abbrev idle : AlphabetMachine 7 where
  states := 1
  start := 0
  transition _ _ := .halt true

private def prepend : Word → AlphabetMachine 7
  | [] => idle
  | b :: rest => (prepend rest).link (emit b) fun good => if good then some (emit b).start else none

private theorem prepend_run (word : Word) (space : Nat) (left : List WorkCell) (first : WorkCell) (right : List WorkCell) :
    (prepend word).runFrom (3 * word.length + 1) (prepend word).start
        (R (List.replicate (word.length + space) 0 ++ left) (first :: right)) =
      some (true, R (List.replicate space 0 ++ left) (cells word ++ first :: right)) := by
  induction word generalizing space with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.map_nil, List.nil_append]
    rfl
  | cons b rest ih =>
    have ready := ih (space + 1)
    have more : cells rest ++ first :: right ≠ [] := by simp
    have put := emit_run b (List.replicate space 0 ++ left) (cells rest ++ first :: right) more
    have joined := (prepend rest).link_continue (emit b) (fun good => if good then some (emit b).start else none)
      ready rfl put
    have blanks : (b :: rest).length + space = rest.length + (space + 1) := by simp; omega
    have time : 3 * (b :: rest).length + 1 = (3 * rest.length + 1) + 3 := by simp; omega
    rw [blanks, time]
    exact joined

private abbrev position : AlphabetMachine 7 where
  states := 2
  start := 0
  transition q a := if q.val = 0 then .step 1 a .right
    else if a = 0 then .step 1 a .right else .halt true

private theorem position_run (space : Nat) (header : List WorkCell) (first : WorkCell) (right : List WorkCell)
    (occupied : first ≠ 0) :
    position.runFrom (space + 2) position.start
      (R header (bodyStart :: (List.replicate space 0 ++ first :: right))) =
      some (true, R (List.replicate space 0 ++ bodyStart :: header) (first :: right)) := by
  have begin : position.Steps 1 0 (R header (bodyStart :: (List.replicate space 0 ++ first :: right)))
      1 (R (bodyStart :: header) (List.replicate space 0 ++ first :: right)) :=
    .one (a := bodyStart) (d := .right) rfl
  have seek := position.sweepRight 1 id (List.replicate space 0) (bodyStart :: header) (first :: right) (by
    intro a ha
    obtain rfl := List.eq_of_mem_replicate ha
    rfl)
  simp only [List.length_replicate, List.reverse_replicate, List.map_id] at seek
  have done : position.transition 1 first = .halt true := by
    change (if first = 0 then AlphabetAction.step (1 : Fin 2) first .right else .halt true) = _
    simp [occupied]
  exact (begin.trans seek).runFrom done (by omega)

private abbrev rewind : AlphabetMachine 7 where
  states := 2
  start := 0
  transition q a := if q.val = 0 then .step 1 a .left
    else if a = 0 then .step 1 a .left else .halt (a == bodyStart)

private theorem rewind_run (space : Nat) (header right : List WorkCell) (nonempty : right ≠ []) :
    rewind.runFrom (space + 2) rewind.start (R (List.replicate space 0 ++ bodyStart :: header) right) =
      some (true, R header (bodyStart :: (List.replicate space 0 ++ right))) := by
  have begin : rewind.Steps 1 0 (R (List.replicate space 0 ++ bodyStart :: header) right)
      1 (L (List.replicate space 0 ++ bodyStart :: header) right) := by
    cases right with
    | nil => contradiction
    | cons a rest => exact .one (a := a) (d := .left) rfl
  have seek := rewind.sweepLeft 1 id (List.replicate space 0) (bodyStart :: header) right (by
    intro a ha
    obtain rfl := List.eq_of_mem_replicate ha
    rfl)
  simp only [List.length_replicate, List.reverse_replicate, List.map_id] at seek
  exact (begin.trans seek).runFrom rfl (by omega)

private def afterPosition (word : Word) := position.link (prepend word) fun good => if good then some (prepend word).start else none

def writePrefix (word : Word) : AlphabetMachine 7 :=
  (afterPosition word).link rewind fun good => if good then some rewind.start else none

def prefixFuel (size space : Nat) : Nat := 4 * size + 2 * space + 5

/-- Prepend a fixed word to a nonblank suffix using the reserved cells. -/
theorem writePrefix_run (word : Word) (space : Nat) (header : List (Cell 7)) (first : Cell 7) (right : List (Cell 7))
    (occupied : first ≠ 0) :
    (writePrefix word).runFrom (prefixFuel word.length space) (writePrefix word).start
      (R header (bodyStart :: (List.replicate (word.length + space) 0 ++ first :: right))) =
      some (true, R header (bodyStart :: (List.replicate space 0 ++ (cells word ++ first :: right)))) := by
  have located := position_run (word.length + space) header first right occupied
  have wrote := prepend_run word space (bodyStart :: header) first right
  have firstRun := position.link_continue (prepend word) (fun good => if good then some (prepend word).start else none)
    located rfl wrote
  have returned := rewind_run space header (cells word ++ first :: right) (by simp)
  have joined := (afterPosition word).link_continue rewind (fun good => if good then some rewind.start else none)
    firstRun rfl returned
  have time : prefixFuel word.length space = (word.length + space + 2 + (3 * word.length + 1)) + (space + 2) := by
    unfold prefixFuel
    omega
  rw [time]
  exact joined

theorem writePrefix_word_run (word suffix : Word) (space : Nat) (header right : List (Cell 7))
    (nonempty : 0 < suffix.length) :
    (writePrefix word).runFrom (prefixFuel word.length space) (writePrefix word).start
      (R header (bodyStart :: (List.replicate (word.length + space) 0 ++ (cells suffix ++ right)))) =
      some (true, R header (bodyStart :: (List.replicate space 0 ++ (cells (word ++ suffix) ++ right)))) := by
  cases suffix with
  | nil => simp at nonempty
  | cons b suffix =>
    have occupied : bit b ≠ 0 := by cases b <;> decide
    have wrote := writePrefix_run word space header (bit b) (cells suffix ++ right) occupied
    simp only [cells, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact wrote

abbrev counted : Cell 7 := 4

private abbrev tick : AlphabetMachine 7 where
  states := 4
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => if a = counted then .step 1 a .left
           else if a = bit true then .step 2 counted .right
           else if a = 0 then .step 3 0 .right else .halt false
    | 2 => if a = counted then .step 2 a .right else .halt true
    | _ => if a = counted then .step 3 a .right else .halt false

private theorem tick_left (done : Nat) (a : WorkCell) (left right : List WorkCell) :
    tick.Steps (1 + done) 0 (R (List.replicate done counted ++ a :: left) (bodyStart :: right))
      1 (L (a :: left) (List.replicate done counted ++ bodyStart :: right)) := by
  have start : tick.Steps 1 0 (R (List.replicate done counted ++ a :: left) (bodyStart :: right))
      1 (L (List.replicate done counted ++ a :: left) (bodyStart :: right)) :=
    .one (a := bodyStart) (d := .left) rfl
  have seek := tick.sweepLeft 1 id (List.replicate done counted) (a :: left) (bodyStart :: right) (by
    intro b hb
    obtain rfl := List.eq_of_mem_replicate hb
    rfl)
  simp only [List.length_replicate, List.reverse_replicate, List.map_id] at seek
  exact start.trans seek

private theorem tick_right (q : Fin 4) (done : Nat) (left right : List WorkCell)
    (command : tick.transition q counted = .step q counted .right) :
    tick.Steps done q (R left (List.replicate done counted ++ right))
      q (R (List.replicate done counted ++ left) right) := by
  simpa only [List.length_replicate, List.reverse_replicate, List.map_id] using
    (tick.sweepRight q id (List.replicate done counted) left right (fun a h => List.eq_of_mem_replicate h ▸ command))

private theorem tick_run (done pending : Nat) (right : List WorkCell) :
    tick.runFrom (2 * done + 3) tick.start
      (R (List.replicate done counted ++ List.replicate (pending + 1) (bit true)) (bodyStart :: right)) =
      some (true, R (List.replicate (done + 1) counted ++ List.replicate pending (bit true)) (bodyStart :: right)) := by
  let left := List.replicate pending (bit true)
  have read := tick_left done (bit true) left right
  have mark : tick.Steps 1 1 (L (bit true :: left) (List.replicate done counted ++ bodyStart :: right))
      2 (R (counted :: left) (List.replicate done counted ++ bodyStart :: right)) :=
    .one (a := counted) (d := .right) rfl
  have back := tick_right 2 done (counted :: left) (bodyStart :: right) rfl
  have header : List.replicate done counted ++ counted :: left = List.replicate (done + 1) counted ++ left := by
    rw [List.replicate_succ', List.append_assoc]
    rfl
  rw [header] at back
  exact (read.trans (mark.trans back)).runFrom rfl (by omega)

private theorem tick_stop (done : Nat) (right : List WorkCell) :
    tick.runFrom (2 * done + 3) tick.start (R (List.replicate done counted) (bodyStart :: right)) =
      some (false, R (List.replicate done counted ++ [0]) (bodyStart :: right)) := by
  have first : tick.Steps 1 0 (R (List.replicate done counted) (bodyStart :: right))
      1 (L (List.replicate done counted) (bodyStart :: right)) := .one (a := bodyStart) (d := .left) rfl
  have seek := tick.sweepLeft 1 id (List.replicate done counted) [] (bodyStart :: right) (by
    intro b hb
    obtain rfl := List.eq_of_mem_replicate hb
    rfl)
  simp only [List.length_replicate, List.reverse_replicate, List.map_id, List.append_nil] at seek
  have turn : tick.Steps 1 1 (L [] (List.replicate done counted ++ bodyStart :: right))
      3 (R [0] (List.replicate done counted ++ bodyStart :: right)) := .one (a := 0) (d := .right) rfl
  have back := tick_right 3 done [0] (bodyStart :: right) rfl
  exact (first.trans (seek.trans (turn.trans back))).runFrom rfl (by omega)

def arityEntries (count : Nat) : Word := (List.replicate count 1).flatMap encodeNat

private theorem arityEntries_succ (count : Nat) : arityEntries (count + 1) = arityEntries count ++ encodeNat 1 := by
  unfold arityEntries
  rw [List.replicate_succ', List.flatMap_append, List.flatMap_singleton]

private def arityStep : AlphabetMachine 7 :=
  tick.link (writePrefix (encodeNat 1)) fun b => if b then some (writePrefix (encodeNat 1)).start else none

def arityMachine : AlphabetMachine 7 := arityStep.repeatWhen fun b _ => b

def arityRoundFuel (count capacity : Nat) : Nat := 2 * count + 3 + prefixFuel 3 capacity

def arityFuel (count capacity : Nat) : Nat := (count + 1) * arityRoundFuel count capacity

private theorem arity_run (done pending count space capacity : Nat) (suffix : Word) (right : List WorkCell)
    (nonempty : 0 < suffix.length) (countBound : done + pending ≤ count) (room : 3 * pending + space ≤ capacity) :
    arityMachine.runFrom ((pending + 1) * arityRoundFuel count capacity) arityMachine.start
      (R (List.replicate done counted ++ List.replicate pending (bit true))
        (bodyStart :: (List.replicate (3 * pending + space) 0 ++ (cells suffix ++ right)))) =
      some (false, R (List.replicate (done + pending) counted ++ [0])
        (bodyStart :: (List.replicate space 0 ++ (cells (arityEntries pending ++ suffix) ++ right)))) := by
  induction pending generalizing done suffix with
  | zero =>
    have stop := tick_stop done (List.replicate space 0 ++ (cells suffix ++ right))
    have once := tick.link_stop (writePrefix (encodeNat 1))
      (fun b => if b then some (writePrefix (encodeNat 1)).start else none) stop rfl
    have ran := arityStep.repeat_stop (fun b _ => b) once rfl
    have enough : 2 * done + 3 ≤ arityRoundFuel count capacity := by unfold arityRoundFuel; omega
    obtain ⟨extra, fuelEq⟩ := Nat.exists_eq_add_of_le enough
    simp only [Nat.zero_add, Nat.one_mul, Nat.mul_zero, Nat.add_zero, List.replicate_zero, List.append_nil, arityEntries,
      List.flatMap_nil, List.nil_append]
    rw [fuelEq]
    exact arityMachine.runFrom_add ran extra
  | succ pending ih =>
    have selected := tick_run done pending
      (List.replicate (3 * (pending + 1) + space) 0 ++ (cells suffix ++ right))
    have step := writePrefix_word_run (encodeNat 1) suffix (3 * pending + space)
      (List.replicate (done + 1) counted ++ List.replicate pending (bit true)) right nonempty
    have size : (encodeNat 1).length = 3 := by decide
    have padding : (encodeNat 1).length + (3 * pending + space) = 3 * (pending + 1) + space := by rw [size]; omega
    rw [padding, size] at step
    have once := tick.link_continue (writePrefix (encodeNat 1))
      (fun b => if b then some (writePrefix (encodeNat 1)).start else none) selected rfl step
    have enough : 2 * done + 3 + prefixFuel 3 (3 * pending + space) ≤ arityRoundFuel count capacity := by
      unfold arityRoundFuel prefixFuel
      change 3 * (pending + 1) + space ≤ capacity at room
      omega
    obtain ⟨extra, fuelEq⟩ := Nat.exists_eq_add_of_le enough
    have firstRun := arityStep.runFrom_add once extra
    rw [← fuelEq] at firstRun
    have more := ih (done + 1) (encodeNat 1 ++ suffix) (by simp [size]; omega) (by omega) (by omega)
    have joined := arityStep.repeat_continue (fun b _ => b) firstRun rfl more
    change arityMachine.runFrom _ arityMachine.start _ = _ at joined
    have total : done + 1 + pending = done + (pending + 1) := by omega
    have cost : (pending + 1 + 1) * arityRoundFuel count capacity =
        arityRoundFuel count capacity + (pending + 1) * arityRoundFuel count capacity := by
      rw [Nat.succ_mul (pending + 1)]
      exact Nat.add_comm _ _
    rw [total] at joined
    rw [cost, arityEntries_succ, List.append_assoc]
    exact joined

/-- Each unary mark in the source header contributes one encoded arity. The
counter marks remain available for encoding the length of the signature. -/
theorem arityMachine_run (count space : Nat) (suffix : Word) (right : List (Cell 7))
    (nonempty : 0 < suffix.length) :
    arityMachine.runFrom (arityFuel count (3 * count + space)) arityMachine.start
      (R (List.replicate count (bit true)) (bodyStart ::
        (List.replicate (3 * count + space) 0 ++ (cells suffix ++ right)))) =
      some (false, R (List.replicate count counted ++ [0])
        (bodyStart :: (List.replicate space 0 ++ (cells (arityEntries count ++ suffix) ++ right)))) := by
  simpa only [List.replicate_zero, List.nil_append, Nat.zero_add, arityFuel] using
    (arity_run 0 count count space (3 * count + space) suffix right nonempty (by omega) (Nat.le_refl _))

private theorem arityFuel_mono {count largerCount space capacity : Nat}
    (countBound : count ≤ largerCount) (spaceBound : space ≤ capacity) :
    arityFuel count space ≤ arityFuel largerCount capacity := by
  have step : arityRoundFuel count space ≤ arityRoundFuel largerCount capacity := by
    unfold arityRoundFuel prefixFuel
    omega
  exact Nat.mul_le_mul (Nat.add_le_add_right countBound 1) step

def entryAndClosure : Word := encodeNat 1 ++ closureWord

theorem payload_format (p : Guarded.Guarded n) :
    encodeInput ⟨Guarded.signature n, Guarded.sentence p⟩ =
      encodeNat (n + 1) ++ (arityEntries (n + 1) ++ (closureWord ++ encodeFormula (Guarded.translate p))) := by
  rw [sentence_format]
  simp [encodeList, Guarded.signature, arityEntries, List.append_assoc]

private theorem entryAndClosure_length : entryAndClosure.length = 47 := by decide

private def seedMachine := Reserve.bodyMachine.link (writePrefix entryAndClosure) fun b =>
  if b then none else some (writePrefix entryAndClosure).start

def machine : AlphabetMachine 7 := seedMachine.link arityMachine fun b => if b then some arityMachine.start else none

def workspace (size : Nat) : Nat := Reserve.reserveSize Reserve.extraPerBit size + OutputLoop.capacityGrowth * size ^ 2

def fuel (size : Nat) : Nat := Reserve.bodyFuel size + prefixFuel 47 (workspace size) + arityFuel size (workspace size)

/-- Starting from a guarded word, emit the arity entries and universal
closure in their proper order before the translated body. -/
theorem machine_run (p : Guarded.Guarded n) :
    let input := encode n p
    let payload := arityEntries (n + 1) ++ (closureWord ++ encodeFormula (Guarded.translate p))
    ∃ spare, 16 * (input.length + 1) ≤ spare ∧ spare ≤ workspace input.length ∧
      machine.runFrom (fuel input.length) machine.start (AlphabetTape.binaryInput 5 input) =
        some (false, R (List.replicate n counted ++ [0])
          (bodyStart :: (List.replicate spare 0 ++ (cells payload ++ [Reserve.sentinel])))) := by
  dsimp only
  let input := encode n p
  let size := input.length
  let body := encodeFormula (Guarded.translate p)
  have countBound : n ≤ size := by simp [size, input, encode]
  have bodyPositive : 0 < body.length := by
    have nodesPositive {σ : Signature} (f : Formula σ) : 0 < f.nodes := by cases f <;> simp [Formula.nodes] <;> omega
    exact Nat.lt_of_lt_of_le (nodesPositive _) (EncodingBounds.encodeFormula_length_ge_nodes (Guarded.translate p))
  obtain ⟨space, reserve, upper, translated⟩ := Reserve.bodyMachine_run p
  change 64 * (size + 1) ≤ space at reserve
  change space ≤ workspace size at upper
  have cost : entryAndClosure.length + 3 * n ≤ space := by rw [entryAndClosure_length]; omega
  obtain ⟨spare, shape⟩ := Nat.exists_eq_add_of_le cost
  have ready : space = entryAndClosure.length + (3 * n + spare) := by omega
  rw [ready] at translated
  have seed := writePrefix_word_run entryAndClosure body (3 * n + spare) (List.replicate n (bit true)) [Reserve.sentinel] bodyPositive
  have seedRun := Reserve.bodyMachine.link_continue (writePrefix entryAndClosure)
    (fun b => if b then none else some (writePrefix entryAndClosure).start) translated rfl seed
  have positive : 0 < (entryAndClosure ++ body).length := by simp [entryAndClosure_length]; omega
  have arities := arityMachine_run n spare (entryAndClosure ++ body) [Reserve.sentinel] positive
  have joined := seedMachine.link_continue arityMachine (fun b => if b then some arityMachine.start else none)
    seedRun rfl arities
  have seedTime : prefixFuel entryAndClosure.length (3 * n + spare) ≤ prefixFuel 47 (workspace size) := by
    rw [entryAndClosure_length]
    unfold prefixFuel
    omega
  have arityTime := arityFuel_mono countBound (show 3 * n + spare ≤ workspace size by omega)
  have bound : Reserve.bodyFuel size + prefixFuel entryAndClosure.length (3 * n + spare) + arityFuel n (3 * n + spare) ≤ fuel size :=
    Nat.add_le_add (Nat.add_le_add_left seedTime _) arityTime
  obtain ⟨extra, time⟩ := Nat.exists_eq_add_of_le bound
  have payload : arityEntries n ++ (entryAndClosure ++ body) = arityEntries (n + 1) ++ (closureWord ++ body) := by
    rw [arityEntries_succ]
    simp [entryAndClosure, List.append_assoc]
  rw [payload] at joined
  refine ⟨spare, ?_, ?_, ?_⟩
  · change 16 * (size + 1) ≤ spare
    rw [entryAndClosure_length] at shape
    omega
  · change spare ≤ workspace size
    omega
  · change machine.runFrom (fuel size) machine.start (AlphabetTape.binaryInput 5 input) = _
    rw [time]
    exact machine.runFrom_add joined extra

def binaryFuel (size : Nat) : Nat := 56 * (size + 2) ^ 2 + 28 * fuel size

theorem machine_binary_run (p : Guarded.Guarded n) :
    let input := encode n p
    let payload := (Guarded.signature n).flatMap encodeNat ++ (closureWord ++ encodeFormula (Guarded.translate p))
    ∃ spare actual, 16 * (input.length + 1) ≤ spare ∧ spare ≤ workspace input.length ∧
      machine.fromBinary.run (binaryFuel input.length) input = some (false, actual) ∧
      actual.SameContents (R (List.replicate n counted ++ [0])
        (bodyStart :: (List.replicate spare 0 ++ (cells payload ++ [Reserve.sentinel])))).encoded := by
  obtain ⟨spare, lower, upper, logical⟩ := machine_run p
  obtain ⟨actual, ran, same⟩ := machine.fromBinary_run logical
  have bound : (AlphabetMachine.packer 5).time (encode n p).length + fuel (encode n p).length * AlphabetMachine.instructionBound 7 ≤
      binaryFuel (encode n p).length := by
    unfold binaryFuel
    change _ + fuel (encode n p).length * 28 ≤ _
    rw [Nat.mul_comm (fuel (encode n p).length) 28]
    exact Nat.add_le_add_right ((AlphabetMachine.packer 5).time_quadratic (encode n p).length) _
  exact ⟨spare, actual, lower, upper, machine.fromBinary.run_mono bound ran, same⟩

end FO2PO.Decoding.GuardedWord.OutputPrefix
