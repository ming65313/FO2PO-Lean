import FO2PO.GuardedFormulaStartTape

/-! Expand the empty output gap by visiting a unary tally beyond the
address and input fields. The final visit restores the tally. -/
namespace FO2PO.Decoding.GuardedWord.FormulaReserveTally

open FO2PO.Statements
open FormulaComparison FormulaStartTape

private abbrev C := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev thenRun (a b : AlphabetMachine 7) := a.link b (fun _ => some b.start)

def admissible (xs : List (Cell 7)) : Prop :=
  ∀ a ∈ xs, a ≠ 3 ∧ a ≠ 4 ∧ a ≠ 7

private def span (address input : List C) (done : Nat) : List C :=
  address ++ 4 :: (input ++ 4 :: List.replicate done 7)

def tallyLayout (address input : List (Cell 7)) (done pending : Nat) (tail : List (Cell 7)) :
    List (Cell 7) :=
  span address input done ++ (List.replicate pending 1 ++ 3 :: tail)

theorem tallyLayout_unmarked (address input : List C) (width : Nat) (tail : List C) :
    tallyLayout address input 0 width tail = address ++ 4 :: (input ++ 4 :: (List.replicate width 1 ++ 3 :: tail)) := by
  simp [tallyLayout, span, List.append_assoc]

private def rightSide (index gap : Nat) : List C :=
  (encodeNat index).map (AlphabetTape.binaryCell 5) ++ (List.replicate gap 0 ++ [4])

private theorem span_clear (address input : List C) (done : Nat)
    (ha : admissible address) (hi : admissible input) :
    ∀ a ∈ span address input done, a ≠ 3 := by
  intro a m
  simp only [span, List.mem_append, List.mem_cons] at m
  rcases m with m | rfl | m | rfl | m
  · exact (ha a m).1
  · decide
  · exact (hi a m).1
  · decide
  · obtain rfl := List.eq_of_mem_replicate m
    decide

private abbrev locateTally : AlphabetMachine 7 where
  states := 5
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | 2 => if a = 4 then .step 3 a .left else .step 2 a .left
    | 3 => if a = 4 then .step 4 a .left else .step 3 a .left
    | _ => if a = 7 then .step 4 a .left else .halt (a == 1)

private theorem locate_tally_run (address input : List C) (done : Nat) (a : C) (left right : List C)
    (ha : admissible address) (hi : admissible input) (notMark : a ≠ 7) (nonempty : right ≠ []) :
    locateTally.runFrom (address.length + input.length + done + 5) locateTally.start
      (R (3 :: (span address input done ++ a :: left)) right) =
    some (a == 1, L (a :: left) ((span address input done).reverse ++ 3 :: right)) := by
  let inSide := input ++ 4 :: (List.replicate done 7 ++ a :: left)
  let start := address ++ 4 :: inSide
  let finish := (span address input done).reverse ++ 3 :: right
  have enter : locateTally.Steps 2 locateTally.start (R (3 :: start) right)
      (2 : Fin 5) (L start (3 :: right)) := by
    cases right with
    | nil => exact (nonempty rfl).elim
    | cons b bs =>
      exact .step (write := b) (direction := .left) rfl
        (.step (write := 3) (direction := .left) rfl (.refl _ _))
  have passAddress := locateTally.sweepLeft (2 : Fin 5) id address (4 :: inSide) (3 :: right) (by
    intro c m
    change (if c = 4 then _ else _) = _
    exact ite_eq_right (ha c m).2.1)
  simp only [List.map_id_fun, id_eq] at passAddress
  let first := address.reverse ++ 3 :: right
  have firstFence := AlphabetMachine.Steps.one (M := locateTally) (t := L (4 :: inSide) first)
    (show locateTally.transition (2 : Fin 5) 4 = .step (3 : Fin 5) 4 .left from rfl)
  have passInput := locateTally.sweepLeft (3 : Fin 5) id input (4 :: (List.replicate done 7 ++ a :: left))
    (4 :: first) (by
      intro c m
      change (if c = 4 then _ else _) = _
      exact ite_eq_right (hi c m).2.1)
  simp only [List.map_id_fun, id_eq] at passInput
  let second := input.reverse ++ 4 :: first
  have secondFence := AlphabetMachine.Steps.one (M := locateTally)
    (t := L (4 :: (List.replicate done 7 ++ a :: left)) second)
    (show locateTally.transition (3 : Fin 5) 4 = .step (4 : Fin 5) 4 .left from rfl)
  have passMarked := locateTally.sweepLeft (4 : Fin 5) id (List.replicate done 7) (a :: left)
    (4 :: second) (by
      intro c m
      obtain rfl := List.eq_of_mem_replicate m
      rfl)
  have finishShape : (List.replicate done 7 : List C).reverse ++ 4 :: second = finish := by
    simp [finish, span, second, first, List.reverse_append, List.append_assoc]
  simp only [List.map_id_fun, id_eq, finishShape, List.length_replicate] at passMarked
  have ran := (((((enter.trans passAddress).trans firstFence).trans passInput).trans secondFence).trans
    passMarked).runFrom
    (show locateTally.transition (4 : Fin 5) a = .halt (a == 1) by
      change (if a = 7 then _ else _) = _
      exact ite_eq_right notMark)
    (show 2 + address.length + 1 + input.length + 1 + done + 1 ≤
      address.length + input.length + done + 5 by omega)
  simpa only [start, inSide, span, finish, List.append_assoc, List.cons_append] using ran

private def restore (more : Bool) (a : C) : C :=
  if more = false ∧ a = 7 then 1 else a

private abbrev returnTally (more : Bool) : AlphabetMachine 7 where
  states := 3
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 (if more then 7 else 3) .right
    | 1 => if a = 3 then .step 2 3 .right else .step 1 (restore more a) .right
    | _ => .halt more

private theorem return_tally_run (more : Bool) (span left right : List C)
    (clear : ∀ a ∈ span, a ≠ 3) :
    (returnTally more).runFrom (span.length + 3) (returnTally more).start
      (L ((if more then 1 else 3) :: left) (span.reverse ++ 3 :: right)) =
    some (more, R (3 :: (span.map (restore more) ++ (if more then 7 else 3) :: left)) right) := by
  let M := returnTally more
  let replaced : C := if more then 7 else 3
  have mark := AlphabetMachine.Steps.one (M := M)
    (t := L ((if more then 1 else 3) :: left) (span.reverse ++ 3 :: right))
    (show M.transition M.start _ = .step (1 : Fin 3) replaced .right from rfl)
  have back := M.sweepRight (1 : Fin 3) (restore more) span.reverse (replaced :: left) (3 :: right) (by
    intro c hc
    change (if c = 3 then _ else _) = _
    exact ite_eq_right (clear c (List.mem_reverse.mp hc)))
  simp only [List.reverse_reverse, List.length_reverse] at back
  have exit := AlphabetMachine.Steps.one (M := M)
    (t := R (span.map (restore more) ++ replaced :: left) (3 :: right))
    (show M.transition (1 : Fin 3) 3 = .step (2 : Fin 3) 3 .right from rfl)
  exact ((mark.trans back).trans exit).runFrom
    (show M.transition (2 : Fin 3) _ = .halt more from rfl) (by omega)

private def tallyRound (stride : Nat) : AlphabetMachine 7 :=
  chooseAfter locateTally (returnTally false) (thenRun (returnTally true) (extendGapBy stride))

private theorem tally_span_length (address input : List C) (done : Nat) :
    (span address input done).length = address.length + input.length + done + 2 := by
  simp only [span, List.length_append, List.length_cons, List.length_replicate]
  omega

private theorem restore_front (xs : List C) (valid : admissible xs) :
    xs.map (restore false) = xs := by
  calc
    _ = xs.map id := List.map_congr_left (fun a ha => by simp [restore, (valid a ha).2.2])
    _ = xs := by simp

private def tallyStepFuel (stride index spanBound gapBound : Nat) :=
  2 * spanBound + 11 + (1 + stride * extendGapFuel index gapBound)

private theorem tally_bit (stride index done rest gap gapBound : Nat) (address input tail : List C)
    (ha : admissible address) (hi : admissible input) (enough : gap + stride ≤ gapBound) :
    (tallyRound stride).runFrom (2 * (address.length + input.length + done) + 10 +
      (1 + stride * extendGapFuel index gapBound)) (tallyRound stride).start
      (blankWorkspace (tallyLayout address input done (rest + 1) tail) index gap) =
    some (true, blankWorkspace (tallyLayout address input (done + 1) rest tail) index (gap + stride)) := by
  let area := span address input done
  let left := List.replicate rest (1 : C) ++ 3 :: tail
  let right := rightSide index gap
  have found := locate_tally_run address input done 1 left right ha hi (by decide) (by simp [right, rightSide])
  have back := return_tally_run true area left right (span_clear address input done ha hi)
  have restoreId : area.map (restore true) = area := by
    have same : restore true = id := by funext x; rfl
    rw [same, List.map_id_fun]
    rfl
  rw [restoreId] at back
  have after : (returnTally true).runFrom (area.length + 3) (returnTally true).start
      (L (1 :: left) (area.reverse ++ 3 :: right)) =
    some (true, blankWorkspace (tallyLayout address input (done + 1) rest tail) index gap) := by
    simpa only [blankWorkspace, tallyLayout, area, span, right, rightSide, left,
      List.replicate_succ', List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
      ite_true] using back
  have extend := extend_gap_by_span_run stride index gap gapBound
    (tallyLayout address input (done + 1) rest tail) enough
  have next := (returnTally true).link_continue (extendGapBy stride) (fun _ => some (extendGapBy stride).start)
    after rfl extend
  have ran := choose_true locateTally (returnTally false) (thenRun (returnTally true) (extendGapBy stride))
    found next
  have time : address.length + input.length + done + 5 + (area.length + 3 + (1 + stride * extendGapFuel index gapBound)) =
      2 * (address.length + input.length + done) + 10 + (1 + stride * extendGapFuel index gapBound) := by
    rw [show area.length = _ from tally_span_length address input done]
    omega
  rw [time] at ran
  simpa only [tallyRound, blankWorkspace, tallyLayout, right, rightSide, left,
    List.replicate_succ, List.cons_append] using ran

private theorem tally_end (stride index done gap : Nat) (address input tail : List C)
    (ha : admissible address) (hi : admissible input) :
    (tallyRound stride).runFrom (2 * (address.length + input.length + done) + 10) (tallyRound stride).start
      (blankWorkspace (tallyLayout address input done 0 tail) index gap) =
    some (false, blankWorkspace (tallyLayout address input 0 done tail) index gap) := by
  let area := span address input done
  let right := rightSide index gap
  have found := locate_tally_run address input done 3 tail right ha hi (by decide) (by simp [right, rightSide])
  have back := return_tally_run false area tail right (span_clear address input done ha hi)
  have mapped : area.map (restore false) = span address input 0 ++ List.replicate done 1 := by
    have fence : restore false 4 = 4 := rfl
    have tally : restore false 7 = 1 := rfl
    simp only [area, span, List.map_append, List.map_cons, List.map_replicate, List.replicate_zero,
      List.cons_append, List.nil_append, restore_front address ha, restore_front input hi, fence, tally,
      List.append_assoc]
  rw [mapped] at back
  have ran := choose_false locateTally (returnTally false) (thenRun (returnTally true) (extendGapBy stride)) found back
  have time : address.length + input.length + done + 5 + (area.length + 3) =
      2 * (address.length + input.length + done) + 10 := by
    rw [show area.length = _ from tally_span_length address input done]
    omega
  rw [time] at ran
  simpa only [tallyRound, blankWorkspace, tallyLayout, right, rightSide, List.replicate_zero, List.nil_append,
    List.append_assoc, Bool.false_eq_true, ite_false] using ran

def growFromTally (stride : Nat) : AlphabetMachine 7 :=
  (tallyRound stride).repeatWhen (fun more _ => more)

def growFromTallyFuel (stride index fieldBound tally gapBound : Nat) : Nat :=
  (tally + 1) * tallyStepFuel stride index fieldBound gapBound

private theorem grow_tally_run (stride index fieldBound gapBound done todo gap : Nat) (address input tail : List C)
    (ha : admissible address) (hi : admissible input)
    (size : address.length + input.length + done + todo ≤ fieldBound)
    (room : gap + todo * stride ≤ gapBound) :
    (growFromTally stride).runFrom (growFromTallyFuel stride index fieldBound todo gapBound)
      (growFromTally stride).start (blankWorkspace (tallyLayout address input done todo tail) index gap) =
    some (false, blankWorkspace (tallyLayout address input 0 (done + todo) tail) index (gap + todo * stride)) := by
  have entry : (growFromTally stride).start = (tallyRound stride).start := rfl
  induction todo generalizing done gap with
  | zero =>
    have ran := tally_end stride index done gap address input tail ha hi
    have time : 2 * (address.length + input.length + done) + 10 ≤
        tallyStepFuel stride index fieldBound gapBound := by unfold tallyStepFuel; omega
    have doneRan := (tallyRound stride).repeat_stop (fun more _ => more) ((tallyRound stride).runFrom_le ran time) rfl
    rw [entry]
    simpa only [growFromTally, growFromTallyFuel, Nat.zero_add, Nat.one_mul, Nat.add_zero, Nat.zero_mul] using doneRan
  | succ todo ih =>
    have product : (todo + 1) * stride = todo * stride + stride := by rw [Nat.add_mul, Nat.one_mul]
    rw [product] at room
    have step := tally_bit stride index done todo gap gapBound address input tail ha hi (by omega)
    have time : 2 * (address.length + input.length + done) + 10 + (1 + stride * extendGapFuel index gapBound) ≤
        tallyStepFuel stride index fieldBound gapBound := by unfold tallyStepFuel; omega
    have joined := (tallyRound stride).repeat_continue (fun more _ => more)
      ((tallyRound stride).runFrom_le step time) rfl (ih (done + 1) (gap + stride) (by omega) (by omega))
    have nextFuel : tallyStepFuel stride index fieldBound gapBound + growFromTallyFuel stride index fieldBound todo gapBound =
        growFromTallyFuel stride index fieldBound (todo + 1) gapBound := by
      simp only [growFromTallyFuel, Nat.add_mul, Nat.one_mul]
      omega
    have count : done + 1 + todo = done + (todo + 1) := by omega
    have space : gap + stride + todo * stride = gap + (todo + 1) * stride := by rw [product]; omega
    rw [nextFuel, count, space] at joined
    exact joined

theorem grow_from_tally_run (stride index fieldBound width gap gapBound : Nat) (address input tail : List C)
    (ha : admissible address) (hi : admissible input)
    (size : address.length + input.length + width ≤ fieldBound) (room : gap + width * stride ≤ gapBound) :
    (growFromTally stride).runFrom (growFromTallyFuel stride index fieldBound width gapBound)
      (growFromTally stride).start (blankWorkspace (tallyLayout address input 0 width tail) index gap) =
    some (false, blankWorkspace (tallyLayout address input 0 width tail) index (gap + width * stride)) := by
  simpa only [Nat.add_zero, Nat.zero_add] using
    grow_tally_run stride index fieldBound gapBound 0 width gap address input tail ha hi (by omega) room

theorem growFromTallyFuel_polynomial (stride : Nat) {index field width gap : Nat → Nat}
    (hi : Complexity.HasPolyBound index) (hf : Complexity.HasPolyBound field)
    (hw : Complexity.HasPolyBound width) (hg : Complexity.HasPolyBound gap) :
    Complexity.HasPolyBound (fun n => growFromTallyFuel stride (index n) (field n) (width n) (gap n)) := by
  let c := Complexity.HasPolyBound.const
  have encoded : Complexity.HasPolyBound (fun n => (encodeNat (index n)).length) := by
    obtain ⟨d, h⟩ := ((c 2).mul hi).add (c 3)
    exact ⟨d, fun n => Nat.le_trans (EncodingBounds.encodeNat_length_le (index n)) (h n)⟩
  have extend : Complexity.HasPolyBound (fun n => extendGapFuel (index n) (gap n)) :=
    ((((c 2).mul encoded).add ((c 2).mul hg)).add (c 5))
  exact (hw.add (c 1)).mul (((c 2).mul hf).add (c 11) |>.add ((c 1).add ((c stride).mul extend)))

end FO2PO.Decoding.GuardedWord.FormulaReserveTally
