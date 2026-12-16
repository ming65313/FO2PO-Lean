import FO2PO.GuardedFormulaThresholdCursor

/-! Write the equality suffix of an odd threshold branch. Above such a
branch the original address bits are the complements of the stored flags.
The temporary delimiter keeps the lower-address flags outside this sweep. -/
namespace FO2PO.Decoding.GuardedWord.FormulaThresholdEquality

open FO2PO.Statements
open FO2PO.Guarded
open FormulaComparison FormulaIndex FormulaStartHeader FormulaThresholdCursor FormulaOutput

private abbrev C := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev widen := AlphabetTape.liftCell (show 6 ≤ 7 by decide)
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev bits (w : Word) : List C := w.map bit
private abbrev fence (fits : Bool) : C := widen (endCell fits)
private def isBit (a : C) : Bool := a == 1 || a == 2

private def boundarySpan (pending done : Word) : List C := marks pending ++ 0 :: marks done

private theorem span_length (pending done : Word) : (boundarySpan pending done).length = pending.length + done.length + 1 := by
  simp only [boundarySpan, marks, List.length_append, List.length_cons, List.length_map]
  omega

private theorem span_clear (pending done : Word) : ∀ a ∈ boundarySpan pending done, a ≠ 3 := by
  intro a mem
  rcases List.mem_append.mp mem with p | rest
  · exact (marks_valid pending a p).2
  · rcases List.mem_cons.mp rest with rfl | d
    · decide
    · exact (marks_valid done a d).2

private abbrev locateSuffix : AlphabetMachine 7 where
  states := 4
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | 2 => if a = 0 then .step 3 a .left else .step 2 a .left
    | _ => if isMark a then .step 3 a .left else .halt (isBit a)

private theorem locate_suffix_run (pending done : Word) (a : C) (left right : List C)
    (nonempty : right ≠ []) (unmarked : isMark a = false) :
    locateSuffix.runFrom (pending.length + done.length + 4) locateSuffix.start
      (R (3 :: (boundarySpan pending done ++ a :: left)) right) =
    some (isBit a, L (a :: left) ((boundarySpan pending done).reverse ++ 3 :: right)) := by
  let middle := marks done ++ a :: left
  let all := marks pending ++ 0 :: middle
  let rightOfPending := (marks pending).reverse ++ 3 :: right
  have enter : locateSuffix.Steps 2 locateSuffix.start (R (3 :: all) right)
      (2 : Fin 4) (L all (3 :: right)) := by
    cases right with
    | nil => exact (nonempty rfl).elim
    | cons b bs =>
      exact .step (write := b) (direction := .left) rfl
        (.step (write := 3) (direction := .left) rfl (.refl _ _))
  have skip := locateSuffix.sweepLeft (2 : Fin 4) id (marks pending) (0 :: middle) (3 :: right) (by
    intro c mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl)
  simp only [List.map_id_fun, id_eq] at skip
  have border := AlphabetMachine.Steps.one (M := locateSuffix) (t := L (0 :: middle) rightOfPending)
    (show locateSuffix.transition (2 : Fin 4) 0 = .step (3 : Fin 4) 0 .left from rfl)
  have visited := locateSuffix.sweepLeft (3 : Fin 4) id (marks done) (a :: left) (0 :: rightOfPending) (by
    intro c mem
    change (if isMark c then _ else _) = _
    exact ite_eq_left (marks_valid done c mem).1)
  have shape : (boundarySpan pending done).reverse ++ 3 :: right =
      (marks done).reverse ++ 0 :: rightOfPending := by
    simp [boundarySpan, rightOfPending, List.reverse_append, List.append_assoc]
  simp only [List.map_id_fun, id_eq, ← shape] at visited
  have trace := (((enter.trans skip).trans border).trans visited)
  have ran := trace.runFrom
    (show locateSuffix.transition (3 : Fin 4) a = .halt (isBit a) by
      change (if isMark a then _ else _) = _
      simp only [unmarked, Bool.false_eq_true, ite_false])
    (show 2 + (marks pending).length + 1 + (marks done).length + 1 ≤ pending.length + done.length + 4 by
      simp only [marks, List.length_map]; omega)
  simpa only [all, middle, boundarySpan, List.append_assoc, List.cons_append] using ran

private def emitTerminal (fits : Bool) : AlphabetMachine 7 :=
  (appendCode (endWord fits)).withAnswer false

private abbrev afterDigit (v : Var) : AlphabetMachine 7 :=
  chooseAfter (returnToIndex true) (emitAddressLiteral v true) (emitAddressLiteral v false)

private abbrev afterSentinel : AlphabetMachine 7 :=
  chooseAfter (returnToIndex false) (emitTerminal false) (emitTerminal true)

private abbrev equalityRound (v : Var) : AlphabetMachine 7 :=
  chooseAfter locateSuffix afterSentinel (afterDigit v)

def writeThresholdEquality (v : Var) : AlphabetMachine 7 :=
  (equalityRound v).repeatWhen (fun again _ => again)

private theorem equality_bit (v : Var) (b fits : Bool) (pending done todo out : Word)
    (tail : List (Cell 6)) (index gap : Nat) (room : 2 ≤ gap) :
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 ∧
      (equalityRound v).runFrom (2 * (pending.length + done.length + 1) + 6 +
        addressLiteralFuel index gap out.length v (!b)) (equalityRound v).start
        (boundaryTape pending done (b :: todo) fits tail index gap out []) =
      some (true, boundaryTape pending (done ++ [b]) todo fits tail (index + 1) spare
        (out ++ fragment v index (!b)) []) := by
  let span := boundarySpan pending done
  let right := numeralSide index gap out []
  let left := bits todo ++ fence fits :: tail.map widen
  have found := locate_suffix_run pending done (bit b) left right (numeralSide_ne_nil index gap out [])
    (by cases b <;> rfl)
  have source : boundaryTape pending done (b :: todo) fits tail index gap out [] =
      R (3 :: (span ++ bit b :: left)) right := by
    simp only [boundaryTape_eq, span, boundarySpan, right, left, List.map_cons, List.append_assoc, List.cons_append]
  rw [← source, show isBit (bit b) = true by cases b <;> rfl] at found
  have select := return_bit_from_span b span left right (span_clear pending done)
  have middle : boundaryTape pending (done ++ [b]) todo fits tail index gap out [] =
      R (3 :: (span ++ (if b then 6 else 5) :: left)) right := by
    rw [boundaryTape_eq]
    simp only [span, boundarySpan, left, right, marks, List.map_append, List.map_singleton,
      List.append_assoc, List.cons_append]
    cases b <;> rfl
  change (returnToIndex true).runFrom _ _ (L (bit b :: left) (span.reverse ++ 3 :: right)) =
    some (b, R (3 :: (span ++ (if b then 6 else 5) :: left)) right) at select
  rw [← middle, show span.length = _ from span_length pending done] at select
  let p : Fin (index + 1) := ⟨index, Nat.lt_succ_self _⟩
  obtain ⟨spare, smaller, used, emitted⟩ := emit_address_literal_run (boundaryField pending (done ++ [b]) todo fits tail)
    [] out gap p v (!b) room
  simp only [List.append_nil] at emitted
  have write := run_index_unpadded (emitAddressLiteral v (!b)) emitted
  have chosen : (afterDigit v).runFrom (pending.length + done.length + 1 + 3 + addressLiteralFuel index gap out.length v (!b))
      (afterDigit v).start (L (bit b :: left) (span.reverse ++ 3 :: right)) =
      some (true, boundaryTape pending (done ++ [b]) todo fits tail (index + 1) spare
        (out ++ fragment v index (!b)) []) := by
    cases b
    · exact choose_false (returnToIndex true) (emitAddressLiteral v true) (emitAddressLiteral v false) select write
    · exact choose_true (returnToIndex true) (emitAddressLiteral v true) (emitAddressLiteral v false) select write
  have all := choose_true locateSuffix afterSentinel (afterDigit v) found chosen
  have time : pending.length + done.length + 4 + (pending.length + done.length + 1 + 3 +
      addressLiteralFuel index gap out.length v (!b)) =
    2 * (pending.length + done.length + 1) + 6 + addressLiteralFuel index gap out.length v (!b) := by omega
  rw [time] at all
  exact ⟨spare, smaller, used, all⟩

private theorem equality_end (v : Var) (fits : Bool) (pending done out : Word) (tail : List (Cell 6))
    (index gap : Nat) :
    (equalityRound v).runFrom (2 * (pending.length + done.length + 1) + 6 +
      literalFuel ((encodeNat index).length + gap) out.length (endWord fits).length) (equalityRound v).start
      (boundaryTape pending done [] fits tail index gap out []) =
    some (false, boundaryTape pending done [] fits tail index gap (out ++ endWord fits) []) := by
  let span := boundarySpan pending done
  let left := tail.map widen
  let right := numeralSide index gap out []
  have found := locate_suffix_run pending done (fence fits) left right (numeralSide_ne_nil index gap out [])
    (by cases fits <;> rfl)
  have view : boundaryTape pending done [] fits tail index gap out [] =
      R (3 :: (span ++ fence fits :: left)) right := by
    simp only [boundaryTape_eq, span, boundarySpan, left, right, List.map_nil, List.nil_append,
      List.append_assoc, List.cons_append]
  rw [← view, show isBit (fence fits) = false by cases fits <;> rfl] at found
  have selected := return_sentinel_from_span fits span left right (span_clear pending done)
  change (returnToIndex false).runFrom _ _ (L (fence fits :: left) (span.reverse ++ 3 :: right)) =
    some (fits, R (3 :: (span ++ fence fits :: left)) right) at selected
  rw [← view, show span.length = _ from span_length pending done] at selected
  have ran := append_code_run (boundaryField pending done [] fits tail) index gap out (endWord fits)
  have ends := (appendCode (endWord fits)).withAnswer_run false ran
  have selectedRun : afterSentinel.runFrom
      (pending.length + done.length + 1 + 3 + literalFuel ((encodeNat index).length + gap) out.length (endWord fits).length)
      afterSentinel.start (L (fence fits :: left) (span.reverse ++ 3 :: right)) =
    some (false, boundaryTape pending done [] fits tail index gap (out ++ endWord fits) []) := by
    cases fits
    · exact choose_false (returnToIndex false) (emitTerminal false) (emitTerminal true) selected ends
    · exact choose_true (returnToIndex false) (emitTerminal false) (emitTerminal true) selected ends
  have all := choose_false locateSuffix afterSentinel (afterDigit v) found selectedRun
  have time : pending.length + done.length + 4 + (pending.length + done.length + 1 + 3 +
      literalFuel ((encodeNat index).length + gap) out.length (endWord fits).length) =
    2 * (pending.length + done.length + 1) + 6 + literalFuel ((encodeNat index).length + gap) out.length
      (endWord fits).length := by omega
  rwa [time] at all

theorem write_threshold_equality_run (v : Var) (fits : Bool) (pending done todo out : Word) (tail : List (Cell 6))
    (index gap bound : Nat) (size : pending.length + done.length + todo.length + 1 ≤ bound)
    (number : index + todo.length ≤ bound) (space : gap ≤ bound) (room : 2 * todo.length ≤ gap)
    (output : out.length + (comparisonBits v index (todo.map Bool.not) fits).length ≤ bound) :
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 * todo.length ∧
      (writeThresholdEquality v).runFrom (comparisonFuel bound todo.length) (writeThresholdEquality v).start
        (boundaryTape pending done todo fits tail index gap out []) =
      some (false, boundaryTape pending (done ++ todo) [] fits tail (index + todo.length) spare
        (out ++ comparisonBits v index (todo.map Bool.not) fits) []) := by
  have start : (writeThresholdEquality v).start = (equalityRound v).start := rfl
  induction todo generalizing done index gap out with
  | nil =>
    have ended := equality_end v fits pending done out tail index gap
    simp only [List.length_nil, Nat.add_zero, List.map_nil, comparisonBits] at size number output
    have time := end_budget fits number space (show out.length ≤ bound by omega) size
    have ran := (equalityRound v).repeat_stop (fun again _ => again) ((equalityRound v).runFrom_le ended time) rfl
    refine ⟨gap, Nat.le_refl _, by simp, ?_⟩
    rw [start]
    simpa only [writeThresholdEquality, comparisonFuel, List.length_nil, Nat.zero_add, Nat.one_mul, List.append_nil,
      List.map_nil, Nat.add_zero, comparisonBits] using ran
  | cons b todo ih =>
    simp only [List.length_cons, List.map_cons, comparisonBits, List.length_append] at size number room output
    obtain ⟨middle, smaller, spent, first⟩ := equality_bit v b fits pending done todo out tail index gap (by omega)
    have time := bit_budget v (!b) (show index ≤ bound by omega) space (show out.length ≤ bound by omega)
      (show pending.length + done.length + 1 ≤ bound by omega)
    obtain ⟨spare, upper, used, rest⟩ := ih (done ++ [b]) (out ++ fragment v index (!b)) (index + 1) middle
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      (by omega) (by omega) (by omega) (by simp only [List.length_append]; omega)
    have linked := (equalityRound v).repeat_continue (fun again _ => again) ((equalityRound v).runFrom_le first time) rfl rest
    have time' : stepBudget bound + comparisonFuel bound todo.length = comparisonFuel bound (b :: todo).length := by
      simp only [comparisonFuel, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    have index' : index + 1 + todo.length = index + (b :: todo).length := by simp only [List.length_cons]; omega
    rw [time', index'] at linked
    refine ⟨spare, by omega, by simp only [List.length_cons]; omega, ?_⟩
    rw [start]
    simpa only [writeThresholdEquality, List.append_assoc, List.singleton_append, List.map_cons, comparisonBits] using linked

end FO2PO.Decoding.GuardedWord.FormulaThresholdEquality
