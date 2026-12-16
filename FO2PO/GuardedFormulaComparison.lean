import FO2PO.GuardedFormulaIndex

/-! A single finite-control machine writes one complete address equality
test. The processed bits are marked and retained to the left of the
predicate-number field. -/
namespace FO2PO.Decoding.GuardedWord.FormulaComparison

open FO2PO.Statements
open FO2PO.Guarded
open FormulaIndex FormulaOutput

private abbrev C := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev larger : 6 ≤ 7 := by decide
private abbrev widen := AlphabetTape.liftCell larger
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev bits (w : Word) : List C := w.map bit

def mark (b : Bool) : Cell 6 := if b then 6 else 5
def endCell (fits : Bool) : Cell 6 := if fits then 4 else 0

/-- Lists at the left of the head are ordered from nearest to farthest. -/
def addressField (done pending : Word) (fits : Bool) (tail : List (Cell 6)) : List (Cell 6) :=
  done.map mark ++ pending.map (AlphabetTape.binaryCell 4) ++ endCell fits :: tail

def comparisonTape (done pending : Word) (fits : Bool) (tail : List (Cell 6))
    (index gap : Nat) (out : Word) (padding : List (Cell 6)) : AlphabetTape 7 :=
  indexTape (addressField done pending fits tail) index gap out padding

def marks (done : Word) : List C := done.map (widen ∘ mark)

def numeralSide (index gap : Nat) (out : Word) (padding : List (Cell 6)) : List C :=
  bits (encodeNat index) ++ (List.replicate gap 0 ++ 4 :: (bits out ++ padding.map widen))

theorem numeralSide_ne_nil (index gap : Nat) (out : Word) (padding : List (Cell 6)) :
    numeralSide index gap out padding ≠ [] := by
  simp [numeralSide]

theorem comparisonTape_eq (done pending : Word) (fits : Bool)
    (tail : List (Cell 6)) (index gap : Nat) (out : Word) (padding : List (Cell 6)) :
    comparisonTape done pending fits tail index gap out padding =
      R (3 :: (marks done ++ bits pending ++ widen (endCell fits) :: tail.map widen))
        (numeralSide index gap out padding) := by
  have symbols : widen ∘ AlphabetTape.binaryCell 4 = bit := by
    funext b
    cases b <;> exact Fin.ext rfl
  simp only [comparisonTape, indexTape_eq, addressField, List.map_append, List.map_map,
    List.map_cons, symbols, marks, numeralSide]

def isMark (a : C) : Bool := a == 5 || a == 6
private def isInputBit (a : C) : Bool := a == 1 || a == 2

theorem marks_valid (done : Word) (a : C) (h : a ∈ marks done) :
    isMark a = true ∧ a ≠ 3 := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
  cases b <;> decide

private def locate : AlphabetMachine 7 where
  states := 3
  start := 0
  transition q a :=
    match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | _ => if isMark a then .step 2 a .left else .halt (isInputBit a)

private theorem locate_run (done : Word) (a : C) (left right : List C)
    (nonempty : right ≠ []) (unmarked : isMark a = false) :
    locate.runFrom (done.length + 3) locate.start
        (R (3 :: (marks done ++ a :: left)) right) =
      some (isInputBit a, L (a :: left) ((marks done).reverse ++ 3 :: right)) := by
  have enter : locate.Steps 2 locate.start (R (3 :: (marks done ++ a :: left)) right)
      (2 : Fin 3) (L (marks done ++ a :: left) (3 :: right)) := by
    cases right with
    | nil => exact (nonempty rfl).elim
    | cons b rest =>
      have first := AlphabetMachine.Steps.one (M := locate)
        (t := R (3 :: (marks done ++ a :: left)) (b :: rest))
        (show locate.transition locate.start b = .step (1 : Fin 3) b .left from rfl)
      have second := AlphabetMachine.Steps.one (M := locate)
        (t := L (3 :: (marks done ++ a :: left)) (b :: rest))
        (show locate.transition (1 : Fin 3) 3 = .step (2 : Fin 3) 3 .left from rfl)
      exact first.trans second
  have move := locate.sweepLeft (2 : Fin 3) id (marks done) (a :: left) (3 :: right) (by
    intro c hc
    change (if isMark c then _ else _) = _
    simp only [(marks_valid done c hc).1] <;> rfl)
  have found : locate.Steps (marks done).length (2 : Fin 3)
      (L (marks done ++ a :: left) (3 :: right)) (2 : Fin 3)
      (L (a :: left) ((marks done).reverse ++ 3 :: right)) := by
    simpa only [List.map_id_fun, id_eq] using move
  exact (enter.trans found).runFrom
    (show locate.transition (2 : Fin 3) a = _ from by
      change (if isMark a then _ else _) = _
      simp only [unmarked, Bool.false_eq_true] <;> rfl)
    (by simp [marks]; omega)

private def inspected (consume b : Bool) : C := if consume then bit b else widen (endCell b)
private def recorded (consume b : Bool) : C := if consume then widen (mark b) else inspected consume b
private def rewindState (b : Bool) : Fin 5 := if b then 2 else 1
private def finishState (b : Bool) : Fin 5 := if b then 4 else 3

/-- Return the selected bit to finite control. A nonterminal bit is marked
before the head returns to the predicate number. -/
def returnToIndex (consume : Bool) : AlphabetMachine 7 where
  states := 5
  start := 0
  transition q a :=
    match q.val with
    | 0 =>
      let b := a == inspected consume true
      .step (rewindState b) (recorded consume b) .right
    | 1 => if a = 3 then .step 3 a .right else .step 1 a .right
    | 2 => if a = 3 then .step 4 a .right else .step 2 a .right
    | 3 => .halt false
    | _ => .halt true

private theorem return_run_span (consume b : Bool) (span left right : List C)
    (clear : ∀ a ∈ span, a ≠ 3) :
    (returnToIndex consume).runFrom (span.length + 3) (returnToIndex consume).start
        (L (inspected consume b :: left) (span.reverse ++ 3 :: right)) =
      some (b, R (3 :: (span ++ recorded consume b :: left)) right) := by
  let M := returnToIndex consume
  have pick : M.Steps 1 M.start (L (inspected consume b :: left) (span.reverse ++ 3 :: right))
      (rewindState b) (R (recorded consume b :: left) (span.reverse ++ 3 :: right)) := by
    exact AlphabetMachine.Steps.one (M := M) (d := .right)
      (t := L (inspected consume b :: left) (span.reverse ++ 3 :: right))
      (a := recorded consume b) (by cases consume <;> cases b <;> rfl)
  have back := M.sweepRight (rewindState b) id span.reverse
    (recorded consume b :: left) (3 :: right) (by
      intro a ha
      have other := clear a (List.mem_reverse.mp ha)
      unfold M
      cases b <;> simp [returnToIndex, rewindState, other])
  have cross : M.Steps 1 (rewindState b) (R (span ++ recorded consume b :: left) (3 :: right))
      (finishState b) (R (3 :: (span ++ recorded consume b :: left)) right) := by
    exact AlphabetMachine.Steps.one (M := M) (d := .right)
      (t := R (span ++ recorded consume b :: left) (3 :: right))
      (a := 3) (by cases b <;> rfl)
  simp only [List.reverse_reverse, List.map_id_fun, id_eq, List.length_reverse] at back
  exact ((pick.trans back).trans cross).runFrom (by cases b <;> rfl) (by omega)

private theorem return_run (consume b : Bool) (done : Word) (left right : List C) :
    (returnToIndex consume).runFrom (done.length + 3) (returnToIndex consume).start
        (L (inspected consume b :: left) ((marks done).reverse ++ 3 :: right)) =
      some (b, R (3 :: (marks done ++ recorded consume b :: left)) right) := by
  simpa only [marks, List.length_map] using
    return_run_span consume b (marks done) left right (fun a h => (marks_valid done a h).2)

theorem return_bit_from_span (b : Bool) (span left right : List (Cell 7))
    (clear : ∀ a ∈ span, a ≠ 3) :
    (returnToIndex true).runFrom (span.length + 3) (returnToIndex true).start
      (AlphabetTape.pointLeft (AlphabetTape.binaryCell 5 b :: left) (span.reverse ++ 3 :: right)) =
      some (b, AlphabetTape.pointRight (3 :: (span ++ (if b then 6 else 5) :: left)) right) := by
  cases b
  · exact return_run_span true false span left right clear
  · exact return_run_span true true span left right clear

theorem return_sentinel_from_span (fits : Bool) (span left right : List (Cell 7))
    (clear : ∀ a ∈ span, a ≠ 3) :
    (returnToIndex false).runFrom (span.length + 3) (returnToIndex false).start
      (AlphabetTape.pointLeft (widen (endCell fits) :: left) (span.reverse ++ 3 :: right)) =
      some (fits, AlphabetTape.pointRight (3 :: (span ++ widen (endCell fits) :: left)) right) :=
  return_run_span false fits span left right clear

theorem return_end_from_span (span left right : List (Cell 7)) (clear : ∀ a ∈ span, a ≠ 3) :
    (returnToIndex false).runFrom (span.length + 3) (returnToIndex false).start
      (AlphabetTape.pointLeft (4 :: left) (span.reverse ++ 3 :: right)) =
      some (true, AlphabetTape.pointRight (3 :: (span ++ 4 :: left)) right) :=
  return_run_span false true span left right clear

def chooseAfter (select no yes : AlphabetMachine k) : AlphabetMachine k :=
  select.link (no.link yes (fun _ => none))
    (fun b => some (if b then yes.start.natAdd no.states else no.start.castAdd yes.states))

theorem choose_false (select no yes : AlphabetMachine k) {b : Bool}
    {s t u : AlphabetTape k} {first rest : Nat}
    (choice : select.runFrom first select.start s = some (false, t))
    (next : no.runFrom rest no.start t = some (b, u)) :
    (chooseAfter select no yes).runFrom (first + rest) (chooseAfter select no yes).start s = some (b, u) := by
  have tail := no.link_stop yes (fun _ => none) next rfl
  exact select.link_continue (no.link yes (fun _ => none)) _ choice rfl tail

theorem choose_true (select no yes : AlphabetMachine k) {b : Bool}
    {s t u : AlphabetTape k} {first rest : Nat}
    (choice : select.runFrom first select.start s = some (true, t))
    (next : yes.runFrom rest yes.start t = some (b, u)) :
    (chooseAfter select no yes).runFrom (first + rest) (chooseAfter select no yes).start s = some (b, u) := by
  let branches := no.link yes (fun _ => none)
  have tail : branches.runFrom rest (yes.start.natAdd no.states) t = some (b, u) := by
    rw [AlphabetMachine.link_right]
    exact next
  exact select.link_continue branches _ choice rfl tail

/-- Final truth value after the low address bits have been emitted. -/
def endWord (fits : Bool) : Word :=
  if fits then Operator.neg.source ++ Operator.falsum.source else Operator.falsum.source

/-- The encoding of one address conjunct uses only the natural predicate number. -/
def fragment (v : Var) (index : Nat) (b : Bool) : Word :=
  addressLiteralPrefix b ++ (encodeNat 1 ++ encodeNat index ++ encodeVar v)

theorem fragment_eq (v : Var) (p : Fin n) (b : Bool) :
    fragment v p.val b = addressLiteral p v b := rfl

def comparisonBits (v : Var) (index : Nat) (digits : Word) (fits : Bool) : Word :=
  match digits with
  | [] => endWord fits
  | b :: bs => fragment v index b ++ comparisonBits v (index + 1) bs fits

private def emitEnd (fits : Bool) : AlphabetMachine 7 :=
  ((appendLiteral (endWord fits)).liftAlphabet larger).withAnswer false

private def onBit (v : Var) : AlphabetMachine 7 :=
  chooseAfter (returnToIndex true) (emitAddressLiteral v false) (emitAddressLiteral v true)

private def onEnd : AlphabetMachine 7 :=
  chooseAfter (returnToIndex false) (emitEnd false) (emitEnd true)

private def round (v : Var) : AlphabetMachine 7 := chooseAfter locate onEnd (onBit v)

def comparisonMachine (v : Var) : AlphabetMachine 7 :=
  (round v).repeatWhen (fun again _ => again)

private theorem comparisonMachine_start (v : Var) : (comparisonMachine v).start = (round v).start := rfl

private theorem round_bit (v : Var) (b fits : Bool) (done todo out : Word)
    (tail padding : List (Cell 6)) (index gap : Nat) (room : 2 ≤ gap) :
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 ∧
      (round v).runFrom (2 * done.length + 6 + addressLiteralFuel index gap out.length v b)
        (round v).start
        (comparisonTape done (b :: todo) fits tail index gap out
          (List.replicate (fragment v index b).length 0 ++ padding)) =
      some (true, comparisonTape (done ++ [b]) todo fits tail (index + 1) spare
        (out ++ fragment v index b) padding) := by
  let p : Fin (index + 1) := ⟨index, Nat.lt_succ_self _⟩
  let nextPadding := List.replicate (fragment v index b).length (0 : Cell 6) ++ padding
  let right := numeralSide index gap out nextPadding
  let left := bits todo ++ widen (endCell fits) :: tail.map widen
  have unmarked : isMark (bit b) = false := by cases b <;> decide
  have hasBit : isInputBit (bit b) = true := by cases b <;> decide
  have found := locate_run done (bit b) left right (numeralSide_ne_nil index gap out nextPadding) unmarked
  rw [hasBit] at found
  have selected := return_run true b done left right
  have startShape : comparisonTape done (b :: todo) fits tail index gap out nextPadding =
      R (3 :: (marks done ++ bit b :: left)) right := by
    simp only [comparisonTape_eq, left, right, bits, List.map_cons, List.append_assoc, List.cons_append]
  have midShape : comparisonTape (done ++ [b]) todo fits tail index gap out nextPadding =
      R (3 :: (marks done ++ recorded true b :: left)) right := by
    rw [comparisonTape_eq]
    simp only [left, right, marks, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append, recorded, ite_true]
    rfl
  rw [← startShape] at found
  change (returnToIndex true).runFrom _ _ (L (bit b :: left) ((marks done).reverse ++ 3 :: right)) =
    some (b, R (3 :: (marks done ++ recorded true b :: left)) right) at selected
  rw [← midShape] at selected
  obtain ⟨spare, smaller, consumed, wrote⟩ := emit_address_literal_run
    (addressField (done ++ [b]) todo fits tail) padding out gap p v b room
  change (emitAddressLiteral v b).runFrom (addressLiteralFuel index gap out.length v b)
    (emitAddressLiteral v b).start
    (comparisonTape (done ++ [b]) todo fits tail index gap out nextPadding) =
    some (true, comparisonTape (done ++ [b]) todo fits tail (index + 1) spare
      (out ++ fragment v index b) padding) at wrote
  have tailRun : (onBit v).runFrom (done.length + 3 + addressLiteralFuel index gap out.length v b)
      (onBit v).start (L (bit b :: left) ((marks done).reverse ++ 3 :: right)) =
      some (true, comparisonTape (done ++ [b]) todo fits tail (index + 1) spare
        (out ++ fragment v index b) padding) := by
    cases b
    · exact choose_false (returnToIndex true) (emitAddressLiteral v false) (emitAddressLiteral v true) selected wrote
    · exact choose_true (returnToIndex true) (emitAddressLiteral v false) (emitAddressLiteral v true) selected wrote
  have composed := choose_true locate onEnd (onBit v) found tailRun
  refine ⟨spare, smaller, consumed, ?_⟩
  have time : done.length + 3 + (done.length + 3 + addressLiteralFuel index gap out.length v b) =
      2 * done.length + 6 + addressLiteralFuel index gap out.length v b := by omega
  rwa [time] at composed

private theorem round_end (v : Var) (fits : Bool) (done out : Word)
    (tail padding : List (Cell 6)) (index gap : Nat) :
    (round v).runFrom (2 * done.length + 6 +
        literalFuel ((encodeNat index).length + gap) out.length (endWord fits).length) (round v).start
      (comparisonTape done [] fits tail index gap out (List.replicate (endWord fits).length 0 ++ padding)) =
    some (false, comparisonTape done [] fits tail index gap (out ++ endWord fits) padding) := by
  let nextPadding := List.replicate (endWord fits).length (0 : Cell 6) ++ padding
  let left := tail.map widen
  let right := numeralSide index gap out nextPadding
  have unmarked : isMark (widen (endCell fits)) = false := by cases fits <;> decide
  have hasBit : isInputBit (widen (endCell fits)) = false := by cases fits <;> decide
  have found := locate_run done (widen (endCell fits)) left right (numeralSide_ne_nil index gap out nextPadding) unmarked
  rw [hasBit] at found
  have selected := return_run false fits done left right
  have shape : comparisonTape done [] fits tail index gap out nextPadding =
      R (3 :: (marks done ++ widen (endCell fits) :: left)) right := by
    simp only [comparisonTape_eq, left, right, bits, List.map_nil, List.append_assoc, List.nil_append]
  rw [← shape] at found
  change (returnToIndex false).runFrom _ _
    (L (widen (endCell fits) :: left) ((marks done).reverse ++ 3 :: right)) =
    some (fits, R (3 :: (marks done ++ widen (endCell fits) :: left)) right) at selected
  rw [← shape] at selected
  have appended := (appendLiteral (endWord fits)).liftAlphabet_run larger
    (append_literal_with_gap_run (addressField done [] fits tail) padding (encodeNat index) out (endWord fits) gap)
  have wrote : (emitEnd fits).runFrom (literalFuel ((encodeNat index).length + gap) out.length (endWord fits).length)
      (emitEnd fits).start (comparisonTape done [] fits tail index gap out nextPadding) =
        some (false, comparisonTape done [] fits tail index gap (out ++ endWord fits) padding) :=
    ((appendLiteral (endWord fits)).liftAlphabet larger).withAnswer_run false appended
  have tailRun : onEnd.runFrom (done.length + 3 +
      literalFuel ((encodeNat index).length + gap) out.length (endWord fits).length)
      onEnd.start (L (widen (endCell fits) :: left) ((marks done).reverse ++ 3 :: right)) =
      some (false, comparisonTape done [] fits tail index gap (out ++ endWord fits) padding) := by
    cases fits
    · exact choose_false (returnToIndex false) (emitEnd false) (emitEnd true) selected wrote
    · exact choose_true (returnToIndex false) (emitEnd false) (emitEnd true) selected wrote
  have composed := choose_false locate onEnd (onBit v) found tailRun
  have time : done.length + 3 + (done.length + 3 +
      literalFuel ((encodeNat index).length + gap) out.length (endWord fits).length) =
        2 * done.length + 6 +
          literalFuel ((encodeNat index).length + gap) out.length (endWord fits).length := by omega
  rwa [time] at composed


theorem literalFuel_le {a b c x y z : Nat}
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) :
    literalFuel a b c ≤ literalFuel x y z := by
  unfold literalFuel
  apply Nat.mul_le_mul (Nat.succ_le_succ hc)
  unfold roundFuel
  omega

private theorem copyFuel_le {a b c x y z : Nat}
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) :
    copyFuelWithGap a b c ≤ copyFuelWithGap x y z := by
  unfold copyFuelWithGap
  apply Nat.mul_le_mul (Nat.succ_le_succ ha)
  unfold roundFuel
  omega

theorem atomFuel_le {a b c x y z : Nat}
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) (v : Var) :
    atomFuelWithGap a b c v ≤ atomFuelWithGap x y z .x := by
  cases v <;> unfold atomFuelWithGap <;>
    exact Nat.add_le_add (Nat.add_le_add
      (literalFuel_le (by omega) hb (Nat.le_refl _))
      (copyFuel_le ha (by omega) hc))
      (literalFuel_le (by omega) (by omega) (by decide))

/-- Uniform per-round bound in the numeric bound on the predicate number,
the lengths of the processed input and output, and the gap. -/
def stepBudget (size : Nat) : Nat :=
  2 * size + 6 + (literalFuel (3 * size + 3) size 12 +
    atomFuelWithGap (2 * size + 3) (size + 12) size .x + (3 + 5 * (2 * size + 3) + 18 + 3))

theorem bit_budget (v : Var) (b : Bool) {size index gap out done : Nat}
    (hi : index ≤ size) (hg : gap ≤ size) (ho : out ≤ size) (hd : done ≤ size) :
    2 * done + 6 + addressLiteralFuel index gap out v b ≤ stepBudget size := by
  have hsize := EncodingBounds.encodeNat_length_le index
  have pre : (addressLiteralPrefix b).length ≤ 12 := by cases b <;> decide
  unfold addressLiteralFuel stepBudget
  apply Nat.add_le_add (show 2 * done + 6 ≤ 2 * size + 6 by omega)
  apply Nat.add_le_add
  · exact Nat.add_le_add (literalFuel_le (by omega) ho pre) (atomFuel_le (by omega) (by omega) hg v)
  · unfold advanceFuel HeaderCount.incrementFuel
    omega

theorem end_budget (fits : Bool) {size index gap out done : Nat}
    (hi : index ≤ size) (hg : gap ≤ size) (ho : out ≤ size) (hd : done ≤ size) :
    2 * done + 6 + literalFuel ((encodeNat index).length + gap) out (endWord fits).length ≤ stepBudget size := by
  have hsize := EncodingBounds.encodeNat_length_le index
  have f : (endWord fits).length ≤ 12 := by cases fits <;> decide
  unfold stepBudget
  apply Nat.add_le_add (show 2 * done + 6 ≤ 2 * size + 6 by omega)
  exact Nat.le_trans (literalFuel_le (by omega) ho f)
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))

def comparisonFuel (size width : Nat) : Nat := (width + 1) * stepBudget size

theorem comparisonFuel_polynomial {size width : Nat → Nat}
    (hs : Complexity.HasPolyBound size) (hw : Complexity.HasPolyBound width) :
    Complexity.HasPolyBound (fun n => comparisonFuel (size n) (width n)) := by
  unfold comparisonFuel stepBudget literalFuel atomFuelWithGap copyFuelWithGap roundFuel
  repeat first
  | exact hs
  | exact hw
  | apply Complexity.HasPolyBound.const
  | apply Complexity.HasPolyBound.add
  | apply Complexity.HasPolyBound.mul

/-- Execution consumes the pending address as a list kept on the tape. The
transition table has no state depending on the number of address bits. -/
theorem run_comparison (v : Var) (fits : Bool) (done digits out : Word)
    (tail padding : List (Cell 6)) (index gap size : Nat)
    (widthBound : done.length + digits.length ≤ size)
    (indexBound : index + digits.length ≤ size)
    (gapBound : gap ≤ size) (room : 2 * digits.length ≤ gap)
    (outputBound : out.length + (comparisonBits v index digits fits).length ≤ size) :
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 * digits.length ∧
      (comparisonMachine v).runFrom (comparisonFuel size digits.length) (comparisonMachine v).start
        (comparisonTape done digits fits tail index gap out
          (List.replicate (comparisonBits v index digits fits).length 0 ++ padding)) =
      some (false, comparisonTape (done ++ digits) [] fits tail (index + digits.length) spare
        (out ++ comparisonBits v index digits fits) padding) := by
  induction digits generalizing done out index gap with
  | nil =>
    have ran := round_end v fits done out tail padding index gap
    have budget := end_budget fits (size := size) (index := index) (gap := gap)
      (out := out.length) (done := done.length) (by simpa using indexBound) gapBound
      (by omega) (by simpa using widthBound)
    have stopped := (round v).repeat_stop (fun again _ => again)
      ((round v).runFrom_le ran budget) rfl
    refine ⟨gap, Nat.le_refl _, by simp, ?_⟩
    rw [comparisonMachine_start]
    simpa [comparisonMachine, comparisonFuel, comparisonBits] using stopped
  | cons b more ih =>
    let word := fragment v index b
    let suffix := comparisonBits v (index + 1) more fits
    have room' : 2 ≤ gap := by simp only [List.length_cons] at room; omega
    obtain ⟨spare, smaller, used, step⟩ :=
      round_bit v b fits done more out tail (List.replicate suffix.length 0 ++ padding) index gap room'
    have budget := bit_budget v b (size := size) (index := index) (gap := gap)
      (out := out.length) (done := done.length) (by omega) gapBound (by omega) (by omega)
    have restWidth : (done ++ [b]).length + more.length ≤ size := by
      simp only [List.length_append, List.length_cons, List.length_nil] at widthBound ⊢
      omega
    have restIndex : index + 1 + more.length ≤ size := by
      simp only [List.length_cons] at indexBound
      omega
    have restGap : 2 * more.length ≤ spare := by
      simp only [List.length_cons] at room
      omega
    have restOut : (out ++ word).length + suffix.length ≤ size := by
      simp only [comparisonBits, List.length_append] at outputBound
      simp only [word, suffix, List.length_append]
      omega
    obtain ⟨finished, finished_le, spent, rest⟩ := ih (done ++ [b]) (out ++ word) (index + 1) spare
      restWidth restIndex (Nat.le_trans smaller gapBound) restGap restOut
    have combined := (round v).repeat_continue (fun again _ => again)
      ((round v).runFrom_le step budget) rfl rest
    have joined : List.replicate word.length (0 : Cell 6) ++ (List.replicate suffix.length 0 ++ padding) =
        List.replicate (comparisonBits v index (b :: more) fits).length 0 ++ padding := by
      simp only [← List.append_assoc, List.replicate_append_replicate, comparisonBits, List.length_append,
        word, suffix]
    have time : stepBudget size + comparisonFuel size more.length = comparisonFuel size (b :: more).length := by
      simp only [comparisonFuel, List.length_cons, Nat.succ_mul]
      omega
    have finalIndex : index + 1 + more.length = index + (b :: more).length := by
      simp only [List.length_cons]
      omega
    refine ⟨finished, Nat.le_trans finished_le smaller, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · rw [comparisonMachine_start]
      rw [time, finalIndex] at combined
      simpa only [comparisonMachine, word, suffix, joined, comparisonBits, List.append_assoc,
        List.singleton_append] using combined

/-- Low bits in the order of the address-predicate declarations. -/
def addressDigits : Nat → Nat → Word
  | 0, _ => []
  | width + 1, target => decide (target % 2 = 1) :: addressDigits width (target / 2)

def highAddress : Nat → Nat → Nat
  | 0, target => target
  | width + 1, target => highAddress width (target / 2)

theorem highAddress_zero (width : Nat) : highAddress width 0 = 0 := by
  induction width with
  | zero => rfl
  | succ n ih => exact ih

theorem addressDigits_zero (width : Nat) : addressDigits width 0 = List.replicate width false := by
  induction width with
  | zero => rfl
  | succ n ih => simpa [addressDigits, List.replicate_succ] using ih

theorem last_address (width : Nat) :
    addressDigits width (2 ^ width - 1) = List.replicate width true ∧
      highAddress width (2 ^ width - 1) = 0 := by
  induction width with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have positive := Nat.two_pow_pos n
    have bit : (2 ^ (n + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
    have quotient : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by rw [Nat.pow_succ]; omega
    constructor
    · simp only [addressDigits, bit, decide_true, quotient, ih.1, List.replicate_succ]
    · simpa only [highAddress, quotient] using ih.2

@[simp] theorem addressDigits_length (width target : Nat) : (addressDigits width target).length = width := by
  induction width generalizing target with
  | zero => rfl
  | succ width ih => simp [addressDigits, ih]

/-- Consecutively numbered address predicates are written in the same order
as the source syntax's little-endian equality test. -/
theorem comparisonBits_eq (v : Var) (ps : List (Fin n)) (first target : Nat)
    (numbered : ∀ j (h : j < ps.length), (ps[j]'h).val = first + j) :
    comparisonBits v first (addressDigits ps.length target) (decide (highAddress ps.length target = 0)) =
      encodeSyntax (Addresses.equalTo v ps target) := by
  rw [← comparisonWord_eq]
  induction ps generalizing first target with
  | nil =>
    by_cases h : target = 0
    · simp [comparisonBits, comparisonWord, addressDigits, highAddress, endWord, h, Operator.source,
        encodeSyntax]
    · simp [comparisonBits, comparisonWord, addressDigits, highAddress, endWord, h]
  | cons p more ih =>
    have base : p.val = first := by
      have key := numbered 0 (by simp)
      change p.val = first + 0 at key
      exact key
    have tail : ∀ j (h : j < more.length), (more[j]'h).val = first + 1 + j := by
      intro j h
      have step := numbered (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at step
      rwa [show first + 1 + j = first + (j + 1) by omega]
    simp only [List.length_cons, addressDigits, highAddress, comparisonBits, comparisonWord]
    rw [ih (first + 1) (target / 2) tail, ← fragment_eq, base]


private def afterAddressBit (body : AlphabetMachine 7) : AlphabetMachine 7 :=
  (returnToIndex true).link body (fun _ => some body.start)

private def countEnd : AlphabetMachine 7 := (returnToIndex false).withAnswer false

/-- Mark one more address digit and execute the body on the numeral.
If every digit is marked, return to the numeral with answer false. -/
def visitAddress (body : AlphabetMachine 7) : AlphabetMachine 7 :=
  chooseAfter locate countEnd (afterAddressBit body)

private theorem select_address_bit (digit fits : Bool) (done todo out : Word)
    (tail padding : List (Cell 6)) (index gap : Nat) :
    ∃ selected,
      locate.runFrom (done.length + 3) locate.start (comparisonTape done (digit :: todo) fits tail index gap out padding) =
        some (true, selected) ∧
      (returnToIndex true).runFrom (done.length + 3) (returnToIndex true).start selected =
        some (digit, comparisonTape (done ++ [digit]) todo fits tail index gap out padding) := by
  let right := numeralSide index gap out padding
  let left := bits todo ++ widen (endCell fits) :: tail.map widen
  have unmarked : isMark (bit digit) = false := by cases digit <;> decide
  have hasBit : isInputBit (bit digit) = true := by cases digit <;> decide
  have found := locate_run done (bit digit) left right (numeralSide_ne_nil index gap out padding) unmarked
  rw [hasBit] at found
  have selected := return_run true digit done left right
  have startShape : comparisonTape done (digit :: todo) fits tail index gap out padding =
      R (3 :: (marks done ++ bit digit :: left)) right := by
    simp only [comparisonTape_eq, left, right, bits, List.map_cons, List.append_assoc, List.cons_append]
  have midShape : comparisonTape (done ++ [digit]) todo fits tail index gap out padding =
      R (3 :: (marks done ++ recorded true digit :: left)) right := by
    rw [comparisonTape_eq]
    simp only [left, right, marks, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append, recorded, ite_true]
    rfl
  rw [← startShape] at found
  change (returnToIndex true).runFrom _ _ (L (bit digit :: left) ((marks done).reverse ++ 3 :: right)) =
    some (digit, R (3 :: (marks done ++ recorded true digit :: left)) right) at selected
  rw [← midShape] at selected
  exact ⟨_, found, selected⟩

theorem visit_address_bit (body : AlphabetMachine 7) (digit fits : Bool) (done todo out : Word)
    (tail padding : List (Cell 6)) (index gap fuel : Nat) {answer : Bool} {result : AlphabetTape 7}
    (ran : body.runFrom fuel body.start
      (comparisonTape (done ++ [digit]) todo fits tail index gap out padding) = some (answer, result)) :
    (visitAddress body).runFrom (2 * done.length + 6 + fuel) (visitAddress body).start
      (comparisonTape done (digit :: todo) fits tail index gap out padding) = some (answer, result) := by
  obtain ⟨_, found, selected⟩ := select_address_bit digit fits done todo out tail padding index gap
  have visited := (returnToIndex true).link_continue body (fun _ => some body.start)
    selected rfl ran
  have composed := choose_true locate countEnd (afterAddressBit body) found visited
  have time : done.length + 3 + (done.length + 3 + fuel) = 2 * done.length + 6 + fuel := by omega
  rwa [time] at composed

/-- The two bodies may depend on the digit just marked. -/
def visitAddressBy (no yes : AlphabetMachine 7) : AlphabetMachine 7 :=
  chooseAfter locate countEnd (chooseAfter (returnToIndex true) no yes)

theorem visit_address_by_false (no yes : AlphabetMachine 7) (fits : Bool) (done todo out : Word)
    (tail padding : List (Cell 6)) (index gap fuel : Nat) {answer : Bool} {result : AlphabetTape 7}
    (ran : no.runFrom fuel no.start
      (comparisonTape (done ++ [false]) todo fits tail index gap out padding) = some (answer, result)) :
    (visitAddressBy no yes).runFrom (2 * done.length + 6 + fuel) (visitAddressBy no yes).start
      (comparisonTape done (false :: todo) fits tail index gap out padding) = some (answer, result) := by
  obtain ⟨_, found, selected⟩ := select_address_bit false fits done todo out tail padding index gap
  have visited := choose_false (returnToIndex true) no yes selected ran
  have all := choose_true locate countEnd (chooseAfter (returnToIndex true) no yes) found visited
  have time : done.length + 3 + (done.length + 3 + fuel) = 2 * done.length + 6 + fuel := by omega
  rwa [time] at all

theorem visit_address_by_true (no yes : AlphabetMachine 7) (fits : Bool) (done todo out : Word)
    (tail padding : List (Cell 6)) (index gap fuel : Nat) {answer : Bool} {result : AlphabetTape 7}
    (ran : yes.runFrom fuel yes.start
      (comparisonTape (done ++ [true]) todo fits tail index gap out padding) = some (answer, result)) :
    (visitAddressBy no yes).runFrom (2 * done.length + 6 + fuel) (visitAddressBy no yes).start
      (comparisonTape done (true :: todo) fits tail index gap out padding) = some (answer, result) := by
  obtain ⟨_, found, selected⟩ := select_address_bit true fits done todo out tail padding index gap
  have visited := choose_true (returnToIndex true) no yes selected ran
  have all := choose_true locate countEnd (chooseAfter (returnToIndex true) no yes) found visited
  have time : done.length + 3 + (done.length + 3 + fuel) = 2 * done.length + 6 + fuel := by omega
  rwa [time] at all

private theorem visit_address_terminal (selectedBody : AlphabetMachine 7) (fits : Bool) (done out : Word)
    (tail padding : List (Cell 6)) (index gap : Nat) :
    (chooseAfter locate countEnd selectedBody).runFrom (2 * done.length + 6)
      (chooseAfter locate countEnd selectedBody).start
      (comparisonTape done [] fits tail index gap out padding) =
    some (false, comparisonTape done [] fits tail index gap out padding) := by
  let left := tail.map widen
  let right := numeralSide index gap out padding
  have unmarked : isMark (widen (endCell fits)) = false := by cases fits <;> decide
  have hasBit : isInputBit (widen (endCell fits)) = false := by cases fits <;> decide
  have found := locate_run done (widen (endCell fits)) left right
    (numeralSide_ne_nil index gap out padding) unmarked
  rw [hasBit] at found
  have selected := return_run false fits done left right
  have shape : comparisonTape done [] fits tail index gap out padding =
      R (3 :: (marks done ++ widen (endCell fits) :: left)) right := by
    simp only [comparisonTape_eq, left, right, bits, List.map_nil, List.append_assoc, List.nil_append]
  rw [← shape] at found
  change (returnToIndex false).runFrom _ _
    (L (widen (endCell fits) :: left) ((marks done).reverse ++ 3 :: right)) =
    some (fits, R (3 :: (marks done ++ widen (endCell fits) :: left)) right) at selected
  rw [← shape] at selected
  have back := (returnToIndex false).withAnswer_run false selected
  have composed := choose_false locate countEnd selectedBody found back
  have time : done.length + 3 + (done.length + 3) = 2 * done.length + 6 := by omega
  rwa [time] at composed

theorem visit_address_end (body : AlphabetMachine 7) (fits : Bool) (done out : Word)
    (tail padding : List (Cell 6)) (index gap : Nat) :
    (visitAddress body).runFrom (2 * done.length + 6) (visitAddress body).start
      (comparisonTape done [] fits tail index gap out padding) =
    some (false, comparisonTape done [] fits tail index gap out padding) :=
  visit_address_terminal (afterAddressBit body) fits done out tail padding index gap

theorem visit_address_by_end (no yes : AlphabetMachine 7) (fits : Bool) (done out : Word)
    (tail padding : List (Cell 6)) (index gap : Nat) :
    (visitAddressBy no yes).runFrom (2 * done.length + 6) (visitAddressBy no yes).start
      (comparisonTape done [] fits tail index gap out padding) =
    some (false, comparisonTape done [] fits tail index gap out padding) :=
  visit_address_terminal (chooseAfter (returnToIndex true) no yes) fits done out tail padding index gap

private abbrev countRound : AlphabetMachine 7 := visitAddress advanceIndex

/-- Count the width by marking the address digits and advancing the numeral
once per digit. The output and the low address bits are preserved. -/
def countAddress : AlphabetMachine 7 := countRound.repeatWhen (fun again _ => again)

private theorem countAddress_start : countAddress.start = countRound.start := rfl

private theorem count_bit_run (digit fits : Bool) (done todo out : Word)
    (tail padding : List (Cell 6)) (index gap : Nat) (room : 2 ≤ gap) :
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 ∧
      countRound.runFrom (2 * done.length + 6 + advanceFuel index) countRound.start
        (comparisonTape done (digit :: todo) fits tail index gap out padding) =
      some (true, comparisonTape (done ++ [digit]) todo fits tail (index + 1) spare out padding) := by
  obtain ⟨spare, smaller, used, ran⟩ :=
    advance_index_run (addressField (done ++ [digit]) todo fits tail) padding index gap out room
  exact ⟨spare, smaller, used,
    visit_address_bit advanceIndex digit fits done todo out tail padding index gap (advanceFuel index) ran⟩

private def countStepFuel (bound : Nat) : Nat := 2 * bound + 6 + (3 + 5 * (2 * bound + 3) + 18 + 3)

def countAddressFuel (bound width : Nat) : Nat := (width + 1) * countStepFuel bound

theorem countAddressFuel_polynomial {bound width : Nat → Nat}
    (hb : Complexity.HasPolyBound bound) (hw : Complexity.HasPolyBound width) :
    Complexity.HasPolyBound (fun n => countAddressFuel (bound n) (width n)) := by
  unfold countAddressFuel countStepFuel
  repeat first
  | exact hb
  | exact hw
  | apply Complexity.HasPolyBound.const
  | apply Complexity.HasPolyBound.add
  | apply Complexity.HasPolyBound.mul

theorem run_count_address (fits : Bool) (done digits out : Word)
    (tail padding : List (Cell 6)) (index gap bound : Nat)
    (lengthBound : done.length + digits.length ≤ bound)
    (indexBound : index + digits.length ≤ bound) (room : 2 * digits.length ≤ gap) :
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 * digits.length ∧
      countAddress.runFrom (countAddressFuel bound digits.length) countAddress.start
        (comparisonTape done digits fits tail index gap out padding) =
      some (false, comparisonTape (done ++ digits) [] fits tail (index + digits.length) spare out padding) := by
  induction digits generalizing done index gap with
  | nil =>
    have run := visit_address_end advanceIndex fits done out tail padding index gap
    have time : 2 * done.length + 6 ≤ countStepFuel bound := by
      simp only [List.length_nil, Nat.add_zero] at lengthBound
      unfold countStepFuel
      omega
    have stopped := countRound.repeat_stop (fun b _ => b) (countRound.runFrom_le run time) rfl
    refine ⟨gap, Nat.le_refl _, by simp, ?_⟩
    rw [countAddress_start]
    simpa [countAddress, countAddressFuel] using stopped
  | cons digit rest ih =>
    have room' : 2 ≤ gap := by simp only [List.length_cons] at room; omega
    obtain ⟨spare, smaller, used, step⟩ := count_bit_run digit fits done rest out tail padding index gap room'
    have laterLength : (done ++ [digit]).length + rest.length ≤ bound := by
      simp only [List.length_append, List.length_cons, List.length_nil] at lengthBound ⊢
      omega
    have laterIndex : index + 1 + rest.length ≤ bound := by simp only [List.length_cons] at indexBound; omega
    have laterRoom : 2 * rest.length ≤ spare := by simp only [List.length_cons] at room; omega
    obtain ⟨last, lastLe, spent, later⟩ := ih (done ++ [digit]) (index + 1) spare laterLength laterIndex laterRoom
    have time : 2 * done.length + 6 + advanceFuel index ≤ countStepFuel bound := by
      have h := EncodingBounds.encodeNat_length_le index
      unfold countStepFuel advanceFuel HeaderCount.incrementFuel
      omega
    have combined := countRound.repeat_continue (fun b _ => b) (countRound.runFrom_le step time) rfl later
    have sum : countStepFuel bound + countAddressFuel bound rest.length = countAddressFuel bound (digit :: rest).length := by
      simp only [countAddressFuel, List.length_cons, Nat.succ_mul]
      omega
    have indexEq : index + 1 + rest.length = index + (digit :: rest).length := by
      simp only [List.length_cons]
      omega
    refine ⟨last, Nat.le_trans lastLe smaller, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · rw [countAddress_start, ← sum]
      simpa only [countAddress, List.append_assoc, List.singleton_append, indexEq] using combined

end FO2PO.Decoding.GuardedWord.FormulaComparison
