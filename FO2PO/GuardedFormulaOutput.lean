import FO2PO.GuardedMacros
import FO2PO.AlphabetControl

/-! Append a guarded operator or atom to a binary output on one tape. A
delimited source field holds the variable-length part of an atom (its
predicate number). Marked digits are restored before returning. -/
namespace FO2PO.Decoding.GuardedWord.FormulaOutput

open Statements

private abbrev C := Cell 6
private abbrev R := @AlphabetTape.pointRight 6
private abbrev L := @AlphabetTape.pointLeft 6
private abbrev bit := AlphabetTape.binaryCell 4
private abbrev cells (w : Word) : List C := w.map bit
private def marked (b : Bool) : C := if b then 6 else 5
private def unmark (a : C) : C := if a = 6 then bit true else bit false

private def sourceLayout (left field : List C) (gap : Nat) (out : Word) (padding : List C) : AlphabetTape 6 :=
  R (3 :: left) (field ++ List.replicate gap 0 ++ 4 :: (cells out ++ padding))

/-- The blanks between the numeral and the output delimiter can be used
when the numeral grows. The output begins immediately after the delimiter. -/
def tapeWithGap (left : List (Cell 6)) (field : Word) (gap : Nat) (output : Word)
    (padding : List (Cell 6)) : AlphabetTape 6 :=
  sourceLayout left (cells field) gap output padding

/-- The head is at the first digit of the source field, or at its right
delimiter if the field is empty. The left list starts with the cell nearest the head. -/
def tape (left : List (Cell 6)) (field output : Word) (padding : List (Cell 6)) : AlphabetTape 6 :=
  tapeWithGap left field 0 output padding

private def seek (b : Bool) : Fin 9 := if b then 2 else 1
private def writeState (b : Bool) : Fin 9 := if b then 8 else 7

private abbrev copyRound : AlphabetMachine 6 where
  states := 9
  start := 0
  transition q a := match q.val with
    | 0 =>
      if a = 5 ∨ a = 6 then .step 0 a .right else
      if a = 4 ∨ a = 0 then .step 4 a .left else
        let b := a == bit true
        .step (seek b) (marked b) .right
    | 1 => if a = 4 then .step 7 a .right else .step 1 a .right
    | 2 => if a = 4 then .step 8 a .right else .step 2 a .right
    | 3 => if a = 3 then .step 5 3 .right else .step 3 a .left
    | 4 => if a = 3 then .step 6 3 .right else .step 4 (unmark a) .left
    | 5 => .halt true
    | 7 => if a = 0 then .step 3 (bit false) .left else .step 7 a .right
    | 8 => if a = 0 then .step 3 (bit true) .left else .step 8 a .right
    | _ => .halt false

private theorem mark_valid (w : Word) (a : C) (mem : a ∈ w.map marked) :
    a ≠ 0 ∧ a ≠ 3 := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
  cases b <;> decide

private theorem bit_valid (w : Word) (a : C) (mem : a ∈ cells w) :
    a ≠ 0 ∧ a ≠ 3 := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
  cases b <;> decide

private theorem restore_marked (w : Word) : (w.map marked).map unmark = cells w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change unmark (marked b) :: (w.map marked).map unmark = bit b :: cells w
    rw [ih]
    cases b <;> rfl

private theorem suffix_valid (field : Word) (a : C) (mem : a ∈ cells field) : a ≠ 4 ∧ a ≠ 3 := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
  cases b <;> decide

/-- Skip the numeral's reserve and the output delimiter before looking for
the first free output cell. The visited symbols may include marked digits. -/
private theorem seek_write (b : Bool) (left visited index padding : List C) (gap : Nat) (out : Word)
    (pl : ∀ a ∈ visited, a ≠ 3) (il : ∀ a ∈ index, a ≠ 4 ∧ a ≠ 3) :
    let suffix := index ++ List.replicate gap 0 ++ 4 :: cells out
    copyRound.Steps (suffix.length + 1 + (suffix.length + visited.length) + 1)
      (seek b) (R (visited.reverse ++ 3 :: left) (suffix ++ 0 :: padding))
      (5 : Fin 9) (R (3 :: left) (visited ++ suffix ++ bit b :: padding)) := by
  let before := visited.reverse ++ 3 :: left
  let middle := index ++ List.replicate gap (0 : C)
  let payload := cells out
  let suffix := middle ++ 4 :: payload
  have middleGood (a : C) (mem : a ∈ middle) : a ≠ 4 ∧ a ≠ 3 := by
    rcases List.mem_append.mp mem with inIndex | inGap
    · exact il a inIndex
    · obtain rfl := List.eq_of_mem_replicate inGap
      decide
  have scan := copyRound.sweepRight (seek b) id middle before (4 :: (payload ++ 0 :: padding)) (by
    intro a mem
    have h := (middleGood a mem).1
    cases b <;> change (if a = 4 then _ else _) = _ <;> rw [ite_eq_right h] <;> rfl)
  have atDivider : copyRound.Steps middle.length (seek b)
      (R before (suffix ++ 0 :: padding)) (seek b)
      (R (middle.reverse ++ before) (4 :: (payload ++ 0 :: padding))) := by
    simpa only [suffix, List.append_assoc, List.cons_append, List.map_id_fun, id_eq] using scan
  have cross := AlphabetMachine.Steps.one (M := copyRound)
    (t := R (middle.reverse ++ before) (4 :: (payload ++ 0 :: padding)))
    (show copyRound.transition (seek b) 4 = .step (writeState b) 4 .right from by cases b <;> rfl)
  have scanOut := copyRound.sweepRight (writeState b) id payload (4 :: middle.reverse ++ before)
    (0 :: padding) (by
      intro a mem
      have h := (bit_valid out a mem).1
      cases b <;> change (if a = 0 then _ else _) = _ <;> rw [ite_eq_right h] <;> rfl)
  have there : copyRound.Steps suffix.length (seek b) (R before (suffix ++ 0 :: padding))
      (writeState b) (R (suffix.reverse ++ before) (0 :: padding)) := by
    have length : suffix.length = middle.length + 1 + payload.length := by
      simp only [suffix, List.length_append, List.length_cons]
      omega
    rw [length]
    simpa only [suffix, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.cons_append, List.map_id_fun, id_eq, List.nil_append] using (atDivider.trans cross).trans scanOut
  have write := AlphabetMachine.Steps.one (M := copyRound) (t := R (suffix.reverse ++ before) (0 :: padding))
    (show copyRound.transition (writeState b) 0 = .step (3 : Fin 9) (bit b) .left from by cases b <;> rfl)
  let crossed := suffix.reverse ++ visited.reverse
  have back := copyRound.sweepLeft (3 : Fin 9) id crossed (3 :: left) (bit b :: padding) (by
    intro a mem
    have h : a ≠ 3 := by
      rcases List.mem_append.mp mem with hs | hp
      · rcases List.mem_append.mp (List.mem_reverse.mp hs) with inMiddle | afterMiddle
        · exact (middleGood a inMiddle).2
        · rcases List.mem_cons.mp afterMiddle with rfl | inOut
          · decide
          · exact (bit_valid out a inOut).2
      · exact pl a (List.mem_reverse.mp hp)
    change (if a = 3 then _ else _) = _
    rw [ite_eq_right h]
    rfl)
  have returned : copyRound.Steps (suffix.length + visited.length) (3 : Fin 9)
      (L (suffix.reverse ++ before) (bit b :: padding))
      (3 : Fin 9) (L (3 :: left) (visited ++ suffix ++ bit b :: padding)) := by
    simpa only [crossed, before, List.map_id_fun, id_eq, List.reverse_append, List.reverse_reverse,
      List.length_append, List.length_reverse, List.append_assoc] using back
  have finish := AlphabetMachine.Steps.one (M := copyRound)
    (t := L (3 :: left) (visited ++ suffix ++ bit b :: padding))
    (show copyRound.transition (3 : Fin 9) 3 = .step (5 : Fin 9) 3 .right from rfl)
  exact ((there.trans write).trans returned).trans finish

private theorem skip_marked (left right : List C) (done : Word) :
    copyRound.Steps done.length copyRound.start
      (R (3 :: left) (done.map marked ++ right)) (0 : Fin 9)
      (R ((done.map marked).reverse ++ 3 :: left) right) := by
  have scan := copyRound.sweepRight copyRound.start id (done.map marked) (3 :: left) right (by
    intro a mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl)
  simpa only [List.length_map, List.map_id_fun, id_eq] using scan

def roundFuel (sourceLength outputLength : Nat) : Nat :=
  2 * (sourceLength + outputLength) + 5

private theorem copy_one (left padding : List C) (done rest out : Word) (gap : Nat) (b : Bool) :
    copyRound.runFrom (roundFuel (done.length + (b :: rest).length + gap) out.length) copyRound.start
        (sourceLayout left (done.map marked ++ cells (b :: rest)) gap out (0 :: padding)) =
      some (true, sourceLayout left ((done ++ [b]).map marked ++ cells rest) gap (out ++ [b]) padding) := by
  let passed := done.map marked
  let visited := passed ++ [marked b]
  let suffix := cells rest ++ List.replicate gap 0 ++ 4 :: cells out
  have pick : copyRound.Steps 1 (0 : Fin 9)
      (R (passed.reverse ++ 3 :: left) (bit b :: (suffix ++ 0 :: padding))) (seek b)
      (R (visited.reverse ++ 3 :: left) (suffix ++ 0 :: padding)) := by
    have cmd : copyRound.transition (0 : Fin 9) (bit b) = .step (seek b) (marked b) .right := by
      cases b <;> rfl
    have reverseVisited : visited.reverse = marked b :: passed.reverse := by
      simp only [visited, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [reverseVisited]
    exact AlphabetMachine.Steps.one (M := copyRound)
      (t := R (passed.reverse ++ 3 :: left) (bit b :: (suffix ++ 0 :: padding))) cmd
  have pl (a : C) (mem : a ∈ visited) : a ≠ 3 := by
    have same : visited = (done ++ [b]).map marked := by simp only [visited, passed, List.map_append, List.map_singleton]
    exact (mark_valid _ a (same ▸ mem)).2
  have written := seek_write b left visited (cells rest) padding gap out pl (suffix_valid rest)
  have path := ((skip_marked left (bit b :: (suffix ++ 0 :: padding)) done).trans pick).trans written
  have ran := path.runFrom (show copyRound.transition (5 : Fin 9) _ = .halt true from rfl)
    (show _ + 1 ≤ roundFuel (done.length + (b :: rest).length + gap) out.length from by
      simp only [visited, passed, cells, List.length_append, List.length_map, List.length_cons,
        List.length_nil, List.length_replicate, roundFuel]
      omega)
  simpa only [sourceLayout, visited, passed, suffix, cells, List.map_cons, List.map_append, List.map_singleton,
    List.append_assoc, List.cons_append, List.singleton_append, List.map_nil, List.nil_append] using ran

private theorem copy_done (left padding : List C) (done out : Word) (gap : Nat) :
    copyRound.runFrom (roundFuel (done.length + gap) out.length) copyRound.start
        (sourceLayout left (done.map marked) gap out padding) =
      some (false, tapeWithGap left done gap out padding) := by
  let right := List.replicate gap (0 : C) ++ 4 :: (cells out ++ padding)
  let passed := done.map marked
  have scan := skip_marked left right done
  have turn : copyRound.Steps 1 (0 : Fin 9) (R (passed.reverse ++ 3 :: left) right)
      (4 : Fin 9) (L (passed.reverse ++ 3 :: left) right) := by
    cases gap with
    | zero =>
      change copyRound.Steps 1 (0 : Fin 9) (R (passed.reverse ++ 3 :: left) (4 :: (cells out ++ padding)))
        (4 : Fin 9) (L (passed.reverse ++ 3 :: left) (4 :: (cells out ++ padding)))
      exact .one (a := 4) (d := .left) rfl
    | succ n =>
      change copyRound.Steps 1 (0 : Fin 9) (R (passed.reverse ++ 3 :: left)
          (0 :: (List.replicate n 0 ++ 4 :: (cells out ++ padding)))) (4 : Fin 9)
        (L (passed.reverse ++ 3 :: left) (0 :: (List.replicate n 0 ++ 4 :: (cells out ++ padding))))
      exact .one (a := 0) (d := .left) rfl
  have back := copyRound.sweepLeft (4 : Fin 9) unmark passed.reverse (3 :: left) right (by
    intro a mem
    have h := (mark_valid done a (List.mem_reverse.mp mem)).2
    change (if a = 3 then _ else _) = _
    rw [ite_eq_right h])
  have restored : copyRound.Steps done.length (4 : Fin 9) (L (passed.reverse ++ 3 :: left) right)
      (4 : Fin 9) (L (3 :: left) (cells done ++ right)) := by
    simpa only [passed, List.length_reverse, List.reverse_reverse, List.length_map, restore_marked] using back
  have finish := AlphabetMachine.Steps.one (M := copyRound) (t := L (3 :: left) (cells done ++ right))
    (show copyRound.transition (4 : Fin 9) 3 = .step (6 : Fin 9) 3 .right from rfl)
  have path := ((scan.trans turn).trans restored).trans finish
  have ran := path.runFrom (show copyRound.transition (6 : Fin 9) _ = .halt false from rfl)
    (show _ + 1 ≤ roundFuel (done.length + gap) out.length from by unfold roundFuel; omega)
  simpa only [sourceLayout, tapeWithGap, right, AlphabetTape.pointLeft, AlphabetTape.move,
    AlphabetTape.pointRight, AlphabetTape.readSide, List.append_assoc] using ran

private def more (answer : Bool) (_ : C) : Bool := answer

def copyField : AlphabetMachine 6 := copyRound.repeatWhen more

private theorem copy_remaining (left padding : List C) (done remaining out : Word) (gap limit : Nat)
    (fits : out.length + remaining.length ≤ limit) :
    copyField.runFrom ((remaining.length + 1) * roundFuel (done.length + remaining.length + gap) limit) copyField.start
        (sourceLayout left (done.map marked ++ cells remaining) gap out (List.replicate remaining.length 0 ++ padding)) =
      some (false, tapeWithGap left (done ++ remaining) gap (out ++ remaining) padding) := by
  induction remaining generalizing done out with
  | nil =>
    have completed := copyRound.repeat_stop more
      (copyRound.runFrom_le (copy_done left padding done out gap)
        (show roundFuel (done.length + gap) out.length ≤ roundFuel (done.length + gap) limit by
          simp only [List.length_nil, Nat.add_zero] at fits
          unfold roundFuel
          omega)) rfl
    simpa only [copyField, AlphabetMachine.repeatWhen, List.length_nil, Nat.add_zero, Nat.zero_add, Nat.one_mul, List.append_nil,
      List.replicate_zero, List.nil_append, cells, List.map_nil] using completed
  | cons b rest ih =>
    let spare := List.replicate rest.length (0 : C) ++ padding
    let count := done.length + (b :: rest).length
    have nextCount : (done ++ [b]).length + rest.length = count := by
      simp only [count, List.length_append, List.length_cons, List.length_nil]
      omega
    have first := copyRound.runFrom_le (copy_one left spare done rest out gap b)
      (show roundFuel (count + gap) out.length ≤ roundFuel (count + gap) limit by unfold roundFuel; omega)
    have next := ih (done ++ [b]) (out ++ [b]) (by
      simp only [List.length_append, List.length_cons, List.length_nil] at fits ⊢
      omega)
    rw [nextCount] at next
    have step := copyRound.repeat_continue more first rfl next
    have total : roundFuel (count + gap) limit + (rest.length + 1) * roundFuel (count + gap) limit =
        ((b :: rest).length + 1) * roundFuel (count + gap) limit := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    rw [total] at step
    simpa only [copyField, AlphabetMachine.repeatWhen, count, spare, List.length_cons, List.replicate_succ,
      List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using step

def copyFuelWithGap (sourceLength outputLength gap : Nat) : Nat :=
  (sourceLength + 1) * roundFuel (sourceLength + gap) (outputLength + sourceLength)

def copyFuel (sourceLength outputLength : Nat) : Nat :=
  copyFuelWithGap sourceLength outputLength 0

theorem copy_field_with_gap_run (left padding : List (Cell 6)) (field out : Word) (gap : Nat) :
    copyField.runFrom (copyFuelWithGap field.length out.length gap) copyField.start
        (tapeWithGap left field gap out (List.replicate field.length 0 ++ padding)) =
      some (false, tapeWithGap left field gap (out ++ field) padding) := by
  simpa only [copyFuelWithGap, tapeWithGap, List.length_nil, Nat.zero_add, List.map_nil, List.nil_append] using
    copy_remaining left padding [] field out gap (out.length + field.length) (Nat.le_refl _)

theorem copy_field_run (left padding : List (Cell 6)) (field out : Word) :
    copyField.runFrom (copyFuel field.length out.length) copyField.start
        (tape left field out (List.replicate field.length 0 ++ padding)) =
      some (false, tape left field (out ++ field) padding) :=
  copy_field_with_gap_run left padding field out 0

private def appendBit (b : Bool) : AlphabetMachine 6 := { copyRound with start := seek b }

private theorem append_bit_run (left padding : List C) (field out : Word) (gap : Nat) (b : Bool) :
    (appendBit b).runFrom (roundFuel (field.length + gap) out.length) (appendBit b).start
        (tapeWithGap left field gap out (0 :: padding)) =
      some (true, tapeWithGap left field gap (out ++ [b]) padding) := by
  let suffix := cells field ++ List.replicate gap 0 ++ 4 :: cells out
  have written := seek_write b left [] (cells field) padding gap out (by simp) (suffix_valid field)
  have ran := written.runFrom (show copyRound.transition (5 : Fin 9) _ = .halt true from rfl)
    (show _ + 1 ≤ roundFuel (field.length + gap) out.length from by
      simp only [cells, List.length_append, List.length_cons, List.length_map, List.length_nil, List.length_replicate, roundFuel]
      omega)
  apply (AlphabetMachine.runFrom_with_start copyRound (seek b) _ (seek b) _).trans
  simpa only [tapeWithGap, sourceLayout, suffix, cells, List.reverse_nil, List.nil_append, List.map_append,
    List.map_singleton, List.append_assoc, List.cons_append, List.singleton_append] using ran

/-- A literal word is fixed at compile time and only the field and
accumulated output vary between runs. -/
def appendLiteral : Word → AlphabetMachine 6
  | [] => ⟨1, 0, fun _ _ => .halt true⟩
  | b :: rest => (appendBit b).link (appendLiteral rest) (fun _ => some (appendLiteral rest).start)

def literalFuel (sourceLength outputLength literalLength : Nat) : Nat :=
  (literalLength + 1) * roundFuel sourceLength (outputLength + literalLength)

theorem append_literal_with_gap_run (left padding : List (Cell 6)) (field out word : Word) (gap : Nat) :
    (appendLiteral word).runFrom (literalFuel (field.length + gap) out.length word.length) (appendLiteral word).start
        (tapeWithGap left field gap out (List.replicate word.length 0 ++ padding)) =
      some (true, tapeWithGap left field gap (out ++ word) padding) := by
  induction word generalizing out with
  | nil =>
    change (appendLiteral []).runFrom (roundFuel (field.length + gap) out.length) (appendLiteral []).start
        (tapeWithGap left field gap out padding) = some (true, tapeWithGap left field gap (out ++ []) padding)
    rw [List.append_nil]
    simp [appendLiteral, roundFuel, AlphabetMachine.runFrom.eq_2,
      show 2 * (field.length + gap + out.length) + 5 = (2 * (field.length + gap + out.length) + 4) + 1 by omega]
  | cons b rest ih =>
    let limit := out.length + (b :: rest).length
    let spare := List.replicate rest.length (0 : C) ++ padding
    have first := (appendBit b).runFrom_le (append_bit_run left spare field out gap b)
      (show roundFuel (field.length + gap) out.length ≤ roundFuel (field.length + gap) limit by unfold roundFuel limit; omega)
    have next := ih (out ++ [b])
    have eqLen : (out ++ [b]).length + rest.length = limit := by
      simp only [limit, List.length_append, List.length_cons, List.length_nil]
      omega
    change (appendLiteral rest).runFrom ((rest.length + 1) *
      roundFuel (field.length + gap) ((out ++ [b]).length + rest.length)) (appendLiteral rest).start _ = _ at next
    rw [eqLen] at next
    have joined := (appendBit b).link_continue (appendLiteral rest) (fun _ => some (appendLiteral rest).start)
      first rfl next
    have budget : roundFuel (field.length + gap) limit + (rest.length + 1) * roundFuel (field.length + gap) limit =
        literalFuel (field.length + gap) out.length (b :: rest).length := by
      simp only [literalFuel, limit, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    rw [budget] at joined
    have run : (appendLiteral (b :: rest)).runFrom (literalFuel (field.length + gap) out.length (b :: rest).length)
        (appendLiteral (b :: rest)).start (tapeWithGap left field gap out (0 :: spare)) =
        some (true, tapeWithGap left field gap ((out ++ [b]) ++ rest) padding) := joined
    simpa only [spare, List.length_cons, List.replicate_succ, List.cons_append, List.append_assoc,
      List.singleton_append, List.nil_append] using run

theorem append_literal_run (left padding : List (Cell 6)) (field out word : Word) :
    (appendLiteral word).runFrom (literalFuel field.length out.length word.length) (appendLiteral word).start
        (tape left field out (List.replicate word.length 0 ++ padding)) =
      some (true, tape left field (out ++ word) padding) :=
  append_literal_with_gap_run left padding field out word 0

def appendOperator (op : Operator) : AlphabetMachine 6 := appendLiteral op.source

theorem append_operator_run (left padding : List (Cell 6)) (field out : Word) (op : Operator) :
    (appendOperator op).runFrom (literalFuel field.length out.length op.source.length) (appendOperator op).start
        (tape left field out (List.replicate op.source.length 0 ++ padding)) =
      some (true, tape left field (out ++ (Token.operator (n := n) op).source) padding) :=
  append_literal_run left padding field out op.source

private def atomTag : Word := encodeNat 1

private def taggedCopy : AlphabetMachine 6 :=
  (appendLiteral atomTag).link copyField (fun _ => some copyField.start)

def appendAtom (v : Var) : AlphabetMachine 6 :=
  let suffix := appendLiteral (encodeVar v)
  taggedCopy.link suffix (fun _ => some suffix.start)

def atomFuelWithGap (indexLength outputLength gap : Nat) (v : Var) : Nat :=
  literalFuel (indexLength + gap) outputLength atomTag.length +
    copyFuelWithGap indexLength (outputLength + atomTag.length) gap +
    literalFuel (indexLength + gap) (outputLength + atomTag.length + indexLength) (encodeVar v).length

def atomFuel (indexLength outputLength : Nat) (v : Var) : Nat :=
  atomFuelWithGap indexLength outputLength 0 v

theorem atomFuel_polynomial {indexLength outputLength : Nat → Nat}
    (indexBound : Complexity.HasPolyBound indexLength) (outputBound : Complexity.HasPolyBound outputLength)
    (v : Var) : Complexity.HasPolyBound (fun n => atomFuel (indexLength n) (outputLength n) v) := by
  unfold atomFuel atomFuelWithGap literalFuel copyFuelWithGap roundFuel
  repeat first
  | exact indexBound
  | exact outputBound
  | apply Complexity.HasPolyBound.const
  | apply Complexity.HasPolyBound.add
  | apply Complexity.HasPolyBound.mul

theorem append_atom_with_gap_run (left padding : List (Cell 6)) (out : Word) (gap : Nat) (p : Fin n) (v : Var) :
    let field := encodeNat p.val
    let atom := (Token.atom p v).source
    (appendAtom v).runFrom (atomFuelWithGap field.length out.length gap v) (appendAtom v).start
        (tapeWithGap left field gap out (List.replicate atom.length 0 ++ padding)) =
      some (true, tapeWithGap left field gap (out ++ atom) padding) := by
  let field := encodeNat p.val
  let suffix := encodeVar v
  let afterTag := List.replicate field.length (0 : C) ++ (List.replicate suffix.length 0 ++ padding)
  have tag := append_literal_with_gap_run left afterTag field out atomTag gap
  have copied := copy_field_with_gap_run left (List.replicate suffix.length 0 ++ padding) field (out ++ atomTag) gap
  have tagged := (appendLiteral atomTag).link_continue copyField (fun _ => some copyField.start) tag rfl copied
  have var := append_literal_with_gap_run left padding field (out ++ atomTag ++ field) suffix gap
  have all := taggedCopy.link_continue (appendLiteral suffix) (fun _ => some (appendLiteral suffix).start)
    tagged rfl var
  have exactRun : (appendAtom v).runFrom
      (literalFuel (field.length + gap) out.length atomTag.length + copyFuelWithGap field.length (out ++ atomTag).length gap +
        literalFuel (field.length + gap) (out ++ atomTag ++ field).length suffix.length) (appendAtom v).start
      (tapeWithGap left field gap out (List.replicate atomTag.length 0 ++ afterTag)) =
      some (true, tapeWithGap left field gap (out ++ atomTag ++ field ++ suffix) padding) := all
  simpa only [atomFuelWithGap, afterTag, field, suffix, atomTag, Token.source, List.length_append, List.append_assoc,
    Nat.add_assoc, ← List.replicate_append_replicate] using exactRun

theorem append_atom_run (left padding : List (Cell 6)) (out : Word) (p : Fin n) (v : Var) :
    let field := encodeNat p.val
    let atom := (Token.atom p v).source
    (appendAtom v).runFrom (atomFuel field.length out.length v) (appendAtom v).start
        (tape left field out (List.replicate atom.length 0 ++ padding)) =
      some (true, tape left field (out ++ atom) padding) :=
  append_atom_with_gap_run left padding out 0 p v

end FO2PO.Decoding.GuardedWord.FormulaOutput
