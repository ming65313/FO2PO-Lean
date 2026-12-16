import FO2PO.AlphabetComplexity
import FO2PO.AlphabetControl

/-! Compose reductions on the same tape. Separate symbols for the two
simulations let the second machine read the first output with blank surroundings.
The final pass erases the remaining work cells before block decoding. -/
namespace FO2PO.Statements

namespace ReductionComposition

private abbrev Cell' := Cell 8
private abbrev R := @AlphabetTape.pointRight 8
private abbrev L := @AlphabetTape.pointLeft 8
private abbrev ordinary := AlphabetTape.binaryCell 6
private abbrev oldBlank : Cell' := 3
private abbrev leftMark : Cell' := 7
private abbrev rightMark : Cell' := 8

private def oldCell : Symbol → Cell'
  | .blank => oldBlank
  | .zero => ordinary false
  | .one => ordinary true

private def newCell : Symbol → Cell'
  | .blank => 6
  | .zero => 4
  | .one => 5

private def oldRead (a : Cell') : Symbol := if a = 1 then .zero else if a = 2 then .one else .blank
private def newRead (a : Cell') : Symbol := if a = 4 then .zero else if a = 5 then .one else .blank
private abbrev oldBits (w : Word) : List Cell' := w.map ordinary
private abbrev newBit (b : Bool) : Cell' := newCell (Symbol.ofBit b)
private abbrev newBits (w : Word) : List Cell' := w.map newBit

private def project (read : Cell' → Symbol) (t : AlphabetTape 8) : Tape :=
  ⟨t.left.map read, read t.head, t.right.map read⟩

private def populated (limit : Nat) (xs : List Cell') : Prop := ∀ a ∈ xs, a ≠ 0 ∧ a.val ≤ limit

private def within (limit : Nat) (t : AlphabetTape 8) : Prop :=
  t.head.val ≤ limit ∧ populated limit t.left ∧ populated limit t.right

private theorem project_right (read : Cell' → Symbol) (zero : read 0 = .blank) (left right : List Cell') :
    project read (R left right) = Tape.pointRight (left.map read) (right.map read) := by
  cases right with
  | nil => simp [R, Tape.pointRight, AlphabetTape.pointRight, Tape.readSide, AlphabetTape.readSide, project, zero]
  | cons a right => rfl

private theorem project_move (read : Cell' → Symbol) (zero : read 0 = .blank) (t : AlphabetTape 8)
    (a : Cell') (dir : Direction) : project read (t.move a dir) = (project read t).move (read a) dir := by
  cases t with
  | mk left head right =>
    cases dir
    · cases left <;> simp [AlphabetTape.move, AlphabetTape.readSide, Tape.move, Tape.readSide, project, zero]
    · cases right <;> simp [AlphabetTape.move, AlphabetTape.readSide, Tape.move, Tape.readSide, project, zero]
    · rfl

private theorem within_move {limit : Nat} {t : AlphabetTape 8} {a : Cell'}
    (frame : within limit t) (cell : a ≠ 0 ∧ a.val ≤ limit) (dir : Direction) : within limit (t.move a dir) := by
  obtain ⟨_, left, right⟩ := frame
  have pushed (xs : List Cell') (ok : populated limit xs) : populated limit (a :: xs) := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact cell
    · exact ok c hc
  cases t with
  | mk ls head rs =>
    cases dir with
    | stay => exact ⟨cell.2, left, right⟩
    | left =>
      cases ls with
      | nil => exact ⟨Nat.zero_le _, left, pushed _ right⟩
      | cons x xs => exact ⟨(left x (List.mem_cons_self ..)).2, fun c hc => left c (List.mem_cons_of_mem _ hc), pushed _ right⟩
    | right =>
      cases rs with
      | nil => exact ⟨Nat.zero_le _, pushed _ left, right⟩
      | cons x xs => exact ⟨(right x (List.mem_cons_self ..)).2, pushed _ left, fun c hc => right c (List.mem_cons_of_mem _ hc)⟩

private abbrev simulate (M : Machine) (read : Cell' → Symbol) (write : Symbol → Cell') : AlphabetMachine 8 where
  states := M.states
  start := M.start
  transition q a := match M.transition q (read a) with
    | .halt b => .halt b
    | .step next s d => .step next (write s) d

private theorem simulate_run (M : Machine) (read : Cell' → Symbol) (write : Symbol → Cell') (limit : Nat)
    (zero : read 0 = .blank) (inverse : ∀ s, read (write s) = s) (live : ∀ s, write s ≠ 0 ∧ (write s).val ≤ limit)
    {work : Nat} {q : Fin M.states} {t : AlphabetTape 8} {out : Tape} {ok : Bool}
    (inFrame : within limit t) (run : M.runFrom work q (project read t) = some (ok, out)) :
    ∃ final, (simulate M read write).runFrom work q t = some (ok, final) ∧ project read final = out ∧ within limit final := by
  induction work generalizing t q with
  | zero => simp [Machine.runFrom] at run
  | succ work ih =>
    have head : (project read t).head = read t.head := rfl
    rw [Machine.runFrom.eq_2, head] at run
    cases e : M.transition q (read t.head) with
    | halt b =>
      rw [e] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj run)
      exact ⟨t, by rw [AlphabetMachine.runFrom.eq_2]; simp only [e], rfl, inFrame⟩
    | step next s d =>
      rw [e] at run
      have tail : M.runFrom work next (project read (t.move (write s) d)) = some (ok, out) := by
        rw [project_move read zero, inverse]
        exact run
      obtain ⟨final, ran, correct, frame⟩ := ih (within_move inFrame (live s) d) tail
      exact ⟨final, by rw [AlphabetMachine.runFrom.eq_2]; simpa only [simulate, e] using ran, correct, frame⟩

private theorem old_input (w : Word) :
    project oldRead (AlphabetTape.binaryInput 6 w) = Tape.input w ∧ within 3 (AlphabetTape.binaryInput 6 w) := by
  have read (b : Bool) : oldRead (ordinary b) = Symbol.ofBit b := by cases b <;> rfl
  have nonzero (b : Bool) : ordinary b ≠ 0 ∧ (ordinary b).val ≤ 3 := by cases b <;> decide
  rw [AlphabetTape.binaryInput_pointRight, project_right oldRead rfl]
  constructor
  · simp [List.map_map, Function.comp_def, read, Tape.input_eq_pointRight]
  · cases w with
    | nil => exact ⟨by decide, by simp [populated, AlphabetTape.pointRight, AlphabetTape.readSide], by simp [populated, AlphabetTape.pointRight, AlphabetTape.readSide]⟩
    | cons b rest =>
      refine ⟨(nonzero b).2, by simp [populated, AlphabetTape.pointRight], ?_⟩
      intro a ha
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      exact nonzero x

/-- Any physical tape can be split at the first blank in its projected view.
    The explicit list may end there and expose the implicit blank. -/
private theorem splitPrefix (read : Cell' → Symbol) (bit : Bool → Cell')
    (zero : read 0 = .blank) (recognize : ∀ (a : Cell') (b : Bool), read a = Symbol.ofBit b → a = bit b)
    (xs : List Cell') :
    ∃ suffix, xs = (Tape.readBits (xs.map read)).map bit ++ suffix ∧ read (R [] suffix).head = .blank := by
  induction xs with
  | nil => exact ⟨[], rfl, zero⟩
  | cons a rest ih =>
    cases decoded : read a with
    | blank => exact ⟨a :: rest, by simp [decoded, Tape.readBits], decoded⟩
    | zero =>
      obtain ⟨suffix, shape, stop⟩ := ih
      refine ⟨suffix, ?_, stop⟩
      simp only [List.map_cons, decoded, Tape.readBits, List.cons_append]
      rw [← shape, recognize a false decoded]
    | one =>
      obtain ⟨suffix, shape, stop⟩ := ih
      refine ⟨suffix, ?_, stop⟩
      simp only [List.map_cons, decoded, Tape.readBits, List.cons_append]
      rw [← shape, recognize a true decoded]

private theorem old_recognize (a : Cell') (b : Bool) (h : oldRead a = Symbol.ofBit b) : a = ordinary b := by
  cases b <;> simp [oldRead, Symbol.ofBit] at h ⊢ <;> split at h <;> simp_all <;> rfl

private theorem new_recognize (a : Cell') (b : Bool) (h : newRead a = Symbol.ofBit b) : a = newBit b := by
  cases b <;> simp [newRead, Symbol.ofBit] at h ⊢ <;> split at h <;> simp_all <;> rfl

private theorem old_is_blank_new {a : Cell'} (h : a.val ≤ 3) : newRead a = .blank := by
  have notFour : a ≠ 4 := fun e => by subst a; exact (by decide : ¬ (4 : Nat) ≤ 3) h
  have notFive : a ≠ 5 := fun e => by subst a; exact (by decide : ¬ (5 : Nat) ≤ 3) h
  simp [newRead, notFour, notFive]

private abbrev bridge : AlphabetMachine 8 where
  states := 3
  start := 0
  transition q a := match q.val with
    | 0 => match oldRead a with
      | .zero => .step 0 (newCell .zero) .right
      | .one => .step 0 (newCell .one) .right
      | .blank => .step 1 oldBlank .left
    | 1 => match newRead a with
      | .blank => .step 2 oldBlank .right
      | _ => .step 1 a .left
    | _ => .halt true

private theorem mapped_blanks (read : Cell' → Symbol) (xs : List Cell') (h : ∀ a ∈ xs, read a = .blank) :
    xs.map read = List.replicate xs.length .blank := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, h a (List.mem_cons_self ..),
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem bridge_prefix (w : Word) (left suffix : List Cell')
    (stop : oldRead (R [] suffix).head = .blank) (oldLeft : ∀ a ∈ left, a.val ≤ 3) :
    bridge.runFrom (2 * w.length + 3) bridge.start (R left (oldBits w ++ suffix)) =
      some (true, R (oldBlank :: (AlphabetTape.readSide left).2) (newBits w ++ oldBlank :: (AlphabetTape.readSide suffix).2)) := by
  have writeBit (b : Bool) : newCell (oldRead (ordinary b)) = newBit b := by cases b <;> rfl
  have sweep := bridge.sweepRight 0 (newCell ∘ oldRead) (oldBits w) left suffix (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  have forward : bridge.Steps w.length 0 (R left (oldBits w ++ suffix)) 0 (R (newBits w.reverse ++ left) suffix) := by
    simpa only [List.length_map, ← List.map_reverse, List.map_map, Function.comp_def, writeBit] using sweep
  let after := oldBlank :: (AlphabetTape.readSide suffix).2
  have turn : bridge.Steps 1 0 (R (newBits w.reverse ++ left) suffix) 1 (L (newBits w.reverse ++ left) after) := by
    apply AlphabetMachine.Steps.one (a := oldBlank) (d := .left)
    change (match oldRead (R [] suffix).head with
      | .zero => AlphabetAction.step (0 : Fin 3) (newCell .zero) .right
      | .one => .step 0 (newCell .one) .right
      | .blank => .step 1 oldBlank .left) = _
    rw [stop]
  have backward := bridge.sweepLeft 1 id (newBits w.reverse) left after (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  simp only [List.length_map, List.length_reverse, List.map_id, ← List.map_reverse, List.reverse_reverse] at backward
  have first : newRead (L left []).head = .blank := by
    cases left with
    | nil => rfl
    | cons a rest => exact old_is_blank_new (oldLeft a (List.mem_cons_self ..))
  have ready : bridge.Steps 1 1 (L left (newBits w ++ after)) 2
      (R (oldBlank :: (AlphabetTape.readSide left).2) (newBits w ++ after)) := by
    apply AlphabetMachine.Steps.one (a := oldBlank) (d := .right)
    change (match newRead (L left []).head with
      | .blank => AlphabetAction.step (2 : Fin 3) oldBlank .right
      | _ => .step 1 (L left []).head .left) = _
    rw [first]
  exact (forward.trans (turn.trans (backward.trans ready))).runFrom rfl (by omega)

private theorem suffix_rest_mem (before suffix : List Cell') {a : Cell'} (used : a ∈ (AlphabetTape.readSide suffix).2) :
    a ∈ (AlphabetTape.readSide (before ++ suffix)).2 := by
  cases before with
  | nil => exact used
  | cons x before =>
    apply List.mem_append_right
    cases suffix with
    | nil => exact False.elim (List.not_mem_nil used)
    | cons y ys => exact List.mem_cons_of_mem _ used

private theorem rest_mem {cells : List Cell'} {a : Cell'} (used : a ∈ (AlphabetTape.readSide cells).2) : a ∈ cells := by
  cases cells with
  | nil => exact used
  | cons x xs => exact List.mem_cons_of_mem _ used

private theorem within_right {limit : Nat} (left right : List Cell') (ls : populated limit left) (rs : populated limit right) :
    within limit (R left right) := by
  cases right with
  | nil => exact ⟨Nat.zero_le _, ls, rs⟩
  | cons a rest => exact ⟨(rs a (List.mem_cons_self ..)).2, ls, fun b hb => rs b (List.mem_cons_of_mem _ hb)⟩

private theorem bridge_run (t : AlphabetTape 8) (frame : within 3 t) :
    let w := (project oldRead t).output
    ∃ ready, bridge.runFrom (2 * w.length + 3) bridge.start t = some (true, ready) ∧
      (project newRead ready).SameContents (Tape.input w) ∧ within 6 ready := by
  dsimp only
  let w := (project oldRead t).output
  obtain ⟨suffix, shape, stop⟩ := splitPrefix oldRead ordinary rfl old_recognize (t.head :: t.right)
  change t.head :: t.right = oldBits w ++ suffix at shape
  let left := oldBlank :: (AlphabetTape.readSide t.left).2
  let after := oldBlank :: (AlphabetTape.readSide suffix).2
  have oldLeft : populated 3 left := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · decide
    · exact frame.2.1 a (rest_mem ha)
  have oldRight : populated 3 after := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · decide
    · have used := suffix_rest_mem (oldBits w) suffix ha
      rw [← shape] at used
      exact frame.2.2 a used
  refine ⟨R left (newBits w ++ after), ?_, ?_, ?_⟩
  · have start : t = R t.left (oldBits w ++ suffix) := by rw [← shape]; cases t; rfl
    change bridge.runFrom (2 * w.length + 3) bridge.start t = _
    rw [start]
    exact bridge_prefix w t.left suffix stop (fun a ha => (frame.2.1 a ha).2)
  · have readBit (b : Bool) : newRead (newBit b) = Symbol.ofBit b := by cases b <;> rfl
    rw [project_right newRead rfl, List.map_append, mapped_blanks newRead left (fun a ha => old_is_blank_new (oldLeft a ha).2),
      mapped_blanks newRead after (fun a ha => old_is_blank_new (oldRight a ha).2), List.map_map]
    simp only [Function.comp_def, readBit]
    exact Tape.pointRight_blanks w left.length after.length
  · apply within_right
    · intro a ha
      obtain ⟨nonzero, count⟩ := oldLeft a ha
      exact ⟨nonzero, by omega⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        cases b <;> decide
      · obtain ⟨nonzero, count⟩ := oldRight a ha
        exact ⟨nonzero, by omega⟩

private abbrev blanks (n : Nat) : List Cell' := List.replicate n 0

private abbrev clean : AlphabetMachine 8 where
  states := 9
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 leftMark .left
    | 2 => if a = 0 then .step 3 0 .right else .step 2 0 .left
    | 3 => if a = leftMark then .step 4 a .right else .step 3 a .right
    | 4 => match newRead a with
      | .zero => .step 4 (ordinary false) .right
      | .one => .step 4 (ordinary true) .right
      | .blank => .step 5 rightMark .right
    | 5 => if a = 0 then .step 6 0 .left else .step 5 0 .right
    | 6 => if a = rightMark then .step 7 0 .left else .step 6 a .left
    | 7 => if a = leftMark then .step 8 0 .right else .step 7 a .left
    | _ => .halt true

private theorem clean_left (head : Cell') (left right : List Cell') (occupied : ∀ a ∈ left, a ≠ 0) :
    let rest := (AlphabetTape.readSide left).2
    clean.Steps (2 * rest.length + 4) clean.start (R left (head :: right))
      4 (R (leftMark :: (blanks rest.length ++ [0])) (head :: right)) := by
  dsimp only
  let rest := (AlphabetTape.readSide left).2
  let data := head :: right
  let marked := leftMark :: data
  have enter : clean.Steps 1 0 (R left data) 1 (L left data) := .one (a := head) (d := .left) rfl
  have mark : clean.Steps 1 1 (L left data) 2 (L rest marked) := .one (a := leftMark) (d := .left) rfl
  have erase : clean.Steps rest.length 2 (L rest marked) 2 (L [] (blanks rest.length ++ marked)) := by
    have sweep := clean.sweepLeft 2 (fun _ => 0) rest [] marked (by
      intro a used
      have nonzero := occupied a (rest_mem used)
      change (if a = 0 then AlphabetAction.step (3 : Fin 9) 0 .right else .step 2 0 .left) = _
      simp [nonzero])
    simpa only [List.append_nil, List.map_const', List.length_reverse] using sweep
  have turn : clean.Steps 1 2 (L [] (blanks rest.length ++ marked)) 3
      (R [0] (blanks rest.length ++ marked)) := .one (a := 0) (d := .right) rfl
  have back : clean.Steps rest.length 3 (R [0] (blanks rest.length ++ marked)) 3
      (R (blanks rest.length ++ [0]) marked) := by
    simpa only [List.length_replicate, List.reverse_replicate, List.map_id] using
      clean.sweepRight 3 id (blanks rest.length) [0] marked (by intro a ha; rw [List.eq_of_mem_replicate ha]; rfl)
  have leave : clean.Steps 1 3 (R (blanks rest.length ++ [0]) marked) 4
      (R (leftMark :: (blanks rest.length ++ [0])) data) := .one (a := leftMark) (d := .right) rfl
  have trace := enter.trans (mark.trans (erase.trans (turn.trans (back.trans leave))))
  have cost : 1 + (1 + (rest.length + (1 + (rest.length + 1)))) = 2 * rest.length + 4 := by omega
  exact cost ▸ trace

private theorem clean_right (word : Word) (left suffix : List Cell') (stop : newRead (R [] suffix).head = .blank)
    (occupied : ∀ a ∈ (AlphabetTape.readSide suffix).2, a ≠ 0) :
    let rest := (AlphabetTape.readSide suffix).2
    clean.Steps (2 * (word.length + rest.length) + 4) 4 (R (leftMark :: left) (newBits word ++ suffix))
      8 (R (0 :: left) (oldBits word ++ 0 :: (blanks rest.length ++ [0]))) := by
  dsimp only
  let rest := (AlphabetTape.readSide suffix).2
  let before := oldBits word.reverse ++ leftMark :: left
  let after := blanks rest.length ++ [0]
  have convert (b : Bool) : oldCell (newRead (newBit b)) = ordinary b := by cases b <;> rfl
  have scan : clean.Steps word.length 4 (R (leftMark :: left) (newBits word ++ suffix)) 4 (R before suffix) := by
    simpa only [before, List.length_map, ← List.map_reverse, List.map_map, Function.comp_def, convert] using
      clean.sweepRight 4 (oldCell ∘ newRead) (newBits word) (leftMark :: left) suffix (by
        intro a ha
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        cases b <;> rfl)
  have mark : clean.Steps 1 4 (R before suffix) 5 (R (rightMark :: before) rest) := by
    apply AlphabetMachine.Steps.one (a := rightMark) (d := .right)
    change (match newRead (R [] suffix).head with
      | .zero => AlphabetAction.step (4 : Fin 9) (ordinary false) .right
      | .one => .step 4 (ordinary true) .right
      | .blank => .step 5 rightMark .right) = _
    rw [stop]
  have erase : clean.Steps rest.length 5 (R (rightMark :: before) rest) 5 (R (blanks rest.length ++ rightMark :: before) []) := by
    have sweep := clean.sweepRight 5 (fun _ => 0) rest (rightMark :: before) [] (by
      intro a ha
      change (if a = 0 then AlphabetAction.step (6 : Fin 9) 0 .left else .step 5 0 .right) = _
      simp [occupied a ha])
    simpa only [List.append_nil, List.map_const', List.length_reverse] using sweep
  have turn : clean.Steps 1 5 (R (blanks rest.length ++ rightMark :: before) []) 6
      (L (blanks rest.length ++ rightMark :: before) [0]) := .one (a := 0) (d := .left) rfl
  have back : clean.Steps rest.length 6 (L (blanks rest.length ++ rightMark :: before) [0]) 6
      (L (rightMark :: before) after) := by
    simpa only [after, List.length_replicate, List.reverse_replicate, List.map_id] using
      clean.sweepLeft 6 id (blanks rest.length) (rightMark :: before) [0] (by intro a ha; rw [List.eq_of_mem_replicate ha]; rfl)
  have unmark : clean.Steps 1 6 (L (rightMark :: before) after) 7 (L before (0 :: after)) := .one (a := 0) (d := .left) rfl
  have wordBack : clean.Steps word.length 7 (L before (0 :: after)) 7 (L (leftMark :: left) (oldBits word ++ 0 :: after)) := by
    simpa only [before, List.length_map, List.length_reverse, List.map_id, ← List.map_reverse, List.reverse_reverse] using
      clean.sweepLeft 7 id (oldBits word.reverse) (leftMark :: left) (0 :: after) (by
        intro a ha
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        cases b <;> rfl)
  have done : clean.Steps 1 7 (L (leftMark :: left) (oldBits word ++ 0 :: after)) 8
      (R (0 :: left) (oldBits word ++ 0 :: after)) := .one (a := 0) (d := .right) rfl
  have trace := scan.trans (mark.trans (erase.trans (turn.trans (back.trans (unmark.trans (wordBack.trans done))))))
  have cost : word.length + (1 + (rest.length + (1 + (rest.length + (1 + (word.length + 1)))))) =
      2 * (word.length + rest.length) + 4 := by omega
  exact cost ▸ trace

private theorem rest_length (xs : List Cell') : (AlphabetTape.readSide xs).2.length ≤ xs.length := by
  cases xs <;> simp [AlphabetTape.readSide]

private theorem binary_contents (w : Word) (left right : Nat) :
    (R (blanks left) (oldBits w ++ blanks (right + 1))).encoded.SameContents
      (Tape.input (AlphabetTape.packedWord 6 w)) := by
  have input := AlphabetTape.encoded_binaryInput 6 w
  cases w with
  | nil => exact ((AlphabetTape.binaryInput 6 []).encoded_pad left right).trans input
  | cons b w => exact ((AlphabetTape.binaryInput 6 (b :: w)).encoded_pad left (right + 1)).trans input

private def cleanFuel (span : Nat) : Nat := 2 * span + 11

private theorem clean_run (t : AlphabetTape 8) (frame : within 6 t) :
    let word := (project newRead t).output
    ∃ out, clean.runFrom (cleanFuel (t.left.length + t.right.length)) clean.start t = some (true, out) ∧
      out.encoded.SameContents (Tape.input (AlphabetTape.packedWord 6 word)) := by
  dsimp only
  let word := (project newRead t).output
  obtain ⟨suffix, shape, stop⟩ := splitPrefix newRead newBit rfl new_recognize (t.head :: t.right)
  change t.head :: t.right = newBits word ++ suffix at shape
  let past := (AlphabetTape.readSide t.left).2
  let rest := (AlphabetTape.readSide suffix).2
  let left := blanks past.length ++ [0]
  let right := 0 :: (blanks rest.length ++ [0])
  have start : clean.Steps (2 * past.length + 4) clean.start t 4
      (R (leftMark :: left) (newBits word ++ suffix)) := by
    rw [← shape]
    exact clean_left t.head t.left t.right (fun a ha => (frame.2.1 a ha).1)
  have occupied : ∀ a ∈ rest, a ≠ 0 := by
    intro a ha
    have member := suffix_rest_mem (newBits word) suffix ha
    rw [← shape] at member
    exact (frame.2.2 a member).1
  have trace := start.trans (clean_right word left suffix stop occupied)
  have length : t.right.length + 1 = word.length + suffix.length := by
    have listLength := congrArg List.length shape
    simpa only [List.length_cons, List.length_append, List.length_map] using listLength
  have leftBound : past.length ≤ t.left.length := rest_length _
  have rightBound := rest_length suffix
  refine ⟨R (0 :: left) (oldBits word ++ right), trace.runFrom rfl (by unfold cleanFuel; omega), ?_⟩
  have padded (n : Nat) : 0 :: (blanks n ++ [0]) = blanks (n + 2) := by
    have grow : blanks (n + 1) = blanks n ++ [0] := List.replicate_succ'
    rw [← grow]
    rfl
  have lshape : 0 :: left = blanks (past.length + 2) := by
    exact padded past.length
  have rshape : right = blanks (rest.length + 1 + 1) := by
    exact padded rest.length
  rw [lshape, rshape]
  exact binary_contents word _ _

private def chain (M N : AlphabetMachine 8) : AlphabetMachine 8 := M.link N fun _ => some N.start

private theorem chain_run (M N : AlphabetMachine 8) {s t u : AlphabetTape 8} {before after : Nat} {a b : Bool}
    (first : M.runFrom before M.start s = some (a, t)) (second : N.runFrom after N.start t = some (b, u)) :
    (chain M N).runFrom (before + after) (chain M N).start s = some (b, u) :=
  M.link_continue N (fun _ => some N.start) first rfl second

private def throughSecond (M N : Machine) := chain (chain (simulate M oldRead oldCell) bridge) (simulate N newRead newCell)

private def composed (M N : Machine) := chain (throughSecond M N) clean

private def prefixFuel (size work : Nat) : Nat := 2 * (size + work + 1) + 3

private def totalFuel (size before after : Nat) : Nat :=
  3 * (before + prefixFuel size before + after) + 2 * size + 11

private theorem composed_run (M N : Machine) (input : Word) {before after : Nat} {a b : Bool} {middle result : Tape}
    (first : M.run before input = some (a, middle)) (second : N.run after middle.output = some (b, result)) :
    ∃ out, (composed M N).runFrom (totalFuel input.length before after) (composed M N).start
      (AlphabetTape.binaryInput 6 input) = some (true, out) ∧
      out.encoded.SameContents (Tape.input (AlphabetTape.packedWord 6 result.output)) := by
  obtain ⟨inputView, inputFrame⟩ := old_input input
  have firstView : M.runFrom before M.start (project oldRead (AlphabetTape.binaryInput 6 input)) = some (a, middle) := by
    rw [inputView]
    exact first
  obtain ⟨physical, firstRun, firstEqual, firstFrame⟩ := simulate_run M oldRead oldCell 3 rfl
    (by intro s; cases s <;> rfl) (by intro s; cases s <;> decide) inputFrame firstView
  obtain ⟨ready, bridged, newView, newFrame⟩ := bridge_run physical firstFrame
  have aligned : (project oldRead physical).output = middle.output := congrArg Tape.output firstEqual
  rw [aligned] at bridged newView
  obtain ⟨nextTape, nextRun, nextEqual⟩ := N.runFrom_sameContents newView.symm second
  obtain ⟨dirty, secondRun, dirtyEqual, dirtyFrame⟩ := simulate_run N newRead newCell 6 rfl
    (by intro s; cases s <;> rfl) (by intro s; cases s <;> decide) newFrame nextRun
  let front := before + (2 * middle.output.length + 3) + after
  have prefixRun : (throughSecond M N).runFrom front (throughSecond M N).start (AlphabetTape.binaryInput 6 input) =
      some (b, dirty) := chain_run _ _ (chain_run _ _ firstRun bridged) secondRun
  obtain ⟨out, cleaned, exactWord⟩ := clean_run dirty dirtyFrame
  have readback : (project newRead dirty).output = result.output := (congrArg Tape.output dirtyEqual).trans nextEqual.symm.output_eq
  rw [readback] at exactWord
  have inputSpan : (AlphabetTape.binaryInput 6 input).left.length + (AlphabetTape.binaryInput 6 input).right.length ≤ input.length := by
    cases input <;> simp [AlphabetTape.binaryInput]
  have visits := (throughSecond M N).runFrom_side_lengths_le prefixRun
  have midSize := M.output_length_le first
  have budget : front + cleanFuel (dirty.left.length + dirty.right.length) ≤ totalFuel input.length before after := by
    unfold totalFuel prefixFuel cleanFuel front at *
    omega
  obtain ⟨extra, raised⟩ := Nat.exists_eq_add_of_le budget
  refine ⟨out, ?_, exactWord⟩
  rw [raised]
  exact (composed M N).runFrom_add (chain_run _ _ prefixRun cleaned) extra

open Complexity

private def middleLength (degree size : Nat) : Nat := size + poly degree size + 1

private def compositionBudget (a b size : Nat) : Nat :=
  totalFuel size (poly a size) (poly b (middleLength a size))

private theorem compositionBudget_polynomial (a b : Nat) : HasPolyBound (compositionBudget a b) := by
  let n := HasPolyBound.argument
  let c := HasPolyBound.const
  let add := @HasPolyBound.add
  let mul := @HasPolyBound.mul
  let pow := @HasPolyBound.pow
  have first : HasPolyBound (poly a) := ⟨a, fun _ => Nat.le_refl _⟩
  have mid : HasPolyBound (middleLength a) := add (add n first) (c 1)
  have second : HasPolyBound (fun s => poly b (middleLength a s)) := pow (add mid (c 2)) b
  have front : HasPolyBound (fun s => prefixFuel s (poly a s)) := add (mul (c 2) mid) (c 3)
  exact add (add (mul (c 3) (add (add first front) second)) (mul (c 2) n)) (c 11)

end ReductionComposition

/-- A composite reduction reads each intermediate output up to its first blank.
    The construction permits arbitrary work symbols outside that output. -/
theorem PolyTimeManyOne.trans {A B C : Language} (ab : PolyTimeManyOne A B) (bc : PolyTimeManyOne B C) :
    PolyTimeManyOne A C := by
  open ReductionComposition in
  obtain ⟨M, a, reducesAB⟩ := ab
  obtain ⟨N, b, reducesBC⟩ := bc
  obtain ⟨d, polynomial⟩ := compositionBudget_polynomial a b
  apply AlphabetMachine.polyTimeManyOne_of_alphabet_contents (composed M N) (d := d)
  intro input
  obtain ⟨firstAnswer, middle, first, correctAB⟩ := reducesAB input
  obtain ⟨nextAnswer, result, second, correctBC⟩ := reducesBC middle.output
  obtain ⟨out, ran, content⟩ := composed_run M N input first second
  have nextBound := Complexity.poly_mono b (M.output_length_le first)
  have work : totalFuel input.length (Complexity.poly a input.length) (Complexity.poly b middle.output.length) ≤
      compositionBudget a b input.length := by
    unfold compositionBudget totalFuel middleLength
    omega
  obtain ⟨extra, enlarged⟩ := Nat.exists_eq_add_of_le (Nat.le_trans work (polynomial input.length))
  refine ⟨true, result.output, out, ?_, content, correctAB.trans correctBC⟩
  rw [enlarged]
  exact (composed M N).runFrom_add ran extra

theorem TwoEXPTIMEHard.transfer {A B : Language} (hard : TwoEXPTIMEHard A) (reduce : PolyTimeManyOne A B) :
    TwoEXPTIMEHard B := fun _ inTime => (hard _ inTime).trans reduce

end FO2PO.Statements
