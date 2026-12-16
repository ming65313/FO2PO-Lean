import FO2PO.GuardedTokenScan

/-! Compare a predicate index with a unary vocabulary size on the shared tape.
The comparator reads the index from the least significant end. One pass over
the header pairs its live marks and retains one mark per pair. An unmatched
mark gives the current bit of the vocabulary size. -/
namespace FO2PO.Decoding.GuardedWord.IndexValidation

open Statements

private abbrev Digit := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev cells (w : Word) := w.map bit
private abbrev parked : Digit := 3
def divider : Digit := 3
private abbrev focus : Digit := 4

private def tick (live : Bool) : Digit := if live then bit true else parked

private def active : Word → Nat
  | [] => 0
  | a :: rest => a.toNat + active rest

private def halve : Bool → Word → Bool × Word
  | odd, [] => (odd, [])
  | odd, a :: rest =>
    let (parity, tail) := halve (odd != a) rest
    (parity, (a && odd) :: tail)

private theorem halve_length (odd : Bool) (header : Word) : (halve odd header).2.length = header.length := by
  induction header generalizing odd with
  | nil => rfl
  | cons a rest ih => simp [halve, ih]

private theorem halve_count (odd : Bool) (header : Word) :
    2 * active (halve odd header).2 + (halve odd header).1.toNat = active header + odd.toNat := by
  induction header generalizing odd with
  | nil => simp [halve, active]
  | cons a rest ih =>
    have next := ih (odd != a)
    cases odd <;> cases a <;> simp [halve, active] at next ⊢ <;> omega

private def lower (less b parity : Bool) : Bool := if b == parity then less else !b

private def compare (remaining : Word) (bound : Nat) (less : Bool) : Bool :=
  decide (bitsValue remaining.reverse < bound) || (decide (bitsValue remaining.reverse = bound) && less)

private theorem compare_bit (b : Bool) (remaining header : Word) (less : Bool) :
    compare (b :: remaining) (active header) less =
      compare remaining (active (halve false header).2) (lower less b (halve false header).1) := by
  have count := halve_count false header
  simp only [compare, List.reverse_cons, EncodedSuccessor.bitsValue_snoc]
  generalize (halve false header).1 = parity at count ⊢
  rw [Bool.eq_iff_iff]
  cases b <;> cases parity <;> cases less <;> simp [lower] at count ⊢ <;> omega

private inductive Request where
  | halve (less digit : Bool)
  | restore (less : Bool)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

private inductive Phase where
  | enter
  | digit (less : Bool)
  | seek (request : Request)
  | halve (less digit parity : Bool)
  | restore (less : Bool)
  | returnDigit (less digit : Bool)
  | returnDivider (less : Bool)
  | leave (less : Bool)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

private def phases : List Phase := [
  .enter, .digit false, .digit true,
  .seek (.halve false false), .seek (.halve false true), .seek (.halve true false), .seek (.halve true true),
  .seek (.restore false), .seek (.restore true),
  .halve false false false, .halve false false true, .halve false true false, .halve false true true,
  .halve true false false, .halve true false true, .halve true true false, .halve true true true,
  .restore false, .restore true,
  .returnDigit false false, .returnDigit false true, .returnDigit true false, .returnDigit true true,
  .returnDivider false, .returnDivider true, .leave false, .leave true]

private theorem phase_mem (p : Phase) : p ∈ phases := by
  cases p with
  | enter => decide
  | digit b | restore b | returnDivider b | leave b => cases b <;> decide
  | seek r => cases r with
    | halve b d => cases b <;> cases d <;> decide
    | restore b => cases b <;> decide
  | halve a b c => cases a <;> cases b <;> cases c <;> decide
  | returnDigit b d => cases b <;> cases d <;> decide

private def q (p : Phase) : Fin phases.length := ⟨phases.idxOf p, List.idxOf_lt_length_of_mem (phase_mem p)⟩

private def onHeader : Request → Phase
  | .halve less digit => .halve less digit false
  | .restore less => .restore less

section

variable (outDivider : Digit)

private def action (outDivider : Digit) (p : Phase) (a : Digit) : AlphabetAction phases.length 7 :=
  match p with
  | .enter => .step (q (.digit false)) a .left
  | .digit less =>
    if a = divider then .step (q (.seek (.restore less))) focus .left
    else if a = bit true || a = bit false then
      .step (q (.seek (.halve less (a == bit true)))) focus .left
    else .halt false
  | .seek request => if a = bodyStart then .step (q (onHeader request)) a .left else .step (q p) a .left
  | .halve less digit parity =>
    if a = bit true then .step (q (.halve less digit (!parity))) (tick parity) .left
    else if a = parked then .step (q p) a .left
    else if a = 0 then .step (q (.returnDigit (lower less digit parity) digit)) a .right
    else .halt false
  | .restore less =>
    if a = bit true then .step (q (.restore true)) a .left
    else if a = parked then .step (q p) (bit true) .left
    else if a = 0 then .step (q (.returnDivider less)) a .right
    else .halt false
  | .returnDigit less digit =>
    if a = focus then .step (q (.digit less)) (bit digit) .left else .step (q p) a .right
  | .returnDivider less =>
    if a = focus then .step (q (.leave less)) outDivider .right else .step (q p) a .right
  | .leave less =>
    if a = bit true || a = bit false then .step (q p) a .right else .halt less

private def compareMachine (outDivider : Digit) : AlphabetMachine 7 where
  states := phases.length
  start := q .enter
  transition s a := action outDivider phases[s.val] a

private theorem edge (p : Phase) (a : Digit) : (compareMachine outDivider).transition (q p) a = action outDivider p a := by
  change action outDivider (getElem phases (phases.idxOf p) (List.idxOf_lt_length_of_mem (phase_mem p))) a = action outDivider p a
  rw [List.getElem_idxOf]

private theorem descend (request : Request) (path left right : List Digit)
    (valid : ∀ a ∈ path, a ≠ bodyStart) :
    (compareMachine outDivider).Steps (path.length + 1) (q (.seek request)) (L (path ++ bodyStart :: left) right)
      (q (onHeader request)) (L left (bodyStart :: (path.reverse ++ right))) := by
  have scan := (compareMachine outDivider).sweepLeft (q (.seek request)) id path (bodyStart :: left) right (by
    intro a ha
    rw [edge outDivider]
    simp [action, valid a ha] <;> rfl)
  simp only [List.map_id] at scan
  have cross : (compareMachine outDivider).Steps 1 (q (.seek request)) (L (bodyStart :: left) (path.reverse ++ right))
      (q (onHeader request)) (L left (bodyStart :: (path.reverse ++ right))) := by
    apply AlphabetMachine.Steps.one (a := bodyStart) (d := .left)
    change (compareMachine outDivider).transition (q (.seek request)) bodyStart = _
    rw [edge outDivider]
    simp [action] <;> rfl
  exact scan.trans cross

private theorem halfSweep (less digit odd : Bool) (header : Word) (left right : List Digit) :
    (compareMachine outDivider).Steps header.length (q (.halve less digit odd)) (L (header.map tick ++ left) right)
      (q (.halve less digit (halve odd header).1)) (L left ((halve odd header).2.reverse.map tick ++ right)) := by
  induction header generalizing odd right with
  | nil => exact .refl _ _
  | cons a header ih =>
    have step : (compareMachine outDivider).Steps 1 (q (.halve less digit odd)) (L (tick a :: (header.map tick ++ left)) right)
        (q (.halve less digit (odd != a))) (L (header.map tick ++ left) (tick (a && odd) :: right)) := by
      apply AlphabetMachine.Steps.one (a := tick (a && odd)) (d := .left)
      change (compareMachine outDivider).transition (q (.halve less digit odd)) (tick a) = _
      rw [edge outDivider]
      cases odd <;> cases a <;> rfl
    simpa [halve, List.reverse_cons, List.append_assoc, Nat.add_comm] using
      step.trans (ih (odd != a) (tick (a && odd) :: right))

private theorem restoreSweep (less : Bool) (header : Word) (left right : List Digit) :
    (compareMachine outDivider).Steps header.length (q (.restore less)) (L (header.map tick ++ left) right)
      (q (.restore (decide (0 < active header) || less)))
      (L left (List.replicate header.length (bit true) ++ right)) := by
  induction header generalizing less right with
  | nil => exact .refl _ _
  | cons a header ih =>
    have step : (compareMachine outDivider).Steps 1 (q (.restore less)) (L (tick a :: (header.map tick ++ left)) right)
        (q (.restore (a || less))) (L (header.map tick ++ left) (bit true :: right)) := by
      apply AlphabetMachine.Steps.one (a := bit true) (d := .left)
      change (compareMachine outDivider).transition (q (.restore less)) (tick a) = _
      rw [edge outDivider]
      cases a <;> rfl
    have answer : (decide (0 < active header) || (a || less)) = (decide (0 < active (a :: header)) || less) := by
      cases a with
      | false => simp [active]
      | true =>
        have pos : 0 < active (true :: header) := by change 0 < 1 + active header; omega
        simp [pos]
    have trace := step.trans (ih (a || less) (bit true :: right))
    simpa only [List.length_cons, Nat.add_comm 1, answer, List.map_cons, List.cons_append,
      List.replicate_succ', List.append_assoc, List.singleton_append, List.nil_append] using trace

private theorem ascend (p : Phase) (path header left right : List Digit)
    (step : ∀ a ∈ header.reverse ++ bodyStart :: path.reverse,
      (compareMachine outDivider).transition (q p) a = .step (q p) a .right) :
    (compareMachine outDivider).Steps (header.length + 1 + path.length) (q p)
      (R (0 :: left) (header.reverse ++ bodyStart :: (path.reverse ++ focus :: right)))
      (q p) (R (path ++ bodyStart :: (header ++ 0 :: left)) (focus :: right)) := by
  have trace := (compareMachine outDivider).sweepRight (q p) id (header.reverse ++ bodyStart :: path.reverse)
    (0 :: left) (focus :: right) step
  have cost : (header.reverse ++ bodyStart :: path.reverse).length = header.length + 1 + path.length := by
    simp only [List.length_append, List.length_reverse, List.length_cons]
    omega
  simpa only [List.append_assoc, List.cons_append, List.map_id, List.reverse_append, List.reverse_cons,
    List.reverse_reverse, List.singleton_append, List.nil_append, cost] using trace

private def pathToHeader (remaining : Word) (trail : List Digit) := cells remaining ++ divider :: trail

private theorem path_clear (remaining : Word) (trail : List Digit)
    (valid : ∀ a ∈ trail, a ≠ bodyStart ∧ a ≠ focus) :
    ∀ a ∈ pathToHeader remaining trail, a ≠ bodyStart ∧ a ≠ focus := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    cases b <;> decide
  · rcases List.mem_cons.mp h with rfl | h
    · decide
    · exact valid a h

private theorem return_clear (header path : List Digit)
    (safeHeader : ∀ a ∈ header, a ≠ focus) (safePath : ∀ a ∈ path, a ≠ focus) :
    ∀ a ∈ header.reverse ++ bodyStart :: path.reverse, a ≠ focus := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact safeHeader a (List.mem_reverse.mp h)
  · rcases List.mem_cons.mp h with rfl | h
    · decide
    · exact safePath a (List.mem_reverse.mp h)

private def atDigit (remaining processed header : Word) (trail left right : List Digit) : AlphabetTape 7 :=
  L (pathToHeader remaining trail ++ bodyStart :: (header.map tick ++ 0 :: left)) (cells processed ++ right)

private theorem compareStep (b less : Bool) (rest processed header : Word) (trail left right : List Digit)
    (valid : ∀ a ∈ trail, a ≠ bodyStart ∧ a ≠ focus) :
    let updated := halve false header
    (compareMachine outDivider).Steps (2 * (rest.length + 1 + trail.length + header.length) + 5) (q (.digit less))
      (atDigit (b :: rest) processed header trail left right) (q (.digit (lower less b updated.1)))
      (atDigit rest (b :: processed) updated.2 trail left right) := by
  dsimp only
  let path := pathToHeader rest trail
  let inputHeader := header.map tick
  let finalHeader := (halve false header).2.map tick
  let updated := lower less b (halve false header).1
  let next := q (.returnDigit updated b)
  let request := Request.halve less b
  let suffix := cells processed ++ right
  let marked := focus :: suffix
  let across := bodyStart :: (path.reverse ++ marked)
  have tag : (compareMachine outDivider).Steps 1 (q (.digit less)) (atDigit (b :: rest) processed header trail left right)
      (q (.seek request)) (L (path ++ bodyStart :: (inputHeader ++ 0 :: left)) marked) := by
    apply AlphabetMachine.Steps.one (a := focus) (d := .left)
    change (compareMachine outDivider).transition (q (.digit less)) (bit b) = _
    rw [edge outDivider]
    cases b <;> rfl
  have there := descend outDivider request path (inputHeader ++ 0 :: left) marked (fun a ha => (path_clear rest trail valid a ha).1)
  have halved := halfSweep outDivider less b false header (0 :: left) across
  have turn : (compareMachine outDivider).Steps 1 (q (.halve less b (halve false header).1))
      (L (0 :: left) (finalHeader.reverse ++ across)) next
      (R (0 :: left) (finalHeader.reverse ++ across)) := by
    apply AlphabetMachine.Steps.one (a := 0) (d := .right)
    change (compareMachine outDivider).transition (q (.halve less b (halve false header).1)) 0 = _
    rw [edge outDivider]
    rfl
  have permitted : ∀ a ∈ finalHeader.reverse ++ bodyStart :: path.reverse, a ≠ focus := by
    apply return_clear
    · intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      cases b <;> decide
    · exact fun a ha => (path_clear rest trail valid a ha).2
  have back := ascend outDivider (.returnDigit updated b) path finalHeader left suffix (by
    intro a ha
    rw [edge outDivider]
    simp [action, permitted a ha] <;> rfl)
  have untag : (compareMachine outDivider).Steps 1 next (R (path ++ bodyStart :: (finalHeader ++ 0 :: left)) marked)
      (q (.digit updated)) (atDigit rest (b :: processed) (halve false header).2 trail left right) := by
    apply AlphabetMachine.Steps.one (a := bit b) (d := .left)
    change (compareMachine outDivider).transition next focus = _
    rw [edge outDivider]
    rfl
  have half' : (compareMachine outDivider).Steps header.length (q (onHeader request))
      (L (inputHeader ++ 0 :: left) across) (q (.halve less b (halve false header).1))
      (L (0 :: left) (finalHeader.reverse ++ across)) := by
    simpa only [request, onHeader, inputHeader, finalHeader, List.map_reverse] using halved
  have work := tag.trans (there.trans (half'.trans (turn.trans (back.trans untag))))
  have lenPath : path.length = rest.length + 1 + trail.length := by simp [path, pathToHeader]; omega
  have lenHeader : finalHeader.length = header.length := by simp [finalHeader, halve_length]
  have time : 1 + ((path.length + 1) + (header.length + (1 + ((finalHeader.length + 1 + path.length) + 1)))) =
      2 * (rest.length + 1 + trail.length + header.length) + 5 := by omega
  exact time ▸ work

private theorem compareFinish (less : Bool) (processed header : Word) (trail left right : List Digit) (last : Digit)
    (valid : ∀ a ∈ trail, a ≠ bodyStart ∧ a ≠ focus) (delimiter : last ≠ bit false ∧ last ≠ bit true) :
    let answer := decide (0 < active header) || less
    ∃ steps, steps ≤ 3 * (processed.length + trail.length + header.length) + 9 ∧
      (compareMachine outDivider).Steps steps (q (.digit less)) (atDigit [] processed header trail left (last :: right))
        (q (.leave answer)) (R (cells processed.reverse ++ outDivider ::
          (trail ++ bodyStart :: (List.replicate header.length (bit true) ++ 0 :: left))) (last :: right)) ∧
      (compareMachine outDivider).transition (q (.leave answer)) last = .halt answer := by
  dsimp only
  let result := decide (0 < active header) || less
  let request := Request.restore less
  let restored := List.replicate header.length (bit true)
  let data := cells processed ++ last :: right
  let marked := focus :: data
  let across := bodyStart :: (trail.reverse ++ marked)
  have tag : (compareMachine outDivider).Steps 1 (q (.digit less)) (atDigit [] processed header trail left (last :: right))
      (q (.seek request)) (L (trail ++ bodyStart :: (header.map tick ++ 0 :: left)) marked) := by
    apply AlphabetMachine.Steps.one (a := focus) (d := .left)
    change (compareMachine outDivider).transition (q (.digit less)) divider = _
    rw [edge outDivider]
    rfl
  have there := descend outDivider request trail (header.map tick ++ 0 :: left) marked (fun a ha => (valid a ha).1)
  have restore := restoreSweep outDivider less header (0 :: left) across
  have turn : (compareMachine outDivider).Steps 1 (q (.restore result)) (L (0 :: left) (restored ++ across))
      (q (.returnDivider result)) (R (0 :: left) (restored.reverse ++ across)) := by
    rw [List.reverse_replicate]
    apply AlphabetMachine.Steps.one (a := 0) (d := .right)
    change (compareMachine outDivider).transition (q (.restore result)) 0 = _
    rw [edge outDivider]
    rfl
  have permitted : ∀ a ∈ restored.reverse ++ bodyStart :: trail.reverse, a ≠ focus := by
    apply return_clear
    · intro a ha
      rw [List.eq_of_mem_replicate ha]
      decide
    · exact fun a ha => (valid a ha).2
  have back := ascend outDivider (.returnDivider result) trail restored left data (by
    intro a ha
    rw [edge outDivider]
    simp [action, permitted a ha] <;> rfl)
  let original := trail ++ bodyStart :: (restored ++ 0 :: left)
  have untag : (compareMachine outDivider).Steps 1 (q (.returnDivider result)) (R original marked)
      (q (.leave result)) (R (outDivider :: original) data) := by
    apply AlphabetMachine.Steps.one (a := outDivider) (d := .right)
    change (compareMachine outDivider).transition (q (.returnDivider result)) focus = _
    rw [edge outDivider]
    rfl
  have leave := (compareMachine outDivider).sweepRight (q (.leave result)) id (cells processed) (outDivider :: original) (last :: right) (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    rw [edge outDivider]
    cases b <;> rfl)
  have trace := tag.trans (there.trans (restore.trans (turn.trans (back.trans (untag.trans leave)))))
  refine ⟨1 + ((trail.length + 1) + (header.length + (1 + ((restored.length + 1 + trail.length) +
    (1 + (cells processed).length))))), ?_, ?_, ?_⟩
  · simp only [restored, List.length_replicate, List.length_map]
    omega
  · simpa only [← List.map_reverse, List.map_id] using trace
  · rw [edge outDivider]
    simp [action, delimiter.1, delimiter.2] <;> rfl

private def budget (digits span : Nat) := (digits + 1) * (3 * span + 10)

private theorem compareLoop (remaining processed header : Word) (trail left right : List Digit)
    (last : Digit) (less : Bool) (valid : ∀ a ∈ trail, a ≠ bodyStart ∧ a ≠ focus)
    (delimiter : last ≠ bit false ∧ last ≠ bit true) :
    let answer := compare remaining (active header) less
    let span := remaining.length + processed.length + trail.length + header.length
    ∃ steps, steps + 1 ≤ budget remaining.length span ∧
      (compareMachine outDivider).Steps steps (q (.digit less)) (atDigit remaining processed header trail left (last :: right))
        (q (.leave answer)) (R (cells (processed.reverse ++ remaining) ++ outDivider ::
          (trail ++ bodyStart :: (List.replicate header.length (bit true) ++ 0 :: left))) (last :: right)) ∧
      (compareMachine outDivider).transition (q (.leave answer)) last = .halt answer := by
  induction remaining generalizing processed header less with
  | nil =>
    obtain ⟨steps, bound, trace, stopped⟩ := compareFinish outDivider less processed header trail left right last valid delimiter
    have answer : compare [] (active header) less = (decide (0 < active header) || less) := by
      change (decide (0 < active header) || (decide (0 = active header) && less)) = _
      by_cases pos : 0 < active header
      · simp [pos]
      · have zero : active header = 0 := by omega
        simp [zero]
    refine ⟨steps, ?_, ?_, ?_⟩
    · simp [budget]; omega
    · simpa only [List.append_nil, answer] using trace
    · simpa only [answer] using stopped
  | cons b remaining ih =>
    let updated := halve false header
    obtain ⟨steps, bound, tail, halt⟩ := ih (b :: processed) updated.2 (lower less b updated.1)
    have result : compare (b :: remaining) (active header) less =
        compare remaining (active updated.2) (lower less b updated.1) := compare_bit b remaining header less
    have count : updated.2.length = header.length := halve_length false header
    have length : remaining.length + (b :: processed).length + trail.length + updated.2.length =
        (b :: remaining).length + processed.length + trail.length + header.length := by
      simp only [List.length_cons, count]
      omega
    have shape : (b :: processed).reverse ++ remaining = processed.reverse ++ (b :: remaining) := by
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    have step := compareStep outDivider b less remaining processed header trail left (last :: right) valid
    have trace := step.trans tail
    rw [length] at bound
    refine ⟨2 * (remaining.length + 1 + trail.length + header.length) + 5 + steps, ?_, ?_, ?_⟩
    · unfold budget at bound ⊢
      simp only [List.length_cons] at bound ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · simpa only [← result, count, shape] using trace
    · simpa only [← result] using halt

private theorem active_full (count : Nat) : active (List.replicate count true) = count := by
  induction count with
  | zero => rfl
  | succ count ih => simp [active, List.replicate_succ, ih, Nat.add_comm]

def fuel (digits span : Nat) : Nat := 1 + budget digits span

/-- Read a prepared numeral at its marked end, then restore the unary header and return to the end cell. -/
private theorem compare_run (index count : Nat) (trail left right : List (Cell 7)) (last : Cell 7)
    (valid : ∀ a ∈ trail, a ≠ bodyStart ∧ a ≠ focus) (delimiter : last ≠ bit false ∧ last ≠ bit true) :
    let payload := EncodedSuccessor.payload index
    let span := payload.length + trail.length + count
    (compareMachine outDivider).runFrom (fuel payload.length span) (compareMachine outDivider).start
      (R (cells payload.reverse ++ divider :: (trail ++ bodyStart :: (List.replicate count (bit true) ++ 0 :: left)))
        (last :: right)) =
      some (decide (index < count), R (cells payload.reverse ++ outDivider ::
        (trail ++ bodyStart :: (List.replicate count (bit true) ++ 0 :: left))) (last :: right)) := by
  dsimp only
  let payload := EncodedSuccessor.payload index
  let header := List.replicate count true
  let front := trail ++ bodyStart :: (List.replicate count (bit true) ++ 0 :: left)
  have headerCells : header.map tick = List.replicate count (bit true) := by simp [header, tick]
  have entered : (compareMachine outDivider).Steps 1 (compareMachine outDivider).start (R (cells payload.reverse ++ divider :: front) (last :: right))
      (q (.digit false)) (atDigit payload.reverse [] header trail left (last :: right)) := by
    unfold atDigit pathToHeader
    rw [headerCells]
    simp only [List.map_nil, List.nil_append, List.append_assoc]
    apply AlphabetMachine.Steps.one (a := last) (d := .left)
    change (compareMachine outDivider).transition (q .enter) last = _
    rw [edge outDivider]
    rfl
  obtain ⟨steps, bound, trace, halted⟩ := compareLoop outDivider payload.reverse [] header trail left right last false valid delimiter
  have result : compare payload.reverse (active header) false = decide (index < count) := by
    simp [compare, payload, header, active_full, EncodedSuccessor.payload_value]
  have tail := entered.trans trace
  rw [result] at halted tail
  simp only [List.reverse_nil, List.nil_append, header, List.length_replicate] at tail
  simp only [List.length_reverse, List.length_nil, Nat.add_zero, header, List.length_replicate] at bound
  exact tail.runFrom halted (by
    change 1 + steps + 1 ≤ 1 + budget payload.length (payload.length + trail.length + count)
    change steps + 1 ≤ budget payload.length (payload.length + trail.length + count) at bound
    omega)

end

def machine : AlphabetMachine 7 := compareMachine (bit false)

/-- Read a prepared numeral and restore the ordinary bit separator used by the guarded lexer. -/
theorem machine_run (index count : Nat) (trail left right : List (Cell 7)) (last : Cell 7)
    (valid : ∀ a ∈ trail, a ≠ bodyStart ∧ a ≠ focus) (delimiter : last ≠ bit false ∧ last ≠ bit true) :
    let payload := EncodedSuccessor.payload index
    let span := payload.length + trail.length + count
    machine.runFrom (fuel payload.length span) machine.start
      (R (cells payload.reverse ++ divider :: (trail ++ bodyStart :: (List.replicate count (bit true) ++ 0 :: left)))
        (last :: right)) =
      some (decide (index < count), R (cells payload.reverse ++ bit false ::
        (trail ++ bodyStart :: (List.replicate count (bit true) ++ 0 :: left))) (last :: right)) :=
  compare_run (bit false) index count trail left right last valid delimiter

def keepDivider : AlphabetMachine 7 := compareMachine divider

/-- Read a prepared numeral while keeping the marked separator.
The cursor returns to the delimiter after its payload for either answer. -/
theorem keep_divider_run (index count : Nat) (trail left right : List (Cell 7)) (last : Cell 7)
    (valid : ∀ a ∈ trail, a ≠ bodyStart ∧ a ≠ focus) (delimiter : last ≠ bit false ∧ last ≠ bit true) :
    let payload := EncodedSuccessor.payload index
    let span := payload.length + trail.length + count
    let tape := R (cells payload.reverse ++ divider ::
      (trail ++ bodyStart :: (List.replicate count (bit true) ++ 0 :: left))) (last :: right)
    keepDivider.runFrom (fuel payload.length span) keepDivider.start tape =
      some (decide (index < count), tape) :=
  compare_run divider index count trail left right last valid delimiter

/-- Compilation to the ordinary three-symbol single-tape machine preserves the strict comparison. -/
theorem compiled_run (index count : Nat) (trail left right : List (Cell 7)) (last : Cell 7)
    (valid : ∀ a ∈ trail, a ≠ bodyStart ∧ a ≠ focus) (delimiter : last ≠ bit false ∧ last ≠ bit true) :
    let payload := EncodedSuccessor.payload index
    let span := payload.length + trail.length + count
    let context := trail ++ bodyStart :: (List.replicate count (bit true) ++ 0 :: left)
    ∃ out, machine.compile.runFrom (fuel payload.length span * AlphabetMachine.instructionBound 7)
      machine.compile.start (R (cells payload.reverse ++ divider :: context) (last :: right)).encoded =
        some (decide (index < count), out) ∧
      out.SameContents (R (cells payload.reverse ++ bit false :: context) (last :: right)).encoded :=
  machine.compile_run (machine_run index count trail left right last valid delimiter)

private abbrev prepareAtom : AlphabetMachine 7 where
  states := 3
  start := 0
  transition s a := match s.val with
    | 0 => if a = NumeralBoundary.origin then .step 1 a .right else .halt false
    | 1 => if a = bit true then .step 1 a .right
           else if a = bit false then .step 2 divider .right else .halt false
    | _ => if a = bit false || a = bit true then .step 2 a .right else .halt true

private theorem prepareAtom_run (payload : Word) (left right : List Digit) (last : Digit)
    (delimiter : last ≠ bit false ∧ last ≠ bit true) :
    let front := List.replicate payload.length (bit true) ++ NumeralBoundary.origin :: left
    prepareAtom.runFrom (2 * payload.length + 3) prepareAtom.start
      (R left (NumeralBoundary.origin :: (List.replicate payload.length (bit true) ++
        bit false :: (cells payload ++ last :: right)))) =
      some (true, R (cells payload.reverse ++ divider :: front) (last :: right)) := by
  dsimp only
  let width := List.replicate payload.length (bit true)
  let front := width ++ NumeralBoundary.origin :: left
  let data := cells payload ++ last :: right
  have enter : prepareAtom.Steps 1 0
      (R left (NumeralBoundary.origin :: (width ++ bit false :: data))) 1
      (R (NumeralBoundary.origin :: left) (width ++ bit false :: data)) := .one (a := NumeralBoundary.origin) (d := .right) rfl
  have scan := prepareAtom.sweepRight 1 id width (NumeralBoundary.origin :: left) (bit false :: data) (by
    intro a ha
    rw [List.eq_of_mem_replicate ha]
    rfl)
  have split : prepareAtom.Steps 1 1 (R front (bit false :: data)) 2 (R (divider :: front) data) :=
    .one (a := divider) (d := .right) rfl
  have body := prepareAtom.sweepRight 2 id (cells payload) (divider :: front) (last :: right) (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  have scan' : prepareAtom.Steps payload.length 1 (R (NumeralBoundary.origin :: left) (width ++ bit false :: data))
      1 (R front (bit false :: data)) := by
    simpa only [front, width, List.reverse_replicate, List.length_replicate, List.map_id] using scan
  have body' : prepareAtom.Steps payload.length 2 (R (divider :: front) data)
      2 (R (cells payload.reverse ++ divider :: front) (last :: right)) := by
    simpa only [← List.map_reverse, List.length_map, List.map_id] using body
  have stopped : prepareAtom.transition 2 last = .halt true := by
    change (if last = bit false || last = bit true then AlphabetAction.step (2 : Fin 3) last .right else .halt true) = _
    simp [delimiter.1, delimiter.2]
  exact (enter.trans (scan'.trans (split.trans body'))).runFrom stopped (by omega)

private def checkFromOriginEntry (answer : Bool) : Option (Fin machine.states) := if answer then some machine.start else none

def checkFromOrigin : AlphabetMachine 7 := prepareAtom.link machine checkFromOriginEntry

def atomFuel (width span : Nat) := 2 * width + 3 + fuel width span

theorem atomFuel_quadratic {width span : Nat} (bound : width ≤ span) : atomFuel width span ≤ 4 * (span + 3) ^ 2 := by
  have product := Nat.mul_le_mul_right (3 * span + 10) (Nat.add_le_add_right bound 1)
  unfold atomFuel fuel budget
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul] at product ⊢
  have scale : span * (3 * span) = 3 * (span * span) := by ac_rfl
  have scaleWidth : width * (3 * span) = 3 * (width * span) := by ac_rfl
  rw [scale, scaleWidth] at product
  rw [scaleWidth]
  omega

/-- Check an atom directly from the origin marker installed by the token scanner.
    The entire numeral and vocabulary header are intact at the return boundary. -/
theorem checkFromOrigin_run (index count : Nat) (trail left right : List (Cell 7)) (last : Cell 7)
    (valid : ∀ a ∈ trail, a ≠ bodyStart ∧ a ≠ focus) (delimiter : last ≠ bit false ∧ last ≠ bit true) :
    let width := (EncodedSuccessor.payload index).length
    let span := width + (width + 1 + trail.length) + count
    let context := trail ++ bodyStart :: (List.replicate count (bit true) ++ 0 :: left)
    checkFromOrigin.runFrom (atomFuel width span) checkFromOrigin.start
      (R context (NumeralBoundary.origin :: (cells (encodeNat index) ++ last :: right))) =
      some (decide (index < count), R (cells (encodeNat index).reverse ++ NumeralBoundary.origin :: context) (last :: right)) := by
  dsimp only
  let payload := EncodedSuccessor.payload index
  let extra := List.replicate payload.length (bit true) ++ NumeralBoundary.origin :: trail
  have safe : ∀ a ∈ extra, a ≠ bodyStart ∧ a ≠ focus := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · rw [List.eq_of_mem_replicate h]
      decide
    · rcases List.mem_cons.mp h with rfl | h
      · decide
      · exact valid a h
  have prep := prepareAtom_run payload (trail ++ bodyStart :: (List.replicate count (bit true) ++ 0 :: left)) right last delimiter
  have read := machine_run index count extra left right last safe delimiter
  dsimp only at prep read
  simp only [extra, List.append_assoc, List.cons_append] at read
  change prepareAtom.runFrom _ prepareAtom.start _ = some (true, _) at prep
  have joined := prepareAtom.link_continue machine checkFromOriginEntry prep rfl read
  have length : (List.replicate (EncodedSuccessor.payload index).length (bit true) ++ NumeralBoundary.origin :: trail).length =
      (EncodedSuccessor.payload index).length + 1 + trail.length := by
    simp only [List.length_append, List.length_replicate, List.length_cons]
    omega
  rw [length] at joined
  have zero : bit false = (1 : Cell 7) := rfl
  have one : bit true = (2 : Cell 7) := rfl
  simp only [atomFuel, payload, EncodedSuccessor.encodeNat_eq, EncodedSuccessor.pack, cells,
    List.map_append, List.map_replicate, List.reverse_append, List.reverse_replicate, List.reverse_cons,
    List.append_assoc, List.map_cons, List.cons_append, List.nil_append, zero, one]
    at joined ⊢
  exact joined

private abbrev findAtom : AlphabetMachine 7 where
  states := 1
  start := 0
  transition _ a :=
    if a = bit false || a = bit true then .step 0 a .right else .halt (a == NumeralBoundary.origin)

private abbrev advance : AlphabetMachine 7 where
  states := 2
  start := 0
  transition s a := if s.val = 1 then .halt true
    else if a = endBit false || a = endBit true then .step 1 a .right else .halt (a == 0)

private def advanceEntry (answer : Bool) : Option (Fin advance.states) := if answer then some advance.start else none
private def atomCheck := checkFromOrigin.link advance advanceEntry
private def exits := atomCheck.link advance fun _ => none
private def routeToken (atom : Bool) : Option (Fin exits.states) :=
  some (if atom then atomCheck.start.castAdd advance.states else advance.start.natAdd atomCheck.states)

def checkToken : AlphabetMachine 7 := findAtom.link exits routeToken

def inRange (count : Nat) : Token m → Bool
  | .operator _ => true
  | .atom p _ => decide (p.val < count)

def tokenFuel (span : Nat) : Nat := 12 + 4 * (span + 3) ^ 2

private theorem end_advance (b : Bool) (left suffix : List Digit) :
    advance.runFrom 2 advance.start (R left (endBit b :: suffix)) = some (true, R (endBit b :: left) suffix) := by
  cases b <;> rfl

private theorem checkOperator (op : Operator) (left suffix : List Digit) :
    checkToken.runFrom 12 checkToken.start (R left ((Token.operator (n := 0) op).crossed.reverse ++ suffix)) =
      some (true, R ((Token.operator (n := 0) op).crossed ++ left) suffix) := by
  cases op with
  | some v | diagonal v => cases v <;> rfl
  | move v d => cases v <;> cases d <;> rfl
  | _ => rfl

theorem checkToken_run (token : Token m) (count span : Nat) (trail left suffix : List (Cell 7))
    (valid : ∀ a ∈ trail, a ≠ bodyStart ∧ a ≠ focus) (bound : token.crossed.length + trail.length + count ≤ span) :
    let wall := bodyStart :: (List.replicate count (bit true) ++ 0 :: left)
    ∃ out, checkToken.runFrom (tokenFuel span) checkToken.start
      (R (trail ++ wall) (token.crossed.reverse ++ suffix)) = some (inRange count token, out) ∧
      (inRange count token = true → out = R (token.crossed ++ trail ++ wall) suffix) := by
  dsimp only
  let wall := bodyStart :: (List.replicate count (bit true) ++ 0 :: left)
  cases token with
  | operator op =>
    have ran := checkOperator op (trail ++ wall) suffix
    obtain ⟨extra, size⟩ := Nat.exists_eq_add_of_le (show 12 ≤ tokenFuel span from Nat.le_add_right _ _)
    refine ⟨R ((Token.operator (n := m) op).crossed ++ (trail ++ wall)) suffix, ?_, fun _ => ?_⟩
    · rw [size]
      exact checkToken.runFrom_add ran extra
    · simp only [List.append_assoc] <;> rfl
  | atom p v =>
    let width := (EncodedSuccessor.payload p.val).length
    let t := bit false :: bit true :: trail
    let size := width + (width + 1 + t.length) + count
    have safe : ∀ a ∈ t, a ≠ bodyStart ∧ a ≠ focus := by
      intro a ha
      simp only [t, List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · decide
      · decide
      · exact valid a ha
    have spanFits : size ≤ span := by
      have hLen := congrArg List.length (Token.crossed_restore (.atom p v))
      simp only [List.length_map, List.length_reverse, Token.source, List.length_append, EncodedSuccessor.encodeNat_eq p.val,
        EncodedSuccessor.pack, List.length_replicate, List.length_cons, List.length_nil] at hLen
      have tag : (encodeNat 1).length = 3 := rfl
      simp only [size, t, width, List.length_cons]
      omega
    have cost := Nat.le_trans (atomFuel_quadratic (width := width) (span := size) (by dsimp only [size]; omega))
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.add_le_add_right spanFits 3) 2))
    have budget : 3 + (atomFuel width size + 2) ≤ tokenFuel span := by unfold tokenFuel; omega
    obtain ⟨extra, larger⟩ := Nat.exists_eq_add_of_le budget
    have runBit (b : Bool) :
        let before := R (trail ++ wall) (bit true :: bit false :: NumeralBoundary.origin ::
          (cells (encodeNat p.val) ++ endBit b :: suffix))
        ∃ out, checkToken.runFrom (tokenFuel span) checkToken.start before = some (decide (p.val < count), out) ∧
          (decide (p.val < count) = true → out = R (endBit b ::
            (cells (encodeNat p.val).reverse ++ NumeralBoundary.origin :: (t ++ wall))) suffix) := by
      dsimp only
      let last := endBit b
      let incoming := NumeralBoundary.origin :: (cells (encodeNat p.val) ++ last :: suffix)
      let exitLeft := cells (encodeNat p.val).reverse ++ NumeralBoundary.origin :: (t ++ wall)
      have found : findAtom.runFrom 3 findAtom.start (R (trail ++ wall) (bit true :: bit false :: incoming)) =
          some (true, R (t ++ wall) incoming) := rfl
      have read := checkFromOrigin_run p.val count t left suffix last safe (by cases b <;> decide)
      have checked : checkFromOrigin.runFrom (atomFuel width size) checkFromOrigin.start (R (t ++ wall) incoming) =
          some (decide (p.val < count), R exitLeft (last :: suffix)) := read
      rw [larger]
      by_cases fits : p.val < count
      · rw [decide_eq_true fits] at checked ⊢
        have next := checkFromOrigin.link_continue advance advanceEntry checked rfl (end_advance b exitLeft suffix)
        have done := atomCheck.link_stop advance (fun _ => none) next rfl
        have first := findAtom.link_continue exits routeToken found rfl done
        exact ⟨_, checkToken.runFrom_add first extra, fun _ => rfl⟩
      · rw [decide_eq_false fits] at checked ⊢
        have no := checkFromOrigin.link_stop advance advanceEntry checked rfl
        have padded := atomCheck.runFrom_add no 2
        have done := atomCheck.link_stop advance (fun _ => none) padded rfl
        have first := findAtom.link_continue exits routeToken found rfl done
        exact ⟨_, checkToken.runFrom_add first extra, by simp⟩
    have finish (b : Bool) (shape : (Token.atom p v).crossed = endBit b ::
        (cells (encodeNat p.val).reverse ++ [NumeralBoundary.origin, bit false, bit true])) :
        ∃ out, checkToken.runFrom (tokenFuel span) checkToken.start
          (R (trail ++ wall) ((Token.atom p v).crossed.reverse ++ suffix)) = some (inRange count (.atom p v), out) ∧
          (inRange count (Token.atom p v) = true → out = R ((Token.atom p v).crossed ++ trail ++ wall) suffix) := by
      obtain ⟨out, ran, stopped⟩ := runBit b
      refine ⟨out, ?_, ?_⟩
      · rw [shape]
        simp only [cells, List.reverse_cons, List.reverse_append, List.append_assoc, ← List.map_reverse,
          List.reverse_reverse, List.singleton_append]
        exact ran
      · rw [shape]
        simpa only [inRange, t, wall, List.append_assoc, List.cons_append, List.nil_append] using stopped
    cases v
    · exact finish false rfl
    · exact finish true rfl

def markedWord (tokens : List (Token n)) : List (Cell 7) := tokens.flatMap fun token => token.crossed.reverse

theorem markedWord_reverse (tokens : List (Token n)) :
    (markedWord tokens).reverse = tokens.reverse.flatMap Token.crossed := by
  induction tokens with
  | nil => rfl
  | cons token rest ih => simp [markedWord, List.reverse_append, ← ih]

private theorem markedWord_regular (tokens : List (Token n)) :
    ∀ a ∈ markedWord tokens, a ≠ 0 ∧ a ≠ bodyStart ∧ a ≠ focus := by
  intro a ha
  obtain ⟨token, _, used⟩ := List.mem_flatMap.mp ha
  exact token.crossed_regular a (List.mem_reverse.mp used)

private theorem crossed_nonempty (token : Token n) : token.crossed ≠ [] := by
  obtain ⟨b, rest, shape, _⟩ := token.crossed_boundary []
  rw [List.append_nil] at shape
  rw [shape]
  exact List.cons_ne_nil b rest

private def continueScan (ok : Bool) (a : Digit) := ok && a != 0

def checkBody := checkToken.repeatWhen continueScan

private theorem tokenAtBlank (left suffix : List Digit) (blank : (R [] suffix).head = 0) :
    checkToken.runFrom 12 checkToken.start (R left suffix) = some (true, R left suffix) := by
  cases suffix with
  | nil => rfl
  | cons a rest =>
    change a = 0 at blank
    subst a
    rfl

private theorem marked_head (token : Token n) (suffix : List Digit) :
    (R [] (token.crossed.reverse ++ suffix)).head ≠ 0 := by
  cases h : token.crossed.reverse with
  | nil => exact False.elim (crossed_nonempty token (by simpa using congrArg List.reverse h))
  | cons a rest =>
    have used : a ∈ token.crossed := List.mem_reverse.mp (h.symm ▸ List.mem_cons_self ..)
    exact (token.crossed_regular a used).1

/-- Check every marked token using the same unary header, preserving the whole
    marked tape on acceptance. The indices of the token witnesses may be arbitrary. -/
theorem checkBody_run (tokens : List (Token n)) (count span : Nat) (trail left suffix : List (Cell 7))
    (valid : ∀ a ∈ trail, a ≠ bodyStart ∧ a ≠ focus) (blank : (R [] suffix).head = 0)
    (size : (markedWord tokens).length + trail.length + count ≤ span) :
    let wall := bodyStart :: (List.replicate count (bit true) ++ 0 :: left)
    let accepted := tokens.all (inRange count)
    ∃ out, checkBody.runFrom ((tokens.length + 1) * tokenFuel span) checkBody.start
      (R (trail ++ wall) (markedWord tokens ++ suffix)) = some (accepted, out) ∧
      (accepted = true → out = R ((markedWord tokens).reverse ++ trail ++ wall) suffix) := by
  dsimp only
  let wall := bodyStart :: (List.replicate count (bit true) ++ 0 :: left)
  induction tokens generalizing trail with
  | nil =>
    have first := tokenAtBlank (trail ++ wall) suffix blank
    have stopped := checkToken.repeat_stop continueScan first (by
      change continueScan true (R [] suffix).head = false
      simp [continueScan, blank])
    obtain ⟨extra, padded⟩ := Nat.exists_eq_add_of_le (show 12 ≤ tokenFuel span from Nat.le_add_right _ _)
    refine ⟨R (trail ++ wall) suffix, ?_, fun _ => rfl⟩
    simp only [markedWord, List.flatMap_nil, List.nil_append, List.length_nil, Nat.zero_add, Nat.one_mul, List.all_nil]
    rw [padded]
    exact checkBody.runFrom_add stopped extra
  | cons token rest ih =>
    have total : (markedWord rest).length + (token.crossed ++ trail).length + count ≤ span := by
      simp only [markedWord, List.flatMap_cons, List.length_append, List.length_reverse] at size ⊢
      omega
    have headSize : token.crossed.length + trail.length + count ≤ span := by
      simp only [List.length_append] at total
      omega
    obtain ⟨mid, first, kept⟩ := checkToken_run token count span trail left (markedWord rest ++ suffix) valid headSize
    have layout : markedWord (token :: rest) ++ suffix = token.crossed.reverse ++ (markedWord rest ++ suffix) := by
      simp [markedWord, List.append_assoc]
    cases check : inRange count token with
    | false =>
      have ran := checkToken.repeat_stop continueScan (show checkToken.runFrom _ _ _ = some (false, mid) by
        simpa only [check] using first) rfl
      have enough : tokenFuel span ≤ ((token :: rest).length + 1) * tokenFuel span :=
        Nat.le_mul_of_pos_left _ (by omega)
      obtain ⟨extra, widened⟩ := Nat.exists_eq_add_of_le enough
      rw [layout, widened, List.all_cons, check]
      exact ⟨mid, checkBody.runFrom_add ran extra, by simp⟩
    | true =>
      have midShape := kept check
      rw [midShape, check] at first
      have validTail : ∀ a ∈ token.crossed ++ trail, a ≠ bodyStart ∧ a ≠ focus := by
        intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact (token.crossed_regular a h).2
        · exact valid a h
      cases rest with
      | nil =>
        simp only [markedWord, List.flatMap_nil, List.nil_append, List.append_assoc] at first
        have stopped := checkToken.repeat_stop continueScan first (by
          change continueScan true (R [] suffix).head = false
          simp [continueScan, blank])
        have work : (([token] : List (Token n)).length + 1) * tokenFuel span = tokenFuel span + tokenFuel span := Nat.two_mul _
        rw [List.all_cons, check, layout, work]
        simp only [markedWord, List.flatMap_nil, List.nil_append, Bool.true_and, List.all_nil]
        have ran := checkBody.runFrom_add stopped (tokenFuel span)
        refine ⟨R (token.crossed ++ trail ++ wall) suffix, ?_, ?_⟩
        · simp only [wall, List.append_assoc] at ran ⊢
          exact ran
        · intro _
          simp [wall, List.flatMap_cons, List.append_assoc]
      | cons next rest =>
        have nonzero : (R [] (markedWord (next :: rest) ++ suffix)).head ≠ 0 := by
          simpa only [markedWord, List.flatMap_cons, List.append_assoc] using marked_head next (markedWord rest ++ suffix)
        have go : continueScan true (R [] (markedWord (next :: rest) ++ suffix)).head = true := by
          simp [continueScan, nonzero]
        obtain ⟨out, later, keptTail⟩ := ih (token.crossed ++ trail) validTail total
        have ran := checkToken.repeat_continue continueScan first go later
        refine ⟨out, ?_, ?_⟩
        · rw [List.all_cons, check, Bool.true_and, layout]
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ (tokenFuel span)] at ran ⊢
          exact ran
        · rw [List.all_cons, check, Bool.true_and]
          intro h
          simpa only [markedWord, List.flatMap_cons, List.reverse_append, List.reverse_reverse, List.append_assoc] using keptTail h

private abbrev rewindBody : AlphabetMachine 7 where
  states := 4
  start := 0
  transition s a := match s.val with
    | 0 => if a = bodyStart then .step 1 a .left else .step 0 a .left
    | 1 => if a = bit true then .step 1 a .left else if a = 0 then .step 2 a .right else .halt false
    | 2 => if a = bodyStart then .step 3 a .right else if a = bit true then .step 2 a .right else .halt false
    | _ => .halt true

private theorem rewind_run (tokens : List (Token n)) (count : Nat) (suffix : List Digit) :
    let body := markedWord tokens
    let unary := List.replicate count (bit true)
    rewindBody.runFrom (body.length + 2 * count + 5) rewindBody.start
      (R (body.reverse ++ bodyStart :: unary) (0 :: suffix)) =
      some (true, R (bodyStart :: (unary ++ [0])) (body ++ 0 :: suffix)) := by
  dsimp only
  let body := markedWord tokens
  let ticks := List.replicate count (bit true)
  let data := body ++ 0 :: suffix
  have begin : rewindBody.Steps 1 0 (R (body.reverse ++ bodyStart :: ticks) (0 :: suffix))
      0 (L (body.reverse ++ bodyStart :: ticks) (0 :: suffix)) := .one (a := 0) (d := .left) rfl
  have sweep := rewindBody.sweepLeft 0 id body.reverse (bodyStart :: ticks) (0 :: suffix) (by
    intro a ha
    have h := (markedWord_regular tokens a (List.mem_reverse.mp ha)).2.1
    change (if a = bodyStart then AlphabetAction.step (1 : Fin 4) a .left else .step 0 a .left) = _
    simp [h])
  simp only [List.reverse_reverse, List.map_id, List.length_reverse] at sweep
  have wall : rewindBody.Steps 1 0 (L (bodyStart :: ticks) data) 1 (L ticks (bodyStart :: data)) :=
    .one (a := bodyStart) (d := .left) rfl
  have header := rewindBody.sweepLeft 1 id ticks [] (bodyStart :: data) (by
    intro a ha
    rw [List.eq_of_mem_replicate ha]
    rfl)
  simp only [ticks, List.reverse_replicate, List.map_id, List.length_replicate, List.append_nil] at header
  have turn : rewindBody.Steps 1 1 (L [] (ticks ++ bodyStart :: data)) 2 (R [0] (ticks ++ bodyStart :: data)) :=
    .one (a := 0) (d := .right) rfl
  have returnHeader := rewindBody.sweepRight 2 id ticks [0] (bodyStart :: data) (by
    intro a ha
    rw [List.eq_of_mem_replicate ha]
    rfl)
  simp only [ticks, List.reverse_replicate, List.map_id, List.length_replicate] at returnHeader
  have done : rewindBody.Steps 1 2 (R (ticks ++ [0]) (bodyStart :: data)) 3 (R (bodyStart :: (ticks ++ [0])) data) :=
    .one (a := bodyStart) (d := .right) rfl
  have trace := begin.trans (sweep.trans (wall.trans (header.trans (turn.trans (returnHeader.trans done)))))
  exact trace.runFrom rfl (by change 1 + (body.length + (1 + (count + (1 + (count + 1))))) + 1 ≤ body.length + 2 * count + 5; omega)

def markedMachine : AlphabetMachine 7 := rewindBody.link checkBody fun ok => if ok then some checkBody.start else none

def markedFuel (span : Nat) : Nat := 2 * span + 5 + (span + 1) * tokenFuel span

theorem markedFuel_polynomial : Complexity.HasPolyBound markedFuel := by
  let n := Complexity.HasPolyBound.argument
  let c := Complexity.HasPolyBound.const
  let add := @Complexity.HasPolyBound.add
  let mul := @Complexity.HasPolyBound.mul
  let pow := @Complexity.HasPolyBound.pow
  exact add (add (mul (c 2) n) (c 5)) (mul (add n (c 1)) (add (c 12) (mul (c 4) (pow (add n (c 3)) 2))))

theorem all_inRange (tokens : List (Token count)) : tokens.all (inRange count) = true := by
  induction tokens with
  | nil => rfl
  | cons token rest ih =>
    have one : inRange count token = true := by
      cases token with
      | operator _ => rfl
      | atom p _ => exact decide_eq_true p.isLt
    simp [one, ih]

theorem sources_at_declared_count (tokens : List (Token n)) (count : Nat)
    (inBounds : tokens.all (inRange count) = true) :
    ∃ declared : List (Token count), declared.flatMap Token.source = tokens.flatMap Token.source := by
  induction tokens with
  | nil => exact ⟨[], rfl⟩
  | cons token rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at inBounds
    obtain ⟨inside, goodTail⟩ := inBounds
    obtain ⟨tail, shape⟩ := ih goodTail
    cases token with
    | operator op => exact ⟨.operator op :: tail, by simp only [List.flatMap_cons, shape, Token.source]⟩
    | atom p v =>
      let index : Fin count := ⟨p.val, of_decide_eq_true inside⟩
      exact ⟨.atom index v :: tail, by simp only [List.flatMap_cons, shape, Token.source, index]⟩

theorem markedWord_length (tokens : List (Token n)) : (markedWord tokens).length = (tokens.flatMap Token.source).length := by
  induction tokens with
  | nil => rfl
  | cons token rest ih =>
    have length := congrArg List.length token.crossed_restore
    simp only [List.length_map, List.length_reverse] at length
    simp only [markedWord, List.flatMap_cons, List.length_append, List.length_reverse] at ih ⊢
    rw [length, ih]

private theorem sourceCount (tokens : List (Token n)) : tokens.length ≤ (tokens.flatMap Token.source).length := by
  induction tokens with
  | nil => simp
  | cons token rest ih =>
    have pos := token.source_nonempty
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

/-- Resume at the end of the lexical scan, validate every predicate index, and
    leave the accepted marks at the same boundary with an explicit left blank. -/
theorem markedMachine_run (tokens : List (Token n)) (count span : Nat) (suffix : List (Cell 7))
    (bound : count + (tokens.flatMap Token.source).length ≤ span) :
    let left := tokens.reverse.flatMap Token.crossed ++ bodyStart :: List.replicate count (bit true)
    let accepted := tokens.all (inRange count)
    ∃ out, markedMachine.runFrom (markedFuel span) markedMachine.start (R left (0 :: suffix)) =
      some (accepted, out) ∧ (accepted = true → out = R (left ++ [0]) (0 :: suffix)) := by
  dsimp only
  have fits : (markedWord tokens).length + ([] : List Digit).length + count ≤ span := by
    rw [markedWord_length]
    simp only [List.length_nil]
    omega
  obtain ⟨out, check, kept⟩ := checkBody_run tokens count span [] [] (0 :: suffix) (by simp) rfl fits
  have joined := rewindBody.link_continue checkBody (fun ok => if ok then some checkBody.start else none)
    (rewind_run tokens count suffix) rfl check
  have headBound : (markedWord tokens).length + 2 * count + 5 ≤ 2 * span + 5 := by omega
  have countBound : tokens.length ≤ span := Nat.le_trans (sourceCount tokens) (by omega)
  have budget := Nat.add_le_add headBound (Nat.mul_le_mul_right (tokenFuel span) (Nat.succ_le_succ countBound))
  obtain ⟨extra, widened⟩ := Nat.exists_eq_add_of_le budget
  refine ⟨out, ?_, ?_⟩
  · rw [show markedFuel span = _ from widened]
    have ran := markedMachine.runFrom_add joined extra
    rw [markedWord_reverse] at ran
    exact ran
  · intro ok
    simpa only [List.append_assoc, List.nil_append, List.cons_append, markedWord_reverse] using kept ok

end FO2PO.Decoding.GuardedWord.IndexValidation
