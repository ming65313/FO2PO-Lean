import FO2PO.AlphabetProgram
import FO2PO.AlphabetCodec
import FO2PO.AlphabetControl
import FO2PO.Decoding

/-! Locate the end of a self-delimiting numeral on a finite-alphabet tape.
Each width mark is paired with one payload bit, then all marks are restored. -/
namespace FO2PO.Decoding.NumeralBoundary

open Statements

private abbrev Digit := Cell 7
private abbrev WorkTape := AlphabetTape 7

private abbrev dataZero : Digit := 1
private abbrev dataOne : Digit := 2
def origin : Digit := 3
private abbrev divider : Digit := 4
private abbrev counted : Digit := 5
private def mark (b : Bool) : Digit := if b then 7 else 6
private def unmark (a : Digit) : Digit := if a = mark true then dataOne else dataZero
private abbrev bit : Bool → Digit := AlphabetTape.binaryCell 5
private abbrev digits (w : Word) : List Digit := w.map bit
private abbrev marks (w : Word) : List Digit := w.map mark

abbrev lexer : AlphabetMachine 7 where
  states := 7
  start := 0
  transition q a := match q.val with
    | 0 =>
      if a = dataOne then .step 0 a .right
      else if a = dataZero then .step 1 divider .left else .halt false
    | 1 =>
      if a = counted then .step 1 a .left
      else if a = dataOne then .step 2 counted .right
      else if a = origin then .step 5 origin .right else .halt false
    | 2 =>
      if a = counted then .step 2 a .right
      else if a = divider then .step 3 divider .right else .halt false
    | 3 =>
      if a = mark false || a = mark true then .step 3 a .right
      else if a = dataZero then .step 4 (mark false) .left
      else if a = dataOne then .step 4 (mark true) .left else .halt false
    | 4 =>
      if a = mark false || a = mark true then .step 4 a .left
      else if a = divider then .step 1 divider .left else .halt false
    | 5 =>
      if a = counted then .step 5 dataOne .right
      else if a = divider then .step 6 dataZero .right else .halt false
    | _ =>
      if a = mark false || a = mark true then .step 6 (unmark a) .right else .halt true

private abbrev atRight := @AlphabetTape.pointRight 7
private abbrev atLeft := @AlphabetTape.pointLeft 7

private abbrev precheck : AlphabetMachine 7 where
  states := 6
  start := 0
  transition q a := match q.val with
    | 0 => if a = dataOne then .step 1 a .right else .halt false
    | 1 => if a = dataOne then .step 2 a .right
           else if a = dataZero then .step 4 a .left else .halt false
    | 2 => if a = dataOne then .step 2 a .right
           else if a = dataZero then .step 3 a .right else .halt false
    | 3 => if a = dataOne then .step 4 a .left else .halt false
    | 4 => if a = origin then .step 5 a .right
           else if a = dataOne || a = dataZero then .step 4 a .left else .halt false
    | _ => .halt true

private def checkFuel (width : Nat) : Nat := 2 * width + 5

private theorem precheck_widthOne (left right : List Digit) :
    precheck.runFrom (checkFuel 1) precheck.start (atRight (origin :: left) (dataOne :: dataZero :: right)) =
      some (true, atRight (origin :: left) (dataOne :: dataZero :: right)) := rfl

private theorem precheck_advance (rest : Nat) (left right : List Digit) :
    precheck.Steps (2 + rest) precheck.start
      (atRight (origin :: left) (List.replicate (rest + 2) dataOne ++ right))
      2 (atRight (List.replicate (rest + 2) dataOne ++ origin :: left) right) := by
  let width := List.replicate rest dataOne ++ right
  have first : precheck.Steps 1 0 (atRight (origin :: left) (dataOne :: dataOne :: width))
      1 (atRight (dataOne :: origin :: left) (dataOne :: width)) := .one (a := dataOne) (d := .right) rfl
  have second : precheck.Steps 1 1 (atRight (dataOne :: origin :: left) (dataOne :: width))
      2 (atRight (dataOne :: dataOne :: origin :: left) width) := .one (a := dataOne) (d := .right) rfl
  have sweep := precheck.sweepRight 2 id (List.replicate rest dataOne)
    (dataOne :: dataOne :: origin :: left) right (by
      intro a member
      rw [List.eq_of_mem_replicate member]
      rfl)
  have trace := (first.trans second).trans sweep
  have shape : List.replicate rest dataOne ++ dataOne :: dataOne :: origin :: left =
      List.replicate (rest + 2) dataOne ++ origin :: left := by
    rw [← List.replicate_append_replicate, List.append_assoc]
    rfl
  simpa [width, List.replicate_succ, List.reverse_replicate, shape] using trace

private theorem precheck_divider (rest : Nat) (left right : List Digit) :
    precheck.Steps (2 + rest + 1) precheck.start
      (atRight (origin :: left) (List.replicate (rest + 2) dataOne ++ dataZero :: right))
      3 (atRight (dataZero :: (List.replicate (rest + 2) dataOne ++ origin :: left)) right) :=
  (precheck_advance rest left (dataZero :: right)).trans (.one (a := dataZero) (d := .right) rfl)

private theorem precheck_large_ok (rest : Nat) (left right : List Digit) :
    precheck.runFrom (checkFuel (rest + 2)) precheck.start
      (atRight (origin :: left) (List.replicate (rest + 2) dataOne ++ dataZero :: dataOne :: right)) =
      some (true, atRight (origin :: left) (List.replicate (rest + 2) dataOne ++ dataZero :: dataOne :: right)) := by
  let front := List.replicate (rest + 2) dataOne
  let body := dataZero :: dataOne :: right
  have turn : precheck.Steps 1 3 (atRight (dataZero :: (front ++ origin :: left)) (dataOne :: right))
      4 (atLeft (dataZero :: (front ++ origin :: left)) (dataOne :: right)) :=
    .one (a := dataOne) (d := .left) rfl
  have back : precheck.Steps 1 4 (atLeft (dataZero :: (front ++ origin :: left)) (dataOne :: right))
      4 (atLeft (front ++ origin :: left) body) := .one (a := dataZero) (d := .left) rfl
  have sweep : precheck.Steps (rest + 2) 4 (atLeft (front ++ origin :: left) body)
      4 (atLeft (origin :: left) (front ++ body)) := by
    simpa [front, List.reverse_replicate] using precheck.sweepLeft 4 id front (origin :: left) body (by
      intro a member
      rw [List.eq_of_mem_replicate member]
      rfl)
  have restart : precheck.Steps 1 4 (atLeft (origin :: left) (front ++ body))
      5 (atRight (origin :: left) (front ++ body)) := .one (a := origin) (d := .right) rfl
  exact ((precheck_divider rest left (dataOne :: right)).trans
    (turn.trans (back.trans (sweep.trans restart)))).runFrom rfl (by unfold checkFuel; omega)

private theorem precheck_large_bad (rest : Nat) (left right : List Digit)
    (bad : (atRight [] right).head ≠ dataOne) :
    ∃ out, precheck.runFrom (checkFuel (rest + 2)) precheck.start
      (atRight (origin :: left) (List.replicate (rest + 2) dataOne ++ dataZero :: right)) = some (false, out) := by
  have halt : precheck.transition 3
      (atRight (dataZero :: (List.replicate (rest + 2) dataOne ++ origin :: left)) right).head = .halt false := by
    change (if (atRight [] right).head = dataOne then AlphabetAction.step (4 : Fin 6) _ .left
      else .halt false) = _
    simp [bad]
  exact ⟨_, (precheck_divider rest left right).runFrom halt (by unfold checkFuel; omega)⟩

private theorem precheck_noDivider (width : Nat) (left right : List Digit) (blank : (atRight [] right).head = 0) :
    ∃ out, precheck.runFrom (checkFuel width) precheck.start
      (atRight (origin :: left) (List.replicate width dataOne ++ right)) = some (false, out) := by
  have headAt (l : List Digit) : (atRight l right).head = 0 := blank
  cases width with
  | zero =>
    refine ⟨atRight (origin :: left) right, ?_⟩
    have halt : precheck.transition 0 (atRight (origin :: left) right).head = .halt false := by rw [headAt]; rfl
    exact (AlphabetMachine.Steps.refl 0 _).runFrom halt (by decide)
  | succ width =>
    cases width with
    | zero =>
      have first : precheck.Steps 1 0 (atRight (origin :: left) (dataOne :: right))
          1 (atRight (dataOne :: origin :: left) right) := .one (a := dataOne) (d := .right) rfl
      have halt : precheck.transition 1 (atRight (dataOne :: origin :: left) right).head = .halt false := by
        rw [headAt]; rfl
      exact ⟨_, first.runFrom halt (by decide)⟩
    | succ rest =>
      have halt : precheck.transition 2
          (atRight (List.replicate (rest + 2) dataOne ++ origin :: left) right).head = .halt false := by
        rw [headAt]; rfl
      exact ⟨_, (precheck_advance rest left right).runFrom halt (by unfold checkFuel; omega)⟩

private theorem constantRight (q : Fin 7) (old new : Digit) (n : Nat) (left right : List Digit)
    (edge : lexer.transition q old = .step q new .right) :
    lexer.Steps n q (atRight left (List.replicate n old ++ right))
      q (atRight (List.replicate n new ++ left) right) := by
  simpa [List.reverse_replicate, List.map_replicate] using
    lexer.sweepRight q (fun _ => new) (List.replicate n old) left right (fun a ha => List.eq_of_mem_replicate ha ▸ edge)

private theorem constantLeft (q : Fin 7) (old new : Digit) (n : Nat) (left right : List Digit)
    (edge : lexer.transition q old = .step q new .left) :
    lexer.Steps n q (atLeft (List.replicate n old ++ left) right)
      q (atLeft left (List.replicate n new ++ right)) := by
  simpa [List.reverse_replicate, List.map_replicate] using
    lexer.sweepLeft q (fun _ => new) (List.replicate n old) left right (fun a ha => List.eq_of_mem_replicate ha ▸ edge)

private theorem mark_right (seen : Word) (left right : List Digit) :
    lexer.Steps seen.length 3 (atRight left (marks seen ++ right))
      3 (atRight (marks seen.reverse ++ left) right) := by
  have edge : ∀ a ∈ marks seen, lexer.transition 3 a = .step 3 a .right := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl
  simpa using lexer.sweepRight 3 id (marks seen) left right edge

private theorem mark_left (seen : Word) (left right : List Digit) :
    lexer.Steps seen.length 4 (atLeft (marks seen.reverse ++ left) right)
      4 (atLeft left (marks seen ++ right)) := by
  have edge : ∀ a ∈ marks seen.reverse, lexer.transition 4 a = .step 4 a .left := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl
  simpa using lexer.sweepLeft 4 id (marks seen.reverse) left right edge

private def atPair (seen rest : Word) (left right : List Digit) : WorkTape :=
  atLeft (List.replicate seen.length counted ++ (List.replicate rest.length dataOne ++ left))
    (divider :: (marks seen ++ (digits rest ++ right)))

private abbrev atWidth (seen rest : Word) (left right : List Digit) : WorkTape :=
  atPair seen rest (origin :: left) right

private def atEnd (payload : Word) (left right : List Digit) : WorkTape :=
  atRight (digits payload.reverse ++ dataZero :: (List.replicate payload.length dataOne ++ origin :: left)) right

private theorem seekPayload (seen : Word) (front afterBit : List Digit) :
    lexer.Steps (3 * seen.length + 2) 1
      (atLeft (List.replicate seen.length counted ++ dataOne :: front) (divider :: (marks seen ++ afterBit)))
      3 (atRight (marks seen.reverse ++ divider :: (List.replicate (seen.length + 1) counted ++ front)) afterBit) := by
  let p := seen.length
  let body := marks seen ++ afterBit
  let newWidth := List.replicate (p + 1) counted ++ front
  have seek := constantLeft 1 counted counted p (dataOne :: front) (divider :: body) rfl
  have select : lexer.Steps 1 1 (atLeft (dataOne :: front) (List.replicate p counted ++ divider :: body))
      2 (atRight (counted :: front) (List.replicate p counted ++ divider :: body)) :=
    .one (a := counted) (d := .right) rfl
  have advance : lexer.Steps p 2 (atRight (counted :: front) (List.replicate p counted ++ divider :: body))
      2 (atRight newWidth (divider :: body)) := by
    have written : List.replicate p counted ++ counted :: front = newWidth := by
      unfold newWidth
      rw [List.replicate_succ', List.append_assoc]
      rfl
    exact written ▸ constantRight 2 counted counted p (counted :: front) (divider :: body) rfl
  have cross : lexer.Steps 1 2 (atRight newWidth (divider :: body))
      3 (atRight (divider :: newWidth) body) := .one (a := divider) (d := .right) rfl
  have find := mark_right seen (divider :: newWidth) afterBit
  have trace := seek.trans (select.trans (advance.trans (cross.trans find)))
  have time : p + (1 + (p + (1 + seen.length))) = 3 * seen.length + 2 := by simp only [p]; omega
  exact time ▸ trace

private theorem pairBit (seen : Word) (b : Bool) (rest : Word) (left right : List Digit) :
    lexer.Steps (4 * seen.length + 4) 1 (atPair seen (b :: rest) left right)
      1 (atPair (seen ++ [b]) rest left right) := by
  let p := seen.length
  let front := List.replicate rest.length dataOne ++ left
  let afterBit := digits rest ++ right
  let newWidth := List.replicate (p + 1) counted ++ front
  have find : lexer.Steps (3 * seen.length + 2) 1 (atPair seen (b :: rest) left right)
      3 (atRight (marks seen.reverse ++ divider :: newWidth) (bit b :: afterBit)) := by
    exact seekPayload seen front (bit b :: afterBit)
  have tag : lexer.Steps 1 3
      (atRight (marks seen.reverse ++ divider :: newWidth) (bit b :: afterBit)) 4
      (atLeft (marks seen.reverse ++ divider :: newWidth) (mark b :: afterBit)) := by
    apply AlphabetMachine.Steps.one (a := mark b) (d := .left)
    cases b <;> rfl
  have rewind := mark_left seen (divider :: newWidth) (mark b :: afterBit)
  have again : lexer.Steps 1 4 (atLeft (divider :: newWidth) (marks seen ++ mark b :: afterBit)) 1
      (atPair (seen ++ [b]) rest left right) := by
    have step : lexer.Steps 1 4 (atLeft (divider :: newWidth) (marks seen ++ mark b :: afterBit)) 1
        (atLeft newWidth (divider :: (marks seen ++ mark b :: afterBit))) := .one (a := divider) (d := .left) rfl
    simpa [newWidth, p, afterBit, front, atPair, List.map_append, List.append_assoc] using step
  have trace := find.trans (tag.trans (rewind.trans again))
  have time : 3 * seen.length + 2 + (1 + (seen.length + 1)) = 4 * seen.length + 4 := by omega
  exact time ▸ trace

private theorem restoreBits (seen : Word) (left right : List Digit) :
    lexer.Steps seen.length 6 (atRight left (marks seen ++ right))
      6 (atRight (digits seen.reverse ++ left) right) := by
  have edge : ∀ a ∈ marks seen, lexer.transition 6 a = .step 6 (unmark a) .right := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl
  have restore (b : Bool) : unmark (mark b) = bit b := by cases b <;> rfl
  simpa [List.map_reverse, List.map_map, Function.comp_def, restore] using
    lexer.sweepRight 6 unmark (marks seen) left right edge

private theorem restore (seen : Word) (left right : List Digit) :
    lexer.Steps (3 * seen.length + 2) 1 (atWidth seen [] left right) 6 (atEnd seen left right) := by
  let p := seen.length
  let body := marks seen ++ right
  have back : lexer.Steps p 1 (atWidth seen [] left right) 1
      (atLeft (origin :: left) (List.replicate p counted ++ divider :: body)) := by
    exact constantLeft 1 counted counted p (origin :: left) (divider :: body) rfl
  have turn : lexer.Steps 1 1 (atLeft (origin :: left) (List.replicate p counted ++ divider :: body)) 5
      (atRight (origin :: left) (List.replicate p counted ++ divider :: body)) := .one (a := origin) (d := .right) rfl
  have widthRestored := constantRight 5 counted dataOne p (origin :: left) (divider :: body) rfl
  have payload : lexer.Steps 1 5
      (atRight (List.replicate p dataOne ++ origin :: left) (divider :: body)) 6
      (atRight (dataZero :: (List.replicate p dataOne ++ origin :: left)) body) := .one (a := dataZero) (d := .right) rfl
  have trace := back.trans (turn.trans (widthRestored.trans
    (payload.trans (restoreBits seen (dataZero :: (List.replicate p dataOne ++ origin :: left)) right))))
  have time : p + (1 + (p + (1 + seen.length))) = 3 * seen.length + 2 := by simp only [p]; omega
  exact time ▸ trace

private theorem pairAll (seen rest : Word) (left right : List Digit) (width : Nat)
    (limit : seen.length + rest.length ≤ width) :
    ∃ steps, steps ≤ rest.length * (4 * width + 4) ∧
      lexer.Steps steps 1 (atPair seen rest left right) 1 (atPair (seen ++ rest) [] left right) := by
  induction rest generalizing seen with
  | nil =>
    exact ⟨0, Nat.zero_le _, by simpa only [List.append_nil] using AlphabetMachine.Steps.refl 1 _⟩
  | cons b rest ih =>
    have fits : (seen ++ [b]).length + rest.length ≤ width := by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at limit ⊢
      omega
    obtain ⟨steps, cost, finishing⟩ := ih (seen ++ [b]) fits
    refine ⟨4 * seen.length + 4 + steps, ?_, ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · simpa [List.append_assoc] using (pairBit seen b rest left right).trans finishing

def fuel (width : Nat) : Nat := width * (4 * width + 4) + 4 * width + 4

private theorem lexer_run_payload (payload : Word) (left suffix : List Digit)
    (plain : (atRight [] suffix).head ≠ mark false ∧ (atRight [] suffix).head ≠ mark true) :
    lexer.runFrom (fuel payload.length) lexer.start
      (atRight (origin :: left) (List.replicate payload.length dataOne ++ dataZero :: (digits payload ++ suffix))) =
        some (true, atEnd payload left suffix) := by
  let w := payload.length
  let right := digits payload ++ suffix
  have widthRead := constantRight 0 dataOne dataOne w (origin :: left) (dataZero :: right) rfl
  have markedDivider : lexer.Steps 1 0 (atRight (List.replicate w dataOne ++ origin :: left) (dataZero :: right))
      1 (atWidth [] payload left suffix) := .one (a := divider) (d := .left) rfl
  obtain ⟨steps, bound, pairs⟩ := pairAll [] payload (origin :: left) suffix w (by simp [w])
  simp only [List.nil_append] at pairs
  have trace := widthRead.trans (markedDivider.trans (pairs.trans (restore payload left suffix)))
  have halted : lexer.transition 6 (atEnd payload left suffix).head = .halt true := by
    change (if (atRight [] suffix).head = mark false || (atRight [] suffix).head = mark true
      then AlphabetAction.step (6 : Fin 7) (unmark (atRight [] suffix).head) .right else .halt true) = _
    simp [plain.1, plain.2]
  exact trace.runFrom halted (by unfold fuel; dsimp only [w] at *; omega)

private theorem lexer_truncated (payload : Word) (missing : Nat) (left suffix : List Digit)
    (blank : (atRight [] suffix).head = 0) :
    ∃ out, lexer.runFrom (fuel (payload.length + (missing + 1))) lexer.start
      (atRight (origin :: left)
        (List.replicate (payload.length + (missing + 1)) dataOne ++ dataZero :: (digits payload ++ suffix))) =
          some (false, out) := by
  let width := payload.length + (missing + 1)
  let front := List.replicate missing dataOne ++ origin :: left
  let right := digits payload ++ suffix
  have initial := constantRight 0 dataOne dataOne width (origin :: left) (dataZero :: right) rfl
  have dividerStep : lexer.Steps 1 0
      (atRight (List.replicate width dataOne ++ origin :: left) (dataZero :: right)) 1
      (atPair [] payload (dataOne :: front) suffix) := by
    have one : lexer.Steps 1 0 (atRight (List.replicate width dataOne ++ origin :: left) (dataZero :: right))
        1 (atLeft (List.replicate width dataOne ++ origin :: left) (divider :: right)) :=
      .one (a := divider) (d := .left) rfl
    simpa [atPair, width, front, right, ← List.replicate_append_replicate, List.replicate_succ, List.append_assoc] using one
  obtain ⟨steps, cost, pairs⟩ := pairAll [] payload (dataOne :: front) suffix width (by simp [width])
  simp only [List.nil_append] at pairs
  have seek : lexer.Steps (3 * payload.length + 2) 1 (atPair payload [] (dataOne :: front) suffix)
      3 (atRight (marks payload.reverse ++ divider :: (List.replicate (payload.length + 1) counted ++ front)) suffix) :=
    seekPayload payload front suffix
  have stopped : lexer.transition 3
      (atRight (marks payload.reverse ++ divider :: (List.replicate (payload.length + 1) counted ++ front)) suffix).head =
      .halt false := by
    change lexer.transition 3 (atRight [] suffix).head = _
    rw [blank]
    rfl
  have work := Nat.mul_le_mul_right (4 * width + 4) (show payload.length ≤ width by simp [width])
  exact ⟨_, (initial.trans (dividerStep.trans (pairs.trans seek))).runFrom stopped (by
    change width + (1 + (steps + (3 * payload.length + 2))) + 1 ≤ fuel width
    unfold fuel
    dsimp only [width] at *
    omega)⟩

private theorem lexer_run_tail (value : Nat) (left suffix : List Digit)
    (plain : (atRight [] suffix).head ≠ mark false ∧ (atRight [] suffix).head ≠ mark true) :
    lexer.runFrom (fuel (EncodedSuccessor.payload value).length) lexer.start
      (atRight (origin :: left) (digits (encodeNat value) ++ suffix)) =
        some (true, atRight (digits (encodeNat value).reverse ++ origin :: left) suffix) := by
  have result := lexer_run_payload (EncodedSuccessor.payload value) left suffix plain
  have zero : bit false = dataZero := rfl
  have one : bit true = dataOne := rfl
  simpa [EncodedSuccessor.encodeNat_eq, EncodedSuccessor.pack, atEnd, List.map_append,
    List.reverse_append, List.append_assoc, List.map_replicate, zero, one] using result

/-- Stop on the bit following a complete numeral, preserving the rest of the tape. -/
theorem lexer_run_beforeBit (value : Nat) (left : List (Cell 7)) (b : Bool) (suffix : List (Cell 7)) :
    lexer.runFrom (fuel (EncodedSuccessor.payload value).length) lexer.start
      (atRight (origin :: left) (digits (encodeNat value) ++ bit b :: suffix)) =
        some (true, atRight (digits (encodeNat value).reverse ++ origin :: left) (bit b :: suffix)) :=
  lexer_run_tail value left _ (by
    change bit b ≠ mark false ∧ bit b ≠ mark true
    cases b <;> decide)

/-- On a canonical numeral, the lexer moves the head to the following word,
leaving the entire numeral intact immediately to its left. -/
theorem lexer_run (value : Nat) (left : List Digit) (suffix : Word) :
    lexer.runFrom (fuel (EncodedSuccessor.payload value).length) lexer.start
      (atRight (origin :: left) (digits (encodeNat value ++ suffix))) =
        some (true, atRight (digits (encodeNat value).reverse ++ origin :: left) (digits suffix)) := by
  simp only [digits, List.map_append]
  apply lexer_run_tail
  cases suffix with
  | nil => decide
  | cons b bs =>
    change bit b ≠ mark false ∧ bit b ≠ mark true
    cases b <;> decide

/-- The same boundary is reached by a three-symbol machine in quadratic time. -/
theorem compiled_lexer_run (value : Nat) (left : List Digit) (suffix : Word) :
    ∃ out, lexer.compile.runFrom (fuel (EncodedSuccessor.payload value).length * AlphabetMachine.instructionBound 7)
      lexer.compile.start (atRight (origin :: left) (digits (encodeNat value ++ suffix))).encoded =
        some (true, out) ∧
      out.SameContents (atRight (digits (encodeNat value).reverse ++ origin :: left) (digits suffix)).encoded :=
  lexer.compile_run (lexer_run value left suffix)

private def checkedEntry (ok : Bool) : Option (Fin lexer.states) := if ok then some lexer.start else none

/-- Reject noncanonical widths and payloads before moving to the numeral boundary. -/
abbrev checkedLexer := precheck.link lexer checkedEntry

def checkedFuel (width : Nat) : Nat := checkFuel width + fuel width

theorem checkedFuel_le_fuel_succ (width : Nat) : checkedFuel width ≤ fuel (width + 1) := by
  unfold checkedFuel checkFuel fuel
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

theorem checkedFuel_mono {a b : Nat} (h : a ≤ b) : checkedFuel a ≤ checkedFuel b := by
  unfold checkedFuel checkFuel fuel
  have product := Nat.mul_le_mul h (show 4 * a + 4 ≤ 4 * b + 4 by omega)
  omega

private theorem precheck_canonical (value : Nat) (left suffix : List Digit) :
    precheck.runFrom (checkFuel (EncodedSuccessor.payload value).length) precheck.start
      (atRight (origin :: left) (digits (encodeNat value) ++ suffix)) =
        some (true, atRight (origin :: left) (digits (encodeNat value) ++ suffix)) := by
  have zero : bit false = dataZero := rfl
  have one : bit true = dataOne := rfl
  simp only [EncodedSuccessor.encodeNat_eq, EncodedSuccessor.pack, List.map_append, List.map_replicate,
    List.map_cons, List.append_assoc, List.cons_append, List.nil_append, zero, one]
  rcases EncodedSuccessor.payload_shape value with shape | ⟨rest, shape⟩
  · rw [shape]
    exact precheck_widthOne left (dataZero :: suffix)
  · rw [shape]
    cases rest with
    | nil => exact precheck_widthOne left (dataOne :: suffix)
    | cons b rest => exact precheck_large_ok rest.length left (bit b :: digits rest ++ suffix)

private theorem checkedLexer_run_tail (value : Nat) (left suffix : List Digit)
    (plain : (atRight [] suffix).head ≠ mark false ∧ (atRight [] suffix).head ≠ mark true) :
    checkedLexer.runFrom (checkedFuel (EncodedSuccessor.payload value).length) checkedLexer.start
      (atRight (origin :: left) (digits (encodeNat value) ++ suffix)) =
        some (true, atRight (digits (encodeNat value).reverse ++ origin :: left) suffix) :=
  precheck.link_continue lexer checkedEntry (precheck_canonical value left suffix) rfl (lexer_run_tail value left suffix plain)

theorem checkedLexer_run_beforeBit (value : Nat) (left : List Digit) (b : Bool) (suffix : List Digit) :
    checkedLexer.runFrom (checkedFuel (EncodedSuccessor.payload value).length) checkedLexer.start
      (atRight (origin :: left) (digits (encodeNat value) ++ bit b :: suffix)) =
        some (true, atRight (digits (encodeNat value).reverse ++ origin :: left) (bit b :: suffix)) :=
  precheck.link_continue lexer checkedEntry (precheck_canonical value left _) rfl (lexer_run_beforeBit value left b suffix)

theorem checkedLexer_run_beforeBlank (value : Nat) (left suffix : List Digit) (blank : (atRight [] suffix).head = 0) :
    checkedLexer.runFrom (checkedFuel (EncodedSuccessor.payload value).length) checkedLexer.start
      (atRight (origin :: left) (digits (encodeNat value) ++ suffix)) =
        some (true, atRight (digits (encodeNat value).reverse ++ origin :: left) suffix) :=
  checkedLexer_run_tail value left suffix (by rw [blank]; decide)

private theorem rejectAfterPrecheck {width : Nat} {t : WorkTape}
    (rejected : ∃ out, precheck.runFrom (checkFuel width) precheck.start t = some (false, out)) :
    ∃ out, checkedLexer.runFrom (checkedFuel width) checkedLexer.start t = some (false, out) := by
  obtain ⟨out, failed⟩ := rejected
  exact ⟨out, checkedLexer.runFrom_add (precheck.link_stop lexer checkedEntry failed rfl) (fuel width)⟩

private theorem rejectAfterWidth {width : Nat} {t : WorkTape}
    (passed : precheck.runFrom (checkFuel width) precheck.start t = some (true, t))
    (truncated : ∃ out, lexer.runFrom (fuel width) lexer.start t = some (false, out)) :
    ∃ out, checkedLexer.runFrom (checkedFuel width) checkedLexer.start t = some (false, out) := by
  obtain ⟨out, failed⟩ := truncated
  exact ⟨out, precheck.link_continue lexer checkedEntry passed rfl failed⟩

private theorem fitting_prefix (width : Nat) (rest : Word) (fits : width ≤ rest.length)
    (canonical : ∃ k, EncodedSuccessor.payload k = rest.take width) :
    ∃ value tail, List.replicate width true ++ false :: rest = encodeNat value ++ tail := by
  obtain ⟨value, payload⟩ := canonical
  have length : (EncodedSuccessor.payload value).length = width := by simp [payload, List.length_take, Nat.min_eq_left fits]
  refine ⟨value, rest.drop width, ?_⟩
  rw [EncodedSuccessor.encodeNat_eq, EncodedSuccessor.pack, length, payload]
  simp [List.append_assoc]

/-- Reject a binary word with no canonical numeral prefix, before a blank-headed tape frame. -/
theorem checkedLexer_reject_framed (input : Word) (left suffix : List Digit)
    (blank : (atRight [] suffix).head = 0)
    (bad : ¬ ∃ value tail, input = encodeNat value ++ tail) :
    ∃ out, checkedLexer.runFrom (checkedFuel input.length) checkedLexer.start
      (atRight (origin :: left) (digits input ++ suffix)) = some (false, out) := by
  have zero : bit false = dataZero := rfl
  have one : bit true = dataOne := rfl
  cases read : unary input with
  | none =>
    have all := unary_none_eq_replicate read
    have shape : digits input = List.replicate input.length dataOne := by
      simpa only [List.map_replicate, one] using congrArg digits all
    rw [shape]
    exact rejectAfterPrecheck (precheck_noDivider input.length left suffix blank)
  | some parsed =>
    obtain ⟨width, rest⟩ := parsed
    have shape := unary_eq_some read
    have reject : ∃ out, checkedLexer.runFrom (checkedFuel width) checkedLexer.start
        (atRight (origin :: left) (List.replicate width dataOne ++ dataZero :: (digits rest ++ suffix))) =
          some (false, out) := by
      cases width with
      | zero =>
        exact rejectAfterPrecheck ⟨_, rfl⟩
      | succ width =>
        cases width with
        | zero =>
          cases rest with
          | nil => exact rejectAfterWidth (precheck_widthOne left suffix) (lexer_truncated [] 0 left suffix blank)
          | cons b rest =>
            have canonical : ∃ k, EncodedSuccessor.payload k = (b :: rest).take 1 := by
              apply (EncodedSuccessor.exists_payload_iff _).mpr
              cases b
              · exact Or.inl rfl
              · exact Or.inr ⟨[], rfl⟩
            exact False.elim (bad (by rw [shape]; exact fitting_prefix 1 _ (by simp) canonical))
        | succ extra =>
          cases rest with
          | nil =>
            exact rejectAfterPrecheck (precheck_large_bad extra left suffix (by rw [blank]; decide))
          | cons b rest =>
            cases b with
            | false => exact rejectAfterPrecheck (precheck_large_bad extra left (dataZero :: (digits rest ++ suffix))
                (by change dataZero ≠ dataOne; decide))
            | true =>
              by_cases fits : extra + 2 ≤ (true :: rest).length
              · have canonical : ∃ k, EncodedSuccessor.payload k = (true :: rest).take (extra + 2) :=
                  (EncodedSuccessor.exists_payload_iff _).mpr (Or.inr ⟨rest.take (extra + 1), rfl⟩)
                exact False.elim (bad (by rw [shape]; exact fitting_prefix (extra + 2) _ fits canonical))
              · have missing : ∃ n, (true :: rest).length + (n + 1) = extra + 2 :=
                  ⟨extra + 2 - ((true :: rest).length + 1), by omega⟩
                obtain ⟨n, widthEq⟩ := missing
                have failed := lexer_truncated (true :: rest) n left suffix blank
                rw [widthEq] at failed
                exact rejectAfterWidth (precheck_large_ok extra left (digits rest ++ suffix)) failed
    obtain ⟨out, failed⟩ := reject
    have size : width ≤ input.length := by rw [shape]; simp
    obtain ⟨more, raised⟩ := Nat.exists_eq_add_of_le (checkedFuel_mono size)
    refine ⟨out, ?_⟩
    have tape : digits input ++ suffix = List.replicate width dataOne ++ dataZero :: (digits rest ++ suffix) := by
      rw [shape]
      simp [one, zero, List.append_assoc]
    rw [tape, raised]
    exact checkedLexer.runFrom_add failed more

/-- The checked scanner has a bounded exact outcome on every binary word. Its accepted
    result restores the numeral and puts the head at the first unconsumed cell. -/
theorem checkedLexer_total_framed (input : Word) (left suffix : List Digit)
    (blank : (atRight [] suffix).head = 0) :
    ∃ answer out, checkedLexer.runFrom (checkedFuel input.length) checkedLexer.start
      (atRight (origin :: left) (digits input ++ suffix)) = some (answer, out) ∧
      if answer then ∃ value tail, input = encodeNat value ++ tail ∧
        out = atRight (digits (encodeNat value).reverse ++ origin :: left) (digits tail ++ suffix)
      else ¬ ∃ value tail, input = encodeNat value ++ tail := by
  by_cases canonical : ∃ value tail, input = encodeNat value ++ tail
  · obtain ⟨value, tail, shape⟩ := canonical
    have plain : (atRight [] (digits tail ++ suffix)).head ≠ mark false ∧
        (atRight [] (digits tail ++ suffix)).head ≠ mark true := by
      cases tail with
      | nil => change (atRight [] suffix).head ≠ mark false ∧ (atRight [] suffix).head ≠ mark true; rw [blank]; decide
      | cons b rest => change bit b ≠ mark false ∧ bit b ≠ mark true; cases b <;> decide
    have size : (EncodedSuccessor.payload value).length ≤ input.length := by
      simp only [shape, EncodedSuccessor.encodeNat_eq, EncodedSuccessor.pack, List.length_append,
        List.length_replicate, List.length_cons, List.length_nil]
      omega
    obtain ⟨more, raised⟩ := Nat.exists_eq_add_of_le (checkedFuel_mono size)
    refine ⟨true, _, ?_, value, tail, shape, rfl⟩
    rw [raised, shape]
    simp only [digits, List.map_append, List.append_assoc]
    exact checkedLexer.runFrom_add (checkedLexer_run_tail value left _ plain) more
  · obtain ⟨out, rejected⟩ := checkedLexer_reject_framed input left suffix blank canonical
    exact ⟨false, out, rejected, canonical⟩

end FO2PO.Decoding.NumeralBoundary
