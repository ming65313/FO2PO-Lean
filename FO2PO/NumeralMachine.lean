import FO2PO.Decoding

/-! In-place successor for the self-delimiting numerals in `Statements.encodeNat`. -/
namespace FO2PO.Decoding.EncodedSuccessor

open Statements

private inductive Phase where
  | scan | flip | check (seenZero : Bool) | toSeparator | insert | padTwo | padOne | rewind | done
  deriving DecidableEq

private def program : Program Phase where
  start := .scan
  command
    | .scan, .blank => .step .flip .blank .left
    | .scan, a => .step .scan a .right
    | .flip, .one => .step .flip .zero .left
    | .flip, .zero => .step (.check false) .one .left
    | .flip, .blank => .halt false
    | .check seen, .blank => .step (if seen then .done else .toSeparator) .blank .right
    | .check _, .zero => .step (.check true) .zero .left
    | .check seen, .one => .step (.check seen) .one .left
    | .toSeparator, .one => .step .toSeparator .one .right
    | .toSeparator, .zero => .step .insert .zero .right
    | .toSeparator, .blank => .halt false
    | .insert, .zero => .step .padTwo .one .right
    | .insert, .blank => .step .padOne .one .right
    | .insert, .one => .halt false
    | .padTwo, .blank => .step .padOne .zero .right
    | .padTwo, a => .step .padTwo a .right
    | .padOne, _ => .step .rewind .zero .left
    | .rewind, .blank => .step .done .blank .right
    | .rewind, a => .step .rewind a .left
    | .done, _ => .halt true

private def states : List Phase :=
  [.scan, .flip, .check false, .check true, .toSeparator, .insert, .padTwo, .padOne, .rewind, .done]

private theorem mem_states (q : Phase) : q ∈ states := by
  cases q with
  | check flag => cases flag <;> decide
  | _ => decide

private def control : program.Control where
  states := states
  start_mem := mem_states _
  closed := fun {_ _ q' _ _} _ _ => mem_states q'

/-- Increment the index field as a whole, including the unary width header. -/
def numeralMachine : Machine := control.compile

private abbrev bits (w : Word) : List Symbol := w.map Symbol.ofBit

private theorem withBudget {steps bound : Nat} {q r : Phase} {s t : Tape}
    (trace : program.Steps steps q s r t) (cost : steps ≤ bound) :
    ∃ k, k ≤ bound ∧ program.Steps k q s r t := ⟨steps, cost, trace⟩

private theorem flipLeft (count : Nat) (left right : List Symbol) :
    program.Steps count .flip (Tape.pointLeft (List.replicate count .one ++ left) right)
      .flip (Tape.pointLeft left (List.replicate count .zero ++ right)) := by
  induction count generalizing right with
  | zero => exact .refl _ _
  | succ count ih =>
    have zeros : List.replicate (count + 1) Symbol.zero = List.replicate count .zero ++ [.zero] :=
      List.replicate_succ'
    rw [zeros, List.append_assoc]
    exact Program.Steps.step (P := program)
      (t := Tape.pointLeft (.one :: (List.replicate count .one ++ left)) right)
      (show program.command .flip .one = .step .flip .zero .left from rfl)
      (ih (.zero :: right))

private def hasZero (w : Word) : Bool := w.any (!·)

private theorem checkLeft (w : Word) (seen : Bool) (left right : List Symbol) :
    program.Steps w.length (.check seen) (Tape.pointLeft (bits w ++ left) right)
      (.check (hasZero w || seen)) (Tape.pointLeft left (bits w.reverse ++ right)) := by
  induction w generalizing seen right with
  | nil => exact .refl _ _
  | cons b w ih =>
    have command : program.command (.check seen) (Symbol.ofBit b) =
        .step (.check (!b || seen)) (Symbol.ofBit b) .left := by cases b <;> rfl
    have trace := Program.Steps.step (P := program)
      (t := Tape.pointLeft (Symbol.ofBit b :: (bits w ++ left)) right) command
      (ih (!b || seen) (Symbol.ofBit b :: right))
    simpa [hasZero, List.reverse_cons, List.map_append, List.append_assoc, Bool.or_comm,
      Bool.or_left_comm, Bool.or_assoc] using trace

private def beforeTurn (front : Word) (count : Nat) : Word := front ++ false :: List.replicate count true
private def afterTurn (front : Word) (count : Nat) : Word := front ++ true :: List.replicate count false

private theorem turn (front : Word) (count : Nat) :
    program.Steps ((beforeTurn front count).length + 2 + count + front.length) .scan
      (Tape.input (beforeTurn front count)) (.check (hasZero front))
      (Tape.pointLeft [] (bits (afterTurn front count) ++ [.blank])) := by
  let left := .zero :: bits front.reverse
  let rs : List Symbol := List.replicate count .zero ++ [.blank]
  have scan : program.Steps (beforeTurn front count).length .scan (Tape.input (beforeTurn front count))
      .scan (Tape.pointRight (List.replicate count .one ++ left) []) := by
    simpa [Tape.input_eq_pointRight, beforeTurn, left, List.reverse_append, List.reverse_cons,
      List.map_append, List.map_replicate, Symbol.ofBit, List.append_assoc] using
        Program.sweepRight (P := program) (q := .scan) (by intro b; cases b <;> rfl) (beforeTurn front count) [] []
  have start : program.Steps 1 .scan (Tape.pointRight (List.replicate count .one ++ left) [])
      .flip (Tape.pointLeft (List.replicate count .one ++ left) [.blank]) := .one (a := .blank) (d := .left) rfl
  have flip := flipLeft count left [.blank]
  have zero : program.Steps 1 .flip (Tape.pointLeft left rs) (.check false)
      (Tape.pointLeft (bits front.reverse) (.one :: rs)) := .one (a := .one) (d := .left) rfl
  have check : program.Steps front.length (.check false) (Tape.pointLeft (bits front.reverse) (.one :: rs))
      (.check (hasZero front)) (Tape.pointLeft [] (bits (afterTurn front count) ++ [.blank])) := by
    have reverse : hasZero front.reverse = hasZero front := by simp [hasZero, List.any_reverse]
    simpa [afterTurn, reverse, Symbol.ofBit, rs, List.map_append, List.map_replicate, List.append_assoc] using
      checkLeft front.reverse false [] (.one :: rs)
  have trace := scan.trans (start.trans (flip.trans (zero.trans check)))
  have cost : (beforeTurn front count).length + 2 + count + front.length =
      (beforeTurn front count).length + (1 + (count + (1 + front.length))) := by omega
  exact cost.symm ▸ trace

private theorem leaveLeft (w : Word) (padding : Nat) (seen : Bool) :
    program.Steps (1 + 0) (.check seen) (Tape.pointLeft [] (bits w ++ List.replicate padding .blank))
      (if seen then .done else .toSeparator) (Tape.input w) := by
  have one : program.Steps 1 (.check seen) (Tape.pointLeft [] (bits w ++ List.replicate padding .blank))
      (if seen then .done else .toSeparator)
      (Tape.pointRight [.blank] (bits w ++ List.replicate padding .blank)) := .one (a := .blank) (d := .right) rfl
  exact one.trans (.represent (Tape.pointRight_blanks w 1 padding))

private theorem rewind (left right : Word) :
    program.Steps (left.length + (1 + 0)) .rewind (Tape.pointLeft (bits left.reverse) (bits right))
      .done (Tape.input (left ++ right)) := by
  have sweep : program.Steps left.length .rewind (Tape.pointLeft (bits left.reverse) (bits right))
      .rewind (Tape.pointLeft [] (bits (left ++ right))) := by
    simpa [List.map_append] using Program.sweepLeft (P := program) (q := .rewind)
      (by intro b; cases b <;> rfl) left.reverse [] (bits right)
  have step : program.Steps 1 .rewind (Tape.pointLeft [] (bits (left ++ right)))
      .done (Tape.pointRight [.blank] (bits (left ++ right))) := .one (a := .blank) (d := .right) rfl
  exact sweep.trans (step.trans (.represent (by simpa using Tape.pointRight_blanks (left ++ right) 1 0)))

private theorem padOne (front : Word) :
    program.Steps (1 + (front.length + (1 + 0))) .padOne (Tape.pointRight (bits front.reverse) [])
      .done (Tape.input (front ++ [false])) := by
  have step : program.Steps 1 .padOne (Tape.pointRight (bits front.reverse) [])
      .rewind (Tape.pointLeft (bits front.reverse) [.zero]) := .one (a := .zero) (d := .left) rfl
  exact step.trans (rewind front [false])

private theorem padTwo (front : Word) :
    program.Steps (1 + (1 + ((front ++ [false]).length + (1 + 0)))) .padTwo
      (Tape.pointRight (bits front.reverse) []) .done (Tape.input (front ++ [false, false])) := by
  have step : program.Steps 1 .padTwo (Tape.pointRight (bits front.reverse) [])
      .padOne (Tape.pointRight (.zero :: bits front.reverse) []) := .one (a := .zero) (d := .right) rfl
  have rest : program.Steps (1 + ((front ++ [false]).length + (1 + 0))) .padOne
      (Tape.pointRight (.zero :: bits front.reverse) []) .done (Tape.input (front ++ [false, false])) := by
    simpa [List.reverse_append, Symbol.ofBit, List.append_assoc] using padOne (front ++ [false])
  exact step.trans rest

private theorem sweepOnes (count : Nat) (left right : List Symbol) :
    program.Steps count .toSeparator (Tape.pointRight left (List.replicate count .one ++ right))
      .toSeparator (Tape.pointRight (List.replicate count .one ++ left) right) := by
  induction count generalizing left with
  | zero => exact .refl _ _
  | succ count ih =>
    have ones : List.replicate count Symbol.one ++ .one :: left = List.replicate (count + 1) .one ++ left := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    have trace : program.Steps (count + 1) .toSeparator
        (Tape.pointRight left (List.replicate (count + 1) .one ++ right))
        .toSeparator (Tape.pointRight (List.replicate count .one ++ .one :: left) right) :=
      Program.Steps.step (P := program)
      (t := Tape.pointRight left (.one :: (List.replicate count .one ++ right)))
      (show program.command .toSeparator .one = .step .toSeparator .one .right from rfl)
      (ih (.one :: left))
    exact congrArg (fun ls => program.Steps (count + 1) .toSeparator
      (Tape.pointRight left (List.replicate (count + 1) .one ++ right))
      .toSeparator (Tape.pointRight ls right)) ones ▸ trace

private theorem grow (width count : Nat) (nonempty : 0 < count) :
    ∃ steps, steps ≤ 2 * width + 2 * count + 8 ∧
      program.Steps steps .toSeparator (Tape.input (List.replicate width true ++ List.replicate count false))
        .done (Tape.input (List.replicate width true ++ false :: true :: List.replicate count false)) := by
  let leading := List.replicate width true
  cases count with
  | zero => omega
  | succ count =>
    have sweep : program.Steps width .toSeparator (Tape.input (leading ++ List.replicate (count + 1) false))
        .toSeparator (Tape.pointRight (bits leading.reverse) (List.replicate (count + 1) .zero)) := by
      simpa [Tape.input_eq_pointRight, leading, List.map_replicate, Symbol.ofBit] using
        sweepOnes width [] (List.replicate (count + 1) .zero)
    have skip : program.Steps 1 .toSeparator (Tape.pointRight (bits leading.reverse) (List.replicate (count + 1) .zero))
        .insert (Tape.pointRight (.zero :: bits leading.reverse) (List.replicate count .zero)) := by
      rw [List.replicate_succ]
      exact .one (a := .zero) (d := .right) rfl
    cases count with
    | zero =>
      have put : program.Steps 1 .insert (Tape.pointRight (.zero :: bits leading.reverse) [])
          .padOne (Tape.pointRight (.one :: .zero :: bits leading.reverse) []) := .one (a := .one) (d := .right) rfl
      have tail := padOne (leading ++ [false, true])
      have point : bits (leading ++ [false, true]).reverse = .one :: .zero :: bits leading.reverse := by
        simp [List.reverse_append, Symbol.ofBit]
      rw [point] at tail
      have trace := sweep.trans (skip.trans (put.trans tail))
      refine withBudget (by simpa [List.append_assoc] using trace) ?_
      simp [leading]
      omega
    | succ tail =>
      let mid := leading ++ [false, true]
      let fill := List.replicate tail false
      have put : program.Steps 1 .insert
          (Tape.pointRight (.zero :: bits leading.reverse) (List.replicate (tail + 1) .zero))
          .padTwo (Tape.pointRight (bits mid.reverse) (bits fill)) := by
        simp [mid, fill, List.reverse_append, Symbol.ofBit, List.replicate_succ]
        exact .one (a := .one) (d := .right) rfl
      have scan : program.Steps tail .padTwo (Tape.pointRight (bits mid.reverse) (bits fill))
          .padTwo (Tape.pointRight (bits (mid ++ fill).reverse) []) := by
        simpa [mid, fill, List.reverse_append, List.map_append] using
          Program.sweepRight (P := program) (q := .padTwo) (by intro b; cases b <;> rfl) fill (bits mid.reverse) []
      have trace := sweep.trans (skip.trans (put.trans (scan.trans (padTwo (mid ++ fill)))))
      refine withBudget (by simpa [mid, fill, List.append_assoc, List.replicate_succ'] using trace) ?_
      simp [leading]
      omega

private theorem splitTrailing (w : Word) :
    (∃ front count, w = beforeTurn front count) ∨ (∃ count, w = List.replicate count true) := by
  induction w with
  | nil => exact Or.inr ⟨0, rfl⟩
  | cons b w ih =>
    rcases ih with ⟨front, count, rfl⟩ | ⟨count, rfl⟩
    · exact Or.inl ⟨b :: front, count, rfl⟩
    · cases b
      · exact Or.inl ⟨[], count, rfl⟩
      · exact Or.inr ⟨count + 1, rfl⟩

private theorem runSteps (k : Nat) :
    ∃ steps, steps ≤ 5 * (encodeNat k).length + 17 ∧
      program.Steps steps .scan (Tape.input (encodeNat k)) .done (Tape.input (encodeNat (k + 1))) := by
  rcases splitTrailing (payload k) with ⟨front, count, shape⟩ | ⟨count, shape⟩
  · let initial := List.replicate (payload k).length true ++ false :: front
    have has : hasZero initial = true := by simp [initial, hasZero]
    have before : encodeNat k = beforeTurn initial count := by
      simp [encodeNat_eq, pack, beforeTurn, initial, List.append_assoc, shape]
    have turned := turn initial count
    rw [has] at turned
    have trace := turned.trans (leaveLeft (afterTurn initial count) 1 true)
    have after : encodeNat (k + 1) = afterTurn initial count := by
      simp only [encodeNat_eq, pack, payload_succ_of_zero shape, afterTurn, initial, List.append_assoc,
        List.cons_append, List.nil_append]
      have len : (front ++ true :: List.replicate count false).length = (payload k).length := by
        rw [shape]; simp [beforeTurn]
      rw [len]
    refine withBudget (by simpa only [before, after, ite_true] using trace) ?_
    rw [before]
    simp [beforeTurn]
    omega
  · let initial := List.replicate count true
    have countEq : (payload k).length = count := by rw [shape]; simp
    have positive : 0 < count := by rw [← countEq, payload_length]; omega
    have has : hasZero initial = false := by simp [initial, hasZero]
    have before : encodeNat k = beforeTurn initial count := by
      simp [encodeNat_eq, pack, shape, beforeTurn, initial]
    have middle : afterTurn initial count = List.replicate (count + 1) true ++ List.replicate count false := by
      simp [afterTurn, initial, List.replicate_succ', List.append_assoc]
    have turned := turn initial count
    rw [has] at turned
    have trace := turned.trans (leaveLeft (afterTurn initial count) 1 false)
    obtain ⟨steps, budget, rest⟩ := grow (count + 1) count positive
    rw [← middle] at rest
    have after : encodeNat (k + 1) = List.replicate (count + 1) true ++ false :: true :: List.replicate count false := by
      simp [encodeNat_eq, pack, payload_succ_of_ones shape]
    refine withBudget (by simpa only [before, after] using trace.trans rest) ?_
    rw [before]
    simp [beforeTurn, initial]
    omega

theorem numeralMachine_run (k : Nat) :
    ∃ out, numeralMachine.run (5 * (encodeNat k).length + 18) (encodeNat k) = some (true, out) ∧
      out.SameContents (Tape.input (encodeNat (k + 1))) := by
  obtain ⟨steps, budget, trace⟩ := runSteps k
  obtain ⟨out, ran, contents⟩ := control.run_steps trace (show program.command .done _ = .halt true from rfl)
  exact ⟨out, numeralMachine.run_mono (by omega) ran, contents.symm⟩

end FO2PO.Decoding.EncodedSuccessor

namespace FO2PO.Decoding.GuardedWord

open Statements EncodedSuccessor

private def varBit : Var → Bool
  | .x => false
  | .y => true

/-- Serialize a translated unary atom from its isolated encoded predicate index.
The variable selects one of the two finite control programs. -/
def atomMachine (v : Var) : Machine :=
  (numeralMachine.seq (Machine.prependWord (encodeNat 3))).seq (Machine.appendBit (varBit v))

theorem atomMachine_run (p : Fin n) (v : Var) :
    ∃ out, (atomMachine v).run (7 * (encodeNat p.val).length + 52) (encodeNat p.val) = some (true, out) ∧
      out.SameContents (Tape.input (encodeFormula (Guarded.translate (.atom p v)))) := by
  obtain ⟨shifted, shiftRun, shiftOutput⟩ := numeralMachine_run p.val
  obtain ⟨tagged, tagRun, tagOutput⟩ := Machine.prependWord_run (encodeNat 3) (encodeNat (p.val + 1))
  obtain ⟨mid, first, firstOutput⟩ := numeralMachine.seq_run_on_word _ shiftRun shiftOutput tagRun
  let marked := encodeNat 3 ++ encodeNat (p.val + 1)
  obtain ⟨final, appendRun, appendOutput⟩ := Machine.appendBit_run (varBit v) marked
  obtain ⟨actual, run, output⟩ := (numeralMachine.seq (Machine.prependWord (encodeNat 3))).seq_run_on_word
    (Machine.appendBit (varBit v)) first (firstOutput.trans tagOutput) appendRun
  have tagLength : (encodeNat 3).length = 5 := by decide
  have indexLength := encodeNat_succ_length_le p.val
  have bound : (5 * (encodeNat p.val).length + 18 + ((encodeNat 3).length * 3 + 1)) +
      (2 * marked.length + 4) ≤ 7 * (encodeNat p.val).length + 52 := by
    simp only [marked, List.length_append, tagLength]
    omega
  refine ⟨actual, (atomMachine v).run_mono bound run, ?_⟩
  have format : marked ++ [varBit v] = encodeFormula (Guarded.translate (.atom p v)) := by
    rw [translated_atom_encoding]
    cases v <;> rfl
  exact output.trans (format ▸ appendOutput)

private inductive AtomPhase where
  | removeFirst | removeSecond | removeThird | scan | readVariable
  | rewind (bit : Bool) | done (bit : Bool)
  deriving DecidableEq

private def atomIndexProgram : Program AtomPhase where
  start := .removeFirst
  command
    | .removeFirst, _ => .step .removeSecond .blank .right
    | .removeSecond, _ => .step .removeThird .blank .right
    | .removeThird, _ => .step .scan .blank .right
    | .scan, .blank => .step .readVariable .blank .left
    | .scan, bit => .step .scan bit .right
    | .readVariable, .blank => .halt false
    | .readVariable, .zero => .step (.rewind false) .blank .left
    | .readVariable, .one => .step (.rewind true) .blank .left
    | .rewind v, .blank => .step (.done v) .blank .right
    | .rewind v, bit => .step (.rewind v) bit .left
    | .done v, _ => .halt v

private def atomIndexStates : List AtomPhase :=
  [.removeFirst, .removeSecond, .removeThird, .scan, .readVariable,
    .rewind false, .rewind true, .done false, .done true]

private theorem mem_atomIndexStates (q : AtomPhase) : q ∈ atomIndexStates := by
  cases q with
  | rewind b | done b => cases b <;> decide
  | _ => decide

private def atomIndexControl : atomIndexProgram.Control where
  states := atomIndexStates
  start_mem := mem_atomIndexStates _
  closed := fun {_ _ q' _ _} _ _ => mem_atomIndexStates q'

/-- Erase the source atom's tag and variable, remembering the latter in the stopping bit. -/
private def atomIndexMachine : Machine := atomIndexControl.compile

private theorem atomIndexMachine_run (p : Fin n) (v : Var) :
    ∃ out, atomIndexMachine.run (2 * (encodeNat p.val).length + 8) (encodeSyntax (.atom p v)) =
      some (varBit v, out) ∧ out.SameContents (Tape.input (encodeNat p.val)) := by
  let index := encodeNat p.val
  let bit := varBit v
  let bits := fun (xs : Word) => xs.map Symbol.ofBit
  let word := index ++ [bit]
  let left := List.replicate 3 Symbol.blank
  have format : Tape.input (encodeSyntax (.atom p v)) =
      Tape.pointRight [] (.one :: .zero :: .one :: bits word) := by
    have tag : encodeNat 1 = [true, false, true] := by decide
    have encodedVar : encodeVar v = [bit] := by cases v <;> rfl
    simp [Tape.input_eq_pointRight, encodeSyntax, tag, encodedVar, bits, word, index, Symbol.ofBit]
  have eraseFirst : atomIndexProgram.Steps 1 .removeFirst
      (Tape.pointRight [] (.one :: .zero :: .one :: bits word))
      .removeSecond (Tape.pointRight [.blank] (.zero :: .one :: bits word)) := .one (a := .blank) (d := .right) rfl
  have eraseSecond : atomIndexProgram.Steps 1 .removeSecond
      (Tape.pointRight [.blank] (.zero :: .one :: bits word)) .removeThird
      (Tape.pointRight [.blank, .blank] (.one :: bits word)) := .one (a := .blank) (d := .right) rfl
  have eraseThird : atomIndexProgram.Steps 1 .removeThird
      (Tape.pointRight [.blank, .blank] (.one :: bits word)) .scan (Tape.pointRight left (bits word)) :=
    .one (a := .blank) (d := .right) rfl
  have scan : atomIndexProgram.Steps (index.length + 1) .scan (Tape.pointRight left (bits word))
      .scan (Tape.pointRight (Symbol.ofBit bit :: (bits index.reverse ++ left)) []) := by
    simpa [word, bits, List.reverse_append, List.map_append] using
      Program.sweepRight (P := atomIndexProgram) (q := .scan) (by intro b; cases b <;> rfl) word left []
  have find : atomIndexProgram.Steps 1 .scan (Tape.pointRight (Symbol.ofBit bit :: (bits index.reverse ++ left)) [])
      .readVariable (Tape.pointLeft (Symbol.ofBit bit :: (bits index.reverse ++ left)) [.blank]) :=
    .one (a := .blank) (d := .left) rfl
  have read : atomIndexProgram.Steps 1 .readVariable
      (Tape.pointLeft (Symbol.ofBit bit :: (bits index.reverse ++ left)) [.blank])
      (.rewind bit) (Tape.pointLeft (bits index.reverse ++ left) [.blank, .blank]) := by
    apply Program.Steps.one (a := .blank) (d := .left)
    cases v <;> rfl
  have back : atomIndexProgram.Steps index.length (.rewind bit)
      (Tape.pointLeft (bits index.reverse ++ left) [.blank, .blank])
      (.rewind bit) (Tape.pointLeft left (bits index ++ [.blank, .blank])) := by
    simpa [bits] using Program.sweepLeft (P := atomIndexProgram) (q := .rewind bit)
      (by intro b; cases b <;> rfl) index.reverse left [.blank, .blank]
  have finish : atomIndexProgram.Steps 1 (.rewind bit) (Tape.pointLeft left (bits index ++ [.blank, .blank]))
      (.done bit) (Tape.pointRight left (bits index ++ [.blank, .blank])) := .one (a := .blank) (d := .right) rfl
  have ready : atomIndexProgram.Steps 0 (.done bit) (Tape.pointRight left (bits index ++ [.blank, .blank]))
      (.done bit) (Tape.input index) := .represent (Tape.pointRight_blanks index 3 2)
  have trace := eraseFirst.trans (eraseSecond.trans (eraseThird.trans
    (scan.trans (find.trans (read.trans (back.trans (finish.trans ready)))))))
  have executed : atomIndexProgram.Steps (2 * index.length + 7) atomIndexProgram.start
      (Tape.input (encodeSyntax (.atom p v))) (.done bit) (Tape.input index) := by
    rw [format]
    have count : 2 * index.length + 7 = 1 + (1 + (1 +
        (index.length + 1 + (1 + (1 + (index.length + (1 + 0))))))) := by omega
    exact count.symm ▸ trace
  obtain ⟨out, ran, contents⟩ := atomIndexControl.run_steps executed (show atomIndexProgram.command (.done bit) _ = .halt bit from rfl)
  exact ⟨out, by simpa [Nat.add_assoc, atomIndexMachine, index, bit] using ran, contents.symm⟩

/-- Translate an isolated source atom in its exact binary encoding. -/
def sourceAtomMachine : Machine :=
  (atomIndexMachine.seqWhen (atomMachine .y) id).seqWhen (atomMachine .x) (!·)

theorem sourceAtomMachine_run (p : Fin n) (v : Var) :
    ∃ out, sourceAtomMachine.run (9 * (encodeSyntax (.atom p v)).length + 60) (encodeSyntax (.atom p v)) =
      some (true, out) ∧ out.SameContents (Tape.input (encodeFormula (Guarded.translate (.atom p v)))) := by
  obtain ⟨index, extracted, indexOutput⟩ := atomIndexMachine_run p v
  obtain ⟨expected, translated, expectedOutput⟩ := atomMachine_run p v
  obtain ⟨out, runOnTape, output⟩ := (atomMachine v).runFrom_sameContents indexOutput.symm translated
  have bound : (2 * (encodeNat p.val).length + 8) + (7 * (encodeNat p.val).length + 52) ≤
      9 * (encodeSyntax (.atom p v)).length + 60 := by
    simp [encodeSyntax]; omega
  have run : sourceAtomMachine.run ((2 * (encodeNat p.val).length + 8) + (7 * (encodeNat p.val).length + 52))
      (encodeSyntax (.atom p v)) = some (true, out) := by
    cases v with
    | x =>
      have noCarry := atomIndexMachine.seqWhen_stop (atomMachine .y) id extracted (show id false = false from rfl)
      exact (atomIndexMachine.seqWhen (atomMachine .y) id).seqWhen_continue (atomMachine .x) (!·) noCarry rfl runOnTape
    | y =>
      have carry := atomIndexMachine.seqWhen_continue (atomMachine .y) id extracted (show id true = true from rfl) runOnTape
      exact (atomIndexMachine.seqWhen (atomMachine .y) id).seqWhen_stop (atomMachine .x) (!·) carry rfl
  exact ⟨out, sourceAtomMachine.run_mono bound run, output.symm.trans expectedOutput⟩

end FO2PO.Decoding.GuardedWord
