import FO2PO.GuardedMachineSubroutine
import FO2PO.TableauRegisterTape

/-! Read an input cell from an index register on the bounded tape. The
controller consumes one input bit and decrements the index per iteration.
It returns the blank case immediately if it reaches the input delimiter. -/
namespace FO2PO.Guarded.Alternation.InputLookup

open FO2PO.Statements (AlphabetTape Cell Machine Symbol Word)
open FO2PO.Statements.TableauRegisterTape
open Subroutine

private def zeroState (q : Fin 6) : Fin 30 := q.castAdd (8 + 6 + 8 + 2)
private def consumeState (q : Fin 8) : Fin 30 := (q.castAdd (6 + 8 + 2)).natAdd 6
private def decrementState (q : Fin 6) : Fin 30 := ((q.castAdd (8 + 2)).natAdd 8).natAdd 6
private def readState (q : Fin 8) : Fin 30 := (((q.castAdd 2).natAdd 6).natAdd 8).natAdd 6
private def resultState (b : Bool) : Fin 30 :=
  (((((if b then 1 else 0 : Fin 2).natAdd 8).natAdd 6).natAdd 8).natAdd 6)

private def consumeMachine := inputReadMachine true Option.isSome
private def readMachine (test : Option Bool → Bool) := inputReadMachine false test

private def afterZero (b : Bool) : Fin 30 :=
  if b then readState (0 : Fin 8) else consumeState consumeMachine.start

private def afterConsume (test : Option Bool → Bool) (b : Bool) : Fin 30 :=
  if b then decrementState (machine false).start else resultState (test none)

def program (test : Option Bool → Bool) : Program 30 5 where
  kind q := if q.val < 28 then .existential else if q.val = 28 then .reject else .accept
  transition q a _ := Fin.addCases
    (fun (s : Fin 6) => command zeroMachine zeroState afterZero s a)
    (Fin.addCases (fun (s : Fin 8) => command consumeMachine consumeState (afterConsume test) s a)
      (Fin.addCases (fun (s : Fin 6) => command (machine false) decrementState (fun _ => zeroState zeroMachine.start) s a)
        (Fin.addCases (fun (s : Fin 8) => command (readMachine test) readState resultState s a)
          (fun (_ : Fin 2) => ⟨a, q, .stay⟩)))) q
  start := zeroState zeroMachine.start
  blank := 0
  inputSymbol b := if b then 2 else 1

private theorem start_eq (test : Option Bool → Bool) : (program test).start = zeroState zeroMachine.start := rfl

private def zeroInstalled (test : Option Bool → Bool) : Installed zeroMachine (program test) where
  entry := zeroState
  leave := afterZero
  kind q := by
    change Fin 6 at q
    have bound : q.val < 6 := q.isLt
    simp only [program, zeroState, Fin.val_castAdd, ite_eq_left (by omega : q.val < 28)]
  transition q a b := by
    change Fin 6 at q
    simp only [program, zeroState, Fin.addCases_left]

private def consumeInstalled (test : Option Bool → Bool) : Installed consumeMachine (program test) where
  entry := consumeState
  leave := afterConsume test
  kind q := by
    change Fin 8 at q
    have bound : q.val < 8 := q.isLt
    simp only [program, consumeState, Fin.val_castAdd, Fin.val_natAdd, ite_eq_left (by omega : 6 + q.val < 28)]
  transition q a b := by
    change Fin 8 at q
    simp only [program, consumeState, Fin.addCases_left, Fin.addCases_right]

private def decrementInstalled (test : Option Bool → Bool) : Installed (machine false) (program test) where
  entry := decrementState
  leave _ := zeroState zeroMachine.start
  kind q := by
    change Fin 6 at q
    have bound : q.val < 6 := q.isLt
    simp only [program, decrementState, Fin.val_castAdd, Fin.val_natAdd,
      ite_eq_left (by omega : 6 + (8 + q.val) < 28)]
  transition q a b := by
    change Fin 6 at q
    simp only [program, decrementState, Fin.addCases_left, Fin.addCases_right]

private def readInstalled (test : Option Bool → Bool) : Installed (readMachine test) (program test) where
  entry := readState
  leave := resultState
  kind q := by
    change Fin 8 at q
    have bound : q.val < 8 := q.isLt
    simp only [program, readState, Fin.val_castAdd, Fin.val_natAdd,
      ite_eq_left (by omega : 6 + (8 + (6 + q.val)) < 28)]
  transition q a b := by
    change Fin 8 at q
    simp only [program, readState, Fin.addCases_left, Fin.addCases_right]

def tape (left : List (Cell 4)) (register : Word) (used : Nat) (todo : Word) (right : List (Cell 4)) :
    AlphabetTape 4 :=
  layout left register (inputTail used todo right)

theorem span_layout (left : List (Cell 4)) (register : Word) (right : List (Cell 4)) :
    span (layout left register right) = left.length + register.length + right.length + 2 := by
  rw [span_eq, layout_size]

theorem span_tape (left : List (Cell 4)) (register : Word) (used : Nat) (todo : Word) (right : List (Cell 4)) :
    span (tape left register used todo right) =
      left.length + register.length + used + todo.length + right.length + 3 := by
  simp only [tape, span_layout, inputTail_length]
  omega

def budget (registerSize used inputSize : Nat) : Nat :=
  (inputSize + 1) * (6 * registerSize + 2 * (used + inputSize) + 11)

theorem lookup_segment (test : Option Bool → Bool) (left right : List (Cell 4)) (register : Word)
    (used : Nat) (todo : Word) (fit : span (tape left register used todo right) = 2 ^ width) :
    ∃ count ≤ budget register.length used todo.length,
      ∃ (out : AlphabetTape 4) (fitOut : span out = 2 ^ width),
        Segment (program test) count (config (tape left register used todo right) fit (program test).start)
          (config out fitOut (resultState (test todo[value register]?))) := by
  induction todo generalizing used register with
  | nil =>
    obtain ⟨cz, hz, zero⟩ := run_segment zeroMachine (zeroInstalled test) fit fit
      (run_zero register left (inputTail used [] right))
    by_cases empty : value register = 0
    · simp only [zeroInstalled, afterZero, empty, decide_true, ↓reduceIte] at zero
      have readRun := run_inputRead false test register used [] left right
      obtain ⟨cr, hr, read⟩ := run_segment (readMachine test) (readInstalled test) fit fit readRun
      refine ⟨cz + cr, ?_, _, fit, ?_⟩
      · simp only [budget, List.length_nil, Nat.add_zero]
        omega
      · simpa [readInstalled, start_eq] using zero.trans read
    · simp only [zeroInstalled, afterZero, empty, decide_false, Bool.false_eq_true, ↓reduceIte] at zero
      have consumeRun := run_inputRead true Option.isSome register used [] left right
      obtain ⟨cc, hc, consume⟩ := run_segment consumeMachine (consumeInstalled test) fit fit consumeRun
      refine ⟨cz + cc, ?_, _, fit, ?_⟩
      · simp only [budget, List.length_nil, Nat.add_zero]
        omega
      · simpa [consumeInstalled, afterConsume, start_eq] using zero.trans consume
  | cons b todo ih =>
    obtain ⟨cz, hz, zero⟩ := run_segment zeroMachine (zeroInstalled test) fit fit
      (run_zero register left (inputTail used (b :: todo) right))
    by_cases empty : value register = 0
    · simp only [zeroInstalled, afterZero, empty, decide_true, ↓reduceIte] at zero
      have readRun := run_inputRead false test register used (b :: todo) left right
      obtain ⟨cr, hr, read⟩ := run_segment (readMachine test) (readInstalled test) fit fit readRun
      refine ⟨cz + cr, ?_, _, fit, ?_⟩
      · unfold budget
        have lower := Nat.le_mul_of_pos_left (6 * register.length + 2 * (used + (b :: todo).length) + 11)
          (show 0 < (b :: todo).length + 1 by omega)
        omega
      · simpa [empty, readInstalled, start_eq] using zero.trans read
    · simp only [zeroInstalled, afterZero, empty, decide_false, Bool.false_eq_true, ↓reduceIte] at zero
      have fitConsume : span (tape left register (used + 1) todo right) = 2 ^ width := by
        rw [span_tape] at fit ⊢
        simp only [List.length_cons] at fit
        omega
      have consumeRun := run_inputRead true Option.isSome register used (b :: todo) left right
      obtain ⟨cc, hc, consume⟩ := run_segment consumeMachine (consumeInstalled test) fit fitConsume consumeRun
      let reg := (adjust false true register).2
      have regLength : reg.length = register.length := adjust_length false true register
      have fitReg : span (tape left reg (used + 1) todo right) = 2 ^ width := by
        simpa only [span_tape, regLength] using fitConsume
      have dec := decrement register (Nat.zero_lt_of_ne_zero empty)
      have decRun := run false register left (inputTail (used + 1) todo right)
      rw [dec.1] at decRun
      obtain ⟨cd, hd, decreased⟩ := run_segment (machine false) (decrementInstalled test) fitConsume fitReg decRun
      obtain ⟨rest, bound, out, fitOut, next⟩ := ih reg (used + 1) fitReg
      refine ⟨cz + cc + cd + rest, ?_, out, fitOut, ?_⟩
      · have count := List.length_cons (a := b) (as := todo)
        have total : used + (b :: todo).length = used + 1 + todo.length := by simp; omega
        unfold budget at bound ⊢
        rw [regLength] at bound
        rw [total, count, Nat.succ_mul]
        omega
      · have index : (b :: todo)[value register]? = todo[value reg]? := by
          rw [dec.2]
          cases h : value register with
          | zero => exact (empty h).elim
          | succ n => simp
        rw [index]
        exact ((zero.trans consume).trans decreased).trans next

private theorem result_kind (test : Option Bool → Bool) (b : Bool) :
    (program test).kind (resultState b) = if b then .accept else .reject := by
  cases b <;> rfl

theorem lookup_terminal_segment (test : Option Bool → Bool) (left right : List (Cell 4)) (register : Word)
    (used : Nat) (todo : Word) (fit : span (tape left register used todo right) = 2 ^ width) :
    ∃ count ≤ budget register.length used todo.length, ∃ dest : Config width 30 5,
      Segment (program test) count (config (tape left register used todo right) fit (program test).start) dest ∧
        (program test).kind dest.state = if test todo[value register]? then .accept else .reject := by
  obtain ⟨count, bound, out, fitOut, segment⟩ := lookup_segment test left right register used todo fit
  exact ⟨count, bound, _, segment, result_kind test (test todo[value register]?)⟩

private theorem result_accepts (test : Option Bool → Bool) (b : Bool)
    (t : AlphabetTape 4) (fit : span t = 2 ^ width) :
    Accepts (program test) (config t fit (resultState b)) ↔ b = true := by
  cases b with
  | false =>
    refine ⟨?_, fun impossible => nomatch impossible⟩
    intro accepted
    have halt : (program test).kind (config t fit (resultState false)).state = .reject := result_kind test false
    cases accepted with
    | accept k => rw [halt] at k; cases k
    | existential _ k _ _ => rw [halt] at k; cases k
    | universal k _ _ _ _ => rw [halt] at k; cases k
  | true => exact ⟨fun _ => rfl, fun _ => .accept (result_kind test true)⟩

theorem lookup_correct (test : Option Bool → Bool) (left right : List (Cell 4)) (register : Word)
    (used : Nat) (todo : Word) (fit : span (tape left register used todo right) = 2 ^ width) :
    let p := program test
    let initial := config (tape left register used todo right) fit p.start
    (Accepts p initial ↔ test todo[value register]? = true) ∧
      ∀ steps c, ReachableIn p initial steps c → steps ≤ budget register.length used todo.length := by
  obtain ⟨count, bound, out, fitOut, segment⟩ := lookup_segment test left right register used todo fit
  refine ⟨segment.accepts_iff.trans (result_accepts test _ out fitOut), fun _ _ path => ?_⟩
  have final := result_kind test (test todo[value register]?)
  have terminal : (program test).kind (config out fitOut (resultState (test todo[value register]?))).state =
      .accept ∨ (program test).kind (config out fitOut (resultState (test todo[value register]?))).state = .reject := by
    change (program test).kind (resultState (test todo[value register]?)) = .accept ∨
      (program test).kind (resultState (test todo[value register]?)) = .reject
    rw [final]
    cases test todo[value register]? <;> decide
  exact Nat.le_trans (segment.bounds_paths terminal path) bound

theorem index_segment {P : Program states 5} (installedIndex : Installed inputIndexMachine P)
    (exponent : Nat) (address : Word) (addressWidth : address.length = exponent + 3)
    (left right : List (Cell 4)) (input : Word)
    (fit : span (tape left address 0 input right) = 2 ^ width) :
    let index := address.take exponent ++ [false, false, false]
    ∃ (fitIndex : span (tape left index 0 input right) = 2 ^ width) (steps : Nat),
      steps ≤ 2 * address.length + 3 ∧
      Segment P steps (config (tape left address 0 input right) fit (installedIndex.entry inputIndexMachine.start))
        (config (tape left index 0 input right) fitIndex (installedIndex.leave (decide (value (address.drop exponent) = 2)))) := by
  let index := address.take exponent ++ [false, false, false]
  have sameWidth : index.length = address.length := by
    simp only [index, List.length_append, List.length_take, addressWidth, List.length_cons, List.length_nil]
    rw [Nat.min_eq_left (by omega)]
  have fitIndex : span (tape left index 0 input right) = 2 ^ width := by
    simpa only [span_tape, sameWidth] using fit
  obtain ⟨steps, bound, segment⟩ := run_segment inputIndexMachine installedIndex fit fitIndex
    (run_inputIndex exponent address addressWidth left (inputTail 0 input right))
  exact ⟨fitIndex, steps, bound, segment⟩

def cellTest (M : Machine) (wanted : Statements.AlternatingTableau.Cell M.states) (atOrigin : Bool)
    (bit : Option Bool) : Bool :=
  decide (wanted =
    ⟨bit.elim .blank Symbol.ofBit, if atOrigin then some (.running M.start) else none⟩)

/-- On the input block, lookup on the masked index checks the requested
initial cell. The caller supplies the result of testing that index for zero
to select whether to include the initial head state. -/
theorem initial_cell_in_block (M : Machine) (wanted : Statements.AlternatingTableau.Cell M.states)
    (left right : List (Cell 4)) (exponent : Nat) (input address : Word)
    (addressWidth : address.length = exponent + 3) (inputFits : input.length ≤ 2 ^ exponent)
    (inBlock : value (address.drop exponent) = 2) (atOrigin : Bool)
    (originTest : atOrigin = decide (value (address.take exponent) = 0))
    (fit : span (tape left (address.take exponent ++ [false, false, false]) 0 input right) = 2 ^ width) :
    let index := address.take exponent ++ [false, false, false]
    let p := program (cellTest M wanted atOrigin)
    let initial := config (tape left index 0 input right) fit p.start
    (Accepts p initial ↔ wanted = (Statements.AlternatingTableau.initial M input).observe
        (Statements.AlternatingTableau.Binary.position (2 ^ exponent) (value address))) ∧
      ∀ steps c, ReachableIn p initial steps c → steps ≤ budget index.length 0 input.length := by
  have check := lookup_correct (cellTest M wanted atOrigin) left right
    (address.take exponent ++ [false, false, false]) 0 input fit
  have cell := read_initial M input address exponent (by omega) inputFits
  simp only [inBlock, ↓reduceIte] at cell
  refine ⟨check.1.trans ?_, check.2⟩
  rw [cell, inputIndex_value]
  simp only [cellTest, originTest, decide_eq_true_eq]

end FO2PO.Guarded.Alternation.InputLookup
