import FO2PO.AlphabetControl
import FO2PO.GuardedInitialCell
import FO2PO.TableauControl

/-! The tableau verifier uses one time register and one address register
on the same tape, followed by the input. Each boundary is marked, so a
deterministic scan can switch registers without altering either one. -/
namespace FO2PO.Guarded.Alternation.TableauFrame

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open Subroutine

structure Frame where
  left : List (Cell 4)
  time : Word
  address : Word
  input : Word
  right : List (Cell 4)

def Frame.atTime (f : Frame) : AlphabetTape 4 :=
  layout f.left f.time (3 :: (cells f.address ++ 4 :: inputTail 0 f.input f.right))

def Frame.atAddress (f : Frame) : AlphabetTape 4 :=
  InputLookup.tape (4 :: cells f.time.reverse ++ 3 :: f.left) f.address 0 f.input f.right

def Frame.size (f : Frame) : Nat :=
  f.left.length + f.time.length + f.address.length + f.input.length + f.right.length + 5

theorem Frame.time_span (f : Frame) : span f.atTime = f.size := by
  simp only [Frame.atTime, Frame.size, InputLookup.span_layout, List.length_cons, List.length_append,
    cells, List.length_map, inputTail_length, Nat.zero_add]
  omega

theorem Frame.address_span (f : Frame) : span f.atAddress = f.size := by
  simp only [Frame.atAddress, Frame.size, InputLookup.span_tape, List.length_cons, List.length_append,
    cells, List.length_map, List.length_reverse]
  omega

def toAddress : AlphabetMachine 4 where
  states := 3
  start := 0
  transition q a := match q.val with
    | 0 => if a = 4 then .step 1 a .right else .step 0 a .right
    | 1 => if a = 3 then .step 2 a .right else .halt false
    | _ => .halt true

theorem run_toAddress (f : Frame) :
    toAddress.runFrom (f.time.length + 3) toAddress.start f.atTime = some (true, f.atAddress) := by
  let backCells := cells f.time.reverse ++ 3 :: f.left
  let payload := cells f.address ++ 4 :: inputTail 0 f.input f.right
  have scan := toAddress.sweepRight toAddress.start id (cells f.time) (3 :: f.left)
    (4 :: 3 :: payload) (by
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      cases b <;> rfl)
  have forward : toAddress.Steps f.time.length toAddress.start f.atTime
      toAddress.start (AlphabetTape.pointRight backCells (4 :: 3 :: payload)) := by
    simpa only [backCells, payload, Frame.atTime, layout, cells, List.length_map,
      List.map_reverse, List.map_id_fun, id_eq] using scan
  have cross : toAddress.Steps 2 (0 : Fin 3) (AlphabetTape.pointRight backCells (4 :: 3 :: payload))
      (2 : Fin 3) f.atAddress := by
    have endTime : toAddress.transition (0 : Fin 3) 4 = .step (1 : Fin 3) 4 .right := rfl
    have startAddress : toAddress.transition (1 : Fin 3) 3 = .step (2 : Fin 3) 3 .right := rfl
    exact .step endTime (.step startAddress (.refl _ _))
  exact (forward.trans cross).runFrom
    (show toAddress.transition (2 : Fin 3) f.atAddress.head = .halt true from rfl) (by omega)

def toTime : AlphabetMachine 4 where
  states := 5
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => if a = 3 then .step 2 a .left else .halt false
    | 2 => if a = 4 then .step 3 a .left else .halt false
    | 3 => if a = 3 then .step 4 a .right else .step 3 a .left
    | _ => .halt true

theorem run_toTime (f : Frame) :
    toTime.runFrom (f.time.length + 5) toTime.start f.atAddress = some (true, f.atTime) := by
  let backCells := cells f.time.reverse ++ 3 :: f.left
  let payload := 4 :: 3 :: (cells f.address ++ 4 :: inputTail 0 f.input f.right)
  have cross : toTime.Steps 3 toTime.start f.atAddress
      (3 : Fin 5) (AlphabetTape.pointLeft backCells payload) := by
    have leaveAddress : toTime.transition toTime.start f.atAddress.head =
        .step (1 : Fin 5) f.atAddress.head .left := rfl
    have startAddress : toTime.transition (1 : Fin 5) 3 = .step (2 : Fin 5) 3 .left := rfl
    have endTime : toTime.transition (2 : Fin 5) 4 = .step (3 : Fin 5) 4 .left := rfl
    have moves := AlphabetMachine.Steps.step (M := toTime) leaveAddress
      (.step startAddress (.step endTime (.refl _ _)))
    cases h : cells f.address <;>
      simpa only [Frame.atAddress, InputLookup.tape, layout, h, backCells, payload, List.nil_append,
        List.cons_append, AlphabetTape.pointLeft, AlphabetTape.pointRight, AlphabetTape.move,
        AlphabetTape.readSide] using moves
  have back := toTime.sweepLeft (3 : Fin 5) id (cells f.time.reverse) (3 :: f.left) payload (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  have backward : toTime.Steps f.time.length (3 : Fin 5) (AlphabetTape.pointLeft backCells payload)
      (3 : Fin 5) (AlphabetTape.pointLeft (3 :: f.left) (cells f.time ++ payload)) := by
    simpa only [backCells, cells, List.length_map, List.length_reverse, List.map_id_fun, id_eq,
      List.map_reverse, List.reverse_reverse] using back
  have finish : toTime.Steps 1 (3 : Fin 5)
      (AlphabetTape.pointLeft (3 :: f.left) (cells f.time ++ payload)) (4 : Fin 5) f.atTime :=
    AlphabetMachine.Steps.one (M := toTime)
      (t := AlphabetTape.pointLeft (3 :: f.left) (cells f.time ++ payload))
      (show toTime.transition (3 : Fin 5) 3 = .step (4 : Fin 5) 3 .right from rfl)
  exact ((cross.trans backward).trans finish).runFrom
    (show toTime.transition (4 : Fin 5) f.atTime.head = .halt true from rfl) (by omega)

def Frame.decrementTime (f : Frame) : Frame :=
  { f with time := (adjust false true f.time).2 }

def Frame.adjustAddress (f : Frame) (increase : Bool) : Frame :=
  { f with address := (adjust increase true f.address).2 }

@[simp] theorem Frame.decrementTime_size (f : Frame) : f.decrementTime.size = f.size := by
  simp only [Frame.decrementTime, Frame.size, adjust_length]

@[simp] theorem Frame.adjustAddress_size (f : Frame) (increase : Bool) :
    (f.adjustAddress increase).size = f.size := by
  simp only [Frame.adjustAddress, Frame.size, adjust_length]

theorem run_decrementTime (f : Frame) :
    (machine false).runFrom (2 * f.time.length + 3) (machine false).start f.atTime =
      some ((adjust false true f.time).1, f.decrementTime.atTime) :=
  run false f.time f.left (3 :: (cells f.address ++ 4 :: inputTail 0 f.input f.right))

theorem run_testTime (f : Frame) :
    zeroMachine.runFrom (2 * f.time.length + 3) zeroMachine.start f.atTime =
      some (decide (value f.time = 0), f.atTime) :=
  run_zero f.time f.left (3 :: (cells f.address ++ 4 :: inputTail 0 f.input f.right))

theorem run_adjustAddress (f : Frame) (increase : Bool) :
    (machine increase).runFrom (2 * f.address.length + 3) (machine increase).start f.atAddress =
      some ((adjust increase true f.address).1, (f.adjustAddress increase).atAddress) :=
  run increase f.address (4 :: cells f.time.reverse ++ 3 :: f.left) (inputTail 0 f.input f.right)

theorem run_testAddress (f : Frame) (exponent : Nat) (width : f.address.length = exponent + 3) :
    seekMachine.runFrom (2 * f.address.length + 3) seekMachine.start f.atAddress =
      some (decide (value f.address < 3 * 2 ^ exponent), f.atAddress) :=
  run_seek exponent f.address width (4 :: cells f.time.reverse ++ 3 :: f.left) (inputTail 0 f.input f.right)

private def returnNo : AlphabetMachine 4 := toAddress.withAnswer false
private def returnYes : AlphabetMachine 4 := toAddress.withAnswer true
private def returnBoth : AlphabetMachine 4 := returnNo.link returnYes (fun _ => none)

private def returnEntry (answer : Bool) : Fin returnBoth.states :=
  if answer then returnYes.start.natAdd returnNo.states else returnNo.start.castAdd returnYes.states

private theorem run_returnBoth (answer : Bool) (f : Frame) :
    returnBoth.runFrom (f.time.length + 3) (returnEntry answer) f.atTime = some (answer, f.atAddress) := by
  cases answer with
  | false =>
    exact returnNo.link_stop returnYes (fun _ => none) (toAddress.withAnswer_run false (run_toAddress f)) rfl
  | true =>
    change (returnNo.link returnYes (fun _ => none)).runFrom (f.time.length + 3)
      (returnYes.start.natAdd returnNo.states) f.atTime = _
    rw [AlphabetMachine.link_right]
    exact toAddress.withAnswer_run true (run_toAddress f)

/-- Execute a subroutine at the time register and return to the address
register, with its Boolean result preserved through the return scan. -/
def onTime (op : AlphabetMachine 4) : AlphabetMachine 4 :=
  let work := op.link returnBoth (some ∘ returnEntry)
  toTime.link work (fun _ => some work.start)

theorem run_onTime (op : AlphabetMachine 4) (f out : Frame) {cost answer}
    (run : op.runFrom cost op.start f.atTime = some (answer, out.atTime)) :
    (onTime op).runFrom (f.time.length + 5 + (cost + (out.time.length + 3))) (onTime op).start f.atAddress =
      some (answer, out.atAddress) := by
  let work := op.link returnBoth (some ∘ returnEntry)
  have processing := op.link_continue returnBoth (some ∘ returnEntry) run rfl (run_returnBoth answer out)
  exact toTime.link_continue work (fun _ => some work.start) (run_toTime f) rfl processing

def testTime : AlphabetMachine 4 := onTime zeroMachine
def decrementTime : AlphabetMachine 4 := onTime (machine false)

theorem run_testTime_atAddress (f : Frame) :
    testTime.runFrom (4 * f.time.length + 11) testTime.start f.atAddress =
      some (decide (value f.time = 0), f.atAddress) := by
  have run := run_onTime zeroMachine f f (run_testTime f)
  have cost : f.time.length + 5 + (2 * f.time.length + 3 + (f.time.length + 3)) =
      4 * f.time.length + 11 := by omega
  exact cost ▸ run

theorem run_decrementTime_atAddress (f : Frame) :
    decrementTime.runFrom (4 * f.time.length + 11) decrementTime.start f.atAddress =
      some ((adjust false true f.time).1, f.decrementTime.atAddress) := by
  have run := run_onTime (machine false) f f.decrementTime (run_decrementTime f)
  have length : f.decrementTime.time.length = f.time.length := adjust_length false true f.time
  have cost : f.time.length + 5 + (2 * f.time.length + 3 + (f.decrementTime.time.length + 3)) =
      4 * f.time.length + 11 := by omega
  exact cost ▸ run

theorem zero_claim (M : Machine) (wanted : AlternatingTableau.Cell M.states) (f : Frame)
    (exponent : Nat) (widthAddress : f.address.length = exponent + 3) (fits : f.size = 2 ^ width) :
    let p := InitialCell.program M wanted
    Accepts p (config f.atAddress (f.address_span.trans fits) p.start) ↔
      AlternatingTableau.Binary.Accepts (AlternatingTableau.Binary.execute M f.input (2 ^ exponent))
        ⟨.claim wanted, 0, value f.address⟩ :=
  InitialCell.claim_zero_correct M wanted (4 :: cells f.time.reverse ++ 3 :: f.left)
    f.right exponent f.input f.address widthAddress (f.address_span.trans fits)

end FO2PO.Guarded.Alternation.TableauFrame
