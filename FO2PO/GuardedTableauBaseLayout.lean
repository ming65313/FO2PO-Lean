import FO2PO.GuardedTableauStamp
import FO2PO.TableauTapeInsert

/-! Build the fixed part of the tableau layout directly on the input tape.
Both registers initially have three zero digits. The input is shifted
intact after the two delimited registers. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open FO2PO.Statements.TableauTapeInsert (insertMany insertMany_run insert_run)
open TableauFrame

private def markInputEnd : AlphabetMachine 4 where
  states := 4
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .right
    | 1 => if a = 0 then .step 2 4 .left else .step 1 a .right
    | 2 => if a = 3 then .step 3 a .right else .step 2 a .left
    | _ => .halt true

private theorem run_markInputEnd (input : Word) (left right : List (Cell 4)) :
    markInputEnd.runFrom (2 * input.length + 4) markInputEnd.start
        (AlphabetTape.pointRight left (3 :: (cells input ++ 0 :: right))) =
      some (true, AlphabetTape.pointRight (3 :: left) (cells input ++ 4 :: right)) := by
  let source := AlphabetTape.pointRight left (3 :: (cells input ++ 0 :: right))
  have enter : markInputEnd.transition (0 : Fin 4) 3 = .step (1 : Fin 4) 3 .right := rfl
  have start := AlphabetMachine.Steps.one (M := markInputEnd) (t := source) enter
  have forward := markInputEnd.sweepRight (1 : Fin 4) id (cells input) (3 :: left) (0 :: right) (by
    intro a mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl)
  have scan : markInputEnd.Steps input.length (1 : Fin 4) (AlphabetTape.pointRight (3 :: left)
      (cells input ++ 0 :: right)) (1 : Fin 4) (AlphabetTape.pointRight (cells input.reverse ++ 3 :: left)
      (0 :: right)) := by
    simpa only [cells, List.length_map, List.map_reverse, List.map_id_fun, id_eq] using forward
  have endMark : markInputEnd.transition (1 : Fin 4) 0 = .step (2 : Fin 4) 4 .left := rfl
  have mark := AlphabetMachine.Steps.one (M := markInputEnd)
    (t := AlphabetTape.pointRight (cells input.reverse ++ 3 :: left) (0 :: right)) endMark
  have backward := markInputEnd.sweepLeft (2 : Fin 4) id (cells input.reverse) (3 :: left) (4 :: right) (by
    intro a mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl)
  have rewind : markInputEnd.Steps input.length (2 : Fin 4)
      (AlphabetTape.pointLeft (cells input.reverse ++ 3 :: left) (4 :: right)) (2 : Fin 4)
      (AlphabetTape.pointLeft (3 :: left) (cells input ++ 4 :: right)) := by
    simpa only [cells, List.length_map, List.length_reverse, List.map_id_fun, id_eq,
      List.map_reverse, List.reverse_reverse] using backward
  have leave : markInputEnd.transition (2 : Fin 4) 3 = .step (3 : Fin 4) 3 .right := rfl
  have finish := AlphabetMachine.Steps.one (M := markInputEnd)
    (t := AlphabetTape.pointLeft (3 :: left) (cells input ++ 4 :: right)) leave
  exact ((((start.trans scan).trans mark).trans rewind).trans finish).runFrom
    (show markInputEnd.transition (3 : Fin 4) _ = .halt true from rfl) (by omega)

def baseFrame (width : Nat) (input : Word) : Frame where
  left := []
  time := emptyRegister 0
  address := emptyRegister 0
  input := input
  right := List.replicate (2 ^ width - (input.length + 11)) 0

theorem base_size (width : Nat) (input : Word) (fits : input.length + 11 ≤ 2 ^ width) :
    (baseFrame width input).size = 2 ^ width := by
  simp only [Frame.size, baseFrame, List.length_nil, Nat.zero_add, emptyRegister_length, List.length_replicate]
  omega

private def headers : List (Cell 4) := [1, 1, 1, 4, 3, 1, 1, 1, 4]

private theorem headers_nonblank (a : Cell 4) (mem : a ∈ headers) : a ≠ 0 := by
  rintro rfl
  exact (by decide : (0 : Cell 4) ∉ headers) mem

theorem cells_nonblank (w : Word) (a : Cell 4) (mem : a ∈ cells w) : a ≠ 0 := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
  cases b <;> decide

private def frameInput := (TableauTapeInsert.insert 3).link markInputEnd (fun _ => some markInputEnd.start)
private def addHeaders := frameInput.link (insertMany headers) (fun _ => some (insertMany headers).start)

def baseAllocator : AlphabetMachine 4 := addHeaders.link toAddress (fun _ => some toAddress.start)

def baseAllocatorFuel (inputLength : Nat) : Nat := 30 * (inputLength + 20)

theorem run_baseAllocator_bounded (width : Nat) (input : Word) (fits : input.length + 11 ≤ 2 ^ width) :
    ∃ fuel, fuel ≤ baseAllocatorFuel input.length ∧
      baseAllocator.runFrom fuel baseAllocator.start (rawTape width input) =
        some (true, (baseFrame width input).atAddress) := by
  let frame := baseFrame width input
  let padding := List.replicate headers.length (0 : Cell 4) ++ frame.right
  have zeros : List.replicate (2 ^ width - input.length) (0 : Cell 4) = 0 :: 0 :: padding := by
    have split : 2 ^ width - input.length = 11 + (2 ^ width - (input.length + 11)) := by omega
    rw [split, ← List.replicate_append_replicate]
    rfl
  have fence := insert_run 3 (cells input) [] (0 :: padding) (cells_nonblank input)
  have endMarked := run_markInputEnd input [] padding
  have inputFramed := (TableauTapeInsert.insert 3).link_continue markInputEnd (fun _ => some markInputEnd.start)
    fence rfl endMarked
  have payload (a : Cell 4) (mem : a ∈ cells input ++ [4]) : a ≠ 0 := by
    rcases List.mem_append.mp mem with bits | last
    · exact cells_nonblank input a bits
    · have eq : a = 4 := List.mem_singleton.mp last
      subst a
      decide
  obtain ⟨headerFuel, headerBound, headerRun⟩ := TableauTapeInsert.insertMany_run_bounded headers (cells input ++ [4]) [3] frame.right
    headers_nonblank payload
  have shifted : (insertMany headers).runFrom headerFuel (insertMany headers).start
      (AlphabetTape.pointRight [3] (cells input ++ 4 :: padding)) = some (true, frame.atTime) := by
    simpa [padding, frame, baseFrame, Frame.atTime, layout, headers, emptyRegister, cells, inputTail,
      List.append_assoc, bitCell] using headerRun
  have laidOut := frameInput.link_continue (insertMany headers) (fun _ => some (insertMany headers).start)
    inputFramed rfl shifted
  have ran := addHeaders.link_continue toAddress (fun _ => some toAddress.start) laidOut rfl (run_toAddress frame)
  refine ⟨2 * (cells input).length + 3 + (2 * input.length + 4) + headerFuel + (frame.time.length + 3), ?_, ?_⟩
  · have timeLen : frame.time.length = 3 := rfl
    simp only [TableauTapeInsert.insertManyFuel, headers, cells, List.length_append, List.length_map,
      List.length_cons, List.length_nil] at headerBound
    simp only [cells, List.length_map, timeLen, baseAllocatorFuel]
    omega
  · change baseAllocator.runFrom _ baseAllocator.start
      (AlphabetTape.pointRight [] (cells input ++ List.replicate (2 ^ width - input.length) 0)) = _
    rw [zeros]
    exact ran

theorem run_baseAllocator (width : Nat) (input : Word) (fits : input.length + 11 ≤ 2 ^ width) :
    ∃ fuel, baseAllocator.runFrom fuel baseAllocator.start (rawTape width input) =
      some (true, (baseFrame width input).atAddress) := by
  obtain ⟨fuel, _, ran⟩ := run_baseAllocator_bounded width input fits
  exact ⟨fuel, ran⟩

end FO2PO.Guarded.Alternation.TableauMachine
