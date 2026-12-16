import FO2PO.GuardedTableauBaseLayout

/-! Extend the time and address registers by transferring blanks from the
right padding and shifting the input unchanged. The head returns to the
start of the address register. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open FO2PO.Statements.TableauTapeInsert (insert_run)
open TableauFrame

private def seekRegisterEnd : AlphabetMachine 4 where
  states := 1
  start := 0
  transition q a := if a = 4 then .halt true else .step q a .right

private theorem run_seekEnd (w : Word) (left right : List (Cell 4)) :
    seekRegisterEnd.runFrom (w.length + 1) seekRegisterEnd.start (layout left w right) =
      some (true, AlphabetTape.pointRight (cells w.reverse ++ 3 :: left) (4 :: right)) := by
  have scan := seekRegisterEnd.sweepRight seekRegisterEnd.start id (cells w) (3 :: left) (4 :: right) (by
    intro a mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl)
  have path : seekRegisterEnd.Steps w.length seekRegisterEnd.start (layout left w right)
      seekRegisterEnd.start (AlphabetTape.pointRight (cells w.reverse ++ 3 :: left) (4 :: right)) := by
    simpa only [layout, cells, List.length_map, List.map_reverse, List.map_id_fun, id_eq] using scan
  exact path.runFrom rfl (Nat.le_refl _)

def returnFront : AlphabetMachine 4 where
  states := 3
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => if a = 3 then .step 2 a .right else .step 1 a .left
    | _ => .halt true

theorem run_returnFront (w : Word) (b : Bool) (left right : List (Cell 4)) :
    returnFront.runFrom (w.length + 3) returnFront.start
        (AlphabetTape.pointRight (cells w.reverse ++ 3 :: left) (bitCell b :: 4 :: right)) =
      some (true, layout left (w ++ [b]) right) := by
  let back := cells w.reverse ++ 3 :: left
  let tail := bitCell b :: 4 :: right
  have turn : returnFront.transition (0 : Fin 3) (bitCell b) = .step (1 : Fin 3) (bitCell b) .left := rfl
  have enter := AlphabetMachine.Steps.one (M := returnFront) (t := AlphabetTape.pointRight back tail) turn
  have rewind := returnFront.sweepLeft (1 : Fin 3) id (cells w.reverse) (3 :: left) tail (by
    intro a mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl)
  have backward : returnFront.Steps w.length (1 : Fin 3) (AlphabetTape.pointLeft back tail)
      (1 : Fin 3) (AlphabetTape.pointLeft (3 :: left) (cells (w ++ [b]) ++ 4 :: right)) := by
    simpa only [back, tail, cells, List.length_map, List.length_reverse, List.map_reverse, List.reverse_reverse,
      List.map_id_fun, id_eq, List.map_append, List.append_assoc, List.singleton_append, List.map_singleton] using rewind
  have stop : returnFront.transition (1 : Fin 3) 3 = .step (2 : Fin 3) 3 .right := rfl
  have finish := AlphabetMachine.Steps.one (M := returnFront)
    (t := AlphabetTape.pointLeft (3 :: left) (cells (w ++ [b]) ++ 4 :: right)) stop
  exact ((enter.trans backward).trans finish).runFrom
    (show returnFront.transition (2 : Fin 3) _ = .halt true from rfl) (by omega)

private def shiftAfterRegister :=
  seekRegisterEnd.link (TableauTapeInsert.insert (bitCell false))
    (fun _ => some (TableauTapeInsert.insert (bitCell false)).start)

def growRegister : AlphabetMachine 4 :=
  shiftAfterRegister.link returnFront (fun _ => some returnFront.start)

theorem grow_register_run (w : Word) (left payload right : List (Cell 4))
    (present : ∀ a ∈ payload, a ≠ 0) :
    ∃ fuel, growRegister.runFrom fuel growRegister.start (layout left w (payload ++ 0 :: right)) =
      some (true, layout left (w ++ [false]) (payload ++ right)) := by
  have nonblank (a : Cell 4) (mem : a ∈ 4 :: payload) : a ≠ 0 := by
    rcases List.mem_cons.mp mem with rfl | mem
    · decide
    · exact present a mem
  have shifted := insert_run (bitCell false) (4 :: payload) (cells w.reverse ++ 3 :: left) right nonblank
  let insertion := TableauTapeInsert.insert (bitCell false)
  have moved := seekRegisterEnd.link_continue insertion (fun _ => some insertion.start)
    (run_seekEnd w left (payload ++ 0 :: right)) rfl shifted
  exact ⟨_, shiftAfterRegister.link_continue returnFront (fun _ => some returnFront.start)
    moved rfl (run_returnFront w false left (payload ++ right))⟩

private def growTime : AlphabetMachine 4 := onTime growRegister

def growBoth : AlphabetMachine 4 := growTime.link growRegister (fun _ => some growRegister.start)

theorem grow_both_framed_run (left block right : List (Cell 4)) (time address input : Word)
    (blockNonblank : ∀ a ∈ block, a ≠ 0) :
    let f : Frame := ⟨left, time, address, input, block ++ 0 :: 0 :: right⟩
    let out : Frame := ⟨left, time ++ [false], address ++ [false], input, block ++ right⟩
    ∃ fuel, growBoth.runFrom fuel growBoth.start f.atAddress = some (true, out.atAddress) := by
  let f : Frame := ⟨left, time, address, input, block ++ 0 :: 0 :: right⟩
  let mid : Frame := ⟨left, time ++ [false], address, input, block ++ 0 :: right⟩
  let out : Frame := ⟨left, time ++ [false], address ++ [false], input, block ++ right⟩
  let source := cells input ++ 4 :: block
  let afterTime := 3 :: (cells address ++ 4 :: source)
  have inputNonblank (a : Cell 4) (mem : a ∈ source) : a ≠ 0 := by
    rcases List.mem_append.mp mem with bit | last
    · exact cells_nonblank input a bit
    · rcases List.mem_cons.mp last with rfl | mem
      · decide
      · exact blockNonblank a mem
  have timeNonblank (a : Cell 4) (mem : a ∈ afterTime) : a ≠ 0 := by
    rcases List.mem_cons.mp mem with rfl | tail
    · decide
    rcases List.mem_append.mp tail with addr | tail
    · exact cells_nonblank address a addr
    rcases List.mem_cons.mp tail with rfl | tail
    · decide
    · exact inputNonblank a tail
  obtain ⟨tFuel, tRun⟩ := grow_register_run time left afterTime (0 :: right) timeNonblank
  have first : growRegister.runFrom tFuel growRegister.start f.atTime = some (true, mid.atTime) := by
    simpa only [f, mid, Frame.atTime, inputTail, List.replicate_zero, List.nil_append,
      afterTime, source, List.cons_append, List.append_assoc, List.singleton_append] using tRun
  let addrLeft := 4 :: cells mid.time.reverse ++ 3 :: mid.left
  obtain ⟨aFuel, aRun⟩ := grow_register_run address addrLeft source right inputNonblank
  have second : growRegister.runFrom aFuel growRegister.start mid.atAddress = some (true, out.atAddress) := by
    simpa only [mid, out, Frame.atAddress, InputLookup.tape, inputTail, List.replicate_zero, List.nil_append,
      addrLeft, source, List.append_assoc, List.cons_append] using aRun
  exact ⟨_, growTime.link_continue growRegister (fun _ => some growRegister.start)
    (run_onTime growRegister f mid first) rfl second⟩

theorem grow_both_run (left right : List (Cell 4)) (time address input : Word) :
    let f : Frame := ⟨left, time, address, input, 0 :: 0 :: right⟩
    let out : Frame := ⟨left, time ++ [false], address ++ [false], input, right⟩
    ∃ fuel, growBoth.runFrom fuel growBoth.start f.atAddress = some (true, out.atAddress) :=
  grow_both_framed_run left [] right time address input (by simp)

end FO2PO.Guarded.Alternation.TableauMachine
