import FO2PO.GuardedTableauInitialization

/-! Fill the two counters once their regions have been reserved. Set the
third bit from the right in each zero register to write its initial value. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open TableauFrame

def emptyRegister (exponent : Nat) : Word := List.replicate exponent false ++ [false, false, false]

@[simp] theorem emptyRegister_length (exponent : Nat) : (emptyRegister exponent).length = exponent + 3 := by
  simp [emptyRegister]

def stamp : AlphabetMachine 4 where
  states := 6
  start := 0
  transition q a := match q.val with
    | 0 => if a = 4 then .step 1 a .left else .step 0 a .right
    | 1 => .step 2 a .left
    | 2 => .step 3 a .left
    | 3 => .step 4 (bitCell true) .left
    | 4 => if a = 3 then .step 5 a .right else .step 4 a .left
    | _ => .halt true

theorem run_stamp (exponent : Nat) (left right : List (Cell 4)) :
    stamp.runFrom (2 * (exponent + 3) + 3) stamp.start (layout left (emptyRegister exponent) right) =
      some (true, layout left (initialWord exponent) right) := by
  let low := List.replicate exponent false
  let digits := cells low.reverse ++ 3 :: left
  have go := stamp.sweepRight stamp.start id (cells (emptyRegister exponent)) (3 :: left) (4 :: right) (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  have forward : stamp.Steps (exponent + 3) stamp.start (layout left (emptyRegister exponent) right)
      stamp.start (AlphabetTape.pointRight (cells (emptyRegister exponent).reverse ++ 3 :: left) (4 :: right)) := by
    simpa only [layout, cells, List.map_id_fun, id_eq, List.length_map, List.map_reverse,
      emptyRegister_length] using go
  have markHere : stamp.Steps 4 (0 : Fin 6)
      (AlphabetTape.pointRight (cells (emptyRegister exponent).reverse ++ 3 :: left) (4 :: right))
      (4 : Fin 6) (AlphabetTape.pointLeft digits (cells [true, false, false] ++ 4 :: right)) := by
    have endMark : stamp.transition (0 : Fin 6) 4 = .step (1 : Fin 6) 4 .left := rfl
    have high : stamp.transition (1 : Fin 6) 1 = .step (2 : Fin 6) 1 .left := rfl
    have middle : stamp.transition (2 : Fin 6) 1 = .step (3 : Fin 6) 1 .left := rfl
    have changeBit : stamp.transition (3 : Fin 6) 1 = .step (4 : Fin 6) 2 .left := rfl
    have marks : stamp.Steps 4 (0 : Fin 6) (AlphabetTape.pointRight (1 :: 1 :: 1 :: digits) (4 :: right))
        (4 : Fin 6) (AlphabetTape.pointLeft digits (2 :: 1 :: 1 :: 4 :: right)) :=
      .step endMark (.step high (.step middle (.step changeBit (.refl _ _))))
    simpa only [digits, low, emptyRegister, cells, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc, List.map_cons, List.map_nil, List.map_append,
      bitCell, Bool.false_eq_true, ↓reduceIte] using marks
  have rewind := stamp.sweepLeft (4 : Fin 6) id (cells low.reverse) (3 :: left)
    (cells [true, false, false] ++ 4 :: right) (by
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      cases b <;> rfl)
  have back : stamp.Steps exponent (4 : Fin 6)
      (AlphabetTape.pointLeft digits (cells [true, false, false] ++ 4 :: right))
      (4 : Fin 6) (AlphabetTape.pointLeft (3 :: left) (cells (initialWord exponent) ++ 4 :: right)) := by
    simpa only [digits, low, initialWord, cells, List.length_replicate, List.length_map,
      List.length_reverse, List.map_reverse, List.reverse_reverse, List.map_id_fun, id_eq,
      List.map_append, List.append_assoc] using rewind
  have finish : stamp.Steps 1 (4 : Fin 6) (AlphabetTape.pointLeft (3 :: left)
      (cells (initialWord exponent) ++ 4 :: right)) (5 : Fin 6) (layout left (initialWord exponent) right) :=
    AlphabetMachine.Steps.one (M := stamp) (t := AlphabetTape.pointLeft (3 :: left)
      (cells (initialWord exponent) ++ 4 :: right))
      (show stamp.transition (4 : Fin 6) 3 = .step (5 : Fin 6) 3 .right from rfl)
  exact (((forward.trans markHere).trans back).trans finish).runFrom
    (show stamp.transition (5 : Fin 6) (layout left (initialWord exponent) right).head = .halt true from rfl) (by omega)

def reserved (degree : Nat) (input : Word) : Frame :=
  let e := Complexity.single degree input.length
  { seed degree input with time := emptyRegister e, address := emptyRegister e }

theorem reserved_size (degree : Nat) (input : Word) :
    (reserved degree input).size = 2 ^ Complexity.poly (degree + 3) input.length := by
  simpa only [reserved, seed, Frame.size, (initialWord_spec _).1, emptyRegister_length] using seed_size degree input

def stampBoth : AlphabetMachine 4 :=
  (onTime stamp).link stamp (fun _ => some stamp.start)

theorem run_stampBoth (degree : Nat) (input : Word) :
    ∃ fuel, stampBoth.runFrom fuel stampBoth.start (reserved degree input).atAddress =
      some (true, (seed degree input).atAddress) := by
  let e := Complexity.single degree input.length
  let old := reserved degree input
  let dest := seed degree input
  let middle : Frame := { old with time := initialWord e }
  have timeRun : stamp.runFrom (2 * (e + 3) + 3) stamp.start old.atTime = some (true, middle.atTime) :=
    run_stamp e old.left (3 :: (cells old.address ++ 4 :: inputTail 0 old.input old.right))
  have timeStamped := run_onTime stamp old middle timeRun
  have addressRun : stamp.runFrom (2 * (e + 3) + 3) stamp.start middle.atAddress = some (true, dest.atAddress) :=
    run_stamp e (4 :: cells middle.time.reverse ++ 3 :: middle.left) (inputTail 0 middle.input middle.right)
  exact ⟨_, (onTime stamp).link_continue stamp (fun _ => some stamp.start) timeStamped rfl addressRun⟩

def Allocates (degree : Nat) (allocator : AlphabetMachine 4) : Prop :=
  ∀ input : Word, ∃ fuel answer,
    allocator.runFrom fuel allocator.start (rawTape (Complexity.poly (degree + 3) input.length) input) =
      some (answer, (reserved degree input).atAddress)

def allocatorThenStamp (allocator : AlphabetMachine 4) : AlphabetMachine 4 :=
  allocator.link stampBoth (fun _ => some stampBoth.start)

theorem initializes_of_allocator (degree : Nat) (allocator : AlphabetMachine 4)
    (allocates : Allocates degree allocator) : Initializes degree (allocatorThenStamp allocator) := by
  intro input
  obtain ⟨fuel, answer, ran⟩ := allocates input
  obtain ⟨cost, written⟩ := run_stampBoth degree input
  exact ⟨fuel + cost, true, allocator.link_continue stampBoth (fun _ => some stampBoth.start) ran rfl written⟩

end FO2PO.Guarded.Alternation.TableauMachine
