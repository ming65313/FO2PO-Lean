import FO2PO.AlphabetProgram
import FO2PO.GuardedMacros
import FO2PO.GuardedTokenScan

/-! The pending-operand update on a unary counter on the shared work tape. -/
namespace FO2PO.Decoding.GuardedWord

open Statements

namespace Pending

private abbrev tick : Cell 7 := 2
def separator : Cell 7 := 3

def tape (slots gap : Nat) (left right : List (Cell 7)) : AlphabetTape 7 :=
  ⟨List.replicate slots tick ++ separator :: left, 0, List.replicate gap 0 ++ right⟩

inductive Update where
  | remove | keep | add

def Update.forToken : Token n → Update
  | .atom .. | .operator .falsum => .remove
  | .operator .and => .add
  | .operator _ => .keep

def Update.slots (pending : Nat) : Update → Nat
  | .remove => pending
  | .keep => pending + 1
  | .add => pending + 2

def Update.gap (spare : Nat) : Update → Nat
  | .remove => spare + 2
  | .keep => spare + 1
  | .add => spare

theorem Update.slots_forToken (pending : Nat) (token : Token n) :
    (forToken token).slots pending = pending + token.arity := by
  cases token with
  | atom index v => simp [forToken, slots, Token.arity]
  | operator op => cases op <;> rfl

abbrev machine (update : Update) : AlphabetMachine 7 where
  states := 5
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 =>
      if a = tick then
        match update with
        | .remove => .step 3 0 .stay
        | .keep => .step 3 a .right
        | .add => .step 2 a .right
      else .step 4 a .right
    | 2 => .step 3 tick .right
    | 3 => .halt true
    | _ => .halt false

theorem update_run (update : Update) (pending spare : Nat) (left right : List (Cell 7)) :
    (machine update).runFrom 4 (machine update).start (tape (pending + 1) (spare + 1) left right) =
      some (true, tape (update.slots pending) (update.gap spare) left right) := by
  cases update <;> rfl

theorem empty_run (update : Update) (spare : Nat) (left right : List (Cell 7)) :
    (machine update).runFrom 4 (machine update).start (tape 0 (spare + 1) left right) =
      some (false, tape 0 (spare + 1) left right) := rfl

/-- On the shared encoded work tape, a token consumes one pending slot and
adds one per operand. It takes a constant number of steps to update the counter. -/
theorem compiled_token_run (token : Token n) (pending spare : Nat) (left right : List (Cell 7)) :
    let update := Update.forToken token
    let counter := (machine update).compile
    ∃ out, counter.runFrom (4 * AlphabetMachine.instructionBound 7) counter.start
      (tape (pending + 1) (spare + 1) left right).encoded = some (true, out) ∧
      out.SameContents (tape (pending + token.arity) (update.gap spare) left right).encoded := by
  dsimp only
  obtain ⟨out, ran, same⟩ := (machine (Update.forToken token)).compile_run
    (update_run (Update.forToken token) pending spare left right)
  rw [Update.slots_forToken] at same
  exact ⟨out, ran, same⟩

namespace ArityProbe

private abbrev R := @AlphabetTape.pointRight 7
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev cells (w : Word) := w.map bit

def marker : Update → Cell 7
  | .remove => 3
  | .keep => 4
  | .add => 5

def readMarker (a : Cell 7) : Option Update :=
  if a = marker .remove then some .remove
  else if a = marker .keep then some .keep
  else if a = marker .add then some .add else none

@[simp] theorem readMarker_marker (update : Update) : readMarker (marker update) = some update := by cases update <;> rfl

abbrev machine : AlphabetMachine 7 where
  states := 12
  start := 0
  transition q a := match q.val with
    | 0 => if a = bit true then .step 1 a .right else .halt false
    | 1 => if a = bit false then .step 5 a .left else if a = bit true then .step 2 a .right else .halt false
    | 2 => if a = bit true then .step 6 a .left else if a = bit false then .step 3 a .right else .halt false
    | 3 => if a = bit true then .step 4 a .right else .halt false
    | 4 => if a = bit false then .step 6 a .left else if a = bit true then .step 7 a .left else .halt false
    | 5 => if isBoundary a then .step 8 a .right
           else if a = bit false || a = bit true then .step 5 a .left else .halt false
    | 6 => if isBoundary a then .step 9 a .right
           else if a = bit false || a = bit true then .step 6 a .left else .halt false
    | 7 => if isBoundary a then .step 10 a .right
           else if a = bit false || a = bit true then .step 7 a .left else .halt false
    | 8 => if a = bit true then .step 11 (marker .remove) .stay else .halt false
    | 9 => if a = bit true then .step 11 (marker .keep) .stay else .halt false
    | 10 => if a = bit true then .step 11 (marker .add) .stay else .halt false
    | _ => .halt true

/-- Read the arity from the initial bits of a restored token. The probe uses
the first bit as a marker for the pending-operand update. -/
theorem run (token : Token n) (wall : Cell 7) (left right : List (Cell 7)) (boundary : isBoundary wall = true) :
    machine.runFrom 12 machine.start (R (wall :: left) (cells token.source ++ right)) =
      some (true, R (wall :: left) (marker (Update.forToken token) :: (cells token.source.tail ++ right))) := by
  have valid : ∀ a : Cell 7, isBoundary a = true → a = 5 ∨ a = 6 ∨ a = 7 := by decide
  rcases valid wall boundary with rfl | rfl | rfl <;> cases token with
  | atom p v => rfl
  | operator op => cases op <;> rfl

abbrev restore : AlphabetMachine 7 where
  states := 2
  start := 0
  transition q a := if q.val = 0 then
      if (readMarker a).isSome then .step 1 (bit true) .stay else .halt false
    else .halt true

/-- Restore the original tag bit after the marker has been used. -/
theorem restore_run (token : Token n) (left right : List (Cell 7)) :
    restore.runFrom 2 restore.start (R left (marker (Update.forToken token) :: (cells token.source.tail ++ right))) =
      some (true, R left (cells token.source ++ right)) := by
  cases token with
  | atom p v => rfl
  | operator op => cases op <;> rfl

end ArityProbe

end Pending
end FO2PO.Decoding.GuardedWord
