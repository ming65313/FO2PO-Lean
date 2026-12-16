import FO2PO.GuardedTableauGrowthLoop

/-! The remaining count generator has one tape specification. The
surrounding programs build the fixed layout, grow both registers,
erase the work count, and stamp the initial values. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open TableauFrame

def countedFrame (degree : Nat) (input : Word) : Frame :=
  let e := Complexity.single degree input.length
  let width := Complexity.poly (degree + 3) input.length
  { baseFrame width input with
    right := workCount 0 0 e (List.replicate (2 ^ width - (e + input.length + 13)) 0) }

theorem counted_size (degree : Nat) (input : Word) :
    (countedFrame degree input).size = 2 ^ Complexity.poly (degree + 3) input.length := by
  have room := counted_capacity degree input.length
  simp only [countedFrame, baseFrame, Frame.size, emptyRegister_length, workCount, List.length_nil,
    List.length_append, List.length_replicate, List.length_cons, Nat.zero_add]
  omega

private theorem extend_emptyRegister (n : Nat) :
    emptyRegister 0 ++ List.replicate n false = emptyRegister n := by
  have expand (m : Nat) : emptyRegister m = List.replicate (m + 3) false := by
    rw [emptyRegister, ← show List.replicate 3 false = [false, false, false] from rfl,
      List.replicate_append_replicate]
  rw [expand, expand, List.replicate_append_replicate]
  congr 1
  omega

theorem run_counted_growth (degree : Nat) (input : Word) :
    ∃ fuel, growByCount.runFrom fuel growByCount.start (countedFrame degree input).atAddress =
      some (false, (reserved degree input).atAddress) := by
  let e := Complexity.single degree input.length
  let width := Complexity.poly (degree + 3) input.length
  let padding := List.replicate (2 ^ width - (3 * e + input.length + 13)) (0 : Cell 4)
  have room : 3 * e + input.length + 13 ≤ 2 ^ width := counted_capacity degree input.length
  have blanks : e + 2 + (2 ^ width - (3 * e + input.length + 13)) =
      2 ^ width - (2 * e + input.length + 11) := by omega
  have spare : 2 * e + (2 ^ width - (3 * e + input.length + 13)) =
      2 ^ width - (e + input.length + 13) := by omega
  let cf : Frame := ⟨[], emptyRegister 0, emptyRegister 0, input,
    workCount 0 0 e (List.replicate (2 ^ width - (e + input.length + 13)) 0)⟩
  let out : Frame := ⟨[], emptyRegister e, emptyRegister e, input,
    List.replicate (2 ^ width - (2 * e + input.length + 11)) 0⟩
  obtain ⟨fuel, ran⟩ := grow_by_compact_count_run [] padding (emptyRegister 0) (emptyRegister 0) input 0 0 e
  refine ⟨fuel, ?_⟩
  change growByCount.runFrom fuel growByCount.start cf.atAddress = some (false, out.atAddress)
  simpa only [cf, out, padding, Nat.add_zero, Nat.zero_add,
    extend_emptyRegister, List.replicate_append_replicate, blanks, spare] using ran

def WritesWorkCount (degree : Nat) (writer : AlphabetMachine 4) : Prop :=
  ∀ input : Word, ∃ fuel answer,
    writer.runFrom fuel writer.start (baseFrame (Complexity.poly (degree + 3) input.length) input).atAddress =
      some (answer, (countedFrame degree input).atAddress)

def allocatorOfCountWriter (writer : AlphabetMachine 4) : AlphabetMachine 4 :=
  let prepare := baseAllocator.link writer (fun _ => some writer.start)
  prepare.link growByCount (fun _ => some growByCount.start)

theorem allocates_of_count_writer (degree : Nat) (writer : AlphabetMachine 4)
    (writes : WritesWorkCount degree writer) : Allocates degree (allocatorOfCountWriter writer) := by
  intro input
  let width := Complexity.poly (degree + 3) input.length
  have fits : input.length + 11 ≤ 2 ^ width := by
    have space := frame_capacity degree input.length
    change 2 * Complexity.single degree input.length + input.length + 11 ≤ 2 ^ width at space
    omega
  obtain ⟨fBase, framed⟩ := run_baseAllocator width input fits
  obtain ⟨fWrite, answer, written⟩ := writes input
  obtain ⟨fGrow, grown⟩ := run_counted_growth degree input
  let prepare := baseAllocator.link writer (fun _ => some writer.start)
  have ready := baseAllocator.link_continue writer (fun _ => some writer.start) framed rfl written
  exact ⟨fBase + fWrite + fGrow, false,
    prepare.link_continue growByCount (fun _ => some growByCount.start) ready rfl grown⟩

end FO2PO.Guarded.Alternation.TableauMachine
