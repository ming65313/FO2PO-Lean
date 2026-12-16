import FO2PO.AlphabetProgram
import FO2PO.RightTransducer

/-! Binary input and output for the finite-alphabet compiler. The first three
logical symbols are blank, zero and one. Extra symbols are available for work. -/
namespace FO2PO.Statements

namespace AlphabetTape

def binaryCell (k : Nat) (bit : Bool) : Cell (k + 2) := if bit then 2 else 1

def binaryInput (k : Nat) : Word → AlphabetTape (k + 2)
  | [] => ⟨[], 0, []⟩
  | b :: bs => ⟨[], binaryCell k b, bs.map (binaryCell k)⟩

theorem binaryInput_pointRight (k : Nat) (w : Word) :
    binaryInput k w = pointRight [] (w.map (binaryCell k)) := by cases w <;> rfl

def packedBit (k : Nat) (b : Bool) : Word := true :: b :: List.replicate (k + 1) false

def packedWord (k : Nat) (w : Word) : Word := w.flatMap (packedBit k)

@[simp] theorem packedBit_length (k : Nat) (b : Bool) : (packedBit k b).length = k + 3 := by
  simp [packedBit]

@[simp] theorem packedWord_length (k : Nat) (w : Word) : (packedWord k w).length = w.length * (k + 3) := by
  induction w with
  | nil => simp [packedWord]
  | cons b w ih =>
    simp only [packedWord, List.flatMap_cons, List.length_append, packedBit_length, List.length_cons, Nat.succ_mul] at ih ⊢
    omega

private theorem packedBit_symbols (k : Nat) (b : Bool) :
    (packedBit k b).map Symbol.ofBit = block (binaryCell k b) := by
  cases b <;> simp [packedBit, binaryCell, block, fill, List.map_replicate, Symbol.ofBit] <;>
    congr 2 <;> omega

private theorem packedWord_symbols (k : Nat) (w : Word) :
    (packedWord k w).map Symbol.ofBit = rightBlocks (w.map (binaryCell k)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change ((packedBit k b ++ packedWord k w).map Symbol.ofBit) =
      block (binaryCell k b) ++ rightBlocks (w.map (binaryCell k))
    rw [List.map_append, packedBit_symbols, ih]

theorem encoded_binaryInput (k : Nat) (w : Word) :
    (binaryInput k w).encoded.SameContents (Tape.input (packedWord k w)) := by
  cases w with
  | nil =>
    simpa [binaryInput, encoded, leftBlocks, rightBlocks, packedWord] using Tape.pointRight_blanks [] 0 (k + 3)
  | cons b w =>
    have same : (binaryInput k (b :: w)).encoded = Tape.input (packedWord k (b :: w)) := by
      rw [Tape.input_eq_pointRight, packedWord_symbols]
      rfl
    exact same ▸ Tape.SameContents.refl _

end AlphabetTape

namespace AlphabetMachine

open AlphabetTape (packedBit packedWord binaryInput)

def packer (k : Nat) : RightTransducer 1 where
  start := 0
  emit q b := (q, packedBit k b)
  accept _ := true
  width := k + 3
  emit_le _ _ := by simp

private theorem packer_from (k : Nat) (xs out : Word) (q : Fin 1) :
    (packer k).runFrom xs q out = (true, packedWord k xs.reverse ++ out) := by
  induction xs generalizing out with
  | nil => rfl
  | cons b xs ih =>
    have emit : (packer k).emit q b = (q, packedBit k b) := rfl
    simp only [RightTransducer.runFrom, emit]
    rw [ih]
    simp [packedWord, List.reverse_cons, List.append_assoc]

@[simp] theorem packer_run (k : Nat) (w : Word) :
    (packer k).run w = (true, packedWord k w) := by
  simp [RightTransducer.run, packer_from]

private def top (k : Nat) : Fin (k + 3) := ⟨k + 2, by omega⟩

/-- Read a dense binary block from right to left, keeping its second bit. -/
def projector (k : Nat) : RightTransducer (k + 3) where
  start := top k
  emit q bit :=
    if q.val = 0 then (top k, [])
    else (⟨q.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) q.isLt⟩, if q.val = 1 then [bit] else [])
  accept _ := true
  width := 1
  emit_le q bit := by split <;> simp; split <;> simp

private theorem projector_skip (k count : Nat) (h : count ≤ k + 1) (suffix out : Word) :
    (projector k).runFrom (List.replicate count false ++ suffix) (⟨count + 1, by omega⟩ : Fin (k + 3)) out =
      (projector k).runFrom suffix 1 out := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have small : count ≤ k + 1 := by omega
    have nonzero : count + 1 + 1 ≠ 0 := by omega
    have nonone : count + 1 + 1 ≠ 1 := by omega
    simpa [List.replicate_succ, RightTransducer.runFrom, projector, nonzero, nonone] using ih small

private theorem projector_block (k : Nat) (b : Bool) (suffix out : Word) :
    (projector k).runFrom ((packedBit k b).reverse ++ suffix) (projector k).start out =
      (projector k).runFrom suffix (projector k).start (b :: out) := by
  have layout : (packedBit k b).reverse = List.replicate (k + 1) false ++ [b, true] := by
    simp [packedBit, List.reverse_cons, List.append_assoc]
  rw [layout, List.append_assoc]
  change (projector k).runFrom (List.replicate (k + 1) false ++ ([b, true] ++ suffix)) (top k) out = _
  have skip := projector_skip k (k + 1) (Nat.le_refl _) ([b, true] ++ suffix) out
  rw [show top k = (⟨k + 1 + 1, by omega⟩ : Fin (k + 3)) from rfl, skip]
  rfl

private theorem projector_from (k : Nat) (xs out : Word) :
    (projector k).runFrom (xs.flatMap fun b => (packedBit k b).reverse) (projector k).start out =
      (true, xs.reverse ++ out) := by
  induction xs generalizing out with
  | nil => rfl
  | cons b rest ih =>
    rw [List.flatMap_cons, projector_block, ih]
    simp [List.reverse_cons, List.append_assoc]

@[simp] theorem projector_run (k : Nat) (w : Word) :
    (projector k).run (packedWord k w) = (true, w) := by
  have layout : (packedWord k w).reverse = w.reverse.flatMap fun b => (packedBit k b).reverse := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      unfold packedWord at ih ⊢
      simp [List.reverse_append, List.reverse_cons, ih]
  simp [RightTransducer.run, layout, projector_from]

/-- A binary-input decider can enter the block simulator by a single initial encoding pass. -/
def fromBinary (M : AlphabetMachine (k + 2)) : Machine := (packer k).machine.seq M.compile

theorem fromBinary_run (M : AlphabetMachine (k + 2)) {fuel : Nat} {w : Word} {out : AlphabetTape (k + 2)}
    {answer : Bool} (run : M.runFrom fuel M.start (binaryInput k w) = some (answer, out)) :
    ∃ result, M.fromBinary.run ((packer k).time w.length + fuel * instructionBound (k + 2)) w =
      some (answer, result) ∧ result.SameContents out.encoded := by
  obtain ⟨input, encoded, contents⟩ := (packer k).machine_run w
  rw [packer_run] at encoded contents
  obtain ⟨target, simulated, targetContents⟩ := M.compile_run run
  have ready := contents.trans (AlphabetTape.encoded_binaryInput k w).symm
  obtain ⟨result, simulatedOnInput, same⟩ := M.compile.runFrom_sameContents ready.symm simulated
  exact ⟨result, (packer k).machine.seq_runFrom M.compile encoded simulatedOnInput,
    same.symm.trans targetContents⟩

/-- Decode an output word after a simulation that leaves the logical tape in
standard binary-output form. -/
def wordMachine (M : AlphabetMachine (k + 2)) : Machine := M.fromBinary.seq (projector k).machine

theorem wordMachine_run_of_contents (M : AlphabetMachine (k + 2)) {fuel : Nat} {w v : Word}
    {answer : Bool} {tape : AlphabetTape (k + 2)}
    (run : M.runFrom fuel M.start (binaryInput k w) = some (answer, tape))
    (ready : tape.encoded.SameContents (Tape.input (packedWord k v))) :
    ∃ result, M.wordMachine.run ((packer k).time w.length + fuel * instructionBound (k + 2) +
      (projector k).time (packedWord k v).length) w = some (true, result) ∧ result.SameContents (Tape.input v) := by
  obtain ⟨mid, simulated, output⟩ := M.fromBinary_run run
  obtain ⟨decoded, extracted, decodedContent⟩ := (projector k).machine_run (packedWord k v)
  rw [projector_run] at extracted decodedContent
  obtain ⟨result, joined, content⟩ := M.fromBinary.seq_run_on_word (projector k).machine simulated (output.trans ready) extracted
  exact ⟨result, joined, content.trans decodedContent⟩

theorem wordMachine_run (M : AlphabetMachine (k + 2)) {fuel : Nat} {w v : Word} {answer : Bool}
    (run : M.runFrom fuel M.start (binaryInput k w) = some (answer, binaryInput k v)) :
    ∃ result, M.wordMachine.run ((packer k).time w.length + fuel * instructionBound (k + 2) +
      (projector k).time (packedWord k v).length) w = some (true, result) ∧ result.SameContents (Tape.input v) :=
  M.wordMachine_run_of_contents run (AlphabetTape.encoded_binaryInput k v)

/-- Pack the binary input and run the directly indexed finite control. -/
def fromBinaryCompact (M : AlphabetMachine (k + 2)) : Machine := (packer k).machineCompact.seq M.compileCompact

theorem fromBinaryCompact_run (M : AlphabetMachine (k + 2)) {fuel : Nat} {w : Word} {out : AlphabetTape (k + 2)}
    {answer : Bool} (run : M.runFrom fuel M.start (binaryInput k w) = some (answer, out)) :
    ∃ result, M.fromBinaryCompact.run ((packer k).time w.length + fuel * instructionBound (k + 2)) w =
      some (answer, result) ∧ result.SameContents out.encoded := by
  obtain ⟨input, encoded, contents⟩ := (packer k).machineCompact_run w
  rw [packer_run] at encoded contents
  obtain ⟨target, simulated, targetContents⟩ := M.compileCompact_run run
  have ready := contents.trans (AlphabetTape.encoded_binaryInput k w).symm
  obtain ⟨result, simulatedOnInput, same⟩ := M.compileCompact.runFrom_sameContents ready.symm simulated
  exact ⟨result, (packer k).machineCompact.seq_runFrom M.compileCompact encoded simulatedOnInput,
    same.symm.trans targetContents⟩


end AlphabetMachine
end FO2PO.Statements
