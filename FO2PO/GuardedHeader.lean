import FO2PO.AlphabetProgram
import FO2PO.AlphabetCodec
import FO2PO.Decoding
import FO2PO.NumeralBoundary

/-! Find and mark the boundary between the unary signature count and the guarded body. -/
namespace FO2PO.Decoding.GuardedWord

open Statements

private abbrev dataZero : Cell 7 := 1
private abbrev dataOne : Cell 7 := 2
def headerMark : Cell 7 := 3

abbrev locateHeaderWith (mark : Cell 7) : AlphabetMachine 7 where
  states := 2
  start := 0
  transition q a :=
    if q.val = 1 then .halt true
    else if a = dataOne then .step 0 a .right
    else if a = dataZero then .step 1 mark .right
    else .halt false

abbrev locateHeader : AlphabetMachine 7 := locateHeaderWith headerMark

def markedHeaderWith (mark : Cell 7) (n : Nat) (body : Word) : AlphabetTape 7 :=
  AlphabetTape.pointRight (mark :: List.replicate n dataOne) (body.map (AlphabetTape.binaryCell 5))

def markedHeader := markedHeaderWith headerMark

theorem locateHeaderWith_framed_run (mark : Cell 7) (n : Nat) (body : List (Cell 7)) :
    (locateHeaderWith mark).runFrom (n + 2) (locateHeaderWith mark).start
      (AlphabetTape.pointRight [] (List.replicate n dataOne ++ dataZero :: body)) =
      some (true, AlphabetTape.pointRight (mark :: List.replicate n dataOne) body) := by
  have onOne : ∀ a ∈ List.replicate n dataOne, (locateHeaderWith mark).transition 0 a = .step 0 (id a) .right := by
    intro a ha
    have equal := List.eq_of_mem_replicate ha
    subst a
    rfl
  have read := (locateHeaderWith mark).sweepRight 0 id (List.replicate n dataOne) [] (dataZero :: body) onOne
  simp only [List.length_replicate, List.reverse_replicate, List.map_id, List.append_nil] at read
  have step : (locateHeaderWith mark).Steps 1 0 (AlphabetTape.pointRight (List.replicate n dataOne) (dataZero :: body))
      1 (AlphabetTape.pointRight (mark :: List.replicate n dataOne) body) := .one (a := mark) (d := .right) rfl
  exact (read.trans step).runFrom rfl (Nat.le_refl _)

theorem locateHeaderWith_run (mark : Cell 7) (n : Nat) (body : Word) :
    (locateHeaderWith mark).runFrom (n + 2) (locateHeaderWith mark).start
      (AlphabetTape.binaryInput 5 (List.replicate n true ++ false :: body)) =
      some (true, markedHeaderWith mark n body) := by
  rw [AlphabetTape.binaryInput_pointRight, List.map_append, List.map_replicate, List.map_cons]
  exact locateHeaderWith_framed_run mark n (body.map (AlphabetTape.binaryCell 5))

theorem locateHeader_run (n : Nat) (body : Word) :
    locateHeader.runFrom (n + 2) locateHeader.start (AlphabetTape.binaryInput 5 (List.replicate n true ++ false :: body)) =
      some (true, markedHeader n body) := locateHeaderWith_run headerMark n body

private theorem headerBudget (input : Word) (n : Nat) (size : n ≤ input.length) :
    (AlphabetMachine.packer 5).time input.length + (n + 2) * AlphabetMachine.instructionBound 7 ≤
      84 * (input.length + 2) ^ 2 := by
  have encode : (AlphabetMachine.packer 5).time input.length ≤ 56 * (input.length + 2) ^ 2 :=
    (AlphabetMachine.packer 5).time_quadratic input.length
  have steps : n + 2 ≤ (input.length + 2) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have move : (n + 2) * 28 ≤ 28 * (input.length + 2) ^ 2 := by
    rw [Nat.mul_comm (n + 2) 28]
    exact Nat.mul_le_mul_left _ steps
  change (AlphabetMachine.packer 5).time input.length + (n + 2) * 28 ≤ _
  omega

/-- On a raw binary input, the compiled machine marks the signature boundary,
leaves the body in place and stops at its first cell. -/
theorem locateHeader_binary_run (n : Nat) (body : Word) :
    let input := List.replicate n true ++ false :: body
    ∃ out, locateHeader.fromBinary.run (84 * (input.length + 2) ^ 2) input = some (true, out) ∧
      out.SameContents (markedHeader n body).encoded := by
  let input := List.replicate n true ++ false :: body
  obtain ⟨out, run, stays⟩ := locateHeader.fromBinary_run (locateHeader_run n body)
  have total := headerBudget input n (by simp [input])
  exact ⟨out, locateHeader.fromBinary.run_mono total run, stays⟩

theorem locateHeaderWith_missing_framed_run (mark : Cell 7) (n : Nat) (right : List (Cell 7))
    (blank : (AlphabetTape.pointRight [] right).head = 0) :
    (locateHeaderWith mark).runFrom (n + 2) (locateHeaderWith mark).start
      (AlphabetTape.pointRight [] (List.replicate n dataOne ++ right)) =
      some (false, AlphabetTape.pointRight (List.replicate n dataOne) right) := by
  have each : ∀ a ∈ List.replicate n dataOne, (locateHeaderWith mark).transition 0 a = .step 0 (id a) .right := by
    intro a ha
    have equal := List.eq_of_mem_replicate ha
    subst a
    rfl
  have trace := (locateHeaderWith mark).sweepRight 0 id (List.replicate n dataOne) [] right each
  simp only [List.length_replicate, List.reverse_replicate, List.map_id, List.append_nil] at trace
  have stop : (locateHeaderWith mark).transition 0 (AlphabetTape.pointRight (List.replicate n dataOne) right).head = .halt false := by
    change (locateHeaderWith mark).transition 0 (AlphabetTape.pointRight [] right).head = _
    rw [blank]
    rfl
  exact trace.runFrom stop (Nat.le_succ _)

private theorem locateHeader_missing (n : Nat) :
    locateHeader.runFrom (n + 2) locateHeader.start (AlphabetTape.binaryInput 5 (List.replicate n true)) =
      some (false, AlphabetTape.pointRight (List.replicate n dataOne) []) := by
  rw [AlphabetTape.binaryInput_pointRight, List.map_replicate]
  have ran := locateHeaderWith_missing_framed_run headerMark n [] rfl
  simp only [List.append_nil] at ran
  exact ran

theorem locateHeader_binary_correct (input : Word) :
    ∃ answer out, locateHeader.fromBinary.run (84 * (input.length + 2) ^ 2) input = some (answer, out) ∧
      match unary input with
      | none => answer = false
      | some (n, body) => answer = true ∧ out.SameContents (markedHeader n body).encoded := by
  cases read : unary input with
  | none =>
    let n := input.length
    have form : input = List.replicate n true := unary_none_eq_replicate read
    obtain ⟨out, run, _⟩ := locateHeader.fromBinary_run (locateHeader_missing n)
    rw [← form] at run
    exact ⟨false, out, locateHeader.fromBinary.run_mono (headerBudget input n (Nat.le_refl _)) run, rfl⟩
  | some result =>
    obtain ⟨n, body⟩ := result
    obtain ⟨out, run, same⟩ := locateHeader_binary_run n body
    rw [← unary_eq_some read] at run
    exact ⟨true, out, run, rfl, same⟩

def locateFirstField : Machine := locateHeader.fromBinary.seq NumeralBoundary.lexer.compile

/-- Start at the raw input, mark the signature boundary and read the first
complete numeric field of the body without re-encoding the intervening tape. -/
theorem locateFirstField_run (n value : Nat) (suffix : Word) :
    let input := List.replicate n true ++ false :: (encodeNat value ++ suffix)
    let lexTime := NumeralBoundary.fuel (EncodedSuccessor.payload value).length * AlphabetMachine.instructionBound 7
    let last := AlphabetTape.pointRight
      ((encodeNat value).reverse.map (AlphabetTape.binaryCell 5) ++ headerMark :: List.replicate n dataOne)
      (suffix.map (AlphabetTape.binaryCell 5))
    ∃ out, locateFirstField.run (84 * (input.length + 2) ^ 2 + lexTime) input = some (true, out) ∧
      out.SameContents last.encoded := by
  dsimp only
  obtain ⟨middle, before, ready⟩ := locateHeader_binary_run n (encodeNat value ++ suffix)
  obtain ⟨expected, after, boundary⟩ := NumeralBoundary.compiled_lexer_run value (List.replicate n dataOne) suffix
  obtain ⟨out, digested, same⟩ := NumeralBoundary.lexer.compile.runFrom_sameContents ready.symm after
  exact ⟨out, locateHeader.fromBinary.seq_runFrom NumeralBoundary.lexer.compile before digested,
    same.symm.trans boundary⟩

end FO2PO.Decoding.GuardedWord
