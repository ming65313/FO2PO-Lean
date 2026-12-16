import FO2PO.GuardedProgramComposition
import FO2PO.GuardedInputLookup
import FO2PO.TableauBiasTape

/-! Check a claim about row zero from the original biased address.
The two scans choose the blank case or the appropriate input lookup,
including the initial machine state at address zero. -/
namespace FO2PO.Guarded.Alternation.InitialCell

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open Subroutine

private def lookup (M : Machine) (wanted : AlternatingTableau.Cell M.states) (origin : Bool) :=
  InputLookup.program (InputLookup.cellTest M wanted origin)

private def choices (M : Machine) (wanted : AlternatingTableau.Cell M.states) : Program 60 5 :=
  (lookup M wanted false).sum (lookup M wanted true)

private def intoChoice (origin : Bool) (q : Fin 30) : Fin 60 :=
  if origin then q.natAdd 30 else q.castAdd 30

private theorem choiceEmbedding (M : Machine) (wanted : AlternatingTableau.Cell M.states) (origin : Bool) :
    Embedding (lookup M wanted origin) (choices M wanted) (intoChoice origin) := by
  cases origin with
  | false => exact (lookup M wanted false).sum_left (lookup M wanted true)
  | true => exact (lookup M wanted false).sum_right (lookup M wanted true)

private def afterZero (M : Machine) (wanted : AlternatingTableau.Cell M.states) (origin : Bool) : Fin 60 :=
  intoChoice origin (lookup M wanted origin).start

private def testIndex (M : Machine) (wanted : AlternatingTableau.Cell M.states) : Program 66 5 :=
  (choices M wanted).withPrefix zeroMachine (afterZero M wanted)

private def blankAnswer (M : Machine) (wanted : AlternatingTableau.Cell M.states) : Bool :=
  InputLookup.cellTest M wanted false none

private def blankProgram (answer : Bool) : Program 1 5 where
  kind _ := if answer then .accept else .reject
  transition q a _ := ⟨a, q, .stay⟩
  start := 0
  blank := 0
  inputSymbol b := if b then 2 else 1

private def dispatch (M : Machine) (wanted : AlternatingTableau.Cell M.states) : Program 67 5 :=
  (testIndex M wanted).sum (blankProgram (blankAnswer M wanted))

private def afterBias (M : Machine) (wanted : AlternatingTableau.Cell M.states) (inside : Bool) : Fin 67 :=
  if inside then (testIndex M wanted).start.castAdd 1 else (0 : Fin 1).natAdd 66

def program (M : Machine) (wanted : AlternatingTableau.Cell M.states) : Program 76 5 :=
  (dispatch M wanted).withPrefix biasMachine (afterBias M wanted)

def budget (width length : Nat) : Nat := 4 * width + 8 + InputLookup.budget width 0 length

private theorem testIndex_segment (M : Machine) (wanted : AlternatingTableau.Cell M.states)
    (left right : List (Cell 4)) (index input : Word)
    (fits : span (InputLookup.tape left index 0 input right) = 2 ^ width) :
    let p := testIndex M wanted
    let start := config (InputLookup.tape left index 0 input right) fits p.start
    let result := InputLookup.cellTest M wanted (decide (value index = 0)) input[value index]?
    ∃ count ≤ 2 * index.length + 3 + InputLookup.budget index.length 0 input.length,
      ∃ dest : Config width 66 5, Segment p count start dest ∧ p.kind dest.state = if result then .accept else .reject := by
  let origin := decide (value index = 0)
  let test := InputLookup.cellTest M wanted origin
  obtain ⟨testSteps, testBound, testPath⟩ := run_segment zeroMachine
    ((choices M wanted).prefixInstalled zeroMachine (afterZero M wanted))
    fits fits (run_zero index left (inputTail 0 input right))
  obtain ⟨lookupSteps, lookupBound, dest, reads, halted⟩ :=
    InputLookup.lookup_terminal_segment test left right index 0 input fits
  let inDispatch := choiceEmbedding M wanted origin
  let tail := (choices M wanted).prefix_tail zeroMachine (afterZero M wanted)
  have selected := (reads.mapState inDispatch).mapState tail
  simp only [config_mapState] at selected
  refine ⟨testSteps + lookupSteps, by omega, _, testPath.trans selected, ?_⟩
  exact (tail.kind _).trans ((inDispatch.kind _).trans halted)

theorem check_segment (M : Machine) (wanted : AlternatingTableau.Cell M.states)
    (left right : List (Cell 4)) (exponent : Nat) (input address : Word)
    (addressWidth : address.length = exponent + 3)
    (fits : span (InputLookup.tape left address 0 input right) = 2 ^ width) :
    let p := program M wanted
    let start := config (InputLookup.tape left address 0 input right) fits p.start
    let result := decide (wanted = (AlternatingTableau.initial M input).observe
      (AlternatingTableau.Binary.position (2 ^ exponent) (value address)))
    ∃ count ≤ budget address.length input.length, ∃ dest : Config width 76 5,
      Segment p count start dest ∧ p.kind dest.state = if result then .accept else .reject := by
  let index := removeBias exponent address
  let written := InputLookup.tape left index 0 input right
  have length : index.length = address.length := removeBias_length exponent address
  have fitsWritten : span written = 2 ^ width := by
    change span (InputLookup.tape left index 0 input right) = _
    simpa only [InputLookup.span_tape, length] using fits
  let rest := dispatch M wanted
  let continuation := afterBias M wanted
  obtain ⟨count, bound, prefixPath⟩ := run_segment biasMachine (rest.prefixInstalled biasMachine continuation)
    fits fitsWritten (run_bias exponent address addressWidth left (inputTail 0 input right))
  have source := AlternatingTableau.Binary.initial_cell_at_address M input (2 ^ exponent) (value address)
  by_cases inTape : 2 * 2 ^ exponent ≤ value address
  · have negative : ¬value address < 2 * 2 ^ exponent := by omega
    have indexValue : value index = value address - 2 * 2 ^ exponent :=
      removeBias_value exponent address addressWidth inTape
    have origin : (value address - 2 * 2 ^ exponent = 0) ↔ value address = 2 * 2 ^ exponent := by omega
    have result : InputLookup.cellTest M wanted (decide (value index = 0)) input[value index]? =
        decide (wanted = (AlternatingTableau.initial M input).observe
          (AlternatingTableau.Binary.position (2 ^ exponent) (value address))) := by
      rw [source, ite_eq_right negative]
      simp only [InputLookup.cellTest, decide_eq_true_eq, origin, indexValue]
    obtain ⟨checks, checkBound, dest, subPath, halted⟩ :=
      testIndex_segment M wanted left right index input fitsWritten
    let inDispatch := (testIndex M wanted).sum_left (blankProgram (blankAnswer M wanted))
    let inProgram := rest.prefix_tail biasMachine continuation
    have reads := (subPath.mapState inDispatch).mapState inProgram
    simp only [config_mapState] at reads
    simp only [Program.prefixInstalled, continuation, afterBias, inTape, decide_true, ↓reduceIte] at prefixPath
    refine ⟨count + checks, ?_, _, prefixPath.trans reads, ?_⟩
    · unfold budget
      rw [length] at checkBound
      omega
    · exact (inProgram.kind _).trans ((inDispatch.kind _).trans (by simpa only [result] using halted))
  · have negative : value address < 2 * 2 ^ exponent := by omega
    have offOrigin : value address ≠ 2 * 2 ^ exponent := by omega
    have result : blankAnswer M wanted = decide (wanted = (AlternatingTableau.initial M input).observe
        (AlternatingTableau.Binary.position (2 ^ exponent) (value address))) := by
      rw [source, ite_eq_left negative, ite_eq_right offOrigin]
      rfl
    let inDispatch := (testIndex M wanted).sum_right (blankProgram (blankAnswer M wanted))
    let inProgram := rest.prefix_tail biasMachine continuation
    have halted := (inProgram.kind ((0 : Fin 1).natAdd 66)).trans (inDispatch.kind (0 : Fin 1))
    simp only [Program.prefixInstalled, continuation, afterBias, inTape, decide_false, Bool.false_eq_true, ↓reduceIte]
      at prefixPath
    refine ⟨count, by unfold budget; omega, _, prefixPath, ?_⟩
    exact halted.trans (by simp only [blankProgram, result])

theorem check_correct (M : Machine) (wanted : AlternatingTableau.Cell M.states)
    (left right : List (Cell 4)) (exponent : Nat) (input address : Word)
    (addressWidth : address.length = exponent + 3)
    (fits : span (InputLookup.tape left address 0 input right) = 2 ^ width) :
    let p := program M wanted
    let start := config (InputLookup.tape left address 0 input right) fits p.start
    (Accepts p start ↔ wanted = (AlternatingTableau.initial M input).observe
      (AlternatingTableau.Binary.position (2 ^ exponent) (value address))) ∧
      ∀ steps q, ReachableIn p start steps q → steps ≤ budget address.length input.length := by
  obtain ⟨count, bound, dest, path, halt⟩ := check_segment M wanted left right exponent input address addressWidth fits
  have correct := path.correct halt
  refine ⟨?_, fun _ _ reachable => Nat.le_trans (correct.2 _ _ reachable) bound⟩
  simpa only [decide_eq_true_eq] using correct.1

theorem claim_zero_correct (M : Machine) (wanted : AlternatingTableau.Cell M.states)
    (left right : List (Cell 4)) (exponent : Nat) (input address : Word)
    (addressWidth : address.length = exponent + 3)
    (fits : span (InputLookup.tape left address 0 input right) = 2 ^ width) :
    let p := program M wanted
    Accepts p (config (InputLookup.tape left address 0 input right) fits p.start) ↔
      AlternatingTableau.Binary.Accepts (AlternatingTableau.Binary.execute M input (2 ^ exponent))
        ⟨.claim wanted, 0, value address⟩ := by
  have binary := AlternatingTableau.Binary.claim_accepts_iff M input (2 ^ exponent) 0 (value address) wanted (by omega)
  have verifies := AlternatingTableau.verify_iff_observe M (AlternatingTableau.initial M input) 0
    (AlternatingTableau.Binary.position (2 ^ exponent) (value address)) wanted
  exact (check_correct M wanted left right exponent input address addressWidth fits).1.trans
    (verifies.symm.trans binary.symm)

end FO2PO.Guarded.Alternation.InitialCell
