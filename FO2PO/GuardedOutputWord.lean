import FO2PO.GuardedHeaderCount
import FO2PO.GuardedArityValidation
import FO2PO.ReductionComposition

/-! Erase the source header marks and the output sentinel, then decode the
packed target word on the ordinary three-symbol tape. -/
namespace FO2PO.Decoding.GuardedWord.OutputWord

open Statements

private abbrev WorkCell := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev cells (w : Word) := w.map bit
private def isBit (a : WorkCell) : Bool := a == bit false || a == bit true

abbrev clean : AlphabetMachine 7 where
  states := 8
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => if a = bodyStart then .step 2 a .left else .halt false
    | 2 => if a = HeaderCount.consumed then .step 2 0 .left
           else if a = 0 then .step 3 0 .right else .halt false
    | 3 => if a = 0 then .step 3 0 .right
           else if a = bodyStart then .step 4 0 .right else .halt false
    | 4 => if a = 0 then .step 4 0 .right
           else if isBit a then .step 5 a .stay else .halt false
    | 5 => if isBit a then .step 5 a .right
           else if a = Reserve.sentinel then .step 6 0 .left else .halt false
    | 6 => if isBit a then .step 6 a .left
           else if a = 0 then .step 7 0 .right else .halt false
    | _ => .halt true

private theorem skipRight (q : Fin 8) (count : Nat) (left right : List WorkCell)
    (command : clean.transition q 0 = .step q 0 .right) :
    clean.Steps count q (R left (List.replicate count 0 ++ right))
      q (R (List.replicate count 0 ++ left) right) := by
  simpa only [List.length_replicate, List.reverse_replicate, List.map_id] using
    (clean.sweepRight q id (List.replicate count 0) left right (fun a h => List.eq_of_mem_replicate h ▸ command))

private theorem eraseHeader (count : Nat) (first : WorkCell) (right : List WorkCell) :
    clean.Steps (2 * count + 4) 0
      (R (bodyStart :: (List.replicate count HeaderCount.consumed ++ [0])) (first :: right))
      4 (R (List.replicate (count + 2) 0) (first :: right)) := by
  let once := List.replicate count HeaderCount.consumed ++ [0]
  let blanked := List.replicate count (0 : WorkCell)
  have begin : clean.Steps 1 0 (R (bodyStart :: once) (first :: right)) 1 (L (bodyStart :: once) (first :: right)) :=
    .one (a := first) (d := .left) rfl
  have cross : clean.Steps 1 1 (L (bodyStart :: once) (first :: right)) 2 (L once (bodyStart :: first :: right)) :=
    .one (a := bodyStart) (d := .left) rfl
  have erase := clean.sweepLeft 2 (fun _ => 0) (List.replicate count HeaderCount.consumed) [0] (bodyStart :: first :: right) (by
    intro a ha
    obtain rfl := List.eq_of_mem_replicate ha
    rfl)
  simp only [List.length_replicate, List.map_const', List.length_reverse] at erase
  have turn : clean.Steps 1 2 (L [0] (blanked ++ bodyStart :: first :: right))
      3 (R [0] (blanked ++ bodyStart :: first :: right)) := .one (a := 0) (d := .right) rfl
  have back := skipRight 3 count [0] (bodyStart :: first :: right) rfl
  have final : clean.Steps 1 3 (R (blanked ++ [0]) (bodyStart :: first :: right))
      4 (R (List.replicate (count + 2) 0) (first :: right)) := by
    have blanks : blanked ++ [0] = List.replicate (count + 1) 0 := (List.replicate_succ').symm
    rw [blanks]
    exact .one (a := 0) (d := .right) rfl
  have trace := begin.trans (cross.trans (erase.trans (turn.trans (back.trans final))))
  have time : 1 + (1 + (count + (1 + (count + 1)))) = 2 * count + 4 := by omega
  rwa [time] at trace

private theorem eraseSentinel (w : Word) (left : Nat) (positive : 0 < w.length) :
    clean.Steps (2 * w.length + 3) 4 (R (List.replicate (left + 1) 0) (cells w ++ [Reserve.sentinel]))
      7 (R (List.replicate (left + 1) 0) (cells w ++ [0])) := by
  let blanked := List.replicate (left + 1) (0 : WorkCell)
  have enter : clean.Steps 1 4 (R blanked (cells w ++ [Reserve.sentinel])) 5 (R blanked (cells w ++ [Reserve.sentinel])) := by
    cases w with
    | nil => simp at positive
    | cons b rest =>
      apply AlphabetMachine.Steps.one (a := bit b) (d := .stay)
      cases b <;> rfl
  have toEnd := clean.sweepRight 5 id (cells w) blanked [Reserve.sentinel] (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  simp only [List.length_map, List.map_id, ← List.map_reverse] at toEnd
  have erase : clean.Steps 1 5 (R (cells w.reverse ++ blanked) [Reserve.sentinel])
      6 (L (cells w.reverse ++ blanked) [0]) := .one (a := 0) (d := .left) rfl
  have toStart := clean.sweepLeft 6 id (cells w.reverse) blanked [0] (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl)
  simp only [List.length_map, List.length_reverse, List.map_id, ← List.map_reverse, List.reverse_reverse] at toStart
  have first : clean.Steps 1 6 (L blanked (cells w ++ [0])) 7 (R blanked (cells w ++ [0])) :=
    .one (a := 0) (d := .right) rfl
  have trace := enter.trans (toEnd.trans (erase.trans (toStart.trans first)))
  have time : 1 + (w.length + (1 + (w.length + 1))) = 2 * w.length + 3 := by omega
  rwa [time] at trace

def cleanFuel (count space size : Nat) : Nat := 2 * count + space + 2 * size + 8

/-- Clean the work markers and stop at the first target bit. -/
theorem clean_run (count space : Nat) (w : Word) (positive : 0 < w.length) :
    clean.runFrom (cleanFuel count space w.length) clean.start
      (R (bodyStart :: (List.replicate count HeaderCount.consumed ++ [0]))
        (List.replicate space 0 ++ (cells w ++ [Reserve.sentinel]))) =
      some (true, (AlphabetTape.binaryInput 5 w).pad (space + (count + 2)) 1) := by
  let data := List.replicate space (0 : WorkCell) ++ (cells w ++ [Reserve.sentinel])
  have begin : clean.Steps (2 * count + 4) 0
      (R (bodyStart :: (List.replicate count HeaderCount.consumed ++ [0])) data)
      4 (R (List.replicate (count + 2) 0) data) := by
    cases shape : data with
    | nil => have length := congrArg List.length shape; simp [data] at length
    | cons first right => exact eraseHeader count first right
  have spaceRead := skipRight 4 space (List.replicate (count + 2) 0) (cells w ++ [Reserve.sentinel]) rfl
  rw [List.replicate_append_replicate] at spaceRead
  have finish := eraseSentinel w (space + (count + 1)) positive
  have sameLength : space + (count + 1) + 1 = space + (count + 2) := by omega
  rw [sameLength] at finish
  have trace := begin.trans (spaceRead.trans finish)
  have final : R (List.replicate (space + (count + 2)) 0) (cells w ++ [0]) =
      (AlphabetTape.binaryInput 5 w).pad (space + (count + 2)) 1 := by
    cases w with
    | nil => simp at positive
    | cons b rest => rfl
  rw [final] at trace
  exact trace.runFrom rfl (by unfold cleanFuel; omega)

def translate : AlphabetMachine 7 := HeaderCount.machine.link clean fun b => if b then some clean.start else none

def fuel (size : Nat) : Nat := HeaderCount.fuel size + cleanFuel size (OutputPrefix.workspace size + 1) (80 * size)

private theorem reduce_encode (p : Guarded.Guarded n) :
    reduce (encode n p) = encodeInput ⟨Guarded.signature n, Guarded.sentence p⟩ := by
  simp only [reduce, decode_encode]
  rfl

private theorem target_length (p : Guarded.Guarded n) :
    (reduce (encode n p)).length ≤ 80 * (encode n p).length := by
  have length := streamReduce_length_le (encode n p)
  rwa [streamReduce_eq_reduce] at length

theorem translate_run (p : Guarded.Guarded n) :
    let input := encode n p
    let target := reduce input
    ∃ padding, translate.runFrom (fuel input.length) translate.start (AlphabetTape.binaryInput 5 input) =
      some (true, (AlphabetTape.binaryInput 5 target).pad padding 1) := by
  dsimp only
  let input := encode n p
  let size := input.length
  let target := reduce input
  obtain ⟨space, upper, ran⟩ := HeaderCount.machine_run p
  rw [← reduce_encode p] at ran
  have positive : 0 < target.length := by
    rw [show target = encodeInput ⟨Guarded.signature n, Guarded.sentence p⟩ from reduce_encode p, OutputPrefix.payload_format]
    have prefixLen := EncodingBounds.encodeNat_length_ge (n + 1)
    simp only [List.length_append]
    omega
  have cleaned := clean_run n space target positive
  have joined := HeaderCount.machine.link_continue clean (fun b => if b then some clean.start else none) ran rfl cleaned
  have countBound : n ≤ size := by simp [size, input, encode]
  have sizeBound : target.length ≤ 80 * size := target_length p
  have cleanBound : cleanFuel n space target.length ≤ cleanFuel size (OutputPrefix.workspace size + 1) (80 * size) := by
    unfold cleanFuel
    change space ≤ OutputPrefix.workspace size + 1 at upper
    omega
  have bound : HeaderCount.fuel size + cleanFuel n space target.length ≤ fuel size := Nat.add_le_add_left cleanBound _
  obtain ⟨extra, time⟩ := Nat.exists_eq_add_of_le bound
  refine ⟨space + (n + 2), ?_⟩
  change translate.runFrom (fuel size) translate.start (AlphabetTape.binaryInput 5 input) = _
  rw [time]
  exact translate.runFrom_add joined extra

def machine : Machine := translate.wordMachine

def binaryFuel (size : Nat) : Nat := 56 * (size + 2) ^ 2 + 28 * fuel size + 21 * (640 * size + 2) ^ 2

theorem binaryFuel_polynomial : Complexity.HasPolyBound binaryFuel := by
  unfold binaryFuel fuel cleanFuel HeaderCount.fuel HeaderCount.lengthFuel HeaderCount.counterFuel HeaderCount.roundFuel
    OutputPrefix.fuel OutputPrefix.prefixFuel OutputPrefix.arityFuel OutputPrefix.arityRoundFuel OutputPrefix.workspace
    Reserve.bodyFuel Reserve.reserveSize OutputLoop.preparedFuel OutputLoop.iterationBound OutputJoin.fuel
  repeat' first
    | exact Complexity.HasPolyBound.argument
    | apply Complexity.HasPolyBound.const
    | apply Complexity.HasPolyBound.add
    | apply Complexity.HasPolyBound.mul
    | apply Complexity.HasPolyBound.pow

/-- From a canonical source formula, the three-symbol machine delivers the
exact target word and halts within an explicit polynomial budget. -/
theorem machine_run (p : Guarded.Guarded n) :
    let input := encode n p
    ∃ actual, machine.run (binaryFuel input.length) input = some (true, actual) ∧
      actual.SameContents (Tape.input (reduce input)) := by
  dsimp only
  let input := encode n p
  let target := reduce input
  obtain ⟨padding, execution⟩ := translate_run p
  obtain ⟨mid, ran, cleanContent⟩ := translate.fromBinary_run execution
  obtain ⟨decoded, decodeRun, decodeContent⟩ := (AlphabetMachine.projector 5).machine_run (AlphabetTape.packedWord 5 target)
  rw [AlphabetMachine.projector_run] at decodeRun decodeContent
  have content := cleanContent.trans (((AlphabetTape.binaryInput 5 target).encoded_pad padding 1).trans
    (AlphabetTape.encoded_binaryInput 5 target))
  obtain ⟨actual, joined, final⟩ := translate.fromBinary.seq_run_on_word (AlphabetMachine.projector 5).machine ran content decodeRun
  have packedLength : (AlphabetTape.packedWord 5 target).length ≤ 640 * input.length := by
    rw [AlphabetTape.packedWord_length]
    have bounded : target.length ≤ 80 * input.length := target_length p
    omega
  have decoder := (AlphabetMachine.projector 5).time_quadratic (AlphabetTape.packedWord 5 target).length
  change (AlphabetMachine.projector 5).time (AlphabetTape.packedWord 5 target).length ≤
    21 * ((AlphabetTape.packedWord 5 target).length + 2) ^ 2 at decoder
  have decodeBound := Nat.le_trans decoder (Nat.mul_le_mul_left 21 (Nat.pow_le_pow_left (Nat.add_le_add_right packedLength 2) 2))
  have packBound := (AlphabetMachine.packer 5).time_quadratic input.length
  have bound : (AlphabetMachine.packer 5).time input.length + fuel input.length * AlphabetMachine.instructionBound 7 +
      (AlphabetMachine.projector 5).time (AlphabetTape.packedWord 5 target).length ≤ binaryFuel input.length := by
    unfold binaryFuel
    change _ + fuel input.length * 28 + _ ≤ _
    rw [Nat.mul_comm (fuel input.length) 28]
    exact Nat.add_le_add (Nat.add_le_add_right packBound _) decodeBound
  exact ⟨actual, machine.run_mono bound joined, final.trans decodeContent⟩

theorem machine_correct_on_encoded (p : Guarded.Guarded n) :
    let input := encode n p
    ∃ actual, machine.run (binaryFuel input.length) input = some (true, actual) ∧
      (language input ↔ RawLanguage actual.output) ∧ (language input ↔ MonadicLanguage actual.output) := by
  obtain ⟨actual, ran, same⟩ := machine_run p
  have content := same.output_eq.trans (Tape.input_output _)
  refine ⟨actual, ran, ?_⟩
  rw [content]
  exact reduce_correct (encode n p)

theorem polynomial_correct_on_encoded :
    ∃ d, ∀ (n : Nat) (p : Guarded.Guarded n),
      let input := encode n p
      ∃ actual, machine.run (Complexity.poly d input.length) input = some (true, actual) ∧
        (language input ↔ RawLanguage actual.output) ∧ (language input ↔ MonadicLanguage actual.output) := by
  obtain ⟨d, budget⟩ := binaryFuel_polynomial
  refine ⟨d, fun n p => ?_⟩
  obtain ⟨actual, ran, raw, monadic⟩ := machine_correct_on_encoded p
  exact ⟨actual, machine.run_mono (budget (encode n p).length) ran, raw, monadic⟩

/-- Transfer one checked input to the translator, or retain the empty output
of the rejecting validator. -/
theorem validated_run (validator : Machine) (work : Nat) (w : Word) (accepted : Bool) (middle : Tape)
    (checked : validator.run work w = some (accepted, middle))
    (valid : accepted = true ↔ ∃ (n : Nat) (p : Guarded.Guarded n), encode n p = w)
    (preserve : accepted = true → middle.SameContents (Tape.input w)) (clear : accepted = false → middle.output = []) :
    ∃ out, (validator.seqWhen machine id).run (work + binaryFuel w.length) w = some (accepted, out) ∧ out.output = reduce w := by
  let composed := validator.seqWhen machine id
  cases accepted with
  | false =>
    have absent : decode w = none := by
      cases decoded : decode w with
      | none => rfl
      | some result =>
        obtain ⟨n, p⟩ := result
        have yes := valid.mpr ⟨n, p, decode_eq_some_iff.mp decoded⟩
        contradiction
    have halted := validator.seqWhen_stop machine id checked rfl
    exact ⟨middle, composed.run_mono (Nat.le_add_right work _) halted, by rw [clear rfl, reduce, absent]⟩
  | true =>
    obtain ⟨n, p, rfl⟩ := valid.mp rfl
    obtain ⟨out, translated, same⟩ := machine_run p
    obtain ⟨actual, ran, final⟩ := machine.runFrom_sameContents (preserve rfl).symm translated
    have joined := validator.seqWhen_continue machine id checked rfl ran
    exact ⟨actual, joined, (final.symm.trans same).output_eq.trans (Tape.input_output _)⟩

/-- A validator that preserves accepted words and clears rejected words can
precede the translator to obtain the reductions on all binary words. -/
theorem polyTimeManyOne_of_validator (validator : Machine) (degree : Nat)
    (validate : ∀ w, ∃ answer middle,
      validator.run (Complexity.poly degree w.length) w = some (answer, middle) ∧
      (answer = true ↔ ∃ (n : Nat) (p : Guarded.Guarded n), encode n p = w) ∧
      (answer = true → middle.SameContents (Tape.input w)) ∧
      (answer = false → middle.output = [])) :
    PolyTimeManyOne language RawLanguage ∧ PolyTimeManyOne language MonadicLanguage := by
  let composed := validator.seqWhen machine id
  have before : Complexity.HasPolyBound (Complexity.poly degree) := ⟨degree, fun _ => Nat.le_refl _⟩
  obtain ⟨d, budget⟩ := Complexity.HasPolyBound.add before binaryFuel_polynomial
  have exactOutput (w : Word) : ∃ a out, composed.run (Complexity.poly d w.length) w = some (a, out) ∧ out.output = reduce w := by
    obtain ⟨a, middle, checked, valid, preserve, clear⟩ := validate w
    obtain ⟨out, ran, target⟩ := validated_run validator _ w a middle checked valid preserve clear
    exact ⟨a, out, composed.run_mono (budget w.length) ran, target⟩
  constructor
  · refine ⟨composed, d, fun w => ?_⟩
    obtain ⟨a, out, ran, word⟩ := exactOutput w
    exact ⟨a, out, ran, by rw [word]; exact (reduce_correct w).1⟩
  · refine ⟨composed, d, fun w => ?_⟩
    obtain ⟨a, out, ran, word⟩ := exactOutput w
    exact ⟨a, out, ran, by rw [word]; exact (reduce_correct w).2⟩

end FO2PO.Decoding.GuardedWord.OutputWord

namespace FO2PO.Decoding.GuardedWord.ArityValidation

open Statements

def checkedTranslation : Machine := machine.seqWhen OutputWord.machine id

def checkedFuel (size : Nat) : Nat := binaryFuel size + OutputWord.binaryFuel size

theorem checkedFuel_polynomial : Complexity.HasPolyBound checkedFuel :=
  Complexity.HasPolyBound.add binaryFuel_polynomial OutputWord.binaryFuel_polynomial

/-- Accept exactly the formula encodings in a stream of canonical, in-range
tokens and return the exact reduction word on the same binary tape. -/
theorem checkedTranslation_run (tokens : List (Token n)) :
    let input := List.replicate n true ++ false :: tokens.flatMap Token.source
    ∃ accepted out, checkedTranslation.run (checkedFuel input.length) input = some (accepted, out) ∧
      out.output = reduce input ∧ (accepted = true ↔ ∃ (m : Nat) (p : Guarded.Guarded m), encode m p = input) := by
  dsimp only
  let input := List.replicate n true ++ false :: tokens.flatMap Token.source
  obtain ⟨accepted, middle, ran, valid, kept, clear⟩ := machine_run tokens
  have h := OutputWord.validated_run machine (binaryFuel input.length) input accepted middle ran valid kept clear
  obtain ⟨out, executed, target⟩ := h
  refine ⟨accepted, out, ?_, target, valid⟩
  simpa only [checkedTranslation, checkedFuel] using executed

/-- A missing vocabulary separator or a body with no canonical tokenization
    produces exactly the reduction's empty output within the same bound. -/
theorem checkedTranslation_lexically_invalid (input : Word)
    (bad : unary input = none ∨ ∃ (count : Nat) (body : Word), unary input = some (count, body) ∧
      ¬ ∃ (n : Nat) (tokens : List (Token n)), body = tokens.flatMap Token.source) :
    ∃ out, checkedTranslation.run (checkedFuel input.length) input = some (false, out) ∧
      out.output = [] ∧ out.output = reduce input := by
  have stopped : ∃ out, machine.run (binaryFuel input.length) input = some (false, out) ∧ out.output = [] := by
    rcases bad with missing | ⟨count, body, header, malformed⟩
    · exact machine_missing_header input missing
    · exact machine_malformed_body input count body header malformed
  have invalid : ¬ ∃ (n : Nat) (p : Guarded.Guarded n), encode n p = input := by
    rintro ⟨n, p, rfl⟩
    rcases bad with missing | ⟨count, body, header, malformed⟩
    · simp [encode] at missing
    · simp only [encode, unary_replicate, Option.some.injEq, Prod.mk.injEq] at header
      have scanned := (scan_iff_formula (input := encodeSyntax p)).mpr ⟨p, rfl, rfl⟩
      obtain ⟨tokens, _, source, _, _, _⟩ := scan_plan scanned
      exact malformed ⟨n, tokens, header.2.symm.trans source.symm⟩
  obtain ⟨middle, halted, empty⟩ := stopped
  have absent : decode input = none := by
    cases decoded : decode input with
    | none => rfl
    | some result =>
      obtain ⟨n, p⟩ := result
      exact False.elim (invalid ⟨n, p, decode_eq_some_iff.mp decoded⟩)
  have word : reduce input = [] := by rw [reduce, absent]
  have rejected : checkedTranslation.run (binaryFuel input.length) input = some (false, middle) :=
    machine.seqWhen_stop OutputWord.machine id halted rfl
  have budget : binaryFuel input.length ≤ checkedFuel input.length := Nat.le_add_right _ _
  exact ⟨middle, checkedTranslation.run_mono budget rejected, empty, empty.trans word.symm⟩

/-- The same single-tape machine returns the exact reduction on every binary word. -/
theorem checkedTranslation_total (input : Word) :
    ∃ accepted out, checkedTranslation.run (checkedFuel input.length) input = some (accepted, out) ∧
      out.output = reduce input ∧ (accepted = true ↔ ∃ (n : Nat) (p : Guarded.Guarded n), encode n p = input) := by
  obtain ⟨accepted, middle, checked, valid, kept, empty⟩ := machine_total input
  obtain ⟨out, ran, output⟩ := OutputWord.validated_run machine (binaryFuel input.length) input accepted middle
    checked valid kept empty
  exact ⟨accepted, out, ran, output, valid⟩

/-- The guarded language reduces to both versions of the partial-order language
    in polynomial time on the specified three-symbol tape model. -/
theorem polyTimeManyOne : PolyTimeManyOne language RawLanguage ∧ PolyTimeManyOne language MonadicLanguage := by
  obtain ⟨degree, bound⟩ := binaryFuel_polynomial
  apply OutputWord.polyTimeManyOne_of_validator machine degree
  intro input
  obtain ⟨accepted, out, ran, valid, preserved, empty⟩ := machine_total input
  exact ⟨accepted, out, machine.run_mono (bound input.length) ran, valid, preserved, empty⟩

/-- Hardness of the encoded guarded source transfers to both partial-order languages. -/
theorem hardness_of_guarded (hard : TwoEXPTIMEHard language) :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage :=
  ⟨hard.transfer polyTimeManyOne.1, hard.transfer polyTimeManyOne.2⟩

end FO2PO.Decoding.GuardedWord.ArityValidation
