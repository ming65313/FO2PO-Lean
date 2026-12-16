import FO2PO.GuardedFormulaRuleMachine
import FO2PO.GuardedLowerBound

/-! Assemble the complete binary formula writer once the prefix setup and
suffix writer have been implemented. The middle stage is the verified
input stream, and the alphabet conversion is accounted for in the time bound. -/
namespace FO2PO.Decoding.GuardedWord.FormulaAssembly

open FO2PO.Statements
open FO2PO.Guarded.Alternation
open FormulaInputStream FormulaThresholdDescent

def afterStreamTape (P : Program states symbols) (width gap : Nat) (w : Word) : AlphabetTape 7 :=
  inputTape width w.length w [] [] gap
    (instancePrefix P width ++ (w.zipIdx).flatMap (fun e => inputChunk P width e.2 e.1)) []

structure StartWriter (P : Program states symbols) (widthDegree : Nat) where
  machine : AlphabetMachine 7
  timeDegree : Nat
  run : ∀ w : Word, ∃ answer padding,
    machine.runFrom (Complexity.poly timeDegree w.length) machine.start (AlphabetTape.binaryInput 5 w) =
      some (answer, (initialStreamTape P (Complexity.poly widthDegree w.length) w).pad 0 padding)

structure FinishWriter (P : Program states symbols) (widthDegree : Nat) where
  machine : AlphabetMachine 7
  timeDegree : Nat
  run : ∀ (w : Word) (gap : Nat) (start : AlphabetTape 7),
    gap ≤ finalStreamGapBound P (Complexity.poly widthDegree w.length) w.length →
    start.encoded.SameContents (afterStreamTape P (Complexity.poly widthDegree w.length) gap w).encoded →
    ∃ answer result,
      machine.runFrom (Complexity.poly timeDegree w.length) machine.start start = some (answer, result) ∧
      result.encoded.SameContents (Tape.input (AlphabetTape.packedWord 5 (encodeInstance P (Complexity.poly widthDegree) w)))

/-- The suffix appender can leave its result in the formula-work layout.
The already verified output cleanup will erase the work fields. -/
structure SuffixAppender (P : Program states symbols) (widthDegree : Nat) where
  machine : AlphabetMachine 7
  timeDegree : Nat
  gapDegree : Nat
  run : ∀ (w : Word) (gap : Nat) (start : AlphabetTape 7),
    gap ≤ finalStreamGapBound P (Complexity.poly widthDegree w.length) w.length →
    start.encoded.SameContents (afterStreamTape P (Complexity.poly widthDegree w.length) gap w).encoded →
    ∃ answer lastGap padding, lastGap ≤ Complexity.poly gapDegree w.length ∧
      machine.runFrom (Complexity.poly timeDegree w.length) machine.start start =
        some (answer, (inputTape (Complexity.poly widthDegree w.length) w.length w [] [] lastGap
          (encodeInstance P (Complexity.poly widthDegree) w) []).pad 0 padding)

private abbrev thenRun (A B : AlphabetMachine 7) : AlphabetMachine 7 :=
  A.link B (fun _ => some B.start)


theorem finishOfAppender {P : Program states symbols} {widthDegree : Nat}
    (suffix : SuffixAppender P widthDegree) : Nonempty (FinishWriter P widthDegree) := by
  let width := Complexity.poly widthDegree
  let cost : Nat → Nat := fun n =>
    Complexity.poly suffix.timeDegree n + (2 * (width n + n) + (2 * (width n + 8) + 3) +
      Complexity.poly suffix.gapDegree n + 8)
  have widthPoly : Complexity.HasPolyBound width := ⟨_, fun _ => Nat.le_refl _⟩
  have timePoly : Complexity.HasPolyBound (Complexity.poly suffix.timeDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  have gapPoly : Complexity.HasPolyBound (Complexity.poly suffix.gapDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  have costPoly : Complexity.HasPolyBound cost := by
    change Complexity.HasPolyBound (fun n => Complexity.poly suffix.timeDegree n +
      (2 * (width n + n) + (2 * (width n + 8) + 3) + Complexity.poly suffix.gapDegree n + 8))
    exact timePoly.add ((((((Complexity.HasPolyBound.const 2).mul
      (widthPoly.add Complexity.HasPolyBound.argument)).add
      (((Complexity.HasPolyBound.const 2).mul (widthPoly.add (Complexity.HasPolyBound.const 8))).add
        (Complexity.HasPolyBound.const 3))).add gapPoly).add (Complexity.HasPolyBound.const 8)))
  obtain ⟨degree, within⟩ := costPoly
  refine ⟨⟨thenRun suffix.machine exposeOutput, degree, ?_⟩⟩
  intro w gap start gapBound ready
  obtain ⟨answer, lastGap, padding, lastGapBound, extended⟩ := suffix.run w gap start gapBound ready
  obtain ⟨output, clean, contents⟩ := run_expose_output (width w.length) w.length lastGap w
    (encodeInstance P width w)
  obtain ⟨leftover, paddedClean⟩ := exposeOutput.runFrom_pad_right padding clean
  have joined := suffix.machine.link_continue exposeOutput (fun _ => some exposeOutput.start) extended rfl paddedClean
  have cleanupBound : exposeFuel (width w.length) w.length lastGap ≤
      2 * (width w.length + w.length) + (2 * (width w.length + 8) + 3) + Complexity.poly suffix.gapDegree w.length + 8 := by
    have h := EncodingBounds.encodeNat_length_le (width w.length + 8)
    unfold exposeFuel
    omega
  have total := Nat.le_trans (Nat.add_le_add_left cleanupBound (Complexity.poly suffix.timeDegree w.length))
    (within w.length)
  exact ⟨true, output.pad 0 leftover, (thenRun suffix.machine exposeOutput).runFrom_le joined total,
    (AlphabetTape.encoded_pad output 0 leftover).trans contents⟩

def assembled (P : Program states symbols) {widthDegree : Nat}
    (head : StartWriter P widthDegree) (tail : FinishWriter P widthDegree) : AlphabetMachine 7 :=
  thenRun (thenRun head.machine (streamMachine P)) tail.machine

theorem run_assembled (P : Program states symbols) {widthDegree : Nat}
    (head : StartWriter P widthDegree) (tail : FinishWriter P widthDegree) :
    ∃ timeDegree, ∀ w : Word, ∃ answer tape,
      (assembled P head tail).runFrom (Complexity.poly timeDegree w.length)
        (assembled P head tail).start (AlphabetTape.binaryInput 5 w) = some (answer, tape) ∧
      tape.encoded.SameContents (Tape.input (AlphabetTape.packedWord 5 (encodeInstance P (Complexity.poly widthDegree) w))) := by
  obtain ⟨middleDegree, middle⟩ := run_word_from_prepared P widthDegree
  have hb : Complexity.HasPolyBound (Complexity.poly head.timeDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  have hm : Complexity.HasPolyBound (Complexity.poly middleDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  have he : Complexity.HasPolyBound (Complexity.poly tail.timeDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨timeDegree, within⟩ := (hb.add hm).add he
  refine ⟨timeDegree, fun w => ?_⟩
  obtain ⟨answer, padding, prepares⟩ := head.run w
  obtain ⟨gap, interim, gapBound, writes, shape⟩ := middle w
  obtain ⟨leftover, paddedWrites⟩ := (streamMachine P).runFrom_pad_right padding writes
  obtain ⟨lastBit, tape, finishes, output⟩ := tail.run w gap (interim.pad 0 leftover) gapBound
    ((AlphabetTape.encoded_pad interim 0 leftover).trans shape)
  have withInput := head.machine.link_continue (streamMachine P) (fun _ => some (streamMachine P).start)
    prepares rfl paddedWrites
  have all := (thenRun head.machine (streamMachine P)).link_continue tail.machine
    (fun _ => some tail.machine.start) withInput rfl finishes
  exact ⟨lastBit, tape, (assembled P head tail).runFrom_le all (within w.length), output⟩

private theorem compile_writer (M : AlphabetMachine 7) (word : Word → Word) (degree lengthDegree : Nat)
    (runs : ∀ w : Word, ∃ answer tape,
      M.runFrom (Complexity.poly degree w.length) M.start (AlphabetTape.binaryInput 5 w) = some (answer, tape) ∧
      tape.encoded.SameContents (Tape.input (AlphabetTape.packedWord 5 (word w))))
    (sizeBound : ∀ w, (word w).length ≤ Complexity.poly lengthDegree w.length) :
    ∃ timeDegree, ∀ w : Word, ∃ answer tape,
      M.wordMachine.run (Complexity.poly timeDegree w.length) w = some (answer, tape) ∧ tape.output = word w := by
  let budget : Nat → Nat := fun n =>
    (AlphabetMachine.packer 5).time n + Complexity.poly degree n * AlphabetMachine.instructionBound 7 +
      Complexity.poly 23 (Complexity.poly lengthDegree n * 8)
  have pack : Complexity.HasPolyBound (AlphabetMachine.packer 5).time :=
    ⟨_, (AlphabetMachine.packer 5).time_le_poly⟩
  have duration : Complexity.HasPolyBound (Complexity.poly degree) :=
    ⟨_, fun _ => Nat.le_refl _⟩
  have outputSize : Complexity.HasPolyBound (Complexity.poly lengthDegree) :=
    ⟨_, fun _ => Nat.le_refl _⟩
  have decode : Complexity.HasPolyBound (fun n => Complexity.poly 23 (Complexity.poly lengthDegree n * 8)) := by
    change Complexity.HasPolyBound (fun n => (Complexity.poly lengthDegree n * 8 + 2) ^ 23)
    exact (((outputSize.mul (Complexity.HasPolyBound.const 8)).add (Complexity.HasPolyBound.const 2)).pow 23)
  have whole : Complexity.HasPolyBound budget :=
    (pack.add (duration.mul (Complexity.HasPolyBound.const (AlphabetMachine.instructionBound 7)))).add decode
  obtain ⟨timeDegree, within⟩ := whole
  refine ⟨timeDegree, fun w => ?_⟩
  obtain ⟨answer, previous, ran, ready⟩ := runs w
  obtain ⟨tape, wrote, layout⟩ := M.wordMachine_run_of_contents ran ready
  have decoder : (AlphabetMachine.projector 5).time (AlphabetTape.packedWord 5 (word w)).length ≤
      Complexity.poly 23 (Complexity.poly lengthDegree w.length * 8) := by
    apply Nat.le_trans ((AlphabetMachine.projector 5).time_le_poly _)
    apply Complexity.poly_mono
    simpa only [AlphabetTape.packedWord_length] using Nat.mul_le_mul_right 8 (sizeBound w)
  have time := Nat.le_trans (Nat.add_le_add_left decoder
    ((AlphabetMachine.packer 5).time w.length + Complexity.poly degree w.length * AlphabetMachine.instructionBound 7))
    (within w.length)
  exact ⟨true, tape, M.wordMachine.run_mono time wrote, layout.output_eq.trans (Tape.input_output _)⟩

theorem write_instance (P : Program states symbols) {widthDegree : Nat}
    (head : StartWriter P widthDegree) (tail : FinishWriter P widthDegree) :
    ∃ timeDegree, ∀ w : Word, ∃ answer tape,
      (assembled P head tail).wordMachine.run (Complexity.poly timeDegree w.length) w = some (answer, tape) ∧
      tape.output = encodeInstance P (Complexity.poly widthDegree) w := by
  have width : Complexity.HasPolyBound (Complexity.poly widthDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨lengthDegree, size⟩ := encoded_length_polynomial P (Complexity.poly widthDegree) width
  obtain ⟨degree, execution⟩ := run_assembled P head tail
  exact compile_writer (assembled P head tail) _ degree lengthDegree execution size

theorem formulaGeneration_of_writers
    (starts : ∀ {states symbols : Nat} (P : Program states symbols) widthDegree, Nonempty (StartWriter P widthDegree))
    (finishes : ∀ {states symbols : Nat} (P : Program states symbols) widthDegree, Nonempty (FinishWriter P widthDegree)) :
    FO2PO.Guarded.LowerBound.FormulaGeneration := by
  intro states symbols P widthDegree
  obtain ⟨head⟩ := starts P widthDegree
  obtain ⟨tail⟩ := finishes P widthDegree
  obtain ⟨degree, generated⟩ := write_instance P head tail
  exact ⟨(assembled P head tail).wordMachine, degree, generated⟩

theorem targetsHard_of_writers
    (starts : ∀ {states symbols : Nat} (P : Program states symbols) widthDegree, Nonempty (StartWriter P widthDegree))
    (finishes : ∀ {states symbols : Nat} (P : Program states symbols) widthDegree, Nonempty (FinishWriter P widthDegree)) :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage :=
  FO2PO.Guarded.LowerBound.targetsHard_of_formula_generation (formulaGeneration_of_writers starts finishes)


theorem targetsHard_of_prefix_and_suffix
    (starts : ∀ {states symbols : Nat} (P : Program states symbols) widthDegree, Nonempty (StartWriter P widthDegree))
    (ends : ∀ {states symbols : Nat} (P : Program states symbols) widthDegree, Nonempty (SuffixAppender P widthDegree)) :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage :=
  targetsHard_of_writers starts (fun P degree => finishOfAppender (Classical.choice (ends P degree)))


/-- The remaining machine receives the completed fixed prefix and all input
conjuncts. The width tally and retained source lie beyond the input field. -/
structure RawSuffixWriter (P : Program states symbols) (widthDegree gapDegree : Nat) where
  machine : AlphabetMachine 7
  timeDegree : Nat
  run : ∀ (w : Word) (gap : Nat),
    gap ≤ Complexity.poly gapDegree w.length →
    ∃ answer result,
      machine.runFrom (Complexity.poly timeDegree w.length) machine.start
        (FormulaRawPrefix.afterRawPrefixTape P (Complexity.poly widthDegree w.length) gap w) =
      some (answer, result) ∧
      result.encoded.SameContents (Tape.input (AlphabetTape.packedWord 5 (encodeInstance P (Complexity.poly widthDegree) w)))


/-- The remaining appender starts after the threshold descent, and leaves a
formula workspace with the input and scratch fields still intact. The cursor
is at the initial-label numeral. -/
structure RawSuffixAppender (P : Program states symbols) (widthDegree gapDegree : Nat) where
  machine : AlphabetMachine 7
  timeDegree : Nat
  finalGapDegree : Nat
  run : ∀ (w : Word) (gap : Nat),
    gap ≤ Complexity.poly gapDegree w.length →
    ∃ answer address lastGap padding, lastGap ≤ Complexity.poly finalGapDegree w.length ∧
      machine.runFrom (Complexity.poly timeDegree w.length) machine.start
        (afterBlankDescentTape P (Complexity.poly widthDegree w.length) gap w) =
      some (answer, (inputTape (Complexity.poly widthDegree w.length) address w []
        (FormulaInputReverse.inputWorkTail (Complexity.poly widthDegree w.length) w) lastGap
        (encodeInstance P (Complexity.poly widthDegree) w) []).pad 0 padding)

private def rawCleanupBudget (width count gap : Nat) : Nat :=
  2 * (width + count) + (2 * (width + 8) + 3) + gap + 8 + 2 * (width + count + 15 + 1)

private theorem rawCleanupBudget_polynomial {width count gap : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hn : Complexity.HasPolyBound count)
    (hg : Complexity.HasPolyBound gap) :
    Complexity.HasPolyBound (fun n => rawCleanupBudget (width n) (count n) (gap n)) := by
  let c := Complexity.HasPolyBound.const
  have size := hw.add hn
  exact (((((c 2).mul size).add ((((c 2).mul (hw.add (c 8))).add (c 3)))).add hg).add (c 8)).add
    ((c 2).mul ((size.add (c 15)).add (c 1)))

private theorem run_raw_appender_cleanup {P : Program states symbols} {widthDegree time : Nat}
    {M : AlphabetMachine 7} {start : AlphabetTape 7} (w : Word) {answer : Bool}
    {address lastGap padding gapBound : Nat} (upper : lastGap ≤ gapBound)
    (extended : M.runFrom time M.start start =
      some (answer, (inputTape (Complexity.poly widthDegree w.length) address w []
        (FormulaInputReverse.inputWorkTail (Complexity.poly widthDegree w.length) w) lastGap
        (encodeInstance P (Complexity.poly widthDegree) w) []).pad 0 padding)) :
    ∃ out, (thenRun M exposeRetainedOutput).runFrom
      (time + rawCleanupBudget (Complexity.poly widthDegree w.length) w.length gapBound)
      (thenRun M exposeRetainedOutput).start start = some (true, out) ∧
      out.encoded.SameContents (Tape.input (AlphabetTape.packedWord 5 (encodeInstance P (Complexity.poly widthDegree) w))) := by
  let width := Complexity.poly widthDegree
  let bits := width w.length
  let tail := FormulaInputReverse.inputWorkTail bits w
  obtain ⟨out, erased, content⟩ := run_expose_retained_output bits address lastGap w (encodeInstance P width w)
    tail (FormulaInputReverse.inputWorkTail_nonblank bits w)
  obtain ⟨unused, padded⟩ := exposeRetainedOutput.runFrom_pad_right padding erased
  have cleared := M.link_continue exposeRetainedOutput (fun _ => some exposeRetainedOutput.start)
    extended rfl padded
  have cleanup : exposeRetainedFuel bits w.length lastGap tail.length ≤ rawCleanupBudget bits w.length gapBound := by
    have h := EncodingBounds.encodeNat_length_le (bits + 8)
    unfold exposeRetainedFuel exposeFuel rawCleanupBudget
    rw [show tail.length = bits + w.length + 15 from FormulaInputReverse.inputWorkTail_length bits w]
    omega
  exact ⟨out.pad 0 unused, (thenRun M exposeRetainedOutput).runFrom_le cleared (Nat.add_le_add_left cleanup time),
    (AlphabetTape.encoded_pad out 0 unused).trans content⟩

theorem finishRawAppender {P : Program states symbols} {widthDegree gapDegree : Nat}
    (suffix : RawSuffixAppender P widthDegree gapDegree) : Nonempty (RawSuffixWriter P widthDegree gapDegree) := by
  let width := Complexity.poly widthDegree
  let finalGap := Complexity.poly suffix.finalGapDegree
  have hw : Complexity.HasPolyBound width := ⟨_, fun _ => Nat.le_refl _⟩
  have hg : Complexity.HasPolyBound finalGap := ⟨_, fun _ => Nat.le_refl _⟩
  have hs : Complexity.HasPolyBound (Complexity.poly suffix.timeDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨blankDegree, blankRan⟩ := blank_descent_after_prefix_polynomial P widthDegree gapDegree
  have hb : Complexity.HasPolyBound (Complexity.poly blankDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨timeDegree, within⟩ := hb.add (hs.add (rawCleanupBudget_polynomial hw Complexity.HasPolyBound.argument hg))
  let final := thenRun suffix.machine exposeRetainedOutput
  refine ⟨⟨thenRun writeBlankThroughDescent final, timeDegree, ?_⟩⟩
  intro w gap upper
  obtain ⟨answer, address, lastGap, padding, lastUpper, extended⟩ := suffix.run w gap upper
  obtain ⟨out, cleared, content⟩ := run_raw_appender_cleanup (P := P) (widthDegree := widthDegree) w lastUpper extended
  have all := writeBlankThroughDescent.link_continue final (fun _ => some final.start) (blankRan w gap upper)
    rfl cleared
  exact ⟨true, out, (thenRun writeBlankThroughDescent final).runFrom_le all (within w.length), content⟩


theorem formulaGeneration_of_raw_suffix_writers
    (finishes : ∀ {states symbols : Nat} (P : Program states symbols) widthDegree gapDegree,
      Nonempty (RawSuffixWriter P widthDegree gapDegree)) :
    FO2PO.Guarded.LowerBound.FormulaGeneration := by
  intro states symbols P widthDegree
  obtain ⟨prefixDegree, gapDegree, front⟩ := FormulaRawPrefix.write_raw_through_input_polynomial P widthDegree
  obtain ⟨suffix⟩ := finishes P widthDegree gapDegree
  let prefixMachine := FormulaRawPrefix.writeRawThroughInput P widthDegree
  let M := thenRun prefixMachine suffix.machine
  have firstTime : Complexity.HasPolyBound (Complexity.poly prefixDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  have lastTime : Complexity.HasPolyBound (Complexity.poly suffix.timeDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨machineDegree, enough⟩ := firstTime.add lastTime
  have ran (w : Word) : ∃ answer out,
      M.runFrom (Complexity.poly machineDegree w.length) M.start (AlphabetTape.binaryInput 5 w) =
        some (answer, out) ∧
      out.encoded.SameContents (Tape.input (AlphabetTape.packedWord 5 (encodeInstance P (Complexity.poly widthDegree) w))) := by
    obtain ⟨gap, padding, upper, before⟩ := front w
    obtain ⟨answer, out, after, output⟩ := suffix.run w gap upper
    obtain ⟨unused, padded⟩ := suffix.machine.runFrom_pad_right padding after
    have composed := prefixMachine.link_continue suffix.machine (fun _ => some suffix.machine.start) before rfl padded
    exact ⟨answer, out.pad 0 unused, M.runFrom_le composed (enough w.length),
      (AlphabetTape.encoded_pad out 0 unused).trans output⟩
  have width : Complexity.HasPolyBound (Complexity.poly widthDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨lengthDegree, size⟩ := encoded_length_polynomial P (Complexity.poly widthDegree) width
  obtain ⟨timeDegree, compiled⟩ := compile_writer M _ machineDegree lengthDegree ran size
  exact ⟨M.wordMachine, timeDegree, compiled⟩

theorem targetsHard_of_raw_suffix
    (finishes : ∀ {states symbols : Nat} (P : Program states symbols) widthDegree gapDegree,
      Nonempty (RawSuffixWriter P widthDegree gapDegree)) :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage :=
  FO2PO.Guarded.LowerBound.targetsHard_of_formula_generation (formulaGeneration_of_raw_suffix_writers finishes)


theorem targetsHard_of_raw_suffix_appenders
    (finishes : ∀ {states symbols : Nat} (P : Program states symbols) widthDegree gapDegree,
      Nonempty (RawSuffixAppender P widthDegree gapDegree)) :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage :=
  targetsHard_of_raw_suffix (fun P widthDegree gapDegree =>
    finishRawAppender (Classical.choice (finishes P widthDegree gapDegree)))

/-- Append the computation rules to the completed initial configuration.
The formula workspace is retained for the verified output cleanup. -/
structure ComputationRulesAppender (P : Program states symbols) (widthDegree gapDegree : Nat) where
  machine : AlphabetMachine 7
  timeDegree : Nat
  finalGapDegree : Nat
  run : ∀ (w : Word) (gap : Nat),
    gap ≤ Complexity.poly gapDegree w.length →
    ∃ answer address lastGap padding, lastGap ≤ Complexity.poly finalGapDegree w.length ∧
      machine.runFrom (Complexity.poly timeDegree w.length) machine.start
        (FormulaInitialBlanks.afterInitialBlanksTape P (Complexity.poly widthDegree w.length) gap w) =
      some (answer, (inputTape (Complexity.poly widthDegree w.length) address w []
        (FormulaInputReverse.inputWorkTail (Complexity.poly widthDegree w.length) w) lastGap
        (encodeInstance P (Complexity.poly widthDegree) w) []).pad 0 padding)

theorem formulaGeneration_of_computation_rule_appenders
    (finishes : ∀ {states symbols : Nat} (P : Program states symbols) widthDegree gapDegree,
      Nonempty (ComputationRulesAppender P widthDegree gapDegree)) :
    FO2PO.Guarded.LowerBound.FormulaGeneration := by
  intro states symbols P widthDegree
  let width := Complexity.poly widthDegree
  obtain ⟨prefixDegree, gapDegree, front⟩ := FormulaInitialBlanks.write_raw_through_initial_blanks_polynomial P widthDegree
  obtain ⟨suffix⟩ := finishes P widthDegree gapDegree
  let frontMachine := FormulaInitialBlanks.writeRawThroughInitialBlanks P widthDegree
  let final := thenRun suffix.machine exposeRetainedOutput
  let M := thenRun frontMachine final
  have hw : Complexity.HasPolyBound width := ⟨_, fun _ => Nat.le_refl _⟩
  have hg : Complexity.HasPolyBound (Complexity.poly suffix.finalGapDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  have hp : Complexity.HasPolyBound (Complexity.poly prefixDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  have hs : Complexity.HasPolyBound (Complexity.poly suffix.timeDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨machineDegree, within⟩ := hp.add (hs.add (rawCleanupBudget_polynomial hw Complexity.HasPolyBound.argument hg))
  have ran (w : Word) : ∃ answer out,
      M.runFrom (Complexity.poly machineDegree w.length) M.start (AlphabetTape.binaryInput 5 w) =
        some (answer, out) ∧
      out.encoded.SameContents (Tape.input (AlphabetTape.packedWord 5 (encodeInstance P width w))) := by
    obtain ⟨gap, padding, upper, prepared⟩ := front w
    obtain ⟨answer, address, lastGap, extra, lastUpper, extended⟩ := suffix.run w gap upper
    obtain ⟨out, cleared, content⟩ := run_raw_appender_cleanup (P := P) (widthDegree := widthDegree) w lastUpper extended
    obtain ⟨unused, padded⟩ := final.runFrom_pad_right padding cleared
    have all := frontMachine.link_continue final (fun _ => some final.start) prepared rfl padded
    exact ⟨true, out.pad 0 unused, M.runFrom_le all (within w.length),
      (AlphabetTape.encoded_pad out 0 unused).trans content⟩
  obtain ⟨lengthDegree, size⟩ := encoded_length_polynomial P width hw
  obtain ⟨timeDegree, compiled⟩ := compile_writer M _ machineDegree lengthDegree ran size
  exact ⟨M.wordMachine, timeDegree, compiled⟩

theorem targetsHard_of_computation_rule_appenders
    (finishes : ∀ {states symbols : Nat} (P : Program states symbols) widthDegree gapDegree,
      Nonempty (ComputationRulesAppender P widthDegree gapDegree)) :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage :=
  FO2PO.Guarded.LowerBound.targetsHard_of_formula_generation (formulaGeneration_of_computation_rule_appenders finishes)


/-- The verified writer starts on a binary input word and leaves exactly the
guarded instance on the binary output tape. -/
theorem formulaGeneration : FO2PO.Guarded.LowerBound.FormulaGeneration := by
  intro states symbols P widthDegree
  let width := Complexity.poly widthDegree
  let writer := FormulaRuleMachine.writeRawInstance P widthDegree
  let M := thenRun writer exposeRetainedOutput
  obtain ⟨writeDegree, gapDegree, writes⟩ := FormulaRuleMachine.write_raw_instance_polynomial P widthDegree
  have hw : Complexity.HasPolyBound width := ⟨_, fun _ => Nat.le_refl _⟩
  have hg : Complexity.HasPolyBound (Complexity.poly gapDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  have ht : Complexity.HasPolyBound (Complexity.poly writeDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨machineDegree, within⟩ := ht.add (rawCleanupBudget_polynomial hw Complexity.HasPolyBound.argument hg)
  have ran (w : Word) : ∃ answer out,
      M.runFrom (Complexity.poly machineDegree w.length) M.start (AlphabetTape.binaryInput 5 w) =
        some (answer, out) ∧
      out.encoded.SameContents (Tape.input (AlphabetTape.packedWord 5 (encodeInstance P width w))) := by
    obtain ⟨gap, padding, upper, written⟩ := writes w
    obtain ⟨out, cleared, content⟩ := run_raw_appender_cleanup (P := P) (widthDegree := widthDegree) w upper written
    exact ⟨true, out, M.runFrom_le cleared (within w.length), content⟩
  obtain ⟨lengthDegree, size⟩ := encoded_length_polynomial P width hw
  obtain ⟨timeDegree, compiled⟩ := compile_writer M _ machineDegree lengthDegree ran size
  exact ⟨M.wordMachine, timeDegree, compiled⟩

theorem targetsHard : TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage :=
  FO2PO.Guarded.LowerBound.targetsHard_of_formula_generation formulaGeneration

end FO2PO.Decoding.GuardedWord.FormulaAssembly
