import FO2PO.GuardedFormulaBlankClause

/-! Split address threshold syntax at the base case of the recursive ceiling
division. The first pass writes the opening of each odd recursive branch and
the base case. The remaining word consists of the corresponding returns. -/
namespace FO2PO.Decoding.GuardedWord.FormulaThresholdDescent

open FO2PO.Statements
open FO2PO.Guarded
open FO2PO.Guarded.Alternation
open FormulaComparison FormulaIndex FormulaAddressNext FormulaStartHeader FormulaInitialClause

private abbrev thenRun (a b : AlphabetMachine 7) := a.link b (fun _ => some b.start)

def thresholdOpen : Word :=
  Operator.neg.source ++ Operator.and.source ++ Operator.neg.source

def thresholdReturn (v : Var) (p : Fin n) (ps : List (Fin n)) (target : Nat) : Word :=
  Operator.neg.source ++ Operator.and.source ++ atomCode v p.val ++
    encodeSyntax (Addresses.equalTo v ps target)

/-- Openings occur in order of increasing predicate index. Each odd
branch contributes a return after the deeper recursive call. -/
def thresholdParts (v : Var) : List (Fin n) → Nat → Word × Word
  | [], target => (endWord (decide (target = 0)), [])
  | p :: ps, target =>
    let odd := decide (target % 2 = 1)
    let deeper := thresholdParts v ps (target / 2 + odd.toNat)
    if odd then (thresholdOpen ++ deeper.1, deeper.2 ++ thresholdReturn v p ps (target / 2))
    else deeper

theorem thresholdParts_eq (v : Var) (ps : List (Fin n)) (target : Nat) :
    (thresholdParts v ps target).1 ++ (thresholdParts v ps target).2 =
      encodeSyntax (Addresses.atLeast v ps target) := by
  induction ps generalizing target with
  | nil =>
    by_cases zero : target = 0
    · simp [thresholdParts, Addresses.atLeast, endWord, Operator.source, zero]
      rfl
    · simp [thresholdParts, Addresses.atLeast, endWord, Operator.source, encodeSyntax, zero]
  | cons p ps ih =>
    by_cases even : target % 2 = 0
    · simpa [thresholdParts, Addresses.atLeast, even] using ih (target / 2)
    · have odd : target % 2 = 1 := by omega
      simp only [thresholdParts, odd, decide_true, ite_true, Bool.toNat_true, Addresses.atLeast]
      let next := target / 2 + 1
      change (thresholdOpen ++ (thresholdParts v ps next).1) ++
        ((thresholdParts v ps next).2 ++ thresholdReturn v p ps (target / 2)) =
        encodeSyntax (.neg (.and (.neg (Addresses.atLeast v ps next))
          (.neg (.and (.atom p v) (Addresses.equalTo v ps (target / 2))))))
      rw [List.append_assoc, ← List.append_assoc (thresholdParts v ps next).1, ih]
      simp [thresholdOpen, thresholdReturn, atomCode, encodeSyntax, Operator.source, List.append_assoc]

private def openFor (b : Bool) : Word := if b then thresholdOpen else []

def thresholdOpenings : Word → Word
  | [] => []
  | b :: bs => openFor b ++ thresholdOpenings bs

def thresholdDescentCode (flags : Word) (available : Bool) : Word :=
  thresholdOpenings flags ++ endWord available

theorem ceiling_parity (target : Nat) (carry : Bool) :
    let low := decide (target % 2 = 1)
    decide ((target + carry.toNat) % 2 = 1) = (low != carry) ∧
      (target + carry.toNat) / 2 + (decide ((target + carry.toNat) % 2 = 1)).toNat =
        target / 2 + (carry || low).toNat := by
  dsimp
  cases carry with
  | false => simp
  | true =>
    by_cases odd : target % 2 = 1
    · have nextEven : (target + 1) % 2 ≠ 1 := by omega
      simp [odd, nextEven, Bool.toNat] <;> omega
    · have nextOdd : (target + 1) % 2 = 1 := by omega
      simp [odd, nextOdd, Bool.toNat] <;> omega

/-- At an odd branch, the equality test on return uses the original
higher bits: the incoming carry has not changed the floor quotient. -/
theorem odd_branch_floor (target : Nat) (carry : Bool)
    (odd : (decide (target % 2 = 1) != carry) = true) :
    (target + carry.toNat) / 2 = target / 2 := by
  cases carry with
  | false => simp
  | true =>
    have even : target % 2 ≠ 1 := by
      intro h
      simp [h] at odd
    simp only [Bool.toNat_true]
    omega

theorem thresholdParts_descent (v : Var) (ps : List (Fin n)) (target : Nat) (carry : Bool) :
    let digits := addressDigits ps.length target
    let parity := ceilingBits carry digits
    (thresholdParts v ps (target + carry.toNat)).1 =
      thresholdDescentCode parity.2 (decide (highAddress ps.length target = 0) && !parity.1) := by
  induction ps generalizing target carry with
  | nil =>
    simp only [List.length_nil, addressDigits, highAddress, ceilingBits, thresholdParts, thresholdDescentCode,
      thresholdOpenings, List.nil_append]
    cases carry <;> by_cases zero : target = 0 <;> simp [zero, Bool.toNat]
  | cons p ps ih =>
    let b := decide (target % 2 = 1)
    let odd := b != carry
    let next := carry || b
    let high := (ceilingBits next (addressDigits ps.length (target / 2))).1
    let flags := (ceilingBits next (addressDigits ps.length (target / 2))).2
    have test := (ceiling_parity target carry).1
    have nextThreshold := (ceiling_parity target carry).2
    change decide ((target + carry.toNat) % 2 = 1) = odd at test
    change (target + carry.toNat) / 2 + (decide ((target + carry.toNat) % 2 = 1)).toNat =
      target / 2 + next.toNat at nextThreshold
    change (thresholdParts v (p :: ps) (target + carry.toNat)).1 =
      thresholdDescentCode (odd :: flags) (decide (highAddress ps.length (target / 2) = 0) && !high)
    rw [thresholdParts, nextThreshold, test]
    have inner : (thresholdParts v ps (target / 2 + next.toNat)).1 =
        thresholdDescentCode flags (decide (highAddress ps.length (target / 2) = 0) && !high) :=
      ih (target / 2) next
    cases odd <;> simp [thresholdDescentCode, thresholdOpenings, openFor, inner, List.append_assoc]

private abbrev openingRound : AlphabetMachine 7 := visitAddressBy (appendCode []) (appendCode thresholdOpen)
private def writeOpenings : AlphabetMachine 7 :=
  openingRound.repeatWhen (fun more _ => more)

private def openingStepFuel (bound : Nat) : Nat := 2 * bound + 6 + literalBudget bound thresholdOpen
private def openingsFuel (width bound : Nat) : Nat := (width + 1) * openingStepFuel bound

private theorem openings_run (done todo out : Word) (fits : Bool) (tail : List (Cell 6))
    (index gap bound : Nat) (size : done.length + todo.length ≤ bound)
    (number : index ≤ bound) (space : gap ≤ bound)
    (written : out.length + (thresholdOpenings todo).length ≤ bound) :
    writeOpenings.runFrom (openingsFuel todo.length bound) writeOpenings.start
      (comparisonTape done todo fits tail index gap out []) =
    some (false, comparisonTape (done ++ todo) [] fits tail index gap (out ++ thresholdOpenings todo) []) := by
  have start : writeOpenings.start = openingRound.start := rfl
  induction todo generalizing done out with
  | nil =>
    have ended := visit_address_by_end (appendCode []) (appendCode thresholdOpen) fits done out tail [] index gap
    have time : 2 * done.length + 6 ≤ openingStepFuel bound := by
      simp only [List.length_nil, Nat.add_zero] at size
      unfold openingStepFuel
      omega
    have ran := openingRound.repeat_stop (fun more _ => more) (openingRound.runFrom_le ended time) rfl
    rw [start]
    simpa only [writeOpenings, openingsFuel, List.length_nil, Nat.zero_add, Nat.one_mul, List.append_nil,
      thresholdOpenings] using ran
  | cons b todo ih =>
    let marked := done ++ [b]
    have later : marked.length + todo.length ≤ bound := by
      simp only [marked, List.length_append, List.length_cons, List.length_nil] at size ⊢
      omega
    have extent : (out ++ openFor b).length + (thresholdOpenings todo).length ≤ bound := by
      simp only [thresholdOpenings, List.length_append] at written
      simp only [List.length_append]
      omega
    have first : openingRound.runFrom (openingStepFuel bound) openingRound.start
        (comparisonTape done (b :: todo) fits tail index gap out []) =
      some (true, comparisonTape marked todo fits tail index gap (out ++ openFor b) []) := by
      cases b with
      | false =>
        have no := write_code_bounded (addressField (done ++ [false]) todo fits tail) index gap bound out []
          number space (by omega)
        have ran := visit_address_by_false (appendCode []) (appendCode thresholdOpen) fits done todo out tail []
          index gap (literalBudget bound []) no
        refine openingRound.runFrom_le ran ?_
        have order : literalBudget bound [] ≤ literalBudget bound thresholdOpen :=
          literalFuel_le (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _)
        unfold openingStepFuel
        omega
      | true =>
        have yes := write_code_bounded (addressField (done ++ [true]) todo fits tail) index gap bound out thresholdOpen
          number space (by omega)
        have ran := visit_address_by_true (appendCode []) (appendCode thresholdOpen) fits done todo out tail []
          index gap (literalBudget bound thresholdOpen) yes
        exact openingRound.runFrom_le ran (by unfold openingStepFuel; omega)
    have rest := ih marked (out ++ openFor b) later extent
    have both := openingRound.repeat_continue (fun more _ => more) first rfl rest
    have time : openingStepFuel bound + openingsFuel todo.length bound = openingsFuel (b :: todo).length bound := by
      simp only [openingsFuel, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    rw [time] at both
    rw [start]
    simpa only [writeOpenings, marked, thresholdOpenings, List.append_assoc, List.singleton_append] using both

private def finishDescent (available : Bool) : AlphabetMachine 7 :=
  thenRun writeOpenings (appendCode (endWord available))

private def finishDescentFuel (width bound : Nat) : Nat :=
  openingsFuel width bound + literalBudget bound (endWord true)

private theorem finish_descent_run (flags out : Word) (fits available : Bool) (tail : List (Cell 6))
    (index gap bound : Nat) (size : flags.length ≤ bound) (number : index ≤ bound) (space : gap ≤ bound)
    (written : out.length + (thresholdDescentCode flags available).length ≤ bound) :
    (finishDescent available).runFrom (finishDescentFuel flags.length bound) (finishDescent available).start
      (comparisonTape [] flags fits tail index gap out []) =
    some (true, comparisonTape flags [] fits tail index gap (out ++ thresholdDescentCode flags available) []) := by
  simp only [thresholdDescentCode, List.length_append] at written
  have openRun := openings_run [] flags out fits tail index gap bound (by simpa using size) number space (by omega)
  simp only [List.nil_append] at openRun
  have terminal := write_code_bounded (addressField flags [] fits tail) index gap bound (out ++ thresholdOpenings flags)
    (endWord available) number space (by simp only [List.length_append]; omega)
  have maxFuel : literalBudget bound (endWord available) ≤ literalBudget bound (endWord true) := by
    apply literalFuel_le (Nat.le_refl _) (Nat.le_refl _)
    cases available <;> simp [endWord, List.length_append]
  have ran := writeOpenings.link_continue (appendCode (endWord available)) (fun _ => some (appendCode (endWord available)).start)
    openRun rfl ((appendCode (endWord available)).runFrom_le terminal maxFuel)
  rw [List.append_assoc] at ran
  exact ran

def writeThresholdDescent : AlphabetMachine 7 :=
  chooseAfter writeCeilingBits (finishDescent false) (finishDescent true)

def thresholdDescentFuel (width bound : Nat) : Nat :=
  (2 * width + 5) + finishDescentFuel width bound

theorem write_threshold_descent_run (digits out : Word) (fits : Bool) (tail : List (Cell 6)) (index gap bound : Nat)
    (size : digits.length ≤ bound) (number : index ≤ bound) (space : gap ≤ bound)
    (written : out.length + (thresholdDescentCode (ceilingBits false digits).2
      (fits && !(ceilingBits false digits).1)).length ≤ bound) :
    writeThresholdDescent.runFrom (thresholdDescentFuel digits.length bound) writeThresholdDescent.start
      (comparisonTape [] digits fits tail index gap out []) =
    some (true, comparisonTape (ceilingBits false digits).2 [] fits tail index gap
      (out ++ thresholdDescentCode (ceilingBits false digits).2 (fits && !(ceilingBits false digits).1)) []) := by
  let flags := (ceilingBits false digits).2
  let available := fits && !(ceilingBits false digits).1
  have scanned := write_ceiling_bits_run digits out fits tail [] index gap
  change _ = some (available, comparisonTape [] flags fits tail index gap out []) at scanned
  have lengths : flags.length = digits.length := ceilingBits_length false digits
  change out.length + (thresholdDescentCode flags available).length ≤ bound at written
  change _ = some (true, comparisonTape flags [] fits tail index gap (out ++ thresholdDescentCode flags available) [])
  cases answer : available with
  | false =>
    simp only [answer] at scanned written ⊢
    have fixed := finish_descent_run flags out fits false tail index gap bound (by rwa [lengths]) number space written
    rw [lengths] at fixed
    exact choose_false writeCeilingBits (finishDescent false) (finishDescent true) scanned fixed
  | true =>
    simp only [answer] at scanned written ⊢
    have fixed := finish_descent_run flags out fits true tail index gap bound (by rwa [lengths]) number space written
    rw [lengths] at fixed
    exact choose_true writeCeilingBits (finishDescent false) (finishDescent true) scanned fixed

theorem thresholdDescentFuel_polynomial {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => thresholdDescentFuel (width n) (bound n)) := by
  let c := Complexity.HasPolyBound.const
  have step := (((c 2).mul hb).add (c 6)).add (literalBudget_polynomial thresholdOpen hb)
  exact (((c 2).mul hw).add (c 5)).add
    (((hw.add (c 1)).mul step).add (literalBudget_polynomial (endWord true) hb))


open FormulaBlankClause FormulaRawPrefix FormulaInputStream FormulaInputReverse

def writeBlankThroughDescent : AlphabetMachine 7 := thenRun writeBlankOpening writeThresholdDescent

def blankThroughDescentFuel (width bound : Nat) : Nat := blankOpeningFuel bound + thresholdDescentFuel width bound

theorem blankThroughDescentFuel_polynomial {width bound : Nat → Nat}
    (hw : Complexity.HasPolyBound width) (hb : Complexity.HasPolyBound bound) :
    Complexity.HasPolyBound (fun n => blankThroughDescentFuel (width n) (bound n)) :=
  (blankOpeningFuel_polynomial hb).add (thresholdDescentFuel_polynomial hw hb)

def blankDescentOutput (P : Program states symbols) (width : Nat) (input : Word) : Word :=
  ((instancePrefix P width ++ inputChunks P width 0 input) ++ blankOpeningCode width) ++
    (thresholdParts .x (addressTags width states symbols) input.length).1

def afterBlankDescentTape (P : Program states symbols) (width gap : Nat) (input : Word) : AlphabetTape 7 :=
  let digits := addressDigits width input.length
  let fits := decide (highAddress width input.length = 0)
  comparisonTape (ceilingBits false digits).2 [] fits (inputField input [] (inputWorkTail width input))
    (width + 8) gap (blankDescentOutput P width input) []

theorem write_blank_through_descent_run (P : Program states symbols) (width gap bound : Nat) (input : Word)
    (number : width + 8 ≤ bound) (space : gap ≤ bound)
    (written : (blankDescentOutput P width input).length ≤ bound) :
    writeBlankThroughDescent.runFrom (blankThroughDescentFuel width bound) writeBlankThroughDescent.start
      (afterRawPrefixTape P width gap input) = some (true, afterBlankDescentTape P width gap input) := by
  let digits := addressDigits width input.length
  let fits := decide (highAddress width input.length = 0)
  let parity := ceilingBits false digits
  let tail := inputField input [] (inputWorkTail width input)
  let out := (instancePrefix P width ++ inputChunks P width 0 input) ++ blankOpeningCode width
  let tags := addressTags width states symbols
  have tagLen : tags.length = width := by simp [tags, addressTags]
  have expected := thresholdParts_descent .x tags input.length false
  change (thresholdParts .x tags input.length).1 = _ at expected
  simp only [tagLen] at expected
  have fixed : (thresholdParts .x tags input.length).1 =
      thresholdDescentCode parity.2 (fits && !parity.1) := expected
  have length : digits.length = width := addressDigits_length _ _
  have extent : out.length + (thresholdParts .x tags input.length).1.length ≤ bound := by
    simpa only [blankDescentOutput, List.length_append, tags, out] using written
  have opened := write_blank_opening_after_prefix P width gap bound input number space
    (by simp only [out, List.length_append] at extent ⊢; omega)
  have descend := write_threshold_descent_run digits out fits tail (width + 8) gap bound
    (by rw [length]; omega) number space (by rw [fixed] at extent; exact extent)
  rw [length, ← fixed] at descend
  have joined := writeBlankOpening.link_continue writeThresholdDescent (fun _ => some writeThresholdDescent.start)
    opened rfl descend
  exact joined


theorem encodeInstance_eq_blank_descent (P : Program states symbols) (width : Nat → Nat) (input : Word) :
    let w := width input.length
    encodeInstance P width input =
      blankDescentOutput P w input ++ (thresholdParts .x (addressTags w states symbols) input.length).2 ++
        blankClosingCode w states P.blank.val ++ encodeSyntax (computationRules P w) := by
  let w := width input.length
  have chunks := encodeInstance_eq_chunks P width input
  change encodeInstance P width input = instancePrefix P w ++
    (input.zipIdx).flatMap (fun e => inputChunk P w e.2 e.1) ++ instanceSuffix P w input.length at chunks
  rw [chunks, ← inputChunks_eq, instanceSuffix_blank_parts, ← thresholdParts_eq]
  simp only [blankDescentOutput, List.append_assoc]
  rfl

theorem blank_descent_after_prefix_polynomial (P : Program states symbols) (widthDegree gapDegree : Nat) :
    ∃ timeDegree, ∀ (input : Word) (gap : Nat), gap ≤ Complexity.poly gapDegree input.length →
      let width := Complexity.poly widthDegree input.length
      writeBlankThroughDescent.runFrom (Complexity.poly timeDegree input.length) writeBlankThroughDescent.start
        (afterRawPrefixTape P width gap input) = some (true, afterBlankDescentTape P width gap input) := by
  let width := Complexity.poly widthDegree
  let gapBound := Complexity.poly gapDegree
  have hw : Complexity.HasPolyBound width := ⟨_, fun _ => Nat.le_refl _⟩
  have hg : Complexity.HasPolyBound gapBound := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨outDegree, outSize⟩ := encoded_length_polynomial P width hw
  let total := Complexity.poly outDegree
  let bound := fun n => width n + 8 + gapBound n + total n
  have ht : Complexity.HasPolyBound total := ⟨_, fun _ => Nat.le_refl _⟩
  have hb : Complexity.HasPolyBound bound := (((hw.add (Complexity.HasPolyBound.const 8)).add hg).add ht)
  obtain ⟨timeDegree, within⟩ := blankThroughDescentFuel_polynomial hw hb
  refine ⟨timeDegree, fun input gap upper => ?_⟩
  let w := width input.length
  let m := bound input.length
  have capacity : m = w + 8 + gapBound input.length + total input.length := rfl
  change gap ≤ gapBound input.length at upper
  have encoded := outSize input
  change (encodeInstance P width input).length ≤ total input.length at encoded
  rw [encodeInstance_eq_blank_descent] at encoded
  simp only [List.length_append] at encoded
  have output : (blankDescentOutput P w input).length ≤ total input.length := by dsimp only [w] at *; omega
  have ran := write_blank_through_descent_run P w gap m input (by omega) (by omega) (by omega)
  exact writeBlankThroughDescent.runFrom_le ran (within input.length)

def writeRawThroughBlankDescent (P : Program states symbols) (widthDegree : Nat) : AlphabetMachine 7 :=
  thenRun (writeRawThroughInput P widthDegree) writeBlankThroughDescent

theorem write_raw_through_blank_descent_polynomial (P : Program states symbols) (widthDegree : Nat) :
    ∃ timeDegree gapDegree, ∀ input : Word, let width := Complexity.poly widthDegree input.length
      ∃ gap padding, gap ≤ Complexity.poly gapDegree input.length ∧
        (writeRawThroughBlankDescent P widthDegree).runFrom (Complexity.poly timeDegree input.length)
          (writeRawThroughBlankDescent P widthDegree).start (AlphabetTape.binaryInput 5 input) =
        some (true, (afterBlankDescentTape P width gap input).pad 0 padding) := by
  obtain ⟨frontDegree, gapDegree, prefixRun⟩ := write_raw_through_input_polynomial P widthDegree
  obtain ⟨blankDegree, blankRun⟩ := blank_descent_after_prefix_polynomial P widthDegree gapDegree
  have first : Complexity.HasPolyBound (Complexity.poly frontDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  have last : Complexity.HasPolyBound (Complexity.poly blankDegree) := ⟨_, fun _ => Nat.le_refl _⟩
  obtain ⟨timeDegree, within⟩ := first.add last
  refine ⟨timeDegree, gapDegree, fun input => ?_⟩
  obtain ⟨gap, padding, upper, before⟩ := prefixRun input
  obtain ⟨sparePadding, after⟩ := writeBlankThroughDescent.runFrom_pad_right padding (blankRun input gap upper)
  have both := (writeRawThroughInput P widthDegree).link_continue writeBlankThroughDescent
    (fun _ => some writeBlankThroughDescent.start) before rfl after
  exact ⟨gap, sparePadding, upper, (writeRawThroughBlankDescent P widthDegree).runFrom_le both (within input.length)⟩

end FO2PO.Decoding.GuardedWord.FormulaThresholdDescent
