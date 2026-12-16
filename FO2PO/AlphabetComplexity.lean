import FO2PO.AlphabetCodec

/-! Transfer finite-alphabet time bounds to the machine model used in the main claims. -/
namespace FO2PO.Statements.AlphabetMachine

open FO2PO.Complexity
open AlphabetTape (binaryInput packedWord)

private def codecDegree (k : Nat) : Nat := 5 * (k + 3 + 1) + 13

private theorem packer_bound (k n : Nat) : (packer k).time n ≤ poly (codecDegree k) n :=
  (packer k).time_le_poly n

private def fromBinaryTime (k : Nat) (time : Nat → Nat) (size : Nat) : Nat :=
  (packer k).time size + time size * instructionBound (k + 2)

theorem fromBinary_DTime (M : AlphabetMachine (k + 2)) {time : Nat → Nat} {L : Language}
    (decides : ∀ w, ∃ a out, M.runFrom (time w.length) M.start (binaryInput k w) = some (a, out) ∧ (a = true ↔ L w)) :
    DTime (fromBinaryTime k time) L := by
  refine ⟨M.fromBinary, fun w => ?_⟩
  obtain ⟨a, out, ran, correct⟩ := decides w
  obtain ⟨result, simulated, _⟩ := M.fromBinary_run ran
  exact ⟨a, result, simulated, correct⟩

private theorem poly_degree (n : Nat) {a b : Nat} (h : a ≤ b) : poly a n ≤ poly b n :=
  Nat.pow_le_pow_right (by omega) h

private theorem const_poly (c n : Nat) : c ≤ poly c n :=
  Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := c))) (Nat.pow_le_pow_left (by omega) c)

private theorem poly_sum (d n : Nat) : poly d n + poly d n ≤ poly (d + 1) n := by
  change poly d n + poly d n ≤ (n + 2) ^ (d + 1)
  rw [Nat.pow_succ, show poly d n + poly d n = poly d n * 2 by omega]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem poly_prod (d n : Nat) : poly d n * poly d n = poly (d + d) n := by
  exact (Nat.pow_add ..).symm

private def degree (k d : Nat) : Nat := d + codecDegree k + instructionBound (k + 2) + 1

private theorem fromBinary_single_bound (k d n : Nat) :
    fromBinaryTime k (single d) n ≤ single (degree k d + 2) n := by
  let e := degree k d
  have pack : (packer k).time n ≤ single e n := by
    have p : (packer k).time n ≤ poly e n :=
      Nat.le_trans (packer_bound k n) (poly_degree n (by unfold e degree; omega))
    exact Nat.le_trans p (Nat.le_of_lt (Nat.lt_two_pow_self ..))
  have factor : instructionBound (k + 2) ≤ single e n := by
    refine Nat.le_trans (const_poly _ n) (Nat.le_trans (poly_degree n ?_) (Nat.le_of_lt (Nat.lt_two_pow_self ..)))
    unfold e degree
    omega
  have time : single d n ≤ single e n := single_mono_degree n (by unfold e degree; omega)
  exact Nat.le_trans (Nat.add_le_add pack (Nat.mul_le_mul time factor)) (single_sum_product e n)

private theorem fromBinary_double_bound (k d n : Nat) :
    fromBinaryTime k (double d) n ≤ double (degree k d + 2) n := by
  let e := degree k d
  have pack : (packer k).time n ≤ double e n := by
    have p : (packer k).time n ≤ poly e n :=
      Nat.le_trans (packer_bound k n) (poly_degree n (by unfold e degree; omega))
    exact Nat.le_trans p (Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self ..)) (Nat.le_of_lt (Nat.lt_two_pow_self ..)))
  have factor : instructionBound (k + 2) ≤ double e n := by
    have p := Nat.le_trans (const_poly (instructionBound (k + 2)) n)
      (poly_degree n (by unfold e degree; omega : instructionBound (k + 2) ≤ e))
    exact Nat.le_trans p (Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self ..)) (Nat.le_of_lt (Nat.lt_two_pow_self ..)))
  have time : double d n ≤ double e n := double_mono_degree n (by unfold e degree; omega)
  exact Nat.le_trans (Nat.add_le_add pack (Nat.mul_le_mul time factor)) (double_sum_product e n)

theorem exptime_of_alphabet (M : AlphabetMachine (k + 2)) {d : Nat} {L : Language}
    (decides : ∀ w, ∃ a out, M.runFrom (single d w.length) M.start (binaryInput k w) = some (a, out) ∧
      (a = true ↔ L w)) : EXPTIME L :=
  ⟨degree k d + 2, (M.fromBinary_DTime decides).mono (fromBinary_single_bound k d)⟩

theorem twoEXPTIME_of_alphabet (M : AlphabetMachine (k + 2)) {d : Nat} {L : Language}
    (decides : ∀ w, ∃ a out, M.runFrom (double d w.length) M.start (binaryInput k w) = some (a, out) ∧
      (a = true ↔ L w)) : TwoEXPTIME L :=
  ⟨degree k d + 2, (M.fromBinary_DTime decides).mono (fromBinary_double_bound k d)⟩

private theorem fromBinary_poly_bound (k d n : Nat) :
    fromBinaryTime k (poly d) n ≤ poly (degree k d + degree k d + 1) n := by
  let e := degree k d
  have pack : (packer k).time n ≤ poly (e + e) n :=
    Nat.le_trans (packer_bound k n) (poly_degree n (by unfold e degree; omega))
  have factor : instructionBound (k + 2) ≤ poly e n :=
    Nat.le_trans (const_poly _ n) (poly_degree n (by unfold e degree; omega))
  have time : poly d n ≤ poly e n := poly_degree n (by unfold e degree; omega)
  have product : poly d n * instructionBound (k + 2) ≤ poly (e + e) n := by
    rw [← poly_prod]
    exact Nat.mul_le_mul time factor
  exact Nat.le_trans (Nat.add_le_add pack product) (poly_sum (e + e) n)

/-- A polynomial-time finite-alphabet reduction with binary input and output
gives a `PolyTimeManyOne` witness in the specified three-symbol model. -/
theorem polyTimeManyOne_of_alphabet_contents (M : AlphabetMachine (k + 2)) {d : Nat} {A B : Language}
    (reduces : ∀ w, ∃ a v tape, M.runFrom (poly d w.length) M.start (binaryInput k w) = some (a, tape) ∧
      tape.encoded.SameContents (Tape.input (packedWord k v)) ∧ (A w ↔ B v)) : PolyTimeManyOne A B := by
  let e := degree k d + degree k d + 1
  let j := (e + 3) * codecDegree k
  let finalDegree := e + j + 1
  refine ⟨M.wordMachine, finalDegree, fun w => ?_⟩
  obtain ⟨a, v, tape, run, contents, correct⟩ := reduces w
  obtain ⟨mid, simulate, middle⟩ := M.fromBinary_run run
  have wbound := M.fromBinary.output_length_le simulate
  have readback : mid.output = packedWord k v :=
    (middle.trans contents).output_eq.trans (Tape.input_output _)
  rw [readback] at wbound
  have simBudget : fromBinaryTime k (poly d) w.length ≤ poly e w.length := fromBinary_poly_bound k d w.length
  have inputBudget : w.length + 1 ≤ poly e w.length := by
    have basic : w.length + 1 ≤ poly 1 w.length := by simp [poly]
    exact Nat.le_trans basic (poly_degree _ (by unfold e degree; omega))
  have outputBudget : (packedWord k v).length ≤ poly (e + 1) w.length := by
    refine Nat.le_trans wbound (Nat.le_trans ?_ (poly_sum e w.length))
    have wcalc := Nat.add_le_add inputBudget simBudget
    change w.length + fromBinaryTime k (poly d) w.length + 1 ≤ poly e w.length + poly e w.length
    omega
  have decoderBudget : (projector k).time (packedWord k v).length ≤ poly j w.length :=
    calc
      _ ≤ poly 23 (packedWord k v).length := (projector k).time_le_poly _
      _ ≤ poly (codecDegree k) (packedWord k v).length := poly_degree _ (by unfold codecDegree; omega)
      _ ≤ poly (codecDegree k) (poly (e + 1) w.length) := poly_mono (codecDegree k) outputBudget
      _ ≤ _ := poly_of_poly (e + 1) (codecDegree k) w.length
  have whole : fromBinaryTime k (poly d) w.length + (projector k).time (packedWord k v).length ≤
      poly finalDegree w.length := by
    refine Nat.le_trans (Nat.add_le_add (Nat.le_trans simBudget (poly_degree _ (by omega : e ≤ e + j)))
      (Nat.le_trans decoderBudget (poly_degree _ (by omega : j ≤ e + j)))) (poly_sum (e + j) _)
  obtain ⟨out, joined, final⟩ := M.wordMachine_run_of_contents run contents
  have word : out.output = v := final.output_eq.trans (Tape.input_output _)
  exact ⟨true, out, M.wordMachine.run_mono whole joined, by simpa only [word] using correct⟩

theorem polyTimeManyOne_of_alphabet (M : AlphabetMachine (k + 2)) {d : Nat} {A B : Language}
    (reduces : ∀ w, ∃ a v, M.runFrom (poly d w.length) M.start (binaryInput k w) = some (a, binaryInput k v) ∧
      (A w ↔ B v)) : PolyTimeManyOne A B := by
  apply M.polyTimeManyOne_of_alphabet_contents
  intro w
  obtain ⟨a, v, run, correct⟩ := reduces w
  exact ⟨a, v, _, run, AlphabetTape.encoded_binaryInput k v, correct⟩

end FO2PO.Statements.AlphabetMachine
