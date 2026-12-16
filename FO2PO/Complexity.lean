import FO2PO.Guarded
import FO2PO.OrbitPruning

namespace FO2PO.Complexity

/-- A uniform choice of polynomial majorants, including at input lengths 0 and 1. -/
def poly (d n : Nat) : Nat := (n + 2) ^ d
def single (d n : Nat) : Nat := 2 ^ poly d n
def double (d n : Nat) : Nat := 2 ^ single d n

theorem poly_mono (d : Nat) {a b : Nat} (h : a ≤ b) : poly d a ≤ poly d b :=
  Nat.pow_le_pow_left (Nat.add_le_add_right h 2) d

theorem single_mono (d : Nat) {a b : Nat} (h : a ≤ b) : single d a ≤ single d b :=
  Nat.pow_le_pow_right (by decide) (poly_mono d h)

theorem double_mono_degree (n : Nat) {a b : Nat} (h : a ≤ b) :
    double a n ≤ double b n :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by omega) h))

private theorem degree_le_poly (d n : Nat) : d ≤ poly d n :=
  Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := d)))
    (Nat.pow_le_pow_left (by omega) d)

private theorem poly_positive (d n : Nat) : 0 < poly d n :=
  Nat.pow_pos (by omega)

def HasPolyBound (f : Nat → Nat) : Prop := ∃ d, ∀ n, f n ≤ poly d n

namespace HasPolyBound

theorem const (c : Nat) : HasPolyBound (fun _ => c) := ⟨c, degree_le_poly c⟩

theorem argument : HasPolyBound (fun n => n) := ⟨1, fun n => by simp [poly]⟩

theorem add {f g : Nat → Nat} (hf : HasPolyBound f) (hg : HasPolyBound g) : HasPolyBound (fun n => f n + g n) := by
  obtain ⟨a, hf⟩ := hf
  obtain ⟨b, hg⟩ := hg
  let d := max a b
  refine ⟨d + 1, fun n => ?_⟩
  have fa := Nat.le_trans (hf n) (Nat.pow_le_pow_right (n := n + 2) (by omega) (Nat.le_max_left a b))
  have gb := Nat.le_trans (hg n) (Nat.pow_le_pow_right (n := n + 2) (by omega) (Nat.le_max_right a b))
  change f n ≤ poly d n at fa
  change g n ≤ poly d n at gb
  calc
    f n + g n ≤ poly d n * 2 := by omega
    _ ≤ poly d n * (n + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = poly (d + 1) n := (Nat.pow_succ _ _).symm

theorem mul {f g : Nat → Nat} (hf : HasPolyBound f) (hg : HasPolyBound g) : HasPolyBound (fun n => f n * g n) := by
  obtain ⟨a, hf⟩ := hf
  obtain ⟨b, hg⟩ := hg
  refine ⟨a + b, fun n => ?_⟩
  calc
    f n * g n ≤ poly a n * poly b n := Nat.mul_le_mul (hf n) (hg n)
    _ = poly (a + b) n := (Nat.pow_add _ _ _).symm

theorem pow {f : Nat → Nat} (hf : HasPolyBound f) (k : Nat) : HasPolyBound (fun n => f n ^ k) := by
  obtain ⟨a, hf⟩ := hf
  refine ⟨a * k, fun n => ?_⟩
  calc
    f n ^ k ≤ (poly a n) ^ k := Nat.pow_le_pow_left (hf n) k
    _ = poly (a * k) n := (Nat.pow_mul _ _ _).symm

end HasPolyBound

private theorem two_le_single (d n : Nat) : 2 ≤ single d n :=
  Nat.pow_le_pow_right (n := 2) (by decide) (poly_positive d n)

theorem single_of_single (a b n : Nat) :
    single b (single a n) ≤ double (a + b + 1) n := by
  apply Nat.pow_le_pow_right (n := 2) (by decide)
  have hsmall : single a n + 2 ≤ 2 ^ (poly a n + 1) := by
    rw [Nat.pow_succ, ← single]
    have h := two_le_single a n
    omega
  have hmul : (poly a n + 1) * b ≤ poly (a + b + 1) n := by
    have ha : poly a n + 1 ≤ poly a n * (n + 2) := by
      have h := poly_positive a n
      calc
        poly a n + 1 ≤ poly a n * 2 := by omega
        _ ≤ poly a n * (n + 2) := Nat.mul_le_mul_left _ (by omega)
    calc
      (poly a n + 1) * b ≤ (poly a n * (n + 2)) * poly b n :=
        Nat.mul_le_mul ha (degree_le_poly b n)
      _ = poly (a + b + 1) n := by
        simp only [poly, Nat.pow_succ, Nat.pow_add]
        ac_rfl
  calc
    poly b (single a n) ≤ (2 ^ (poly a n + 1)) ^ b := Nat.pow_le_pow_left hsmall b
    _ = 2 ^ ((poly a n + 1) * b) := (Nat.pow_mul ..).symm
    _ ≤ single (a + b + 1) n := Nat.pow_le_pow_right (by decide) hmul

theorem double_mul_self (d n : Nat) :
    double d n * double d n ≤ double (d + 1) n := by
  change 2 ^ single d n * 2 ^ single d n ≤ 2 ^ single (d + 1) n
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (n := 2) (by decide)
  have h : poly d n + 1 ≤ poly (d + 1) n := by
    have heq : poly (d + 1) n = poly d n * (n + 2) := by simp [poly, Nat.pow_succ]
    rw [heq]
    have hd := poly_positive d n
    calc
      poly d n + 1 ≤ poly d n * 2 := by omega
      _ ≤ poly d n * (n + 2) := Nat.mul_le_mul_left _ (by omega)
  simpa [single, Nat.pow_succ, Nat.mul_two] using
    Nat.pow_le_pow_right (n := 2) (by decide) h

private theorem double_positive (d n : Nat) : 0 < double d n :=
  Nat.pow_pos (by decide)

theorem double_sum_product (d n : Nat) :
    double d n + double d n * double d n ≤ double (d + 2) n := by
  have h := double_mul_self d n
  have hpos := double_positive d n
  have hd₂ : 2 ≤ double d n := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_trans (by decide : 1 ≤ 2) (two_le_single d n))
  have hm : double d n ≤ double (d + 1) n := double_mono_degree n (by omega)
  have hd' : 2 ≤ double (d + 1) n := Nat.le_trans hd₂ hm
  calc
    double d n + double d n * double d n ≤ double (d + 1) n * 2 := by omega
    _ ≤ double (d + 1) n * double (d + 1) n := Nat.mul_le_mul_left _ hd'
    _ ≤ double (d + 2) n := double_mul_self (d + 1) n

/-- Addition of normalizer work and sequential work for all branches.
The hypotheses refer to the actual branch-size bounds of the chosen encoding. -/
theorem compose_budget (a b n buildWork count m : Nat)
    (buildBound : buildWork ≤ double a n)
    (branchBound : count ≤ double a n)
    (sizeBound : m ≤ single a n) :
    buildWork + count * single b m ≤ double (a + b + 3) n := by
  let d := a + b + 1
  have ha : double a n ≤ double d n := double_mono_degree n (by dsimp [d]; omega)
  have hb : single b m ≤ double d n :=
    Nat.le_trans (single_mono b sizeBound) (single_of_single a b n)
  calc
    buildWork + count * single b m ≤ double d n + double d n * double d n :=
      Nat.add_le_add (Nat.le_trans buildBound ha) (Nat.mul_le_mul (Nat.le_trans branchBound ha) hb)
    _ ≤ double (d + 2) n := double_sum_product d n

theorem poly_of_poly (a b n : Nat) :
    poly b (poly a n) ≤ poly ((a + 2) * b) n := by
  change (poly a n + 2) ^ b ≤ (n + 2) ^ ((a + 2) * b)
  rw [Nat.pow_mul]
  apply Nat.pow_le_pow_left
  have hd := poly_positive a n
  have hn : 3 ≤ (n + 2) ^ 2 := by
    exact Nat.le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_left (by omega) 2)
  calc
    poly a n + 2 ≤ poly a n * 3 := by omega
    _ ≤ poly a n * (n + 2) ^ 2 := Nat.mul_le_mul_left _ hn
    _ = (n + 2) ^ (a + 2) := (Nat.pow_add ..).symm

theorem single_of_poly (a b n : Nat) :
    single b (poly a n) ≤ single ((a + 2) * b) n :=
  Nat.pow_le_pow_right (by decide) (poly_of_poly a b n)

theorem single_mono_degree (n : Nat) {a b : Nat} (h : a ≤ b) :
    single a n ≤ single b n :=
  Nat.pow_le_pow_right (n := 2) (by decide) (Nat.pow_le_pow_right (by omega) h)

theorem single_mul_self (d n : Nat) :
    single d n * single d n ≤ single (d + 1) n := by
  change 2 ^ poly d n * 2 ^ poly d n ≤ 2 ^ poly (d + 1) n
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (n := 2) (by decide)
  change poly d n + poly d n ≤ poly d n * (n + 2)
  rw [← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

theorem single_sum_product (d n : Nat) :
    single d n + single d n * single d n ≤ single (d + 2) n := by
  have h := single_mul_self d n
  have hm : single d n ≤ single (d + 1) n := single_mono_degree n (by omega)
  calc
    single d n + single d n * single d n ≤ single (d + 1) n * 2 := by omega
    _ ≤ single (d + 1) n * single (d + 1) n := Nat.mul_le_mul_left _ (two_le_single _ _)
    _ ≤ single (d + 2) n := single_mul_self (d + 1) n

/-- Explicit normal forms have single-exponential total work if protected
branch sizes are polynomial and every protected branch has a single-
exponential solver. -/
theorem explicit_budget (a b c n buildWork count q : Nat)
    (buildBound : buildWork ≤ single c n)
    (branchBound : count ≤ single c n)
    (sizeBound : q ≤ poly a n) :
    buildWork + count * single b q ≤ single (c + (a + 2) * b + 2) n := by
  let d := c + (a + 2) * b
  have hc : single c n ≤ single d n := single_mono_degree n (by dsimp [d]; omega)
  have hd : single ((a + 2) * b) n ≤ single d n :=
    single_mono_degree n (by dsimp [d]; omega)
  have hb : single b q ≤ single d n :=
    Nat.le_trans (single_mono b sizeBound) (Nat.le_trans (single_of_poly a b n) hd)
  calc
    buildWork + count * single b q ≤ single d n + single d n * single d n :=
      Nat.add_le_add (Nat.le_trans buildBound hc) (Nat.mul_le_mul (Nat.le_trans branchBound hc) hb)
    _ ≤ single (d + 2) n := single_sum_product d n

theorem poly_of_single (e d k : Nat) :
    poly e (single d k) ≤ single (d + e + 1) k := by
  let x := single d k
  have two : 2 ≤ x := by
    unfold x single poly
    exact Nat.pow_le_pow_right (n := 2) (by decide) (Nat.one_le_pow d (k + 2) (by omega))
  have base : x + 2 ≤ x * x := by
    have h := Nat.mul_le_mul_left x two
    omega
  calc
    poly e x ≤ (x * x) ^ e := Nat.pow_le_pow_left base _
    _ = (x ^ 2) ^ e := by rw [Nat.pow_two]
    _ = 2 ^ (poly d k * (2 * e)) := by
      unfold x single
      rw [← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ single (d + e + 1) k := by
      unfold single
      apply Nat.pow_le_pow_right (by decide)
      have bound : 2 * e ≤ poly (e + 1) k := by
        have linear : e ≤ (k + 2) ^ e := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self ..))
          (Nat.pow_le_pow_left (by omega) _)
        change 2 * e ≤ (k + 2) ^ (e + 1)
        rw [Nat.pow_succ, Nat.mul_comm 2 e]
        exact Nat.mul_le_mul linear (by omega)
      have eq : poly d k * poly (e + 1) k = poly (d + e + 1) k := by
        unfold poly
        rw [← Nat.pow_add, ← Nat.add_assoc]
      rw [← eq]
      exact Nat.mul_le_mul_left _ bound

end FO2PO.Complexity
