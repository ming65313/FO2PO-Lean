import FO2PO.Statements
import FO2PO.Guarded

/-! Length bounds for binary encodings and the translation of guarded formulas. -/

namespace FO2PO.EncodingBounds

open FO2PO.Statements
open FO2PO.Complexity
open FO2PO.NormalForm

/-! ### Part 1: Elementary Arithmetic & List-Length Helpers -/

private theorem sum_map_le {α : Type} (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_map_ge {α : Type} (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, c ≤ f x) : xs.length * c ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    rw [Nat.pow_succ]; omega

private theorem log2_le_self (n : Nat) : n.log2 ≤ n := by
  by_cases h0 : n = 0
  · subst h0; simp
  · exact Nat.le_trans (nat_le_two_pow n.log2) (Nat.log2_self_le h0)

private theorem poly_pow_mul (a b n : Nat) : poly a n * poly b n = poly (a + b) n := by
  simp [poly, Nat.pow_add]

private theorem poly_mono_deg (n : Nat) {a b : Nat} (h : a ≤ b) : poly a n ≤ poly b n :=
  Nat.pow_le_pow_right (by omega) h

private theorem le_poly_one (n : Nat) : n ≤ poly 1 n := by
  simp [poly]

private theorem add_two_le_poly_one (n : Nat) : n + 2 ≤ poly 1 n := by
  simp [poly]

/-! ### Part 2: Binary Encoding Length Bounds -/

theorem encodeNat_length (n : Nat) : (encodeNat n).length = 2 * (n.log2 + 1) + 1 := by
  unfold encodeNat
  simp only [List.length_append, List.length_replicate, List.length_map, List.length_range,
    List.length_singleton]
  omega

theorem encodeNat_length_ge (n : Nat) : 3 ≤ (encodeNat n).length := by
  rw [encodeNat_length]; omega

theorem encodeNat_length_le (n : Nat) : (encodeNat n).length ≤ 2 * n + 3 := by
  rw [encodeNat_length]
  have := log2_le_self n
  omega

theorem encodeList_length_le {α : Type} (f : α → Word) (xs : List α) (c : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ c) :
    (encodeList f xs).length ≤ 2 * xs.length + 3 + xs.length * c := by
  unfold encodeList
  rw [List.length_append, List.length_flatMap]
  have h1 := encodeNat_length_le xs.length
  have h2 := sum_map_le xs (fun x => (f x).length) c h
  omega

theorem encodeList_length_ge_len {α : Type} (f : α → Word) (xs : List α)
    (h : ∀ x ∈ xs, 1 ≤ (f x).length) :
    xs.length ≤ (encodeList f xs).length := by
  unfold encodeList
  rw [List.length_append, List.length_flatMap]
  have h2 := sum_map_ge xs (fun x => (f x).length) 1 h
  simp only [Nat.mul_one] at h2
  omega

theorem encodeFormula_length_ge_nodes {σ : Signature} (p : Formula σ) :
    p.nodes ≤ (encodeFormula p).length := by
  induction p with
  | falsum =>
    simp only [Formula.nodes, encodeFormula]
    have := encodeNat_length_ge 0; omega
  | eq a b =>
    simp only [Formula.nodes, encodeFormula, List.length_append]
    have := encodeNat_length_ge 1; omega
  | lt a b =>
    simp only [Formula.nodes, encodeFormula, List.length_append]
    have := encodeNat_length_ge 2; omega
  | rel r args =>
    simp only [Formula.nodes, encodeFormula, List.length_append]
    have := encodeNat_length_ge 3; omega
  | neg p ih =>
    simp only [Formula.nodes, encodeFormula, List.length_append]
    have := encodeNat_length_ge 4; omega
  | and p q ip iq =>
    simp only [Formula.nodes, encodeFormula, List.length_append]
    have := encodeNat_length_ge 5; omega
  | ex v p ih =>
    simp only [Formula.nodes, encodeFormula, List.length_append]
    have := encodeNat_length_ge 6; omega

theorem encodeInput_sig_plus_nodes_le (i : Decision.Input) :
    i.1.length + i.2.1.nodes ≤ (encodeInput i).length := by
  unfold encodeInput
  rw [List.length_append]
  have h1 : i.1.length ≤ (encodeList encodeNat i.1).length :=
    encodeList_length_ge_len encodeNat i.1 (fun a _ => Nat.le_trans (by decide) (encodeNat_length_ge a))
  have h2 : i.2.1.nodes ≤ (encodeFormula i.2.1).length := encodeFormula_length_ge_nodes i.2.1
  omega

/-- Target-list length of a B1–B10 clause (`0` for clauses without a target list). -/
def clauseTargetsLen {k : Nat} : Clause k → Nat
  | .b6 _ xs | .b7 _ xs | .b8 _ xs | .b9 xs | .b10 xs => xs.length
  | _ => 0

theorem encodeClause_length_ge {k : Nat} (cl : Clause k) : 3 ≤ (encodeClause cl).length := by
  cases cl with
  | b1 a | b2a a | b2b a b | b3 a b | b4 a b | b5a a | b5b a b
  | b6 a xs | b7 a xs | b8 a xs | b9 xs | b10 xs =>
    simp only [encodeClause, List.length_append]
    have := encodeNat_length_ge 0
    have := encodeNat_length_ge 1
    have := encodeNat_length_ge 2
    have := encodeNat_length_ge 3
    have := encodeNat_length_ge 4
    have := encodeNat_length_ge 5
    have := encodeNat_length_ge 6
    have := encodeNat_length_ge 7
    have := encodeNat_length_ge 8
    have := encodeNat_length_ge 9
    have := encodeNat_length_ge 10
    have := encodeNat_length_ge 11
    omega

theorem encodeClause_length_le {k t : Nat} (cl : Clause k) (ht : clauseTargetsLen cl ≤ t) :
    (encodeClause cl).length ≤ (t + 3) * (2 * k + 11) := by
  have htag : ∀ m ≤ 11, (encodeNat m).length ≤ 11 := by
    intro m hm
    rw [encodeNat_length]
    have hlog : m.log2 ≤ 4 := by
      cases m with
      | zero => simp
      | succ m => exact Nat.le_of_lt ((Nat.log2_lt (by omega)).mpr (by omega))
    omega
  have hfin : ∀ a : Fin k, (encodeNat a.val).length ≤ 2 * k + 3 := fun a =>
    Nat.le_trans (encodeNat_length_le a.val) (by have := a.isLt; omega)
  have htgt : ∀ xs : List (Fin k), xs.length ≤ t →
      (encodeList (fun a : Fin k => encodeNat a.val) xs).length ≤
        2 * t + 3 + t * (2 * k + 3) := by
    intro xs hxs
    have h1 := encodeList_length_le (fun a : Fin k => encodeNat a.val) xs (2 * k + 3)
      (fun a _ => hfin a)
    have h2 : xs.length * (2 * k + 3) ≤ t * (2 * k + 3) := Nat.mul_le_mul_right _ hxs
    omega
  have h3le : 3 * (2 * k + 11) ≤ (t + 3) * (2 * k + 11) := Nat.mul_le_mul_right _ (by omega)
  have htmul : t * (2 * k + 3) + 2 * t ≤ t * (2 * k + 11) := by
    have h1 : t * (2 * k + 3) + t * 2 = t * (2 * k + 5) := (Nat.mul_add t (2 * k + 3) 2).symm
    have h2 : t * (2 * k + 5) ≤ t * (2 * k + 11) := Nat.mul_le_mul_left t (by omega)
    rw [Nat.mul_comm 2 t]; omega
  have hexp : (t + 3) * (2 * k + 11) = t * (2 * k + 11) + 3 * (2 * k + 11) := Nat.add_mul ..
  cases cl with
  | b1 a =>
    simp only [encodeClause, List.length_append]
    have := htag 0 (by omega); have := hfin a; omega
  | b2a a =>
    simp only [encodeClause, List.length_append]
    have := htag 1 (by omega); have := hfin a; omega
  | b2b a b =>
    simp only [encodeClause, List.length_append]
    have := htag 2 (by omega); have := hfin a; have := hfin b; omega
  | b3 a b =>
    simp only [encodeClause, List.length_append]
    have := htag 3 (by omega); have := hfin a; have := hfin b; omega
  | b4 a b =>
    simp only [encodeClause, List.length_append]
    have := htag 4 (by omega); have := hfin a; have := hfin b; omega
  | b5a a =>
    simp only [encodeClause, List.length_append]
    have := htag 5 (by omega); have := hfin a; omega
  | b5b a b =>
    simp only [encodeClause, List.length_append]
    have := htag 6 (by omega); have := hfin a; have := hfin b; omega
  | b6 a xs =>
    simp only [encodeClause, List.length_append]
    have := htag 7 (by omega); have := hfin a; have := htgt xs ht; omega
  | b7 a xs =>
    simp only [encodeClause, List.length_append]
    have := htag 8 (by omega); have := hfin a; have := htgt xs ht; omega
  | b8 a xs =>
    simp only [encodeClause, List.length_append]
    have := htag 9 (by omega); have := hfin a; have := htgt xs ht; omega
  | b9 xs =>
    simp only [encodeClause, List.length_append]
    have := htag 10 (by omega); have := htgt xs ht; omega
  | b10 xs =>
    simp only [encodeClause, List.length_append]
    have := htag 11 (by omega); have := htgt xs ht; omega

theorem encodeNormal_colors_plus_clauses_le (I : NormalForm.Input) :
    I.colors + I.clauses.length ≤ (encodeNormal I).length := by
  unfold encodeNormal
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  have hcl : I.clauses.length ≤ (encodeList encodeClause I.clauses).length :=
    encodeList_length_ge_len encodeClause I.clauses
      (fun c _ => Nat.le_trans (by decide) (encodeClause_length_ge c))
  omega

theorem encodeNormal_length_le (I : NormalForm.Input) (t : Nat)
    (ht : ∀ cl ∈ I.clauses, clauseTargetsLen cl ≤ t) :
    (encodeNormal I).length ≤
      I.colors + 4 + 2 * I.clauses.length + I.clauses.length * ((t + 3) * (2 * I.colors + 11)) := by
  unfold encodeNormal
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  have hlist := encodeList_length_le encodeClause I.clauses ((t + 3) * (2 * I.colors + 11))
    (fun cl hcl => encodeClause_length_le cl (ht cl hcl))
  omega

/-! ### Part 3: Polynomial Binary Encoding Bound for `Guarded.sentence` -/

private theorem encodeFormula_length_le_monadic {σ : Signature} (hmon : ∀ a ∈ σ, a = 1)
    (p : Formula σ) :
    (encodeFormula p).length ≤ p.nodes * (2 * σ.length + 14) := by
  have htag : ∀ m ≤ 6, (encodeNat m).length ≤ 9 := by
    intro m hm
    rw [encodeNat_length]
    have hlog : m.log2 ≤ 3 := by
      cases m with
      | zero => simp
      | succ m => exact Nat.le_of_lt ((Nat.log2_lt (by omega)).mpr (by omega))
    omega
  induction p with
  | falsum =>
    simp only [encodeFormula, Formula.nodes, Nat.one_mul]
    have := htag 0 (by omega); omega
  | eq a b =>
    simp only [encodeFormula, Formula.nodes, List.length_append, Nat.one_mul]
    have := htag 1 (by omega)
    have ha : (encodeVar a).length = 1 := by cases a <;> rfl
    have hb : (encodeVar b).length = 1 := by cases b <;> rfl
    omega
  | lt a b =>
    simp only [encodeFormula, Formula.nodes, List.length_append, Nat.one_mul]
    have := htag 2 (by omega)
    have ha : (encodeVar a).length = 1 := by cases a <;> rfl
    have hb : (encodeVar b).length = 1 := by cases b <;> rfl
    omega
  | rel r args =>
    simp only [encodeFormula, Formula.nodes, List.length_append, List.length_flatMap, Nat.one_mul]
    have h3 := htag 3 (by omega)
    have hr : (encodeNat r.val).length ≤ 2 * σ.length + 3 :=
      Nat.le_trans (encodeNat_length_le r.val) (by have := r.isLt; omega)
    have har : σ.get r = 1 := hmon (σ.get r) (List.get_mem σ r)
    have hargs : ((List.finRange (σ.get r)).map fun i => (encodeVar (args i)).length).sum ≤ 1 := by
      have h1 := sum_map_le (List.finRange (σ.get r)) (fun i => (encodeVar (args i)).length) 1
        (fun i _ => by cases args i <;> simp [encodeVar])
      rw [List.length_finRange] at h1
      have h2 : σ.get r * 1 = 1 := by omega
      exact Nat.le_trans h1 (Nat.le_of_eq h2)
    omega
  | neg p ih =>
    simp only [encodeFormula, Formula.nodes, List.length_append]
    have h4 := htag 4 (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | and p q ip iq =>
    simp only [encodeFormula, Formula.nodes, List.length_append]
    have h5 := htag 5 (by omega)
    have hexp : (1 + p.nodes + q.nodes) * (2 * σ.length + 14) =
        (2 * σ.length + 14) + p.nodes * (2 * σ.length + 14) + q.nodes * (2 * σ.length + 14) := by
      simp [Nat.add_mul, Nat.one_mul]
    omega
  | ex v p ih =>
    simp only [encodeFormula, Formula.nodes, List.length_append]
    have h6 := htag 6 (by omega)
    have hv : (encodeVar v).length = 1 := by cases v <;> rfl
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- The guarded translation produces a monadic-signature `FO2PO` input preserving satisfiability,
with explicit polynomial binary encoding length `≤ Complexity.poly 7 (n + p.nodes)`. -/
theorem guarded_encodeInput_poly {n : Nat} (p : Guarded.Guarded n) :
    let inp : Decision.Input := ⟨Guarded.signature n, Guarded.sentence p⟩
    (∀ a ∈ inp.1, a = 1) ∧
    (Guarded.Satisfiable.{0} p ↔ Decision.Sat inp) ∧
    (encodeInput inp).length ≤ poly 7 (n + Guarded.nodes p) := by
  intro inp
  have hmon : ∀ a ∈ inp.1, a = 1 := fun a ha => List.eq_of_mem_replicate ha
  refine ⟨hmon, Guarded.satisfiable_translate p, ?_⟩
  let s := n + Guarded.nodes p
  have hsig_len : inp.1.length = n + 1 := by simp [inp, Guarded.signature]
  have hsig_enc : (encodeList encodeNat inp.1).length ≤ 7 * (n + 1) + 3 := by
    have h1 := encodeList_length_le encodeNat inp.1 5
      (fun a ha => by rw [hmon a ha]; exact encodeNat_length_le 1)
    rw [hsig_len] at h1
    omega
  have hform_enc : (encodeFormula inp.2.1).length ≤ (11 * Guarded.nodes p + 6) * (2 * (n + 1) + 14) := by
    have h1 := encodeFormula_length_le_monadic hmon inp.2.1
    rw [hsig_len] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Guarded.sentence_nodes p))
  have htotal : (encodeInput inp).length ≤
      7 * (n + 1) + 3 + (11 * Guarded.nodes p + 6) * (2 * (n + 1) + 14) := by
    unfold encodeInput
    rw [List.length_append]
    omega
  have hs1 : 11 * Guarded.nodes p + 6 ≤ 11 * (s + 2) := by omega
  have hs2 : 2 * (n + 1) + 14 ≤ 8 * (s + 2) := by omega
  have hprod : (11 * Guarded.nodes p + 6) * (2 * (n + 1) + 14) ≤ 88 * (s + 2) ^ 2 := by
    calc (11 * Guarded.nodes p + 6) * (2 * (n + 1) + 14)
        ≤ (11 * (s + 2)) * (8 * (s + 2)) := Nat.mul_le_mul hs1 hs2
      _ = (11 * 8) * ((s + 2) * (s + 2)) := by ac_rfl
      _ = 88 * (s + 2) ^ 2 := by simp [Nat.pow_succ]
  have hlin : 7 * (n + 1) + 3 ≤ 7 * (s + 2) ^ 2 := by
    have h1 : s + 2 ≤ (s + 2) ^ 2 := by
      calc s + 2 = (s + 2) * 1 := (Nat.mul_one _).symm
        _ ≤ (s + 2) * (s + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = (s + 2) ^ 2 := by simp [Nat.pow_succ]
    omega
  have hsum : (encodeInput inp).length ≤ 95 * (s + 2) ^ 2 := by omega
  have hnodes_pos : 1 ≤ Guarded.nodes p := by cases p <;> simp [Guarded.nodes] <;> omega
  have hs3 : 3 ≤ s + 2 := by omega
  have hpow5 : 95 ≤ (s + 2) ^ 5 := by
    have : 3 ^ 5 ≤ (s + 2) ^ 5 := Nat.pow_le_pow_left hs3 5
    omega
  calc (encodeInput inp).length
      ≤ 95 * (s + 2) ^ 2 := hsum
    _ ≤ (s + 2) ^ 5 * (s + 2) ^ 2 := Nat.mul_le_mul_right _ hpow5
    _ = poly 7 s := by simp [poly, ← Nat.pow_add]

end FO2PO.EncodingBounds
