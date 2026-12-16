import Std

namespace FO2PO.BuchiTree

/-! ### 1. Nondeterministic Büchi Tree Automata on infinite full binary trees -/

/-- A nondeterministic Büchi tree automaton over infinite full binary trees
(domain `List Bool`, with left child `v ++ [false]` and right child `v ++ [true]`).
Input symbols are absorbed into states for emptiness checking. -/
structure Auto (n : Nat) where
  init : Fin n → Bool
  accept : Fin n → Bool
  trans : Fin n → Fin n → Fin n → Bool

/-- Prefix of length `k` along an infinite branch `π : Nat → Bool`. -/
def branchPrefix (π : Nat → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => branchPrefix π k ++ [π k]

theorem branchPrefix_length (π : Nat → Bool) (k : Nat) :
    (branchPrefix π k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [branchPrefix, ih]

/-- A run `ρ : List Bool → Fin n` respects `A.init` at the root and `A.trans` at every node. -/
def ValidRun {n : Nat} (A : Auto n) (ρ : List Bool → Fin n) : Prop :=
  A.init (ρ []) = true ∧
  ∀ v : List Bool, A.trans (ρ v) (ρ (v ++ [false])) (ρ (v ++ [true])) = true

/-- Büchi acceptance: every infinite branch visits an accepting state infinitely often. -/
def BuchiAccepts {n : Nat} (A : Auto n) (ρ : List Bool → Fin n) : Prop :=
  ∀ (π : Nat → Bool) (k : Nat), ∃ m, k ≤ m ∧ A.accept (ρ (branchPrefix π m)) = true

/-- Emptiness / nonemptiness of a nondeterministic Büchi tree automaton. -/
def Nonempty {n : Nat} (A : Auto n) : Prop :=
  ∃ ρ : List Bool → Fin n, ValidRun A ρ ∧ BuchiAccepts A ρ

/-! ### 2. Executable nested fixed-point emptiness decision procedure -/

/-- One-step controllable predecessor: states `q` having a transition `(qL, qR)` with
both children in `S`. -/
def cpre {n : Nat} (A : Auto n) (S : Fin n → Bool) (q : Fin n) : Bool :=
  (List.finRange n).any fun qL =>
    (List.finRange n).any fun qR =>
      A.trans q qL qR && S qL && S qR

theorem cpre_eq_true {n : Nat} (A : Auto n) (S : Fin n → Bool) (q : Fin n) :
    cpre A S q = true ↔
      ∃ qL qR : Fin n, A.trans q qL qR = true ∧ S qL = true ∧ S qR = true := by
  unfold cpre
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, and_assoc]

theorem cpre_mono {n : Nat} (A : Auto n) {S T : Fin n → Bool}
    (h : ∀ q, S q = true → T q = true) {q : Fin n} (hq : cpre A S q = true) :
    cpre A T q = true := by
  obtain ⟨qL, qR, htr, hL, hR⟩ := (cpre_eq_true A S q).mp hq
  exact (cpre_eq_true A T q).mpr ⟨qL, qR, htr, h qL hL, h qR hR⟩

/-- Inner least fixed-point iteration `μ Y. target ∪ CPre(Y)` computing states that can
force every branch into `target` in at most `k` steps. -/
def attrIter {n : Nat} (A : Auto n) (target : Fin n → Bool) : Nat → Fin n → Bool
  | 0, _ => false
  | k + 1, q => target q || cpre A (attrIter A target k) q

def attr {n : Nat} (A : Auto n) (target : Fin n → Bool) : Fin n → Bool :=
  attrIter A target n

/-- Target for one outer round: accepting states that can transition back into `X`. -/
def stepTarget {n : Nat} (A : Auto n) (X : Fin n → Bool) (q : Fin n) : Bool :=
  A.accept q && cpre A X q

/-- Outer greatest fixed-point iteration `ν X. attr(F ∩ CPre(X))`. -/
def winIter {n : Nat} (A : Auto n) : Nat → Fin n → Bool
  | 0, _ => true
  | k + 1, q => attr A (stepTarget A (winIter A k)) q

def winSet {n : Nat} (A : Auto n) : Fin n → Bool :=
  winIter A n

/-- Store a whole round before using it as the input of the next round. -/
private def attrTable {n : Nat} (A : Auto n) (target : Vector Bool n) : Nat → Vector Bool n
  | 0 => Vector.replicate n false
  | k + 1 =>
    let before := attrTable A target k
    Vector.ofFn fun q => target[q.val] || cpre A (fun p => before[p.val]) q

private theorem attrTable_get {n : Nat} (A : Auto n) (target : Vector Bool n)
    (k : Nat) (q : Fin n) :
    (attrTable A target k)[q.val] = attrIter A (fun p => target[p.val]) k q := by
  induction k generalizing q with
  | zero => simp [attrTable, attrIter]
  | succ k ih =>
    have before : (fun p : Fin n => (attrTable A target k)[p.val]) = attrIter A (fun p => target[p.val]) k :=
      funext ih
    simp only [attrTable, Vector.getElem_ofFn, attrIter, before]

private def winTable {n : Nat} (A : Auto n) : Nat → Vector Bool n
  | 0 => Vector.replicate n true
  | k + 1 =>
    let before := winTable A k
    let target := Vector.ofFn (stepTarget A fun p => before[p.val])
    attrTable A target n

private theorem winTable_get {n : Nat} (A : Auto n) (k : Nat) (q : Fin n) :
    (winTable A k)[q.val] = winIter A k q := by
  induction k generalizing q with
  | zero => simp [winTable, winIter]
  | succ k ih =>
    have before : (fun p : Fin n => (winTable A k)[p.val]) = winIter A k := funext ih
    rw [winTable, attrTable_get, winIter, attr]
    simp only [Vector.getElem_ofFn, before]

/-- Executable polynomial-time nonemptiness checker for `BuchiTree.Auto n`. -/
def isNonempty {n : Nat} (A : Auto n) : Bool :=
  let winning := winTable A n
  (List.finRange n).any fun q => A.init q && winning[q.val]

theorem isNonempty_eq_scan {n : Nat} (A : Auto n) :
    isNonempty A =
  (List.finRange n).any fun q => A.init q && winSet A q
  := by simp only [isNonempty, winTable_get, winSet]

/-! ### 3. Monotonicity and finite stabilization of the inner and outer fixed points -/

private def countTrue {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter S).length

private theorem countTrue_le {n : Nat} (S : Fin n → Bool) : countTrue S ≤ n :=
  Nat.le_trans (List.length_filter_le ..) (by simp)

private theorem filter_length_le_of_imp {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons]
    cases hp : p a
    · cases q a <;> simp <;> omega
    · have hq : q a = true := h a (List.mem_cons_self ..) hp
      simp only [hq, ite_true, List.length_cons]; omega

private theorem filter_length_lt_of_strict {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q x = true)
    (hstrict : ∃ x ∈ xs, p x = false ∧ q x = true) :
    (xs.filter p).length < (xs.filter q).length := by
  induction xs with
  | nil => rcases hstrict with ⟨_, hm, _⟩; cases hm
  | cons a xs ih =>
    have htail : ∀ x ∈ xs, p x = true → q x = true :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.filter_cons]
    rcases hstrict with ⟨x, hx, hpx, hqx⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hpx, hqx]
      have hle := filter_length_le_of_imp xs p q htail
      simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
    · have hlt := ih htail ⟨x, hx', hpx, hqx⟩
      cases hp : p a
      · cases q a <;> simp <;> omega
      · have hq : q a = true := h a (List.mem_cons_self ..) hp
        simp only [hq, ite_true, List.length_cons]; omega

private theorem countTrue_lt_of_ne {n : Nat} {S T : Fin n → Bool}
    (hle : ∀ q, S q = true → T q = true) (hne : S ≠ T) :
    countTrue S < countTrue T := by
  have hex : ∃ q : Fin n, S q = false ∧ T q = true := by
    by_cases h : ∃ q : Fin n, S q = false ∧ T q = true
    · exact h
    · exfalso; apply hne; funext q
      cases hS : S q
      · cases hT : T q
        · rfl
        · exact False.elim (h ⟨q, hS, hT⟩)
      · exact (hle q hS).symm
  obtain ⟨q, hSq, hTq⟩ := hex
  exact filter_length_lt_of_strict (List.finRange n) S T (fun x _ => hle x)
    ⟨q, List.mem_finRange q, hSq, hTq⟩

private def lfpIter {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool)) : Nat → Fin n → Bool
  | 0 => fun _ => false
  | k + 1 => F (lfpIter F k)

private def gfpIter {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool)) : Nat → Fin n → Bool
  | 0 => fun _ => true
  | k + 1 => F (gfpIter F k)

/-- Generic stabilization for an increasing chain `lfpIter F`: reaches a fixed point by step `n`. -/
private theorem lfp_stabilizes {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool))
    (hmono : ∀ S T, (∀ q, S q = true → T q = true) → ∀ q, F S q = true → F T q = true) :
    F (lfpIter F n) = lfpIter F n := by
  have hstep : ∀ k q, lfpIter F k q = true → lfpIter F (k + 1) q = true := by
    intro k
    induction k with
    | zero => intro q h; cases h
    | succ k ih => exact fun q h => hmono (lfpIter F k) (lfpIter F (k + 1)) ih q h
  have hstay : ∀ k, lfpIter F (k + 1) = lfpIter F k → ∀ m, lfpIter F (k + m) = lfpIter F k := by
    intro k hfix m
    induction m with
    | zero => rfl
    | succ m ih =>
      show lfpIter F ((k + m) + 1) = lfpIter F k
      change F (lfpIter F (k + m)) = lfpIter F k
      rw [ih]; exact hfix
  have hgrow : ∀ k, (∀ j, j < k → lfpIter F (j + 1) ≠ lfpIter F j) → k ≤ countTrue (lfpIter F k) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hne
      have h1 := ih (fun j hj => hne j (Nat.lt_succ_of_lt hj))
      have h2 := countTrue_lt_of_ne (hstep k) (Ne.symm (hne k (Nat.lt_succ_self k)))
      omega
  by_cases hfp : ∃ j, j ≤ n ∧ lfpIter F (j + 1) = lfpIter F j
  · obtain ⟨j, hjle, hjeq⟩ := hfp
    have h1 := hstay j hjeq (n - j)
    have h2 := hstay j hjeq (n - j + 1)
    have heq1 : j + (n - j) = n := by omega
    have heq2 : j + (n - j + 1) = n + 1 := by omega
    rw [heq1] at h1; rw [heq2] at h2
    exact h2.trans h1.symm
  · exfalso
    have hall : ∀ j, j < n + 1 → lfpIter F (j + 1) ≠ lfpIter F j := by
      intro j hj heq; exact hfp ⟨j, by omega, heq⟩
    have h1 := hgrow (n + 1) hall
    have h2 := countTrue_le (lfpIter F (n + 1))
    omega

/-- Generic stabilization for a decreasing chain `gfpIter F`: reaches a fixed point by step `n`. -/
private theorem gfp_stabilizes {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool))
    (hmono : ∀ S T, (∀ q, S q = true → T q = true) → ∀ q, F S q = true → F T q = true) :
    F (gfpIter F n) = gfpIter F n := by
  have hstep : ∀ k q, gfpIter F (k + 1) q = true → gfpIter F k q = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih => exact fun q h => hmono (gfpIter F (k + 1)) (gfpIter F k) ih q h
  have hstay : ∀ k, gfpIter F (k + 1) = gfpIter F k → ∀ m, gfpIter F (k + m) = gfpIter F k := by
    intro k hfix m
    induction m with
    | zero => rfl
    | succ m ih =>
      show gfpIter F ((k + m) + 1) = gfpIter F k
      change F (gfpIter F (k + m)) = gfpIter F k
      rw [ih]; exact hfix
  have hshrink : ∀ k, (∀ j, j < k → gfpIter F (j + 1) ≠ gfpIter F j) → countTrue (gfpIter F k) + k ≤ n := by
    intro k
    induction k with
    | zero => intro _; simpa using countTrue_le (gfpIter F 0)
    | succ k ih =>
      intro hne
      have h1 := ih (fun j hj => hne j (Nat.lt_succ_of_lt hj))
      have h2 := countTrue_lt_of_ne (hstep k) (hne k (Nat.lt_succ_self k))
      omega
  by_cases hfp : ∃ j, j ≤ n ∧ gfpIter F (j + 1) = gfpIter F j
  · obtain ⟨j, hjle, hjeq⟩ := hfp
    have h1 := hstay j hjeq (n - j)
    have h2 := hstay j hjeq (n - j + 1)
    have heq1 : j + (n - j) = n := by omega
    have heq2 : j + (n - j + 1) = n + 1 := by omega
    rw [heq1] at h1; rw [heq2] at h2
    exact h2.trans h1.symm
  · exfalso
    have hall : ∀ j, j < n + 1 → gfpIter F (j + 1) ≠ gfpIter F j := by
      intro j hj heq; exact hfp ⟨j, by omega, heq⟩
    have h1 := hshrink (n + 1) hall
    omega

theorem attrIter_mono_step {n : Nat} (A : Auto n) (target : Fin n → Bool) (k : Nat) (q : Fin n)
    (h : attrIter A target k q = true) : attrIter A target (k + 1) q = true := by
  induction k generalizing q with
  | zero => cases h
  | succ k ih =>
    simp only [attrIter, Bool.or_eq_true] at h ⊢
    rcases h with ht | hc
    · exact Or.inl ht
    · exact Or.inr (cpre_mono A ih hc)

theorem attrIter_mono_le {n : Nat} (A : Auto n) (target : Fin n → Bool) {k m : Nat} (hkm : k ≤ m)
    (q : Fin n) (h : attrIter A target k q = true) : attrIter A target m q = true := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact attrIter_mono_step A target _ q ih

theorem attrIter_le_attr {n : Nat} (A : Auto n) (target : Fin n → Bool) {k : Nat} (hk : k ≤ n)
    (q : Fin n) (h : attrIter A target k q = true) : attr A target q = true :=
  attrIter_mono_le A target hk q h

theorem attr_fixed {n : Nat} (A : Auto n) (target : Fin n → Bool) :
    (fun q => target q || cpre A (attr A target) q) = attr A target := by
  let F : (Fin n → Bool) → (Fin n → Bool) := fun Y q => target q || cpre A Y q
  have hmono : ∀ S T, (∀ q, S q = true → T q = true) → ∀ q, F S q = true → F T q = true := by
    intro S T hST q hq
    simp only [F, Bool.or_eq_true] at hq ⊢
    exact hq.imp id (cpre_mono A hST)
  have hstab := lfp_stabilizes F hmono
  have heq : ∀ k, lfpIter F k = attrIter A target k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => funext q; change F (lfpIter F k) q = _; rw [ih]; rfl
  rw [heq n] at hstab
  exact hstab

theorem attr_mono_target {n : Nat} (A : Auto n) {T₁ T₂ : Fin n → Bool}
    (h : ∀ q, T₁ q = true → T₂ q = true) (q : Fin n) :
    attr A T₁ q = true → attr A T₂ q = true := by
  have hiter : ∀ k q, attrIter A T₁ k q = true → attrIter A T₂ k q = true := by
    intro k; induction k with
    | zero => intro _ h0; cases h0
    | succ k ih =>
      intro q hq
      simp only [attrIter, Bool.or_eq_true] at hq ⊢
      exact hq.imp (h q) (cpre_mono A ih)
  exact hiter n q

theorem winSet_fixed {n : Nat} (A : Auto n) :
    attr A (stepTarget A (winSet A)) = winSet A := by
  let F : (Fin n → Bool) → (Fin n → Bool) := fun X => attr A (stepTarget A X)
  have hmono : ∀ S T, (∀ q, S q = true → T q = true) → ∀ q, F S q = true → F T q = true := by
    intro S T hST q hq
    apply attr_mono_target A _ q hq
    intro p hp
    simp only [stepTarget, Bool.and_eq_true] at hp ⊢
    exact ⟨hp.1, cpre_mono A hST hp.2⟩
  have hstab := gfp_stabilizes F hmono
  have heq : ∀ k, gfpIter F k = winIter A k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => funext q; change F (gfpIter F k) q = _; rw [ih]; rfl
  rw [heq n] at hstab
  exact hstab

/-! ### 4. Soundness: positional strategy builds an accepting infinite tree run -/

/-- Find the least rank `r ≤ n` such that `attrIter A (stepTarget A (winSet A)) r q = true`. -/
private def minRank {n : Nat} (A : Auto n) (q : Fin n) : Nat :=
  match (List.range (n + 1)).find? (fun r => attrIter A (stepTarget A (winSet A)) r q) with
  | some r => r
  | none => n + 1

private theorem minRank_spec {n : Nat} (A : Auto n) {q : Fin n} (hw : winSet A q = true) :
    1 ≤ minRank A q ∧ minRank A q ≤ n ∧
    attrIter A (stepTarget A (winSet A)) (minRank A q) q = true ∧
    ∀ r, r < minRank A q → attrIter A (stepTarget A (winSet A)) r q = false := by
  have hattr : attrIter A (stepTarget A (winSet A)) n q = true := by
    have := congrFun (winSet_fixed A) q
    rw [← this] at hw; exact hw
  have hex : ∃ r ∈ List.range (n + 1), attrIter A (stepTarget A (winSet A)) r q = true :=
    ⟨n, List.mem_range.mpr (Nat.lt_succ_self n), hattr⟩
  unfold minRank
  cases hf : (List.range (n + 1)).find? (fun r => attrIter A (stepTarget A (winSet A)) r q) with
  | none =>
    exfalso
    obtain ⟨r, hr, htr⟩ := hex
    have := List.find?_eq_none.mp hf r hr
    simp [htr] at this
  | some r =>
    have htr : attrIter A (stepTarget A (winSet A)) r q = true := by
      simpa using List.find?_some hf
    have hr_pos : 1 ≤ r := by
      cases r with
      | zero => cases htr
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hr_le : r ≤ n := by
      have hmem : r ∈ List.range (n + 1) := by
        -- Prove membership in `List.range (n + 1)` from `find? = some r`.
        have hfind_mem : ∀ (xs : List Nat) (p : Nat → Bool) (a : Nat),
            xs.find? p = some a → a ∈ xs := by
          intro xs p a h
          induction xs with
          | nil => cases h
          | cons x xs ih =>
            simp only [List.find?_cons] at h
            cases hp : p x
            · simp only [hp] at h; exact List.mem_cons_of_mem _ (ih h)
            · simp only [hp, Option.some.injEq] at h; subst h; exact List.mem_cons_self ..
        exact hfind_mem _ _ _ hf
      have := List.mem_range.mp hmem
      omega
    have hmin : ∀ r', r' < r → attrIter A (stepTarget A (winSet A)) r' q = false := by
      intro r' hr'
      have hbefore : ∀ (k : Nat) (p : Nat → Bool) (a b : Nat),
          (List.range k).find? p = some a → b < a → p b = false := by
        intro k p a b
        -- Direct proof by induction on a prefix helper for `List.find?`.
        have hfind_idx : ∀ (xs : List Nat) (p : Nat → Bool) (a : Nat),
            xs.find? p = some a → ∀ i (hi : i < xs.length),
              (∀ j (hj : j < i), xs[j]'(Nat.lt_trans hj hi) ≠ a) → xs[i] ≠ a → p xs[i] = false := by
          intro xs p a
          induction xs with
          | nil => intro h; cases h
          | cons x xs ih =>
            intro h i hi hprev hne
            simp only [List.find?_cons] at h
            cases hp : p x
            · simp only [hp] at h
              cases i with
              | zero => exact hp
              | succ m =>
                have hm : m < xs.length := by simp at hi; omega
                exact ih h m hm (fun j hj heq => hprev (j + 1) (Nat.succ_lt_succ hj) heq) hne
            · simp only [hp, Option.some.injEq] at h
              subst h
              cases i with
              | zero => exact False.elim (hne rfl)
              | succ m => exact False.elim (hprev 0 (Nat.succ_pos m) rfl)
        intro h hba
        have ha_lt : a < k := List.mem_range.mp (by
          have hm : ∀ (xs : List Nat), xs.find? p = some a → a ∈ xs := by
            intro xs; induction xs with
            | nil => intro h; cases h
            | cons x xs ih =>
              intro h; simp only [List.find?_cons] at h
              cases hp : p x <;> simp only [hp] at h
              · exact List.mem_cons_of_mem _ (ih h)
              · cases h; exact List.mem_cons_self ..
          exact hm _ h)
        have hb_lt : b < (List.range k).length := by simp; omega
        have := hfind_idx (List.range k) p a h b hb_lt
          (fun j hj heq => by simp [List.getElem_range] at heq; omega)
          (by simp [List.getElem_range]; omega)
        simpa [List.getElem_range] using this
      exact hbefore (n + 1) _ r r' hf hr'
    exact ⟨hr_pos, hr_le, htr, hmin⟩

/-- Positional strategy on `winSet A`: at rank 1 (accepting), jump to any children in
`winSet A`; at rank `r + 1 > 1`, jump to children of strictly smaller rank `≤ r`. -/
private def strategy {n : Nat} (A : Auto n) (q : Fin n) : Fin n × Fin n :=
  let r := minRank A q
  let childPred : Fin n → Bool :=
    if r == 1 then winSet A
    else attrIter A (stepTarget A (winSet A)) (r - 1)
  match (List.finRange n).find? (fun qL =>
      (List.finRange n).any fun qR => A.trans q qL qR && childPred qL && childPred qR) with
  | none => (q, q)
  | some qL =>
    match (List.finRange n).find? (fun qR => A.trans q qL qR && childPred qL && childPred qR) with
    | none => (q, q)
    | some qR => (qL, qR)

private theorem strategy_spec {n : Nat} (A : Auto n) {q : Fin n} (hw : winSet A q = true) :
    A.trans q (strategy A q).1 (strategy A q).2 = true ∧
    winSet A (strategy A q).1 = true ∧ winSet A (strategy A q).2 = true ∧
    (A.accept q = true ∨ (minRank A (strategy A q).1 < minRank A q ∧ minRank A (strategy A q).2 < minRank A q)) := by
  obtain ⟨hr1, hrn, htr, hmin⟩ := minRank_spec A hw
  have hpick : ∀ (S : Fin n → Bool), cpre A S q = true →
      ∃ qL qR, (match (List.finRange n).find? (fun qL =>
          (List.finRange n).any fun qR => A.trans q qL qR && S qL && S qR) with
        | none => (q, q)
        | some qL =>
          match (List.finRange n).find? (fun qR => A.trans q qL qR && S qL && S qR) with
          | none => (q, q)
          | some qR => (qL, qR)) = (qL, qR) ∧
        A.trans q qL qR = true ∧ S qL = true ∧ S qR = true := by
    intro S hc
    obtain ⟨qL0, qR0, htr0, hL0, hR0⟩ := (cpre_eq_true A S q).mp hc
    cases hf1 : (List.finRange n).find? (fun qL =>
        (List.finRange n).any fun qR => A.trans q qL qR && S qL && S qR) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf1 qL0 (List.mem_finRange qL0)
      have hany : (List.finRange n).any (fun qR => A.trans q qL0 qR && S qL0 && S qR) = true :=
        List.any_eq_true.mpr ⟨qR0, List.mem_finRange qR0, by simp [htr0, hL0, hR0]⟩
      simp [hany] at this
    | some qL =>
      have hany := List.find?_some hf1
      obtain ⟨qR1, _, hR1⟩ := List.any_eq_true.mp hany
      cases hf2 : (List.finRange n).find? (fun qR => A.trans q qL qR && S qL && S qR) with
      | none =>
        exfalso
        have := List.find?_eq_none.mp hf2 qR1 (List.mem_finRange qR1)
        simp [hR1] at this
      | some qR =>
        have hok := List.find?_some hf2
        simp only [Bool.and_eq_true] at hok
        exact ⟨qL, qR, by simp [hf2], hok.1.1, hok.1.2, hok.2⟩
  by_cases h1 : minRank A q = 1
  · have hstep : stepTarget A (winSet A) q = true := by
      rw [h1] at htr
      simp only [attrIter, Bool.or_eq_true] at htr
      rcases htr with ht | hc
      · exact ht
      · obtain ⟨_, _, _, h0, _⟩ := (cpre_eq_true A _ q).mp hc
        cases h0
    simp only [stepTarget, Bool.and_eq_true] at hstep
    obtain ⟨qL, qR, hst, htr', hL, hR⟩ := hpick (winSet A) hstep.2
    have hstrat : strategy A q = (qL, qR) := by
      unfold strategy; simp only [h1, beq_self_eq_true, ite_true]; exact hst
    rw [hstrat]
    exact ⟨htr', hL, hR, Or.inl hstep.1⟩
  · have hr2 : 2 ≤ minRank A q := by omega
    have hprev_eq : minRank A q = (minRank A q - 1) + 1 := by omega
    have htr' : attrIter A (stepTarget A (winSet A)) ((minRank A q - 1) + 1) q = true := by
      rwa [← hprev_eq]
    simp only [attrIter, Bool.or_eq_true] at htr'
    have hnot_tgt : stepTarget A (winSet A) q = false := by
      cases ht : stepTarget A (winSet A) q
      · rfl
      · exfalso
        have h1_lt : 1 < minRank A q := by omega
        have hf := hmin 1 h1_lt
        simp [attrIter, ht] at hf
    have hc : cpre A (attrIter A (stepTarget A (winSet A)) (minRank A q - 1)) q = true := by
      rcases htr' with ht | hc
      · rw [hnot_tgt] at ht; cases ht
      · exact hc
    obtain ⟨qL, qR, hst, htr'', hL, hR⟩ := hpick _ hc
    have hstrat : strategy A q = (qL, qR) := by
      unfold strategy
      have hbne : (minRank A q == 1) = false := beq_false_of_ne h1
      simp only [hbne, Bool.false_eq_true, ite_false]
      exact hst
    rw [hstrat]
    have hwL : winSet A qL = true := by
      rw [← winSet_fixed A]; exact attrIter_le_attr A _ (by omega) qL hL
    have hwR : winSet A qR = true := by
      rw [← winSet_fixed A]; exact attrIter_le_attr A _ (by omega) qR hR
    have hrankL : minRank A qL < minRank A q := by
      obtain ⟨_, _, _, hminL⟩ := minRank_spec A hwL
      exact Classical.byContradiction fun hge => by
        have hlt : minRank A q - 1 < minRank A qL := by omega
        have := hminL (minRank A q - 1) hlt
        rw [hL] at this; cases this
    have hrankR : minRank A qR < minRank A q := by
      obtain ⟨_, _, _, hminR⟩ := minRank_spec A hwR
      exact Classical.byContradiction fun hge => by
        have hlt : minRank A q - 1 < minRank A qR := by omega
        have := hminR (minRank A q - 1) hlt
        rw [hR] at this; cases this
    exact ⟨htr'', hwL, hwR, Or.inr ⟨hrankL, hrankR⟩⟩

/-- Build the infinite tree run generated by `strategy A` starting at `q₀`. -/
private def runFrom {n : Nat} (A : Auto n) : Fin n → List Bool → Fin n
  | q, [] => q
  | q, false :: bs => runFrom A (strategy A q).1 bs
  | q, true :: bs => runFrom A (strategy A q).2 bs

private theorem runFrom_append_false {n : Nat} (A : Auto n) (q : Fin n) (v : List Bool) :
    runFrom A q (v ++ [false]) = (strategy A (runFrom A q v)).1 := by
  induction v generalizing q with
  | nil => rfl
  | cons b v ih => cases b <;> exact ih _

private theorem runFrom_append_true {n : Nat} (A : Auto n) (q : Fin n) (v : List Bool) :
    runFrom A q (v ++ [true]) = (strategy A (runFrom A q v)).2 := by
  induction v generalizing q with
  | nil => rfl
  | cons b v ih => cases b <;> exact ih _

theorem soundness {n : Nat} (A : Auto n) (h : isNonempty A = true) : Nonempty A := by
  rw [isNonempty_eq_scan] at h
  obtain ⟨q₀, _, hq₀⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hq₀
  obtain ⟨hinit, hwin₀⟩ := hq₀
  let ρ := runFrom A q₀
  have hwin_all : ∀ v : List Bool, winSet A (ρ v) = true := by
    intro v
    have hgen : ∀ (q : Fin n), winSet A q = true → winSet A (runFrom A q v) = true := by
      induction v with
      | nil => intro q hq; exact hq
      | cons b v ih =>
        intro q hq
        have hsp := strategy_spec A hq
        cases b
        · exact ih (strategy A q).1 hsp.2.1
        · exact ih (strategy A q).2 hsp.2.2.1
    exact hgen q₀ hwin₀
  refine ⟨ρ, ⟨hinit, ?_⟩, ?_⟩
  · intro v
    have hsp := strategy_spec A (hwin_all v)
    dsimp only [ρ]
    rw [runFrom_append_false, runFrom_append_true]
    exact hsp.1
  · intro π k
    -- Strong induction on `minRank A (ρ (branchPrefix π k))`!
    have hreach : ∀ (r : Nat) (k : Nat), minRank A (ρ (branchPrefix π k)) ≤ r →
        ∃ m, k ≤ m ∧ A.accept (ρ (branchPrefix π m)) = true := by
      intro r
      induction r with
      | zero =>
        intro k hr
        have hpos := (minRank_spec A (hwin_all (branchPrefix π k))).1
        omega
      | succ r ih =>
        intro k hr
        have hsp := strategy_spec A (hwin_all (branchPrefix π k))
        rcases hsp.2.2.2 with hacc | ⟨hL, hR⟩
        · exact ⟨k, Nat.le_refl k, hacc⟩
        · have hnext : minRank A (ρ (branchPrefix π (k + 1))) ≤ r := by
            simp only [branchPrefix]
            cases hπ : π k
            · dsimp only [ρ] at hL hr ⊢
              rw [runFrom_append_false]; omega
            · dsimp only [ρ] at hR hr ⊢
              rw [runFrom_append_true]; omega
          obtain ⟨m, hm, hacc⟩ := ih (k + 1) hnext
          exact ⟨m, by omega, hacc⟩
    exact hreach (minRank A (ρ (branchPrefix π k))) k (Nat.le_refl _)

/-! ### 5. Completeness: any accepting run witnesses `isNonempty A = true` -/

private noncomputable def badPathAux {n : Nat} (A : Auto n) (occ : Fin n → Bool)
    (ρ : List Bool → Fin n)
    (hbad : ∀ u : List Bool, attr A (stepTarget A occ) (ρ u) = false →
      A.accept (ρ u) = false ∧
      ∃ b : Bool, attr A (stepTarget A occ) (ρ (u ++ [b])) = false)
    (v₀ : List Bool) (hv₀ : attr A (stepTarget A occ) (ρ v₀) = false) :
    Nat → { u : List Bool // attr A (stepTarget A occ) (ρ u) = false }
  | 0 => ⟨v₀, hv₀⟩
  | k + 1 =>
    let prev := badPathAux A occ ρ hbad v₀ hv₀ k
    let b := Classical.choose (hbad prev.1 prev.2).2
    ⟨prev.1 ++ [b], Classical.choose_spec (hbad prev.1 prev.2).2⟩

theorem completeness {n : Nat} (A : Auto n) (h : Nonempty A) : isNonempty A = true := by
  classical
  obtain ⟨ρ, ⟨hinit, htrans⟩, hacc⟩ := h
  let occ (q : Fin n) : Bool := decide (∃ v : List Bool, ρ v = q)
  -- Key claim: `occ ⊆ attr A (stepTarget A occ)`.
  have hstep_occ : ∀ q, occ q = true → attr A (stepTarget A occ) q = true := by
    intro q hq
    cases ha : attr A (stepTarget A occ) q
    · exfalso
      obtain ⟨v₀, hv₀⟩ := of_decide_eq_true hq
      -- Helper: any node `u` with `attr ... (ρ u) = false` has `A.accept (ρ u) = false`
      -- and at least one child with `attr ... = false`.
      have hbad : ∀ u : List Bool, attr A (stepTarget A occ) (ρ u) = false →
          A.accept (ρ u) = false ∧
          ∃ b : Bool, attr A (stepTarget A occ) (ρ (u ++ [b])) = false := by
        intro u hu
        have hfix := congrFun (attr_fixed A (stepTarget A occ)) (ρ u)
        rw [hu] at hfix
        simp only [Bool.or_eq_false_iff] at hfix
        have hcpre_occ : cpre A occ (ρ u) = true :=
          (cpre_eq_true A occ (ρ u)).mpr ⟨ρ (u ++ [false]), ρ (u ++ [true]), htrans u,
            decide_eq_true ⟨u ++ [false], rfl⟩, decide_eq_true ⟨u ++ [true], rfl⟩⟩
        have hnot_acc : A.accept (ρ u) = false := by
          cases hA : A.accept (ρ u)
          · rfl
          · have hst : stepTarget A occ (ρ u) = true := by simp [stepTarget, hA, hcpre_occ]
            rw [hst] at hfix; cases hfix.1
        have hchild : ∃ b : Bool, attr A (stepTarget A occ) (ρ (u ++ [b])) = false := by
          cases hL : attr A (stepTarget A occ) (ρ (u ++ [false]))
          · exact ⟨false, hL⟩
          · cases hR : attr A (stepTarget A occ) (ρ (u ++ [true]))
            · exact ⟨true, hR⟩
            · exfalso
              have hc : cpre A (attr A (stepTarget A occ)) (ρ u) = true :=
                (cpre_eq_true A _ (ρ u)).mpr ⟨_, _, htrans u, hL, hR⟩
              rw [hc] at hfix; cases hfix.2
        exact ⟨hnot_acc, hchild⟩
      -- Build an infinite escaping path starting from `v₀`.
      have hv₀_bad : attr A (stepTarget A occ) (ρ v₀) = false := hv₀ ▸ ha
      let badPath := badPathAux A occ ρ hbad v₀ hv₀_bad
      let π : Nat → Bool := fun i =>
        if hlt : i < v₀.length then v₀[i]'hlt
        else Classical.choose (hbad (badPath (i - v₀.length)).1 (badPath (i - v₀.length)).2).2
      have hpref_v0 : branchPrefix π v₀.length = v₀ := by
        have hgen : ∀ k (hk : k ≤ v₀.length), branchPrefix π k = v₀.take k := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk
            rw [branchPrefix, ih (by omega)]
            have hπk : π k = v₀[k]'(by omega) := by
              dsimp only [π]; simp [show k < v₀.length by omega]
            rw [hπk, List.take_succ_eq_append_getElem (by omega)]
        simpa [List.take_length] using hgen v₀.length (Nat.le_refl _)
      have hpref_bad : ∀ k, branchPrefix π (v₀.length + k) = (badPath k).1 := by
        intro k
        induction k with
        | zero => simpa [badPath, badPathAux] using hpref_v0
        | succ k ih =>
          have heq : v₀.length + (k + 1) = (v₀.length + k) + 1 := by omega
          rw [heq, branchPrefix, ih]
          have hnot : ¬ (v₀.length + k < v₀.length) := by omega
          have hsub : v₀.length + k - v₀.length = k := by omega
          have hπk : π (v₀.length + k) =
              Classical.choose (hbad (badPath k).1 (badPath k).2).2 := by
            dsimp only [π]; simp only [hnot, dite_false, hsub]
          rw [hπk]; rfl
      obtain ⟨m, hm, hacc_m⟩ := hacc π v₀.length
      have hm_eq : m = v₀.length + (m - v₀.length) := by omega
      rw [hm_eq, hpref_bad (m - v₀.length)] at hacc_m
      have hna := (hbad _ (badPath (m - v₀.length)).2).1
      rw [hna] at hacc_m; cases hacc_m
    · rfl
  -- By induction on `k`, `occ ⊆ winIter A k` for all `k`.
  have hsub : ∀ k q, occ q = true → winIter A k q = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro q hq
      apply attr_mono_target A _ q (hstep_occ q hq)
      intro p hp
      simp only [stepTarget, Bool.and_eq_true] at hp ⊢
      exact ⟨hp.1, cpre_mono A ih hp.2⟩
  rw [isNonempty_eq_scan]
  refine List.any_eq_true.mpr ⟨ρ [], List.mem_finRange _, ?_⟩
  simp only [Bool.and_eq_true]
  exact ⟨hinit, hsub n (ρ []) (decide_eq_true ⟨[], rfl⟩)⟩

/-- **Exact Decidability Theorem for Nondeterministic Büchi Tree Automata**:
`isNonempty A = true` if and only if `A` accepts some infinite binary tree. -/
theorem isNonempty_iff {n : Nat} (A : Auto n) : isNonempty A = true ↔ Nonempty A :=
  ⟨soundness A, completeness A⟩

/-! ### 6. Generalized Büchi Tree Automata → standard Büchi Tree Automata -/

/-- A generalized Büchi tree automaton with `d` Büchi acceptance sets (`d` obligations
that must each be visited infinitely often on every infinite branch). -/
structure GenAuto (n d : Nat) where
  init : Fin n → Bool
  accepts : Fin d → Fin n → Bool
  trans : Fin n → Fin n → Fin n → Bool

def GenValidRun {n d : Nat} (G : GenAuto n d) (ρ : List Bool → Fin n) : Prop :=
  G.init (ρ []) = true ∧
  ∀ v : List Bool, G.trans (ρ v) (ρ (v ++ [false])) (ρ (v ++ [true])) = true

def GenBuchiAccepts {n d : Nat} (G : GenAuto n d) (ρ : List Bool → Fin n) : Prop :=
  ∀ (π : Nat → Bool) (i : Fin d) (k : Nat),
    ∃ m, k ≤ m ∧ G.accepts i (ρ (branchPrefix π m)) = true

def GenNonempty {n d : Nat} (G : GenAuto n d) : Prop :=
  ∃ ρ : List Bool → Fin n, GenValidRun G ρ ∧ GenBuchiAccepts G ρ

/-- Round-robin counter compilation from `GenAuto n d` to `Auto (n * (d + 1))`.
State `(q, c)` has index `q.val * (d + 1) + c.val`:
- counter `c < d` stays at `c` unless `G.accepts ⟨c, _⟩ q = true`, in which case it advances to `c + 1`;
- counter `c = d` is the unique accepting state and immediately resets to `0`. -/
def genState {n d : Nat} (q : Fin n) (c : Fin (d + 1)) : Fin (n * (d + 1)) :=
  ⟨q.val * (d + 1) + c.val, by
    have hq := q.isLt; have hc := c.isLt
    have h1 : (q.val + 1) * (d + 1) ≤ n * (d + 1) := Nat.mul_le_mul_right (d + 1) hq
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

def genStateQ {n d : Nat} (s : Fin (n * (d + 1))) : Fin n :=
  ⟨s.val / (d + 1), Nat.div_lt_of_lt_mul (Nat.mul_comm n (d + 1) ▸ s.isLt)⟩

def genStateC {n d : Nat} (s : Fin (n * (d + 1))) : Fin (d + 1) :=
  ⟨s.val % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩

theorem genStateQ_genState {n d : Nat} (q : Fin n) (c : Fin (d + 1)) :
    genStateQ (genState q c) = q := by
  apply Fin.ext; dsimp only [genStateQ, genState]
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt c.isLt, Nat.add_zero]

theorem genStateC_genState {n d : Nat} (q : Fin n) (c : Fin (d + 1)) :
    genStateC (genState q c) = c := by
  apply Fin.ext; dsimp only [genStateC, genState]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]

def nextCounter {n d : Nat} (G : GenAuto n d) (q : Fin n) (c : Fin (d + 1)) : Fin (d + 1) :=
  if h : c.val < d then
    if G.accepts ⟨c.val, h⟩ q then ⟨c.val + 1, by omega⟩ else c
  else ⟨0, Nat.succ_pos d⟩

def compileGen {n d : Nat} (G : GenAuto n d) : Auto (n * (d + 1)) where
  init s := G.init (genStateQ s) && (genStateC s == ⟨0, Nat.succ_pos d⟩)
  accept s := genStateC s == ⟨d, Nat.lt_succ_self d⟩
  trans s sL sR :=
    let q := genStateQ s
    let c := genStateC s
    let c' := nextCounter G q c
    G.trans q (genStateQ sL) (genStateQ sR) && (genStateC sL == c') && (genStateC sR == c')

private def ctrFrom {n d : Nat} (G : GenAuto n d) (ρ : List Bool → Fin n) :
    Fin (d + 1) → List Bool → List Bool → Fin (d + 1)
  | c, _, [] => c
  | c, pref, b :: rest => ctrFrom G ρ (nextCounter G (ρ pref) c) (pref ++ [b]) rest

/-- Exact semantic equivalence of the round-robin generalized Büchi compilation. -/
theorem genNonempty_iff_compileGen {n d : Nat} (G : GenAuto n d) :
    GenNonempty G ↔ Nonempty (compileGen G) := by
  constructor
  · rintro ⟨ρ, ⟨hinit, htrans⟩, hacc⟩
    have hctr_append : ∀ (c : Fin (d + 1)) (pref v : List Bool) (b : Bool),
        ctrFrom G ρ c pref (v ++ [b]) = nextCounter G (ρ (pref ++ v)) (ctrFrom G ρ c pref v) := by
      intro c pref v b
      induction v generalizing c pref with
      | nil => simp [ctrFrom]
      | cons a v ih =>
        simp only [List.cons_append, ctrFrom]
        have := ih (nextCounter G (ρ pref) c) (pref ++ [a])
        simpa [List.append_assoc] using this
    let σ (v : List Bool) : Fin (n * (d + 1)) := genState (ρ v) (ctrFrom G ρ ⟨0, Nat.succ_pos d⟩ [] v)
    have hvalid : ValidRun (compileGen G) σ := by
      refine ⟨?_, ?_⟩
      · simp [compileGen, σ, ctrFrom, genStateQ_genState, genStateC_genState, hinit]
      · intro v
        simp only [compileGen, σ, genStateQ_genState, genStateC_genState, Bool.and_eq_true, beq_iff_eq]
        refine ⟨⟨htrans v, ?_⟩, ?_⟩
        · simpa using hctr_append ⟨0, Nat.succ_pos d⟩ [] v false
        · simpa using hctr_append ⟨0, Nat.succ_pos d⟩ [] v true
    refine ⟨σ, hvalid, ?_⟩
    intro π k
    -- Along branch `π`, the counter at step `m` advances from `c_k` to `d`!
    let C (m : Nat) : Fin (d + 1) := ctrFrom G ρ ⟨0, Nat.succ_pos d⟩ [] (branchPrefix π m)
    have hC_step : ∀ m, C (m + 1) = nextCounter G (ρ (branchPrefix π m)) (C m) := by
      intro m
      dsimp only [C, branchPrefix]
      simpa using hctr_append ⟨0, Nat.succ_pos d⟩ [] (branchPrefix π m) (π m)
    -- Helper: from any step `m` with `C m = c`, we eventually reach `d`.
    have hreach : ∀ (rem : Nat) (m : Nat), d - (C m).val ≤ rem →
        ∃ m', m ≤ m' ∧ (C m').val = d := by
      intro rem
      induction rem with
      | zero =>
        intro m hm
        have hle := (C m).isLt
        exact ⟨m, Nat.le_refl m, by omega⟩
      | succ rem ih =>
        intro m hm
        by_cases hdone : (C m).val = d
        · exact ⟨m, Nat.le_refl m, hdone⟩
        · have hlt : (C m).val < d := by have := (C m).isLt; omega
          -- Either `C` already moved past `(C m).val` before hitting an accepting state for `(C m).val`,
          -- or it stays at `(C m).val` until the guaranteed `accepts ⟨(C m).val, hlt⟩` at some `t ≥ m`!
          obtain ⟨t, hmt, hacc_t⟩ := hacc π ⟨(C m).val, hlt⟩ m
          have hstay_or_inc : ∀ s, m ≤ s → (∃ m', m ≤ m' ∧ (C m').val = (C m).val + 1) ∨ (C s).val = (C m).val := by
            intro s hms
            induction hms with
            | refl => exact Or.inr rfl
            | @step s' hms' ihs =>
              rcases ihs with hinc | hsame
              · exact Or.inl hinc
              · have hst := hC_step s'
                have hcs_lt : (C s').val < d := by omega
                unfold nextCounter at hst
                simp only [hcs_lt, dite_true] at hst
                cases hga : G.accepts ⟨(C s').val, hcs_lt⟩ (ρ (branchPrefix π s'))
                · simp only [hga, Bool.false_eq_true, ite_false] at hst
                  exact Or.inr (by rw [hst, hsame])
                · simp only [hga, ite_true] at hst
                  exact Or.inl ⟨s' + 1, Nat.le_succ_of_le hms', by rw [hst]; simp [hsame]⟩
          have hinc : ∃ m', m ≤ m' ∧ (C m').val = (C m).val + 1 := by
            rcases hstay_or_inc t hmt with hinc | hsame
            · exact hinc
            · refine ⟨t + 1, by omega, ?_⟩
              have hst := hC_step t
              have hct_lt : (C t).val < d := by omega
              unfold nextCounter at hst
              have hacc_t' : G.accepts ⟨(C t).val, hct_lt⟩ (ρ (branchPrefix π t)) = true := by
                have heq : (⟨(C t).val, hct_lt⟩ : Fin d) = ⟨(C m).val, hlt⟩ := Fin.ext hsame
                rw [heq]; exact hacc_t
              simp only [hct_lt, dite_true, hacc_t', ite_true] at hst
              rw [hst]; simp [hsame]
          obtain ⟨m', hmm', hcm'⟩ := hinc
          obtain ⟨m'', hm'm'', hd⟩ := ih m' (by omega)
          exact ⟨m'', by omega, hd⟩
    obtain ⟨m, hkm, hcm⟩ := hreach d k (by omega)
    refine ⟨m, hkm, ?_⟩
    simp only [compileGen, σ, genStateC_genState, beq_iff_eq]
    exact Fin.ext hcm
  · rintro ⟨σ, ⟨hinit, htrans⟩, hacc⟩
    let ρ (v : List Bool) : Fin n := genStateQ (σ v)
    let C (v : List Bool) : Fin (d + 1) := genStateC (σ v)
    have hinit' : G.init (ρ []) = true := by
      simp only [compileGen, Bool.and_eq_true] at hinit; exact hinit.1
    have htrans' : ∀ v, G.trans (ρ v) (ρ (v ++ [false])) (ρ (v ++ [true])) = true := by
      intro v; have h := htrans v
      simp only [compileGen, Bool.and_eq_true] at h; exact h.1.1
    have hstep_b : ∀ v (b : Bool), C (v ++ [b]) = nextCounter G (ρ v) (C v) := by
      intro v b; have h := htrans v
      simp only [compileGen, Bool.and_eq_true, beq_iff_eq] at h
      cases b
      · exact h.1.2
      · exact h.2
    refine ⟨ρ, ⟨hinit', htrans'⟩, ?_⟩
    intro π i k
    -- First visit counter `d` at some `m₁ ≥ k`; at `m₁ + 1` counter resets to `0`.
    -- Then visit counter `d` again at some `m₂ ≥ m₁ + 1`.
    -- Between `m₁ + 1` (counter `0`) and `m₂` (counter `d`), counter moves by at most `+1` per step,
    -- so it must cross from `i` to `i + 1` at some step `t` where `G.accepts i (ρ ...) = true`!
    obtain ⟨m₁, hkm₁, hacc₁⟩ := hacc π k
    have hcm₁ : (C (branchPrefix π m₁)).val = d := by
      simp only [compileGen, beq_iff_eq] at hacc₁
      exact congrArg Fin.val hacc₁
    have hcm₁_next : (C (branchPrefix π (m₁ + 1))).val = 0 := by
      have hst := hstep_b (branchPrefix π m₁) (π m₁)
      change C (branchPrefix π (m₁ + 1)) = nextCounter G (ρ (branchPrefix π m₁)) (C (branchPrefix π m₁)) at hst
      unfold nextCounter at hst
      have hnot : ¬ (C (branchPrefix π m₁)).val < d := by omega
      simp only [hnot, dite_false] at hst
      rw [hst]
    obtain ⟨m₂, hm₁m₂, hacc₂⟩ := hacc π (m₁ + 1)
    have hcm₂ : (C (branchPrefix π m₂)).val = d := by
      simp only [compileGen, beq_iff_eq] at hacc₂
      exact congrArg Fin.val hacc₂
    -- Intermediate value theorem on the counter between `m₁ + 1` (`= 0`) and `m₂` (`= d`):
    have hcross : ∀ (s : Nat), m₁ + 1 ≤ s → i.val < (C (branchPrefix π s)).val →
        ∃ t, m₁ + 1 ≤ t ∧ t < s ∧ G.accepts i (ρ (branchPrefix π t)) = true := by
      intro s
      induction s with
      | zero => intro hle; omega
      | succ s ih =>
        intro hle hgt
        by_cases hs : s < m₁ + 1
        · have heq : s + 1 = m₁ + 1 := by omega
          rw [heq, hcm₁_next] at hgt; omega
        · by_cases hprev : i.val < (C (branchPrefix π s)).val
          · obtain ⟨t, ht1, ht2, hta⟩ := ih (by omega) hprev
            exact ⟨t, ht1, by omega, hta⟩
          · -- At step `s`, `C s ≤ i`, and at step `s + 1`, `C (s + 1) > i`!
            have hst := hstep_b (branchPrefix π s) (π s)
            change C (branchPrefix π (s + 1)) = nextCounter G (ρ (branchPrefix π s)) (C (branchPrefix π s)) at hst
            unfold nextCounter at hst
            have hcs_lt : (C (branchPrefix π s)).val < d := by have := i.isLt; omega
            simp only [hcs_lt, dite_true] at hst
            cases ha : G.accepts ⟨(C (branchPrefix π s)).val, hcs_lt⟩ (ρ (branchPrefix π s))
            · simp only [ha, Bool.false_eq_true, ite_false] at hst
              rw [hst] at hgt; omega
            · simp only [ha, ite_true] at hst
              have hval_eq : (C (branchPrefix π s)).val = i.val := by
                have hnext_val : (C (branchPrefix π (s + 1))).val = (C (branchPrefix π s)).val + 1 := by
                  rw [hst]
                omega
              have hi_eq : (⟨(C (branchPrefix π s)).val, hcs_lt⟩ : Fin d) = i := Fin.ext hval_eq
              rw [hi_eq] at ha
              exact ⟨s, by omega, Nat.lt_succ_self s, ha⟩
    obtain ⟨t, ht1, _, hta⟩ := hcross m₂ hm₁m₂ (by rw [hcm₂]; exact i.isLt)
    exact ⟨t, by omega, hta⟩

def genIsNonempty {n d : Nat} (G : GenAuto n d) : Bool :=
  isNonempty (compileGen G)

theorem genIsNonempty_iff {n d : Nat} (G : GenAuto n d) :
    genIsNonempty G = true ↔ GenNonempty G :=
  (isNonempty_iff (compileGen G)).trans (genNonempty_iff_compileGen G).symm

/-! ### 7. Explicit polynomial work budget for Büchi tree emptiness -/

/-- Transition-table scan budget for the inner fixed-point rounds:
`n` outer iterations × `n` inner iterations × `n` states × `n^2` child pairs = `n^5`. -/
def emptinessBudget (n : Nat) : Nat := n * n * (n * n * n)

theorem emptinessBudget_eq (n : Nat) : emptinessBudget n = n ^ 5 := by
  unfold emptinessBudget
  simp [Nat.pow_succ, Nat.mul_assoc]

theorem genEmptinessBudget_le (n d : Nat) :
    emptinessBudget (n * (d + 1)) = (n * (d + 1)) ^ 5 :=
  emptinessBudget_eq (n * (d + 1))

/-- Charge the target construction as well as every inner round. Each
predecessor scan considers at most `n²` child-state pairs. -/
def transitionBudget (n : Nat) : Nat := n * (n + 1) * (n * n * n)

theorem transitionBudget_le (n : Nat) : transitionBudget n ≤ 2 * emptinessBudget n := by
  cases n with
  | zero => decide
  | succ n =>
    unfold transitionBudget emptinessBudget
    calc
      _ ≤ (n + 1) * (2 * (n + 1)) * ((n + 1) * (n + 1) * (n + 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ac_rfl

end FO2PO.BuchiTree
