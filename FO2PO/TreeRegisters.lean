import FO2PO.ModelPrep
import FO2PO.BuchiTree

/-!
# Tree register automata over a dense order and subtree extrema

This module covers two parts of the decision procedure.

1. **Dense-domain tree register automata → single-exponential Büchi tree automata**:
   - Finite total preorders on `Fin k`, canonically coded in `Fin (k ^ k)` via little-endian
     base-`k` rank vectors (`orderType`, `canonicalize`, `isCanonical`, `restrictBlock`).
   - Constructive dense one-step preorder extension on `(List Bool, ModelPrep.treeLt)`:
     `extend_orderType_dense` (using `treeLt_append_false`, `treeLt_append_true`, and an explicit
     midpoint function `treeMid`).
   - Nondeterministic Büchi and generalized Büchi tree register automata (`TreeRegAuto s r`,
     `GenTreeRegAuto s r d`), their exact single-exponential finite abstractions
     `abstractAuto : BuchiTree.Auto (s * r ^ r)` and `abstractGenAuto : BuchiTree.GenAuto (s * r ^ r) d`,
     executable emptiness decision procedures `treeRegIsNonempty` / `genTreeRegIsNonempty`,
     exact soundness/completeness equivalences, and explicit single-exponential size/budget bounds
     (`r ^ r ≤ 2 ^ (r * r)`).

2. **Subtree extrema attainment & inorder prefix/suffix propagation**:
   - Exact structural decomposition of strict inorder prefixes and suffixes on `List Bool`
     (`treeLt_iff_outside_or_left`, `strictlyBeforeOutside_append_false`,
     `strictlyBeforeOutside_append_true`, and symmetric suffix lemmas).
   - Exact propagation theorem (`prefixSup_exact`, `suffixSup_exact`) showing that the local
     recurrence `b_root = bot`, `b_{vL} = b_v`, `b_{vR} = max(b_v, val v, subSup vL)` computes
     the exact supremum over every strict inorder prefix (over any `OrbitPairs.AxisOrder`).
   - The Büchi test for attainment (`attainment_buchi_sound`, `attainment_local_complete`,
     `attainment_buchi_iff`) combines a local Boolean recurrence with child pointers.
     On every infinite branch, infinitely many steps must break the pointer chain.
   - Strict-inorder density criterion (`dense_subset_iff_no_suffix_min`):
     a marked subset of tree nodes is dense iff no element's strict suffix has an attained minimum.
-/

namespace FO2PO.TreeRegisters

open FO2PO.ModelPrep
open FO2PO.OrbitPairs
open FO2PO.BuchiTree

/-! ### Part 1: Decidable inorder and constructive midpoint on `List Bool` -/

/-- Decidable Boolean version of `ModelPrep.treeLt`. -/
def treeLtB : List Bool → List Bool → Bool
  | [], [] => false
  | [], false :: _ => false
  | [], true :: _ => true
  | false :: _, [] => true
  | true :: _, [] => false
  | false :: _, true :: _ => true
  | true :: _, false :: _ => false
  | false :: xs, false :: ys => treeLtB xs ys
  | true :: xs, true :: ys => treeLtB xs ys

theorem treeLtB_eq_true (xs ys : List Bool) : treeLtB xs ys = true ↔ treeLt xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [treeLtB, treeLt]
    | cons b ys' => cases b <;> simp [treeLtB, treeLt]
  | cons bx xs' ih =>
    cases ys with
    | nil => cases bx <;> simp [treeLtB, treeLt]
    | cons by_ ys' =>
      cases bx <;> cases by_
      · exact ih ys'
      · simp [treeLtB, treeLt]
      · simp [treeLtB, treeLt]
      · exact ih ys'

theorem treeLtB_eq_false (xs ys : List Bool) : treeLtB xs ys = false ↔ ¬ treeLt xs ys := by
  constructor
  · intro hf h
    have ht := (treeLtB_eq_true xs ys).mpr h
    rw [hf] at ht; cases ht
  · intro h
    cases hb : treeLtB xs ys
    · rfl
    · exact False.elim (h ((treeLtB_eq_true xs ys).mp hb))

/-- Explicit constructive midpoint between `xs` and `ys` when `treeLt xs ys`. -/
def treeMid : (xs ys : List Bool) → treeLt xs ys → { zs : List Bool // treeLt xs zs ∧ treeLt zs ys }
  | [], [], h => False.elim h
  | [], false :: _, h => False.elim h
  | [], true :: ys', _ => ⟨true :: (ys' ++ [false]), trivial, treeLt_append_false ys'⟩
  | false :: xs', [], _ => ⟨false :: (xs' ++ [true]), treeLt_append_true xs', trivial⟩
  | true :: _, [], h => False.elim h
  | false :: _, true :: _, _ => ⟨[], trivial, trivial⟩
  | true :: _, false :: _, h => False.elim h
  | false :: xs', false :: ys', h =>
    let r := treeMid xs' ys' h
    ⟨false :: r.1, r.2.1, r.2.2⟩
  | true :: xs', true :: ys', h =>
    let r := treeMid xs' ys' h
    ⟨true :: r.1, r.2.1, r.2.2⟩

/-! ### Part 2: Canonical Total Preorder Codes in `Fin (k ^ k)` -/

/-- Little-endian base-`k` packing of `m` digits in `Fin k` into `Fin (k ^ m)`. -/
def packBase (k : Nat) : (m : Nat) → (Fin m → Fin k) → Fin (k ^ m)
  | 0, _ => ⟨0, by simp⟩
  | m + 1, f =>
    let d0 := f ⟨0, Nat.succ_pos m⟩
    let tail := packBase k m (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    ⟨d0.val + k * tail.val, by
      have hd : d0.val < k := d0.isLt
      have ht : tail.val + 1 ≤ k ^ m := tail.isLt
      have hmul : k * (tail.val + 1) ≤ k * k ^ m := Nat.mul_le_mul_left k ht
      have hpow : k * k ^ m = k ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega⟩

/-- Extract the `i`-th base-`k` digit of `c : Fin (k ^ m)`. -/
def unpackBase (k m : Nat) (hk : 0 < k) (c : Fin (k ^ m)) (i : Fin m) : Fin k :=
  ⟨(c.val / k ^ i.val) % k, Nat.mod_lt _ hk⟩

theorem unpackBase_packBase (k m : Nat) (hk : 0 < k) (f : Fin m → Fin k) (i : Fin m) :
    unpackBase k m hk (packBase k m f) i = f i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    apply Fin.ext
    cases i using Fin.cases with
    | zero =>
      dsimp only [unpackBase, packBase]
      simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (f ⟨0, Nat.succ_pos m⟩).isLt]
      rfl
    | succ j =>
      dsimp only [unpackBase, packBase]
      rw [Fin.val_succ]
      have hpow : k ^ (j.val + 1) = k * k ^ j.val := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdiv : ((f ⟨0, Nat.succ_pos m⟩).val + k * (packBase k m fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val) / k =
          (packBase k m fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val := by
        rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (f ⟨0, Nat.succ_pos m⟩).isLt, Nat.zero_add]
      rw [hdiv]
      exact congrArg Fin.val (ih (fun u => f ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩) j)

/-- Extract the `i`-th rank from a code `c : Fin (k ^ k)`. -/
def rankOfCode (k : Nat) (c : Fin (k ^ k)) (i : Fin k) : Fin k :=
  unpackBase k k (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) c i

/-- Encode a rank function `f : Fin k → Fin k` into `Fin (k ^ k)`. -/
def codeOfRank (k : Nat) (f : Fin k → Fin k) : Fin (k ^ k) :=
  packBase k k f

theorem rankOfCode_codeOfRank (k : Nat) (f : Fin k → Fin k) (i : Fin k) :
    rankOfCode k (codeOfRank k f) i = f i :=
  unpackBase_packBase k k (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) f i

private theorem filter_length_lt_of_mem_false {α : Type} (xs : List α) (p : α → Bool)
    {a : α} (ha : a ∈ xs) (hp : p a = false) :
    (xs.filter p).length < xs.length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp only [hp, Bool.false_eq_true, ite_false]
      have hle := List.length_filter_le p xs
      omega
    · have hlt := ih hmem
      cases p x
      · simp only [Bool.false_eq_true, ite_false]; omega
      · simp only [ite_true, List.length_cons]; omega

private theorem filter_length_lt_of_subset_strict {α : Type} (xs : List α) (p q : α → Bool)
    (hsub : ∀ x ∈ xs, p x = true → q x = true)
    (hex : ∃ x ∈ xs, p x = false ∧ q x = true) :
    (xs.filter p).length < (xs.filter q).length := by
  induction xs with
  | nil => obtain ⟨_, h, _, _⟩ := hex; cases h
  | cons a xs ih =>
    have htail : ∀ x ∈ xs, p x = true → q x = true :=
      fun x hx => hsub x (List.mem_cons_of_mem a hx)
    have hle : ∀ (ys : List α), (∀ x ∈ ys, p x = true → q x = true) →
        (ys.filter p).length ≤ (ys.filter q).length := by
      intro ys h
      induction ys with
      | nil => exact Nat.zero_le _
      | cons y ys ihy =>
        simp only [List.filter_cons]
        have ih' := ihy (fun x hx => h x (List.mem_cons_of_mem y hx))
        cases hp : p y
        · cases q y <;> simp <;> omega
        · have hq := h y (List.mem_cons_self ..) hp
          simp only [hq, ite_true, List.length_cons]; omega
    obtain ⟨x, hx, hpx, hqx⟩ := hex
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hpx, hqx]
      have := hle xs htail
      simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
    · have hlt := ih htail ⟨x, hx', hpx, hqx⟩
      cases hp : p a
      · cases q a <;> simp <;> omega
      · have hq := hsub a (List.mem_cons_self ..) hp
        simp only [hq, ite_true, List.length_cons]; omega

private theorem filter_congr_mem {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) :
    xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.filter_cons, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- For any function `g : Fin k → Nat`, define its compressed canonical rank
`i ↦ |{ j : Fin k | g j < g i }|`. -/
def countStrictLt (k : Nat) (g : Fin k → Nat) (i : Fin k) : Fin k :=
  ⟨((List.finRange k).filter fun j => decide (g j < g i)).length, by
    have hlt := filter_length_lt_of_mem_false (List.finRange k) (fun j => decide (g j < g i))
      (List.mem_finRange i) (by simp)
    simpa [List.length_finRange] using hlt⟩

theorem countStrictLt_lt_iff (k : Nat) (g : Fin k → Nat) (i j : Fin k) :
    (countStrictLt k g i).val < (countStrictLt k g j).val ↔ g i < g j := by
  have hfwd : ∀ a b : Fin k, g a < g b → (countStrictLt k g a).val < (countStrictLt k g b).val := by
    intro a b hab
    exact filter_length_lt_of_subset_strict (List.finRange k) _ _
      (fun u _ hu => decide_eq_true (Nat.lt_trans (of_decide_eq_true hu) hab))
      ⟨a, List.mem_finRange a, by simp, decide_eq_true hab⟩
  have heq : ∀ a b : Fin k, g a = g b → countStrictLt k g a = countStrictLt k g b := by
    intro a b hab
    apply Fin.ext; dsimp only [countStrictLt]
    rw [filter_congr_mem (List.finRange k) _ _ (fun u _ => by rw [hab])]
  constructor
  · intro hlt
    rcases Nat.lt_trichotomy (g i) (g j) with h | h | h
    · exact h
    · rw [heq i j h] at hlt; exact False.elim (Nat.lt_irrefl _ hlt)
    · have := hfwd j i h; omega
  · exact hfwd i j

theorem countStrictLt_eq_iff (k : Nat) (g : Fin k → Nat) (i j : Fin k) :
    countStrictLt k g i = countStrictLt k g j ↔ g i = g j := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy (g i) (g j) with hlt | heq | hgt
    · have := (countStrictLt_lt_iff k g i j).mpr hlt; rw [h] at this; exact False.elim (Nat.lt_irrefl _ this)
    · exact heq
    · have := (countStrictLt_lt_iff k g j i).mpr hgt; rw [h] at this; exact False.elim (Nat.lt_irrefl _ this)
  · intro h
    apply Fin.ext; dsimp only [countStrictLt]
    rw [filter_congr_mem (List.finRange k) _ _ (fun u _ => by rw [h])]

/-- Canonicalize any code `c : Fin (k ^ k)` so its ranks are exact strict-predecessor counts. -/
def canonicalize (k : Nat) (c : Fin (k ^ k)) : Fin (k ^ k) :=
  codeOfRank k (countStrictLt k (fun i => (rankOfCode k c i).val))

def isCanonical (k : Nat) (c : Fin (k ^ k)) : Bool :=
  canonicalize k c == c

theorem rankOfCode_canonicalize_lt_iff (k : Nat) (c : Fin (k ^ k)) (i j : Fin k) :
    (rankOfCode k (canonicalize k c) i).val < (rankOfCode k (canonicalize k c) j).val ↔
    (rankOfCode k c i).val < (rankOfCode k c j).val := by
  unfold canonicalize
  rw [rankOfCode_codeOfRank, rankOfCode_codeOfRank]
  exact countStrictLt_lt_iff k (fun u => (rankOfCode k c u).val) i j

theorem canonicalize_idempotent (k : Nat) (c : Fin (k ^ k)) :
    canonicalize k (canonicalize k c) = canonicalize k c := by
  unfold canonicalize
  congr 1
  funext i
  apply Fin.ext
  dsimp only [countStrictLt]
  congr 1
  apply filter_congr_mem
  intro j _
  have hiff : (rankOfCode k (codeOfRank k (countStrictLt k fun u => (rankOfCode k c u).val)) j).val <
      (rankOfCode k (codeOfRank k (countStrictLt k fun u => (rankOfCode k c u).val)) i).val ↔
      (rankOfCode k c j).val < (rankOfCode k c i).val := by
    rw [rankOfCode_codeOfRank, rankOfCode_codeOfRank]
    exact countStrictLt_lt_iff k (fun u => (rankOfCode k c u).val) j i
  by_cases h : (rankOfCode k c j).val < (rankOfCode k c i).val
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

theorem isCanonical_canonicalize (k : Nat) (c : Fin (k ^ k)) :
    isCanonical k (canonicalize k c) = true := by
  simp [isCanonical, canonicalize_idempotent]

/-- Canonical order-type code of a dense tuple `val : Fin k → List Bool`. -/
def orderTypeRank (k : Nat) (val : Fin k → List Bool) (i : Fin k) : Fin k :=
  ⟨((List.finRange k).filter fun j => treeLtB (val j) (val i)).length, by
    have hlt := filter_length_lt_of_mem_false (List.finRange k)
      (fun j => treeLtB (val j) (val i)) (List.mem_finRange i)
      ((treeLtB_eq_false _ _).mpr (treeLt_irrefl _))
    simpa [List.length_finRange] using hlt⟩

def orderType (k : Nat) (val : Fin k → List Bool) : Fin (k ^ k) :=
  codeOfRank k (orderTypeRank k val)

theorem orderTypeRank_lt_iff (k : Nat) (val : Fin k → List Bool) (i j : Fin k) :
    (orderTypeRank k val i).val < (orderTypeRank k val j).val ↔ treeLt (val i) (val j) := by
  have hfwd : ∀ a b : Fin k, treeLt (val a) (val b) →
      (orderTypeRank k val a).val < (orderTypeRank k val b).val := by
    intro a b hab
    exact filter_length_lt_of_subset_strict (List.finRange k) _ _
      (fun u _ hu => (treeLtB_eq_true _ _).mpr (treeLt_trans ((treeLtB_eq_true _ _).mp hu) hab))
      ⟨a, List.mem_finRange a, (treeLtB_eq_false _ _).mpr (treeLt_irrefl _),
        (treeLtB_eq_true _ _).mpr hab⟩
  have heq : ∀ a b : Fin k, val a = val b → orderTypeRank k val a = orderTypeRank k val b := by
    intro a b hab
    apply Fin.ext; dsimp only [orderTypeRank]
    rw [filter_congr_mem (List.finRange k) _ _ (fun u _ => by rw [hab])]
  constructor
  · intro hlt
    rcases treeLt_total (val i) (val j) with h | h | h
    · rw [heq i j h] at hlt; exact False.elim (Nat.lt_irrefl _ hlt)
    · exact h
    · have := hfwd j i h; omega
  · exact hfwd i j

theorem rankOfCode_orderType_lt_iff (k : Nat) (val : Fin k → List Bool) (i j : Fin k) :
    (rankOfCode k (orderType k val) i).val < (rankOfCode k (orderType k val) j).val ↔
    treeLt (val i) (val j) := by
  unfold orderType
  rw [rankOfCode_codeOfRank, rankOfCode_codeOfRank]
  exact orderTypeRank_lt_iff k val i j

theorem rankOfCode_orderType_eq_iff (k : Nat) (val : Fin k → List Bool) (i j : Fin k) :
    rankOfCode k (orderType k val) i = rankOfCode k (orderType k val) j ↔ val i = val j := by
  constructor
  · intro h
    rcases treeLt_total (val i) (val j) with heq | hlt | hgt
    · exact heq
    · have := (rankOfCode_orderType_lt_iff k val i j).mpr hlt
      rw [h] at this; exact False.elim (Nat.lt_irrefl _ this)
    · have := (rankOfCode_orderType_lt_iff k val j i).mpr hgt
      rw [h] at this; exact False.elim (Nat.lt_irrefl _ this)
  · intro h
    unfold orderType
    rw [rankOfCode_codeOfRank, rankOfCode_codeOfRank]
    apply Fin.ext; dsimp only [orderTypeRank]
    rw [filter_congr_mem (List.finRange k) _ _ (fun u _ => by rw [h])]

theorem isCanonical_orderType (k : Nat) (val : Fin k → List Bool) :
    isCanonical k (orderType k val) = true := by
  simp only [isCanonical, beq_iff_eq]
  unfold canonicalize orderType
  congr 1
  funext i
  apply Fin.ext
  dsimp only [countStrictLt, orderTypeRank]
  congr 1
  apply filter_congr_mem
  intro j _
  have hiff : (rankOfCode k (codeOfRank k (orderTypeRank k val)) j).val <
      (rankOfCode k (codeOfRank k (orderTypeRank k val)) i).val ↔
      treeLt (val j) (val i) := by
    rw [rankOfCode_codeOfRank, rankOfCode_codeOfRank]
    exact orderTypeRank_lt_iff k val j i
  by_cases h : treeLt (val j) (val i)
  · simp [hiff.mpr h, (treeLtB_eq_true _ _).mpr h]
  · simp [mt hiff.mp h, (treeLtB_eq_false _ _).mpr h]

theorem orderType_eq_of_iff (k : Nat) (val₁ val₂ : Fin k → List Bool)
    (h : ∀ i j, treeLt (val₁ i) (val₁ j) ↔ treeLt (val₂ i) (val₂ j)) :
    orderType k val₁ = orderType k val₂ := by
  unfold orderType
  congr 1
  funext i
  apply Fin.ext
  dsimp only [orderTypeRank]
  congr 1
  apply filter_congr_mem
  intro j _
  by_cases h1 : treeLt (val₁ j) (val₁ i)
  · rw [(treeLtB_eq_true _ _).mpr h1, (treeLtB_eq_true _ _).mpr ((h j i).mp h1)]
  · rw [(treeLtB_eq_false _ _).mpr h1, (treeLtB_eq_false _ _).mpr (mt (h j i).mpr h1)]

/-! ### Part 3: Block indexing and Constructive Dense Extension on `List Bool` -/

/-- Index into the `blk`-th block (`0`, `1`, or `2`) of `3 * r` coordinates. -/
def blockIdx (r : Nat) (blk : Fin 3) (i : Fin r) : Fin (3 * r) :=
  ⟨blk.val * r + i.val, by
    have hb : blk.val < 3 := blk.isLt
    have hi : i.val < r := i.isLt
    have hle : blk.val * r + r ≤ 3 * r := by
      have : (blk.val + 1) * r ≤ 3 * r := Nat.mul_le_mul_right r hb
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega⟩

/-- Combine three `r`-tuples `(val0, val1, val2)` into a single `(3 * r)`-tuple. -/
def combine3 {X : Type} {r : Nat} (val0 val1 val2 : Fin r → X) (u : Fin (3 * r)) : X :=
  if h0 : u.val < r then val0 ⟨u.val, h0⟩
  else if h1 : u.val < 2 * r then val1 ⟨u.val - r, by omega⟩
  else val2 ⟨u.val - 2 * r, by omega⟩

theorem combine3_block0 {X : Type} {r : Nat} (val0 val1 val2 : Fin r → X) (i : Fin r) :
    combine3 val0 val1 val2 (blockIdx r ⟨0, by omega⟩ i) = val0 i := by
  simp [combine3, blockIdx]

theorem combine3_block1 {X : Type} {r : Nat} (val0 val1 val2 : Fin r → X) (i : Fin r) :
    combine3 val0 val1 val2 (blockIdx r ⟨1, by omega⟩ i) = val1 i := by
  unfold combine3 blockIdx
  have h1 : ¬ (1 * r + i.val < r) := by omega
  have h2 : 1 * r + i.val < 2 * r := by have := i.isLt; omega
  simp only [h1, dite_false, h2, dite_true]
  congr 1; apply Fin.ext; simp

theorem combine3_block2 {X : Type} {r : Nat} (val0 val1 val2 : Fin r → X) (i : Fin r) :
    combine3 val0 val1 val2 (blockIdx r ⟨2, by omega⟩ i) = val2 i := by
  unfold combine3 blockIdx
  have h1 : ¬ (2 * r + i.val < r) := by omega
  have h2 : ¬ (2 * r + i.val < 2 * r) := by omega
  simp only [h1, h2, dite_false]
  congr 1; apply Fin.ext; simp

/-- Restrict a represented preorder to a specified tuple of registers and renumber its ranks. -/
def projectOrderType {m n : Nat} (f : Fin m → Fin n) (J : Fin (n ^ n)) : Fin (m ^ m) :=
  codeOfRank m (countStrictLt m (fun i => (rankOfCode n J (f i)).val))

theorem projectOrderType_orderType {m n : Nat} (f : Fin m → Fin n) (v : Fin n → List Bool) :
    projectOrderType f (orderType n v) = orderType m (fun i => v (f i)) := by
  unfold projectOrderType orderType
  congr 1
  funext i
  apply Fin.ext
  apply congrArg List.length
  apply filter_congr_mem
  intro j _
  change decide ((rankOfCode n (orderType n v) (f j)).val <
    (rankOfCode n (orderType n v) (f i)).val) = treeLtB (v (f j)) (v (f i))
  rw [Bool.eq_iff_iff, decide_eq_true_eq, rankOfCode_orderType_lt_iff, treeLtB_eq_true]

/-- Restrict a joint `(3 * r)`-preorder code `J` to one of the three `r`-blocks (canonicalized). -/
def restrictBlock (r : Nat) (blk : Fin 3) (J : Fin ((3 * r) ^ (3 * r))) : Fin (r ^ r) :=
  codeOfRank r (countStrictLt r (fun i => (rankOfCode (3 * r) J (blockIdx r blk i)).val))

theorem restrictBlock_orderType_combine3 {r : Nat} (val0 val1 val2 : Fin r → List Bool) :
    restrictBlock r ⟨0, by omega⟩ (orderType (3 * r) (combine3 val0 val1 val2)) = orderType r val0 ∧
    restrictBlock r ⟨1, by omega⟩ (orderType (3 * r) (combine3 val0 val1 val2)) = orderType r val1 ∧
    restrictBlock r ⟨2, by omega⟩ (orderType (3 * r) (combine3 val0 val1 val2)) = orderType r val2 := by
  have hgen : ∀ (blk : Fin 3) (v : Fin r → List Bool),
      (∀ i, combine3 val0 val1 val2 (blockIdx r blk i) = v i) →
      restrictBlock r blk (orderType (3 * r) (combine3 val0 val1 val2)) = orderType r v := by
    intro blk v hv
    unfold restrictBlock orderType
    congr 1
    funext i
    apply Fin.ext
    dsimp only [countStrictLt, orderTypeRank]
    congr 1
    apply filter_congr_mem
    intro j _
    have hiff := rankOfCode_orderType_lt_iff (3 * r) (combine3 val0 val1 val2)
      (blockIdx r blk j) (blockIdx r blk i)
    rw [hv j, hv i] at hiff
    dsimp only [orderType] at hiff
    by_cases h : treeLt (v j) (v i)
    · simp [hiff.mpr h, (treeLtB_eq_true _ _).mpr h]
    · simp [mt hiff.mp h, (treeLtB_eq_false _ _).mpr h]
  exact ⟨hgen ⟨0, by omega⟩ val0 (combine3_block0 val0 val1 val2),
         hgen ⟨1, by omega⟩ val1 (combine3_block1 val0 val1 val2),
         hgen ⟨2, by omega⟩ val2 (combine3_block2 val0 val1 val2)⟩

/-! #### Constructive dense completion of a partial strictly-increasing assignment -/

private def listMaxFin {m : Nat} : (xs : List (Fin m)) → xs ≠ [] → { t : Fin m // t ∈ xs ∧ ∀ u ∈ xs, u.val ≤ t.val }
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨x, List.mem_cons_self .., fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hnil
      · exact Nat.le_refl _
      · cases hnil⟩
  | x :: y :: xs, _ =>
    let r := listMaxFin (y :: xs) (by simp)
    if h : x.val ≤ r.1.val then
      ⟨r.1, List.mem_cons_of_mem x r.2.1, fun u hu => by
        rcases List.mem_cons.mp hu with rfl | htail
        · exact h
        · exact r.2.2 u htail⟩
    else
      ⟨x, List.mem_cons_self .., fun u hu => by
        rcases List.mem_cons.mp hu with rfl | htail
        · exact Nat.le_refl _
        · have := r.2.2 u htail; omega⟩

private def listMinFin {m : Nat} : (xs : List (Fin m)) → xs ≠ [] → { t : Fin m // t ∈ xs ∧ ∀ u ∈ xs, t.val ≤ u.val }
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨x, List.mem_cons_self .., fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hnil
      · exact Nat.le_refl _
      · cases hnil⟩
  | x :: y :: xs, _ =>
    let r := listMinFin (y :: xs) (by simp)
    if h : r.1.val ≤ x.val then
      ⟨r.1, List.mem_cons_of_mem x r.2.1, fun u hu => by
        rcases List.mem_cons.mp hu with rfl | htail
        · exact h
        · exact r.2.2 u htail⟩
    else
      ⟨x, List.mem_cons_self .., fun u hu => by
        rcases List.mem_cons.mp hu with rfl | htail
        · exact Nat.le_refl _
        · have := r.2.2 u htail; omega⟩

private def PartialMono (m : Nat) (g : Fin m → Option (List Bool)) : Prop :=
  ∀ t₁ t₂ x₁ x₂, g t₁ = some x₁ → g t₂ = some x₂ → t₁.val < t₂.val → treeLt x₁ x₂

private def countNone {m : Nat} (g : Fin m → Option (List Bool)) : Nat :=
  ((List.finRange m).filter fun t => (g t).isNone).length

private def fillOne {m : Nat} (g : Fin m → Option (List Bool)) (hmono : PartialMono m g)
    (t₀ : Fin m) (hnone : g t₀ = none) :
    { g' : Fin m → Option (List Bool) //
      PartialMono m g' ∧
      (∀ t x, g t = some x → g' t = some x) ∧
      countNone g' < countNone g } :=
  let below := (List.finRange m).filter fun t => decide (t.val < t₀.val) && (g t).isSome
  let above := (List.finRange m).filter fun t => decide (t₀.val < t.val) && (g t).isSome
  -- Pick a fresh point `z` strictly between `below` and `above`.
  let zPair : { z : List Bool //
      (∀ t x, g t = some x → t.val < t₀.val → treeLt x z) ∧
      (∀ t x, g t = some x → t₀.val < t.val → treeLt z x) } :=
    if hB : below = [] then
      if hA : above = [] then
        ⟨[], ⟨fun t x hgx hlt => (by
            exfalso
            have hmem : t ∈ below := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [hlt, hgx]⟩
            rw [hB] at hmem; cases hmem),
          fun t x hgx hgt => (by
            exfalso
            have hmem : t ∈ above := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [hgt, hgx]⟩
            rw [hA] at hmem; cases hmem)⟩⟩
      else
        let rA := listMinFin above hA
        have hrA_mem := List.mem_filter.mp rA.2.1
        have hrA_gt : t₀.val < rA.1.val := by
          have := (Bool.and_eq_true _ _).mp hrA_mem.2
          exact of_decide_eq_true this.1
        have hrA_some : (g rA.1).isSome = true := ((Bool.and_eq_true _ _).mp hrA_mem.2).2
        let x₂ := (g rA.1).get hrA_some
        have hx₂ : g rA.1 = some x₂ := (Option.some_get hrA_some).symm
        ⟨x₂ ++ [false],
          ⟨fun t x hgx hlt => (by
            exfalso
            have hmem : t ∈ below := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [hlt, hgx]⟩
            rw [hB] at hmem; cases hmem),
          fun t x hgx hgt => (by
            have hmem : t ∈ above := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [hgt, hgx]⟩
            have hle : rA.1.val ≤ t.val := rA.2.2 t hmem
            have h1 : treeLt (x₂ ++ [false]) x₂ := treeLt_append_false x₂
            by_cases heq : rA.1.val = t.val
            · have hteq : rA.1 = t := Fin.ext heq
              rw [← hteq] at hgx; rw [hx₂] at hgx; cases hgx; exact h1
            · exact treeLt_trans h1 (hmono rA.1 t x₂ x hx₂ hgx (by omega)))⟩⟩
    else
      let rB := listMaxFin below hB
      have hrB_mem := List.mem_filter.mp rB.2.1
      have hrB_lt : rB.1.val < t₀.val := by
        have := (Bool.and_eq_true _ _).mp hrB_mem.2
        exact of_decide_eq_true this.1
      have hrB_some : (g rB.1).isSome = true := ((Bool.and_eq_true _ _).mp hrB_mem.2).2
      let x₁ := (g rB.1).get hrB_some
      have hx₁ : g rB.1 = some x₁ := (Option.some_get hrB_some).symm
      if hA : above = [] then
        ⟨x₁ ++ [true],
          ⟨fun t x hgx hlt => (by
            have hmem : t ∈ below := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [hlt, hgx]⟩
            have hle : t.val ≤ rB.1.val := rB.2.2 t hmem
            have h1 : treeLt x₁ (x₁ ++ [true]) := treeLt_append_true x₁
            by_cases heq : t.val = rB.1.val
            · have hteq : t = rB.1 := Fin.ext heq
              rw [hteq] at hgx; rw [hx₁] at hgx; cases hgx; exact h1
            · exact treeLt_trans (hmono t rB.1 x x₁ hgx hx₁ (by omega)) h1),
          fun t x hgx hgt => (by
            exfalso
            have hmem : t ∈ above := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [hgt, hgx]⟩
            rw [hA] at hmem; cases hmem)⟩⟩
      else
        let rA := listMinFin above hA
        have hrA_mem := List.mem_filter.mp rA.2.1
        have hrA_gt : t₀.val < rA.1.val := by
          have := (Bool.and_eq_true _ _).mp hrA_mem.2
          exact of_decide_eq_true this.1
        have hrA_some : (g rA.1).isSome = true := ((Bool.and_eq_true _ _).mp hrA_mem.2).2
        let x₂ := (g rA.1).get hrA_some
        have hx₂ : g rA.1 = some x₂ := (Option.some_get hrA_some).symm
        have h12 : treeLt x₁ x₂ := hmono rB.1 rA.1 x₁ x₂ hx₁ hx₂ (by omega)
        let mid := treeMid x₁ x₂ h12
        ⟨mid.1,
          ⟨fun t x hgx hlt => (by
            have hmem : t ∈ below := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [hlt, hgx]⟩
            have hle : t.val ≤ rB.1.val := rB.2.2 t hmem
            by_cases heq : t.val = rB.1.val
            · have hteq : t = rB.1 := Fin.ext heq
              rw [hteq] at hgx; rw [hx₁] at hgx; cases hgx; exact mid.2.1
            · exact treeLt_trans (hmono t rB.1 x x₁ hgx hx₁ (by omega)) mid.2.1),
          fun t x hgx hgt => (by
            have hmem : t ∈ above := List.mem_filter.mpr ⟨List.mem_finRange t, by simp [hgt, hgx]⟩
            have hle : rA.1.val ≤ t.val := rA.2.2 t hmem
            by_cases heq : rA.1.val = t.val
            · have hteq : rA.1 = t := Fin.ext heq
              rw [← hteq] at hgx; rw [hx₂] at hgx; cases hgx; exact mid.2.2
            · exact treeLt_trans mid.2.2 (hmono rA.1 t x₂ x hx₂ hgx (by omega)))⟩⟩
  let g' : Fin m → Option (List Bool) := fun t => if t = t₀ then some zPair.1 else g t
  ⟨g',
    by
      intro t₁ t₂ x₁ x₂ h1 h2 hlt
      by_cases e1 : t₁ = t₀
      · subst e1
        simp only [g', ite_true, Option.some.injEq] at h1
        have e2 : t₂ ≠ t₁ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
        simp only [g', e2, ite_false] at h2
        rw [← h1]
        exact zPair.2.2 t₂ x₂ h2 hlt
      · simp only [g', e1, ite_false] at h1
        by_cases e2 : t₂ = t₀
        · subst e2
          simp only [g', ite_true, Option.some.injEq] at h2
          rw [← h2]
          exact zPair.2.1 t₁ x₁ h1 hlt
        · simp only [g', e2, ite_false] at h2
          exact hmono t₁ t₂ x₁ x₂ h1 h2 hlt,
    by
      intro t x hgx
      by_cases e : t = t₀
      · subst e; rw [hnone] at hgx; cases hgx
      · simp [g', e, hgx],
    by
      exact filter_length_lt_of_subset_strict (List.finRange m)
        (fun t => (g' t).isNone) (fun t => (g t).isNone)
        (fun t _ ht => by
          by_cases e : t = t₀
          · subst e; simp [g'] at ht
          · simpa [g', e] using ht)
        ⟨t₀, List.mem_finRange t₀, by simp [g'], by simp [hnone]⟩⟩

private def completePartialAux {m : Nat} : (fuel : Nat) →
    (g : Fin m → Option (List Bool)) → PartialMono m g → countNone g ≤ fuel →
    { f : Fin m → List Bool //
      (∀ t₁ t₂ : Fin m, t₁.val < t₂.val → treeLt (f t₁) (f t₂)) ∧
      (∀ t x, g t = some x → f t = x) }
  | 0, g, hmono, hle =>
    have hall : ∀ t : Fin m, (g t).isSome = true := by
      intro t
      cases hgt : g t with
      | some _ => rfl
      | none =>
        exfalso
        have hmem : t ∈ (List.finRange m).filter (fun u => (g u).isNone) :=
          List.mem_filter.mpr ⟨List.mem_finRange t, by simp [hgt]⟩
        have hpos : 0 < countNone g := List.length_pos_of_mem hmem
        omega
    ⟨fun t => (g t).get (hall t),
      ⟨fun t₁ t₂ hlt => hmono t₁ t₂ _ _ (Option.some_get (hall t₁)).symm (Option.some_get (hall t₂)).symm hlt,
      fun t x hgx => Option.some.inj ((Option.some_get (hall t)).trans hgx)⟩⟩
  | fuel + 1, g, hmono, hle =>
    match hf : (List.finRange m).find? (fun t => (g t).isNone) with
    | none =>
      have hall : ∀ t : Fin m, (g t).isSome = true := by
        intro t
        cases hgt : g t with
        | some _ => rfl
        | none =>
          exfalso
          have := List.find?_eq_none.mp hf t (List.mem_finRange t)
          simp [hgt] at this
      ⟨fun t => (g t).get (hall t),
        ⟨fun t₁ t₂ hlt => hmono t₁ t₂ _ _ (Option.some_get (hall t₁)).symm (Option.some_get (hall t₂)).symm hlt,
        fun t x hgx => Option.some.inj ((Option.some_get (hall t)).trans hgx)⟩⟩
    | some t₀ =>
      have hnone : g t₀ = none := by
        have h := List.find?_some hf
        cases hgt : g t₀ with
        | none => rfl
        | some _ => simp [hgt] at h
      let step := fillOne g hmono t₀ hnone
      let res := completePartialAux fuel step.1 step.2.1 (by have := step.2.2.2; omega)
      ⟨res.1, ⟨res.2.1, fun t x hgx => res.2.2 t x (step.2.2.1 t x hgx)⟩⟩

/-- Constructively complete any strictly-increasing partial map `g : Fin m → Option (List Bool)`
into a total strictly-increasing map `f : Fin m → List Bool`. -/
def completePartialOrder (m : Nat) (g : Fin m → Option (List Bool)) (hmono : PartialMono m g) :
    { f : Fin m → List Bool //
      (∀ t₁ t₂ : Fin m, t₁.val < t₂.val → treeLt (f t₁) (f t₂)) ∧
      (∀ t x, g t = some x → f t = x) } :=
  completePartialAux (countNone g) g hmono (Nat.le_refl _)

/-- **Constructive Realization of Any Canonical Preorder (`orderType` surjectivity)**:
every canonical code `p : Fin (r ^ r)` is realized by an explicit `val : Fin r → List Bool`. -/
def realizeCanonical (r : Nat) (p : Fin (r ^ r)) (hcan : isCanonical r p = true) :
    { val : Fin r → List Bool // orderType r val = p } :=
  let f := completePartialOrder r (fun _ => none) (fun _ _ _ _ h => by cases h)
  let val : Fin r → List Bool := fun i => f.1 (rankOfCode r p i)
  ⟨val, by
    have hp_eq : canonicalize r p = p := beq_iff_eq.mp hcan
    rw [← hp_eq]
    unfold orderType canonicalize
    congr 1
    funext i
    apply Fin.ext
    dsimp only [orderTypeRank, countStrictLt]
    congr 1
    apply filter_congr_mem
    intro j _
    have hiff : treeLt (val j) (val i) ↔ (rankOfCode r p j).val < (rankOfCode r p i).val := by
      constructor
      · intro hlt
        rcases Nat.lt_trichotomy (rankOfCode r p j).val (rankOfCode r p i).val with h | h | h
        · exact h
        · have heq : rankOfCode r p j = rankOfCode r p i := Fin.ext h
          simp only [val, heq] at hlt
          exact False.elim (treeLt_irrefl _ hlt)
        · have hgt := f.2.1 (rankOfCode r p i) (rankOfCode r p j) h
          exact False.elim (treeLt_irrefl _ (treeLt_trans hlt hgt))
      · exact f.2.1 (rankOfCode r p j) (rankOfCode r p i)
    by_cases h : (rankOfCode r p j).val < (rankOfCode r p i).val
    · simp [h, (treeLtB_eq_true _ _).mpr (hiff.mpr h)]
    · simp [h, (treeLtB_eq_false _ _).mpr (mt hiff.mp h)]⟩

/-- **Constructive Dense One-Step Preorder Extension**:
given any valuation `val0 : Fin r → List Bool` and any canonical joint preorder `J` on `3 * r`
coordinates whose first `r`-block matches `orderType r val0`, there exist explicit child
valuations `(val1, val2)` such that `orderType (3 * r) (combine3 val0 val1 val2) = J`. -/
def extendOrderTypeDense (r : Nat) (val0 : Fin r → List Bool)
    (J : Fin ((3 * r) ^ (3 * r)))
    (hcan : isCanonical (3 * r) J = true)
    (hres : restrictBlock r ⟨0, by omega⟩ J = orderType r val0) :
    { p : (Fin r → List Bool) × (Fin r → List Bool) //
      orderType (3 * r) (combine3 val0 p.1 p.2) = J } :=
  let R : Fin (3 * r) → Fin (3 * r) := rankOfCode (3 * r) J
  have h0_lt : ∀ i j : Fin r, (R (blockIdx r ⟨0, by omega⟩ i)).val < (R (blockIdx r ⟨0, by omega⟩ j)).val ↔
      treeLt (val0 i) (val0 j) := by
    intro i j
    have h1 := (countStrictLt_lt_iff r (fun u => (R (blockIdx r ⟨0, by omega⟩ u)).val) i j).symm
    have h2 : ∀ u : Fin r, countStrictLt r (fun w => (R (blockIdx r ⟨0, by omega⟩ w)).val) u =
        orderTypeRank r val0 u := by
      intro u
      have := congrArg (fun c => rankOfCode r c u) hres
      simpa only [restrictBlock, orderType, rankOfCode_codeOfRank] using this
    rw [h2 i, h2 j] at h1
    exact h1.trans (orderTypeRank_lt_iff r val0 i j)
  have h0_eq : ∀ i j : Fin r, R (blockIdx r ⟨0, by omega⟩ i) = R (blockIdx r ⟨0, by omega⟩ j) →
      val0 i = val0 j := by
    intro i j heq
    rcases treeLt_total (val0 i) (val0 j) with h | h | h
    · exact h
    · have := (h0_lt i j).mpr h; rw [heq] at this; exact False.elim (Nat.lt_irrefl _ this)
    · have := (h0_lt j i).mpr h; rw [heq] at this; exact False.elim (Nat.lt_irrefl _ this)
  let g₀ : Fin (3 * r) → Option (List Bool) := fun t =>
    match (List.finRange r).find? (fun i => R (blockIdx r ⟨0, by omega⟩ i) == t) with
    | some i => some (val0 i)
    | none => none
  have hg₀_spec : ∀ t x, g₀ t = some x → ∃ i : Fin r, R (blockIdx r ⟨0, by omega⟩ i) = t ∧ val0 i = x := by
    intro t x hgx
    dsimp only [g₀] at hgx
    cases hf : (List.finRange r).find? (fun i => R (blockIdx r ⟨0, by omega⟩ i) == t) with
    | none => rw [hf] at hgx; cases hgx
    | some i =>
      rw [hf] at hgx; cases hgx
      have := List.find?_some hf
      exact ⟨i, beq_iff_eq.mp this, rfl⟩
  have hg₀_mono : PartialMono (3 * r) g₀ := by
    intro t₁ t₂ x₁ x₂ h1 h2 hlt
    obtain ⟨i₁, hi₁, hx₁⟩ := hg₀_spec t₁ x₁ h1
    obtain ⟨i₂, hi₂, hx₂⟩ := hg₀_spec t₂ x₂ h2
    rw [← hx₁, ← hx₂]
    exact (h0_lt i₁ i₂).mp (by rw [hi₁, hi₂]; exact hlt)
  have hg₀_val : ∀ i : Fin r, g₀ (R (blockIdx r ⟨0, by omega⟩ i)) = some (val0 i) := by
    intro i
    dsimp only [g₀]
    cases hf : (List.finRange r).find? (fun j => R (blockIdx r ⟨0, by omega⟩ j) == R (blockIdx r ⟨0, by omega⟩ i)) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf i (List.mem_finRange i)
      simp at this
    | some j =>
      have hj : R (blockIdx r ⟨0, by omega⟩ j) = R (blockIdx r ⟨0, by omega⟩ i) :=
        beq_iff_eq.mp (by simpa using List.find?_some hf)
      exact congrArg some (h0_eq j i hj)
  let f := completePartialOrder (3 * r) g₀ hg₀_mono
  let val1 : Fin r → List Bool := fun i => f.1 (R (blockIdx r ⟨1, by omega⟩ i))
  let val2 : Fin r → List Bool := fun i => f.1 (R (blockIdx r ⟨2, by omega⟩ i))
  ⟨(val1, val2), by
    have hcomb : ∀ u : Fin (3 * r), combine3 val0 val1 val2 u = f.1 (R u) := by
      intro u
      by_cases h0 : u.val < r
      · let i : Fin r := ⟨u.val, h0⟩
        have hu : u = blockIdx r ⟨0, by omega⟩ i := by apply Fin.ext; simp [blockIdx, i]
        rw [hu, combine3_block0]
        exact (f.2.2 (R (blockIdx r ⟨0, by omega⟩ i)) (val0 i) (hg₀_val i)).symm
      · by_cases h1 : u.val < 2 * r
        · let i : Fin r := ⟨u.val - r, by omega⟩
          have hu : u = blockIdx r ⟨1, by omega⟩ i := by apply Fin.ext; simp [blockIdx, i]; omega
          rw [hu, combine3_block1]
        · let i : Fin r := ⟨u.val - 2 * r, by omega⟩
          have hu : u = blockIdx r ⟨2, by omega⟩ i := by apply Fin.ext; simp [blockIdx, i]; omega
          rw [hu, combine3_block2]
    have hJ_eq : canonicalize (3 * r) J = J := beq_iff_eq.mp hcan
    rw [← hJ_eq]
    unfold orderType canonicalize
    congr 1
    funext u
    apply Fin.ext
    dsimp only [orderTypeRank, countStrictLt]
    congr 1
    apply filter_congr_mem
    intro w _
    have hiff : treeLt (combine3 val0 val1 val2 w) (combine3 val0 val1 val2 u) ↔
        (R w).val < (R u).val := by
      rw [hcomb w, hcomb u]
      constructor
      · intro hlt
        rcases Nat.lt_trichotomy (R w).val (R u).val with h | h | h
        · exact h
        · have heq : R w = R u := Fin.ext h
          rw [heq] at hlt; exact False.elim (treeLt_irrefl _ hlt)
        · have hgt := f.2.1 (R u) (R w) h
          exact False.elim (treeLt_irrefl _ (treeLt_trans hlt hgt))
      · exact f.2.1 (R w) (R u)
    by_cases h : (R w).val < (R u).val
    · simp [R, h, (treeLtB_eq_true _ _).mpr (hiff.mpr h)]
    · simp [R, h, (treeLtB_eq_false _ _).mpr (mt hiff.mp h)]⟩

/-! ### Part 4: Dense-Domain Tree Register Automata → Single-Exponential Büchi Tree Automata -/

/-- A nondeterministic Büchi tree register automaton with `s` control states and `r` dense-order
registers per node of the infinite binary tree (`List Bool`, ordered by `treeLt`).
Transitions inspect the parent control state, both children's control states, and the canonical
total preorder `orderType (3 * r) (combine3 (val v) (val vL) (val vR))` on the `3r` registers
in the parent-children window. -/
structure TreeRegAuto (s r : Nat) where
  init : Fin s → Fin (r ^ r) → Bool
  accept : Fin s → Fin (r ^ r) → Bool
  trans : Fin s → Fin s → Fin s → Fin ((3 * r) ^ (3 * r)) → Bool

def TreeRegAuto.ValidRun {s r : Nat} (A : TreeRegAuto s r)
    (q : List Bool → Fin s) (val : List Bool → Fin r → List Bool) : Prop :=
  A.init (q []) (orderType r (val [])) = true ∧
  ∀ v : List Bool,
    A.trans (q v) (q (v ++ [false])) (q (v ++ [true]))
      (orderType (3 * r) (combine3 (val v) (val (v ++ [false])) (val (v ++ [true])))) = true

def TreeRegAuto.BuchiAccepts {s r : Nat} (A : TreeRegAuto s r)
    (q : List Bool → Fin s) (val : List Bool → Fin r → List Bool) : Prop :=
  ∀ (π : Nat → Bool) (k : Nat),
    ∃ m, k ≤ m ∧ A.accept (q (branchPrefix π m)) (orderType r (val (branchPrefix π m))) = true

def TreeRegAuto.Nonempty {s r : Nat} (A : TreeRegAuto s r) : Prop :=
  ∃ (q : List Bool → Fin s) (val : List Bool → Fin r → List Bool),
    A.ValidRun q val ∧ A.BuchiAccepts q val

/-- Pack `(q : Fin s, p : Fin (r ^ r))` into `Fin (s * r ^ r)`. -/
def regState {s r : Nat} (q : Fin s) (p : Fin (r ^ r)) : Fin (s * r ^ r) :=
  ⟨q.val * r ^ r + p.val, by
    have hq : q.val < s := q.isLt
    have hp : p.val < r ^ r := p.isLt
    have h1 : (q.val + 1) * r ^ r ≤ s * r ^ r := Nat.mul_le_mul_right (r ^ r) hq
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

private theorem pow_self_pos (r : Nat) : 0 < r ^ r := by
  cases r with
  | zero => simp
  | succ r => exact Nat.pow_pos (Nat.succ_pos r)

def regStateQ {s r : Nat} (st : Fin (s * r ^ r)) : Fin s :=
  ⟨st.val / r ^ r, Nat.div_lt_of_lt_mul (Nat.mul_comm s (r ^ r) ▸ st.isLt)⟩

def regStateP {s r : Nat} (st : Fin (s * r ^ r)) : Fin (r ^ r) :=
  ⟨st.val % r ^ r, Nat.mod_lt _ (pow_self_pos r)⟩

theorem regStateQ_regState {s r : Nat} (q : Fin s) (p : Fin (r ^ r)) :
    regStateQ (regState q p) = q := by
  apply Fin.ext; dsimp only [regStateQ, regState]
  rw [Nat.mul_comm, Nat.mul_add_div (pow_self_pos r), Nat.div_eq_of_lt p.isLt, Nat.add_zero]

theorem regStateP_regState {s r : Nat} (q : Fin s) (p : Fin (r ^ r)) :
    regStateP (regState q p) = p := by
  apply Fin.ext; dsimp only [regStateP, regState]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]

/-- Finite Büchi tree automaton abstraction of `TreeRegAuto s r`.
States are `(q, p) ∈ Fin s × Fin (r ^ r)` (size `s * r ^ r`). -/
def abstractAuto {s r : Nat} (A : TreeRegAuto s r) : BuchiTree.Auto (s * r ^ r) where
  init st := isCanonical r (regStateP st) && A.init (regStateQ st) (regStateP st)
  accept st := A.accept (regStateQ st) (regStateP st)
  trans st stL stR :=
    (List.finRange ((3 * r) ^ (3 * r))).any fun J =>
      isCanonical (3 * r) J &&
      (restrictBlock r ⟨0, by omega⟩ J == regStateP st) &&
      (restrictBlock r ⟨1, by omega⟩ J == regStateP stL) &&
      (restrictBlock r ⟨2, by omega⟩ J == regStateP stR) &&
      A.trans (regStateQ st) (regStateQ stL) (regStateQ stR) J

/-- Extract the witness joint preorder `J` from a valid `abstractAuto` transition. -/
private def pickJointCode {s r : Nat} (A : TreeRegAuto s r)
    (st stL stR : Fin (s * r ^ r))
    (ht : (abstractAuto A).trans st stL stR = true) :
    { J : Fin ((3 * r) ^ (3 * r)) //
      isCanonical (3 * r) J = true ∧
      restrictBlock r ⟨0, by omega⟩ J = regStateP st ∧
      restrictBlock r ⟨1, by omega⟩ J = regStateP stL ∧
      restrictBlock r ⟨2, by omega⟩ J = regStateP stR ∧
      A.trans (regStateQ st) (regStateQ stL) (regStateQ stR) J = true } :=
  let pred : Fin ((3 * r) ^ (3 * r)) → Bool := fun J =>
    isCanonical (3 * r) J &&
    (restrictBlock r ⟨0, by omega⟩ J == regStateP st) &&
    (restrictBlock r ⟨1, by omega⟩ J == regStateP stL) &&
    (restrictBlock r ⟨2, by omega⟩ J == regStateP stR) &&
    A.trans (regStateQ st) (regStateQ stL) (regStateQ stR) J
  match hf : (List.finRange ((3 * r) ^ (3 * r))).find? pred with
  | some J =>
    ⟨J, by
      have hp := List.find?_some hf
      simp only [pred, Bool.and_eq_true, beq_iff_eq] at hp
      exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩⟩
  | none =>
    False.elim (by
      obtain ⟨J, hmem, hJ⟩ := List.any_eq_true.mp ht
      have := List.find?_eq_none.mp hf J hmem
      simp only [pred] at this
      rw [hJ] at this; exact this rfl)

/-- Top-down constructive realization of an `abstractAuto A` run into a dense register run. -/
private def buildValFrom {s r : Nat} (A : TreeRegAuto s r)
    (σ : List Bool → Fin (s * r ^ r))
    (htrans : ∀ v, (abstractAuto A).trans (σ v) (σ (v ++ [false])) (σ (v ++ [true])) = true) :
    (pref : List Bool) → (val : Fin r → List Bool) → orderType r val = regStateP (σ pref) →
    List Bool → Fin r → List Bool
  | _, val, _, [] => val
  | pref, val, hval, b :: rest =>
    let J := pickJointCode A (σ pref) (σ (pref ++ [false])) (σ (pref ++ [true])) (htrans pref)
    let ext := extendOrderTypeDense r val J.1 J.2.1 (J.2.2.1.trans hval.symm)
    let hres := restrictBlock_orderType_combine3 val ext.1.1 ext.1.2
    match b with
    | false =>
      have hL : orderType r ext.1.1 = regStateP (σ (pref ++ [false])) := by
        rw [← hres.2.1, ext.2]; exact J.2.2.2.1
      buildValFrom A σ htrans (pref ++ [false]) ext.1.1 hL rest
    | true =>
      have hR : orderType r ext.1.2 = regStateP (σ (pref ++ [true])) := by
        rw [← hres.2.2, ext.2]; exact J.2.2.2.2.1
      buildValFrom A σ htrans (pref ++ [true]) ext.1.2 hR rest

private theorem buildValFrom_orderType {s r : Nat} (A : TreeRegAuto s r)
    (σ : List Bool → Fin (s * r ^ r))
    (htrans : ∀ v, (abstractAuto A).trans (σ v) (σ (v ++ [false])) (σ (v ++ [true])) = true)
    (pref v : List Bool) (val : Fin r → List Bool) (hval : orderType r val = regStateP (σ pref)) :
    orderType r (buildValFrom A σ htrans pref val hval v) = regStateP (σ (pref ++ v)) := by
  induction v generalizing pref val with
  | nil => simpa [buildValFrom] using hval
  | cons b v ih =>
    cases b
    · simpa [buildValFrom, List.append_assoc] using ih (pref ++ [false]) _ _
    · simpa [buildValFrom, List.append_assoc] using ih (pref ++ [true]) _ _

private theorem buildValFrom_trans {s r : Nat} (A : TreeRegAuto s r)
    (σ : List Bool → Fin (s * r ^ r))
    (htrans : ∀ v, (abstractAuto A).trans (σ v) (σ (v ++ [false])) (σ (v ++ [true])) = true)
    (pref v : List Bool) (val : Fin r → List Bool) (hval : orderType r val = regStateP (σ pref)) :
    A.trans (regStateQ (σ (pref ++ v)))
      (regStateQ (σ (pref ++ v ++ [false])))
      (regStateQ (σ (pref ++ v ++ [true])))
      (orderType (3 * r) (combine3
        (buildValFrom A σ htrans pref val hval v)
        (buildValFrom A σ htrans pref val hval (v ++ [false]))
        (buildValFrom A σ htrans pref val hval (v ++ [true])))) = true := by
  induction v generalizing pref val with
  | nil =>
    simp only [List.append_nil, List.nil_append, buildValFrom]
    let J := pickJointCode A (σ pref) (σ (pref ++ [false])) (σ (pref ++ [true])) (htrans pref)
    let ext := extendOrderTypeDense r val J.1 J.2.1 (J.2.2.1.trans hval.symm)
    change A.trans (regStateQ (σ pref)) (regStateQ (σ (pref ++ [false]))) (regStateQ (σ (pref ++ [true])))
      (orderType (3 * r) (combine3 val ext.1.1 ext.1.2)) = true
    rw [ext.2]
    exact J.2.2.2.2.2
  | cons b v ih =>
    cases b
    · simpa [buildValFrom, List.cons_append, List.append_assoc] using ih (pref ++ [false]) _ _
    · simpa [buildValFrom, List.cons_append, List.append_assoc] using ih (pref ++ [true]) _ _

/-- Equivalence of dense-domain tree register automata and finite Büchi tree automata. -/
theorem treeReg_nonempty_iff_buchi {s r : Nat} (A : TreeRegAuto s r) :
    A.Nonempty ↔ BuchiTree.Nonempty (abstractAuto A) := by
  constructor
  · rintro ⟨q, val, ⟨hinit, htrans⟩, hacc⟩
    let σ (v : List Bool) : Fin (s * r ^ r) := regState (q v) (orderType r (val v))
    refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
    · simp [abstractAuto, σ, regStateQ_regState, regStateP_regState, isCanonical_orderType, hinit]
    · intro v
      simp only [abstractAuto, σ, regStateQ_regState, regStateP_regState]
      let J := orderType (3 * r) (combine3 (val v) (val (v ++ [false])) (val (v ++ [true])))
      refine List.any_eq_true.mpr ⟨J, List.mem_finRange J, ?_⟩
      have hres := restrictBlock_orderType_combine3 (val v) (val (v ++ [false])) (val (v ++ [true]))
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨isCanonical_orderType _ _, hres.1⟩, hres.2.1⟩, hres.2.2⟩, htrans v⟩
    · intro π k
      obtain ⟨m, hkm, hm⟩ := hacc π k
      refine ⟨m, hkm, ?_⟩
      simpa [abstractAuto, σ, regStateQ_regState, regStateP_regState] using hm
  · rintro ⟨σ, ⟨hinit, htrans⟩, hacc⟩
    simp only [abstractAuto, Bool.and_eq_true] at hinit
    let v0 := realizeCanonical r (regStateP (σ [])) hinit.1
    let val : List Bool → Fin r → List Bool := buildValFrom A σ htrans [] v0.1 v0.2
    let q : List Bool → Fin s := fun v => regStateQ (σ v)
    have hord : ∀ v, orderType r (val v) = regStateP (σ v) := fun v => by
      simpa using buildValFrom_orderType A σ htrans [] v v0.1 v0.2
    refine ⟨q, val, ⟨?_, ?_⟩, ?_⟩
    · rw [hord []]; exact hinit.2
    · intro v
      simpa [q, val] using buildValFrom_trans A σ htrans [] v v0.1 v0.2
    · intro π k
      obtain ⟨m, hkm, hm⟩ := hacc π k
      refine ⟨m, hkm, ?_⟩
      rw [hord (branchPrefix π m)]
      exact hm

/-- Executable emptiness decision procedure for `TreeRegAuto s r`. -/
def treeRegIsNonempty {s r : Nat} (A : TreeRegAuto s r) : Bool :=
  BuchiTree.isNonempty (abstractAuto A)

theorem treeRegIsNonempty_iff {s r : Nat} (A : TreeRegAuto s r) :
    treeRegIsNonempty A = true ↔ A.Nonempty :=
  (BuchiTree.isNonempty_iff (abstractAuto A)).trans (treeReg_nonempty_iff_buchi A).symm

/-! #### Generalized Büchi Tree Register Automata -/

/-- A generalized Büchi tree register automaton with `d` Büchi acceptance obligations. -/
structure GenTreeRegAuto (s r d : Nat) where
  init : Fin s → Fin (r ^ r) → Bool
  accepts : Fin d → Fin s → Fin (r ^ r) → Bool
  trans : Fin s → Fin s → Fin s → Fin ((3 * r) ^ (3 * r)) → Bool

def GenTreeRegAuto.ValidRun {s r d : Nat} (G : GenTreeRegAuto s r d)
    (q : List Bool → Fin s) (val : List Bool → Fin r → List Bool) : Prop :=
  G.init (q []) (orderType r (val [])) = true ∧
  ∀ v : List Bool,
    G.trans (q v) (q (v ++ [false])) (q (v ++ [true]))
      (orderType (3 * r) (combine3 (val v) (val (v ++ [false])) (val (v ++ [true])))) = true

def GenTreeRegAuto.GenBuchiAccepts {s r d : Nat} (G : GenTreeRegAuto s r d)
    (q : List Bool → Fin s) (val : List Bool → Fin r → List Bool) : Prop :=
  ∀ (π : Nat → Bool) (i : Fin d) (k : Nat),
    ∃ m, k ≤ m ∧ G.accepts i (q (branchPrefix π m)) (orderType r (val (branchPrefix π m))) = true

def GenTreeRegAuto.Nonempty {s r d : Nat} (G : GenTreeRegAuto s r d) : Prop :=
  ∃ (q : List Bool → Fin s) (val : List Bool → Fin r → List Bool),
    G.ValidRun q val ∧ G.GenBuchiAccepts q val

/-- Abstract `GenTreeRegAuto s r d` into `BuchiTree.GenAuto (s * r ^ r) d`. -/
def abstractGenAuto {s r d : Nat} (G : GenTreeRegAuto s r d) : BuchiTree.GenAuto (s * r ^ r) d where
  init st := isCanonical r (regStateP st) && G.init (regStateQ st) (regStateP st)
  accepts i st := G.accepts i (regStateQ st) (regStateP st)
  trans st stL stR :=
    (List.finRange ((3 * r) ^ (3 * r))).any fun J =>
      isCanonical (3 * r) J &&
      (restrictBlock r ⟨0, by omega⟩ J == regStateP st) &&
      (restrictBlock r ⟨1, by omega⟩ J == regStateP stL) &&
      (restrictBlock r ⟨2, by omega⟩ J == regStateP stR) &&
      G.trans (regStateQ st) (regStateQ stL) (regStateQ stR) J

/-- Forget the acceptance sets of `G` into a `TreeRegAuto` sharing the exact same `init`/`trans`. -/
private def eraseAccepts {s r d : Nat} (G : GenTreeRegAuto s r d) : TreeRegAuto s r where
  init := G.init
  accept _ _ := true
  trans := G.trans

theorem genTreeReg_nonempty_iff_buchi {s r d : Nat} (G : GenTreeRegAuto s r d) :
    G.Nonempty ↔ BuchiTree.GenNonempty (abstractGenAuto G) := by
  constructor
  · rintro ⟨q, val, ⟨hinit, htrans⟩, hacc⟩
    let σ (v : List Bool) : Fin (s * r ^ r) := regState (q v) (orderType r (val v))
    refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
    · simp [abstractGenAuto, σ, regStateQ_regState, regStateP_regState, isCanonical_orderType, hinit]
    · intro v
      simp only [abstractGenAuto, σ, regStateQ_regState, regStateP_regState]
      let J := orderType (3 * r) (combine3 (val v) (val (v ++ [false])) (val (v ++ [true])))
      refine List.any_eq_true.mpr ⟨J, List.mem_finRange J, ?_⟩
      have hres := restrictBlock_orderType_combine3 (val v) (val (v ++ [false])) (val (v ++ [true]))
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨isCanonical_orderType _ _, hres.1⟩, hres.2.1⟩, hres.2.2⟩, htrans v⟩
    · intro π i k
      obtain ⟨m, hkm, hm⟩ := hacc π i k
      refine ⟨m, hkm, ?_⟩
      simpa [abstractGenAuto, σ, regStateQ_regState, regStateP_regState] using hm
  · rintro ⟨σ, ⟨hinit, htrans⟩, hacc⟩
    simp only [abstractGenAuto, Bool.and_eq_true] at hinit
    let A := eraseAccepts G
    have htransA : ∀ v, (abstractAuto A).trans (σ v) (σ (v ++ [false])) (σ (v ++ [true])) = true := htrans
    let v0 := realizeCanonical r (regStateP (σ [])) hinit.1
    let val : List Bool → Fin r → List Bool := buildValFrom A σ htransA [] v0.1 v0.2
    let q : List Bool → Fin s := fun v => regStateQ (σ v)
    have hord : ∀ v, orderType r (val v) = regStateP (σ v) := fun v => by
      simpa using buildValFrom_orderType A σ htransA [] v v0.1 v0.2
    refine ⟨q, val, ⟨?_, ?_⟩, ?_⟩
    · rw [hord []]; exact hinit.2
    · intro v
      simpa [A, eraseAccepts, q, val] using buildValFrom_trans A σ htransA [] v v0.1 v0.2
    · intro π i k
      obtain ⟨m, hkm, hm⟩ := hacc π i k
      refine ⟨m, hkm, ?_⟩
      rw [hord (branchPrefix π m)]
      exact hm

/-- Executable single-exponential emptiness decider for generalized Büchi tree register automata. -/
def genTreeRegIsNonempty {s r d : Nat} (G : GenTreeRegAuto s r d) : Bool :=
  BuchiTree.genIsNonempty (abstractGenAuto G)

theorem genTreeRegIsNonempty_iff {s r d : Nat} (G : GenTreeRegAuto s r d) :
    genTreeRegIsNonempty G = true ↔ G.Nonempty :=
  (BuchiTree.genIsNonempty_iff (abstractGenAuto G)).trans (genTreeReg_nonempty_iff_buchi G).symm

/-! #### Explicit Single-Exponential State & Work Bounds -/

private theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    rw [Nat.pow_succ]; omega

/-- Elementary bound `r ^ r ≤ 2 ^ (r * r)`: finite total preorder states are single-exponential
in `r^2`. -/
theorem pow_self_le_two_pow_sq (r : Nat) : r ^ r ≤ 2 ^ (r * r) := by
  have hbase : r ≤ 2 ^ r := nat_le_two_pow r
  have h1 : r ^ r ≤ (2 ^ r) ^ r := Nat.pow_le_pow_left hbase r
  simpa [Nat.pow_mul] using h1

/-- Explicit state-space bound for compiled generalized Büchi tree register automata. -/
theorem genTreeReg_states_bound (s r d : Nat) :
    s * r ^ r * (d + 1) ≤ s * 2 ^ (r * r) * (d + 1) := by
  exact Nat.mul_le_mul_right (d + 1) (Nat.mul_le_mul_left s (pow_self_le_two_pow_sq r))

/-- Explicit Büchi emptiness work budget for `genTreeRegIsNonempty`. -/
theorem genTreeReg_budget_bound (s r d : Nat) :
    BuchiTree.emptinessBudget (s * r ^ r * (d + 1)) ≤ (s * 2 ^ (r * r) * (d + 1)) ^ 5 := by
  rw [BuchiTree.emptinessBudget_eq]
  exact Nat.pow_le_pow_left (genTreeReg_states_bound s r d) 5

/-! ### Part 5: Structural Decomposition of Strict Inorder Prefixes & Suffixes -/

/-- `u` lies in the subtree rooted at `v`. -/
def InSubtree (u v : List Bool) : Prop :=
  ∃ w : List Bool, u = v ++ w

/-- `u` precedes `v` in tree inorder and lies outside the subtree rooted at `v`. -/
def StrictlyBeforeOutside (u v : List Bool) : Prop :=
  treeLt u v ∧ ¬ InSubtree u v

/-- `u` follows `v` in tree inorder and lies outside the subtree rooted at `v`. -/
def StrictlyAfterOutside (u v : List Bool) : Prop :=
  treeLt v u ∧ ¬ InSubtree u v

private theorem treeLt_append_same_prefix (v w₁ w₂ : List Bool) :
    treeLt (v ++ w₁) (v ++ w₂) ↔ treeLt w₁ w₂ := by
  induction v with
  | nil => simp
  | cons b v ih => cases b <;> exact ih

theorem treeLt_left_subtree (v w : List Bool) : treeLt (v ++ false :: w) v := by
  have := (treeLt_append_same_prefix v (false :: w) []).mpr (show treeLt (false :: w) [] from trivial)
  simpa using this

theorem treeLt_right_subtree (v w : List Bool) : treeLt v (v ++ true :: w) := by
  have := (treeLt_append_same_prefix v [] (true :: w)).mpr (show treeLt [] (true :: w) from trivial)
  simpa using this

/-- If `u` is NOT in the subtree rooted at `v`, then comparing `u` with `v ++ w` in `treeLt`
gives the exact same result as comparing `u` with `v`. -/
theorem treeLt_outside_append_iff {u v : List Bool} (hout : ¬ InSubtree u v) (w : List Bool) :
    (treeLt u (v ++ w) ↔ treeLt u v) ∧ (treeLt (v ++ w) u ↔ treeLt v u) := by
  induction v generalizing u with
  | nil =>
    exfalso; exact hout ⟨u, rfl⟩
  | cons bv v ih =>
    cases u with
    | nil =>
      cases bv <;> simp [treeLt]
    | cons bu u =>
      cases bu <;> cases bv
      · have hout' : ¬ InSubtree u v := fun ⟨w', hw'⟩ => hout ⟨w', by simp [hw']⟩
        exact ih hout'
      · simp [treeLt]
      · simp [treeLt]
      · have hout' : ¬ InSubtree u v := fun ⟨w', hw'⟩ => hout ⟨w', by simp [hw']⟩
        exact ih hout'

theorem strictlyBeforeOutside_nil (u : List Bool) : ¬ StrictlyBeforeOutside u [] :=
  fun h => h.2 ⟨u, rfl⟩

theorem strictlyAfterOutside_nil (u : List Bool) : ¬ StrictlyAfterOutside u [] :=
  fun h => h.2 ⟨u, rfl⟩

/-- Exact decomposition of `treeLt u v`: either outside `v`'s subtree or inside `v`'s left subtree. -/
theorem treeLt_iff_outside_or_left (u v : List Bool) :
    treeLt u v ↔ StrictlyBeforeOutside u v ∨ InSubtree u (v ++ [false]) := by
  constructor
  · intro hlt
    by_cases hin : InSubtree u v
    · obtain ⟨w, rfl⟩ := hin
      cases w with
      | nil =>
        simp at hlt; exact False.elim (treeLt_irrefl v hlt)
      | cons b w' =>
        cases b
        · exact Or.inr ⟨w', by simp⟩
        · exact False.elim (treeLt_irrefl _ (treeLt_trans hlt (treeLt_right_subtree v w')))
    · exact Or.inl ⟨hlt, hin⟩
  · rintro (⟨hlt, _⟩ | ⟨w, rfl⟩)
    · exact hlt
    · simpa [List.append_assoc] using treeLt_left_subtree v w

/-- Symmetric decomposition of `treeLt v u`: either outside `v`'s subtree or in `v`'s right subtree. -/
theorem treeLt_iff_outside_or_right (u v : List Bool) :
    treeLt v u ↔ StrictlyAfterOutside u v ∨ InSubtree u (v ++ [true]) := by
  constructor
  · intro hlt
    by_cases hin : InSubtree u v
    · obtain ⟨w, rfl⟩ := hin
      cases w with
      | nil =>
        simp at hlt; exact False.elim (treeLt_irrefl v hlt)
      | cons b w' =>
        cases b
        · exact False.elim (treeLt_irrefl _ (treeLt_trans (treeLt_left_subtree v w') hlt))
        · exact Or.inr ⟨w', by simp⟩
    · exact Or.inl ⟨hlt, hin⟩
  · rintro (⟨hlt, _⟩ | ⟨w, rfl⟩)
    · exact hlt
    · simpa [List.append_assoc] using treeLt_right_subtree v w

/-- Left-child inheritance of outside prefix. -/
theorem strictlyBeforeOutside_append_false (u v : List Bool) :
    StrictlyBeforeOutside u (v ++ [false]) ↔ StrictlyBeforeOutside u v := by
  constructor
  · rintro ⟨hlt, houtL⟩
    by_cases hin : InSubtree u v
    · exfalso
      obtain ⟨w, rfl⟩ := hin
      cases w with
      | nil =>
        simp only [List.append_nil] at hlt
        exact treeLt_irrefl _ (treeLt_trans hlt (treeLt_append_false v))
      | cons b w' =>
        cases b
        · exact houtL ⟨w', by simp⟩
        · exact treeLt_irrefl _ (treeLt_trans (treeLt_trans hlt (treeLt_append_false v)) (treeLt_right_subtree v w'))
    · exact ⟨((treeLt_outside_append_iff hin [false]).1).mp hlt, hin⟩
  · rintro ⟨hlt, hout⟩
    refine ⟨((treeLt_outside_append_iff hout [false]).1).mpr hlt, ?_⟩
    rintro ⟨w, rfl⟩
    exact hout ⟨false :: w, by simp⟩

/-- Right-child update of outside prefix:
`StrictlyBeforeOutside u (v ++ [true]) ↔ StrictlyBeforeOutside u v ∨ u = v ∨ InSubtree u (v ++ [false])`. -/
theorem strictlyBeforeOutside_append_true (u v : List Bool) :
    StrictlyBeforeOutside u (v ++ [true]) ↔
    StrictlyBeforeOutside u v ∨ u = v ∨ InSubtree u (v ++ [false]) := by
  constructor
  · rintro ⟨hlt, houtR⟩
    by_cases hin : InSubtree u v
    · obtain ⟨w, rfl⟩ := hin
      cases w with
      | nil => exact Or.inr (Or.inl (by simp))
      | cons b w' =>
        cases b
        · exact Or.inr (Or.inr ⟨w', by simp⟩)
        · exfalso; exact houtR ⟨w', by simp⟩
    · exact Or.inl ⟨((treeLt_outside_append_iff hin [true]).1).mp hlt, hin⟩
  · rintro (⟨hlt, hout⟩ | heq | ⟨w, rfl⟩)
    · refine ⟨((treeLt_outside_append_iff hout [true]).1).mpr hlt, ?_⟩
      rintro ⟨w, rfl⟩; exact hout ⟨true :: w, by simp⟩
    · rw [heq]
      refine ⟨treeLt_append_true v, ?_⟩
      rintro ⟨w, hw⟩
      have hlen := congrArg List.length hw
      simp at hlen
    · refine ⟨treeLt_trans (by simpa [List.append_assoc] using treeLt_left_subtree v w)
          (treeLt_append_true v), ?_⟩
      rintro ⟨w', hw'⟩
      simp [List.append_assoc] at hw'

/-- Right-child inheritance of outside suffix (dual of `strictlyBeforeOutside_append_false`). -/
theorem strictlyAfterOutside_append_true (u v : List Bool) :
    StrictlyAfterOutside u (v ++ [true]) ↔ StrictlyAfterOutside u v := by
  constructor
  · rintro ⟨hlt, houtR⟩
    by_cases hin : InSubtree u v
    · exfalso
      obtain ⟨w, rfl⟩ := hin
      cases w with
      | nil =>
        simp only [List.append_nil] at hlt
        exact treeLt_irrefl _ (treeLt_trans (treeLt_append_true v) hlt)
      | cons b w' =>
        cases b
        · exact treeLt_irrefl _ (treeLt_trans (treeLt_left_subtree v w') (treeLt_trans (treeLt_append_true v) hlt))
        · exact houtR ⟨w', by simp⟩
    · exact ⟨((treeLt_outside_append_iff hin [true]).2).mp hlt, hin⟩
  · rintro ⟨hlt, hout⟩
    refine ⟨((treeLt_outside_append_iff hout [true]).2).mpr hlt, ?_⟩
    rintro ⟨w, rfl⟩
    exact hout ⟨true :: w, by simp⟩

/-- Left-child update of outside suffix (dual of `strictlyBeforeOutside_append_true`). -/
theorem strictlyAfterOutside_append_false (u v : List Bool) :
    StrictlyAfterOutside u (v ++ [false]) ↔
    StrictlyAfterOutside u v ∨ u = v ∨ InSubtree u (v ++ [true]) := by
  constructor
  · rintro ⟨hlt, houtL⟩
    by_cases hin : InSubtree u v
    · obtain ⟨w, rfl⟩ := hin
      cases w with
      | nil => exact Or.inr (Or.inl (by simp))
      | cons b w' =>
        cases b
        · exfalso; exact houtL ⟨w', by simp⟩
        · exact Or.inr (Or.inr ⟨w', by simp⟩)
    · exact Or.inl ⟨((treeLt_outside_append_iff hin [false]).2).mp hlt, hin⟩
  · rintro (⟨hlt, hout⟩ | heq | ⟨w, rfl⟩)
    · refine ⟨((treeLt_outside_append_iff hout [false]).2).mpr hlt, ?_⟩
      rintro ⟨w, rfl⟩; exact hout ⟨false :: w, by simp⟩
    · rw [heq]
      refine ⟨treeLt_append_false v, ?_⟩
      rintro ⟨w, hw⟩
      have hlen := congrArg List.length hw
      simp at hlen
    · refine ⟨treeLt_trans (treeLt_append_false v)
          (by simpa [List.append_assoc] using treeLt_right_subtree v w), ?_⟩
      rintro ⟨w', hw'⟩
      simp [List.append_assoc] at hw'

/-! ### Part 6: Exact Prefix/Suffix Supremum Propagation -/

theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) (xs : List α) : P xs := by
  have hrev : ∀ ys : List α, P ys.reverse := by
    intro ys
    induction ys with
    | nil => exact hnil
    | cons y ys ih => simpa [List.reverse_cons] using hsnoc ys.reverse y ih
  simpa [List.reverse_reverse] using hrev xs.reverse

section AxisExtrema

variable {X : Type} (O : AxisOrder X)

private theorem axisLe_refl (x : X) : O.le x x := Or.inl rfl

private theorem axisLe_trans {x y z : X} (h1 : O.le x y) (h2 : O.le y z) : O.le x z := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (O.trans h1 h2)

private theorem axisLe_antisymm {x y : X} (h1 : O.le x y) (h2 : O.le y x) : x = y := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · exact False.elim (O.irrefl x (O.trans h1 h2))

/-- `m` is the exact supremum of `{bot} ∪ {val u | P u}` in `(X, O)`. -/
def IsSupWithBot (bot : X) (val : List Bool → X) (P : List Bool → Prop) (m : X) : Prop :=
  O.le bot m ∧
  (∀ u, P u → O.le (val u) m) ∧
  (∀ z, O.le bot z → (∀ u, P u → O.le (val u) z) → O.le m z)

/-- `m` is the exact supremum of `{val u | InSubtree u v}` in `(X, O)`. -/
def IsSubtreeSup (val : List Bool → X) (v : List Bool) (m : X) : Prop :=
  (∀ u, InSubtree u v → O.le (val u) m) ∧
  (∀ z, (∀ u, InSubtree u v → O.le (val u) z) → O.le m z)

/-- Binary maximum relation in a linear order: `m = max(x, y)`. -/
def IsMax2 (x y m : X) : Prop :=
  O.le x m ∧ O.le y m ∧ ∀ z, O.le x z → O.le y z → O.le m z

/-- Ternary maximum relation in a linear order: `m = max(x, y, z)`. -/
def IsMax3 (x y z m : X) : Prop :=
  O.le x m ∧ O.le y m ∧ O.le z m ∧ ∀ w, O.le x w → O.le y w → O.le z w → O.le m w

/-- **Exact Inorder Prefix Supremum Propagation Theorem**:
If `subSup v` is the exact subtree supremum of `val` at every node `v`, and `b : List Bool → X`
satisfies the local top-down recurrence
- `b [] = bot`,
- `b (v ++ [false]) = b v`,
- `b (v ++ [true]) = max(b v, val v, subSup (v ++ [false]))`,
then for every node `v : List Bool`:
1. `b v` is the exact supremum of `{bot} ∪ {val u | StrictlyBeforeOutside u v}`;
2. any `p = max(b v, subSup (v ++ [false]))` is the exact supremum of `{bot} ∪ {val u | treeLt u v}`. -/
theorem prefixSup_exact
    (bot : X) (val subSup b : List Bool → X)
    (hsub : ∀ v, IsSubtreeSup O val v (subSup v))
    (hroot : b [] = bot)
    (hleft : ∀ v, b (v ++ [false]) = b v)
    (hright : ∀ v, IsMax3 O (b v) (val v) (subSup (v ++ [false])) (b (v ++ [true]))) :
    (∀ v, IsSupWithBot O bot val (fun u => StrictlyBeforeOutside u v) (b v)) ∧
    (∀ v p, IsMax2 O (b v) (subSup (v ++ [false])) p →
      IsSupWithBot O bot val (fun u => treeLt u v) p) := by
  have hb_all : ∀ v, IsSupWithBot O bot val (fun u => StrictlyBeforeOutside u v) (b v) := by
    intro v
    refine list_snoc_ind (P := fun v => IsSupWithBot O bot val (fun u => StrictlyBeforeOutside u v) (b v)) ?_ ?_ v
    · rw [hroot]
      exact ⟨axisLe_refl O bot,
        fun u hu => False.elim (strictlyBeforeOutside_nil u hu),
        fun z hz _ => hz⟩
    · intro v bit ih
      cases bit
      · rw [hleft v]
        refine ⟨ih.1, ?_, ?_⟩
        · intro u hu
          exact ih.2.1 u ((strictlyBeforeOutside_append_false u v).mp hu)
        · intro z hz hup
          exact ih.2.2 z hz (fun u hu => hup u ((strictlyBeforeOutside_append_false u v).mpr hu))
      · obtain ⟨h1, h2, h3, hleast⟩ := hright v
        refine ⟨axisLe_trans O ih.1 h1, ?_, ?_⟩
        · intro u hu
          rcases (strictlyBeforeOutside_append_true u v).mp hu with hout | rfl | hinL
          · exact axisLe_trans O (ih.2.1 u hout) h1
          · exact h2
          · exact axisLe_trans O ((hsub (v ++ [false])).1 u hinL) h3
        · intro z hz hup
          have hbv : O.le (b v) z := ih.2.2 z hz (fun u hu =>
            hup u ((strictlyBeforeOutside_append_true u v).mpr (Or.inl hu)))
          have hvalv : O.le (val v) z :=
            hup v ((strictlyBeforeOutside_append_true v v).mpr (Or.inr (Or.inl rfl)))
          have hsubL : O.le (subSup (v ++ [false])) z :=
            (hsub (v ++ [false])).2 z (fun u hu =>
              hup u ((strictlyBeforeOutside_append_true u v).mpr (Or.inr (Or.inr hu))))
          exact hleast z hbv hvalv hsubL
  refine ⟨hb_all, ?_⟩
  intro v p ⟨hp1, hp2, hpleast⟩
  have hbv := hb_all v
  refine ⟨axisLe_trans O hbv.1 hp1, ?_, ?_⟩
  · intro u hu
    rcases (treeLt_iff_outside_or_left u v).mp hu with hout | hinL
    · exact axisLe_trans O (hbv.2.1 u hout) hp1
    · exact axisLe_trans O ((hsub (v ++ [false])).1 u hinL) hp2
  · intro z hz hup
    have h1 : O.le (b v) z := hbv.2.2 z hz (fun u hu =>
      hup u ((treeLt_iff_outside_or_left u v).mpr (Or.inl hu)))
    have h2 : O.le (subSup (v ++ [false])) z := (hsub (v ++ [false])).2 z (fun u hu =>
      hup u ((treeLt_iff_outside_or_left u v).mpr (Or.inr hu)))
    exact hpleast z h1 h2

/-- Symmetric **Exact Inorder Suffix Supremum Propagation Theorem**. -/
theorem suffixSup_exact
    (bot : X) (val subSup s : List Bool → X)
    (hsub : ∀ v, IsSubtreeSup O val v (subSup v))
    (hroot : s [] = bot)
    (hright : ∀ v, s (v ++ [true]) = s v)
    (hleft : ∀ v, IsMax3 O (s v) (val v) (subSup (v ++ [true])) (s (v ++ [false]))) :
    (∀ v, IsSupWithBot O bot val (fun u => StrictlyAfterOutside u v) (s v)) ∧
    (∀ v p, IsMax2 O (s v) (subSup (v ++ [true])) p →
      IsSupWithBot O bot val (fun u => treeLt v u) p) := by
  have hs_all : ∀ v, IsSupWithBot O bot val (fun u => StrictlyAfterOutside u v) (s v) := by
    intro v
    refine list_snoc_ind (P := fun v => IsSupWithBot O bot val (fun u => StrictlyAfterOutside u v) (s v)) ?_ ?_ v
    · rw [hroot]
      exact ⟨axisLe_refl O bot,
        fun u hu => False.elim (strictlyAfterOutside_nil u hu),
        fun z hz _ => hz⟩
    · intro v bit ih
      cases bit
      · obtain ⟨h1, h2, h3, hleast⟩ := hleft v
        refine ⟨axisLe_trans O ih.1 h1, ?_, ?_⟩
        · intro u hu
          rcases (strictlyAfterOutside_append_false u v).mp hu with hout | rfl | hinR
          · exact axisLe_trans O (ih.2.1 u hout) h1
          · exact h2
          · exact axisLe_trans O ((hsub (v ++ [true])).1 u hinR) h3
        · intro z hz hup
          have hsv : O.le (s v) z := ih.2.2 z hz (fun u hu =>
            hup u ((strictlyAfterOutside_append_false u v).mpr (Or.inl hu)))
          have hvalv : O.le (val v) z :=
            hup v ((strictlyAfterOutside_append_false v v).mpr (Or.inr (Or.inl rfl)))
          have hsubR : O.le (subSup (v ++ [true])) z :=
            (hsub (v ++ [true])).2 z (fun u hu =>
              hup u ((strictlyAfterOutside_append_false u v).mpr (Or.inr (Or.inr hu))))
          exact hleast z hsv hvalv hsubR
      · rw [hright v]
        refine ⟨ih.1, ?_, ?_⟩
        · intro u hu
          exact ih.2.1 u ((strictlyAfterOutside_append_true u v).mp hu)
        · intro z hz hup
          exact ih.2.2 z hz (fun u hu => hup u ((strictlyAfterOutside_append_true u v).mpr hu))
  refine ⟨hs_all, ?_⟩
  intro v p ⟨hp1, hp2, hpleast⟩
  have hsv := hs_all v
  refine ⟨axisLe_trans O hsv.1 hp1, ?_, ?_⟩
  · intro u hu
    rcases (treeLt_iff_outside_or_right u v).mp hu with hout | hinR
    · exact axisLe_trans O (hsv.2.1 u hout) hp1
    · exact axisLe_trans O ((hsub (v ++ [true])).1 u hinR) hp2
  · intro z hz hup
    have h1 : O.le (s v) z := hsv.2.2 z hz (fun u hu =>
      hup u ((treeLt_iff_outside_or_right u v).mpr (Or.inl hu)))
    have h2 : O.le (subSup (v ++ [true])) z := (hsub (v ++ [true])).2 z (fun u hu =>
      hup u ((treeLt_iff_outside_or_right u v).mpr (Or.inr hu)))
    exact hpleast z h1 h2

/-! ### Part 7: Büchi Witness for Subtree Extremum Attainment -/

/-- Local attainment pointer at a node: achieved locally, or delegated to the left/right child. -/
inductive AttainDir where
  | here
  | left
  | right
  deriving DecidableEq, Repr

/-- Whether step `b` follows the attainment pointer `d`. -/
def followsDir : AttainDir → Bool → Bool
  | .here, _ => false
  | .left, false => true
  | .left, true => false
  | .right, false => false
  | .right, true => true

/-- Local validity of an attainment flag `att` and pointer `dir` for target values `M` and
masked candidates `(mask, val)`. -/
def LocalAttainValid (val M : List Bool → X) (mask att : List Bool → Bool)
    (dir : List Bool → AttainDir) : Prop :=
  ∀ v : List Bool,
    (att v = true →
      (dir v = .here ∧ mask v = true ∧ val v = M v) ∨
      (dir v = .left ∧ att (v ++ [false]) = true ∧ M (v ++ [false]) = M v) ∨
      (dir v = .right ∧ att (v ++ [true]) = true ∧ M (v ++ [true]) = M v)) ∧
    ((mask v = true ∧ val v = M v) ∨
      (att (v ++ [false]) = true ∧ M (v ++ [false]) = M v) ∨
      (att (v ++ [true]) = true ∧ M (v ++ [true]) = M v) →
      att v = true)

/-- Büchi termination condition for an attainment pointer: every infinite branch infinitely often
does NOT follow `dir` (so every pointer chain is finite). -/
def AttainBuchi (dir : List Bool → AttainDir) : Prop :=
  ∀ (π : Nat → Bool) (k : Nat), ∃ m, k ≤ m ∧ followsDir (dir (branchPrefix π m)) (π m) = false

/-- Chase `dir` from `v₀` for `k` steps, staying at the current node once `.here` is reached. -/
private def chaseNode (dir : List Bool → AttainDir) (v₀ : List Bool) : Nat → List Bool
  | 0 => v₀
  | k + 1 =>
    let u := chaseNode dir v₀ k
    match dir u with
    | .here => u
    | .left => u ++ [false]
    | .right => u ++ [true]

/-- **Soundness of the Büchi Attainment Witness**:
If `(att, dir)` is locally valid and satisfies `AttainBuchi`, then `att v = true` guarantees an
actual candidate node `v ++ w` in the subtree of `v` with `val (v ++ w) = M v`. -/
theorem attainment_buchi_sound (val M : List Bool → X) (mask att : List Bool → Bool)
    (dir : List Bool → AttainDir)
    (hloc : LocalAttainValid val M mask att dir)
    (hbuchi : AttainBuchi dir) :
    ∀ v : List Bool, att v = true → ∃ w : List Bool, mask (v ++ w) = true ∧ val (v ++ w) = M v := by
  intro v₀ hatt₀
  -- If no step along `chaseNode dir v₀` ever hits `.here`, we build an infinite branch that
  -- follows `dir` at every step ≥ `v₀.length`, contradicting `AttainBuchi`!
  by_cases hhit : ∃ k : Nat, dir (chaseNode dir v₀ k) = .here
  · -- Take the least `k` hitting `.here` (actually by induction on `k`, `chaseNode` preserves
    -- `InSubtree _ v₀`, `att = true`, and `M = M v₀` for ALL `k`!).
    have hinv : ∀ k, (∃ w, chaseNode dir v₀ k = v₀ ++ w) ∧
        att (chaseNode dir v₀ k) = true ∧ M (chaseNode dir v₀ k) = M v₀ := by
      intro k
      induction k with
      | zero => exact ⟨⟨[], by simp [chaseNode]⟩, hatt₀, rfl⟩
      | succ k ih =>
        obtain ⟨⟨w, hw⟩, hattk, hMk⟩ := ih
        have hstep := (hloc (chaseNode dir v₀ k)).1 hattk
        rcases hstep with ⟨hd, _, _⟩ | ⟨hd, hattL, hML⟩ | ⟨hd, hattR, hMR⟩
        · simp only [chaseNode, hd]
          exact ⟨⟨w, hw⟩, hattk, hMk⟩
        · simp only [chaseNode, hd]
          exact ⟨⟨w ++ [false], by rw [hw, List.append_assoc]⟩, hattL, hML.trans hMk⟩
        · simp only [chaseNode, hd]
          exact ⟨⟨w ++ [true], by rw [hw, List.append_assoc]⟩, hattR, hMR.trans hMk⟩
    obtain ⟨k, hk⟩ := hhit
    obtain ⟨⟨w, hw⟩, hattk, hMk⟩ := hinv k
    have hstep := (hloc (chaseNode dir v₀ k)).1 hattk
    rcases hstep with ⟨_, hmask, hval⟩ | ⟨hd, _, _⟩ | ⟨hd, _, _⟩
    · refine ⟨w, ?_, ?_⟩
      · rw [← hw]; exact hmask
      · rw [← hw, hval, hMk]
    · rw [hk] at hd; cases hd
    · rw [hk] at hd; cases hd
  · exfalso
    have hnever : ∀ k, dir (chaseNode dir v₀ k) ≠ .here := fun k hk => hhit ⟨k, hk⟩
    let stepBit (k : Nat) : Bool :=
      match dir (chaseNode dir v₀ k) with
      | .left => false
      | .right => true
      | .here => false
    have hchase_step : ∀ k, chaseNode dir v₀ (k + 1) = chaseNode dir v₀ k ++ [stepBit k] := by
      intro k
      dsimp only [chaseNode, stepBit]
      cases hd : dir (chaseNode dir v₀ k)
      · exact False.elim (hnever k hd)
      · rfl
      · rfl
    let π : Nat → Bool := fun i =>
      if hlt : i < v₀.length then v₀[i]'hlt else stepBit (i - v₀.length)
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
    have hpref_chase : ∀ k, branchPrefix π (v₀.length + k) = chaseNode dir v₀ k := by
      intro k
      induction k with
      | zero => simpa [chaseNode] using hpref_v0
      | succ k ih =>
        have heq : v₀.length + (k + 1) = (v₀.length + k) + 1 := by omega
        rw [heq, branchPrefix, ih, hchase_step k]
        have hnot : ¬ (v₀.length + k < v₀.length) := by omega
        have hsub : v₀.length + k - v₀.length = k := by omega
        have hπk : π (v₀.length + k) = stepBit k := by
          dsimp only [π]; simp only [hnot, dite_false, hsub]
        rw [hπk]
    obtain ⟨m, hm, hfalse⟩ := hbuchi π v₀.length
    have hm_eq : m = v₀.length + (m - v₀.length) := by omega
    let k := m - v₀.length
    have hbr : branchPrefix π m = chaseNode dir v₀ k := by
      rw [hm_eq]; exact hpref_chase k
    have hπm : π m = stepBit k := by
      dsimp only [π]
      have hnot : ¬ (m < v₀.length) := by omega
      simp [hnot, k]
    rw [hbr, hπm] at hfalse
    dsimp only [stepBit] at hfalse
    cases hd : dir (chaseNode dir v₀ k)
    · exact hnever k hd
    · rw [hd] at hfalse; cases hfalse
    · rw [hd] at hfalse; cases hfalse

/-- **Converse of Local Attainment Propagation**: when `M` is monotonically bounded along the tree
(`M (v ++ [b]) ≤ M v` and `mask v = true → val v ≤ M v`), any real witness `v ++ w` with
`val (v ++ w) = M v` forces `att v = true` under any `LocalAttainValid` assignment. -/
theorem attainment_local_complete (val M : List Bool → X) (mask att : List Bool → Bool)
    (dir : List Bool → AttainDir)
    (hmono : ∀ v b, O.le (M (v ++ [b])) (M v))
    (hbound : ∀ v, mask v = true → O.le (val v) (M v))
    (hloc : LocalAttainValid val M mask att dir) :
    ∀ v w : List Bool, mask (v ++ w) = true → val (v ++ w) = M v → att v = true := by
  intro v w
  induction w generalizing v with
  | nil =>
    intro hmask hval
    simp only [List.append_nil] at hmask hval
    exact (hloc v).2 (Or.inl ⟨hmask, hval⟩)
  | cons b w ih =>
    intro hmask hval
    have hsub : ∀ u z, O.le (M (u ++ z)) (M u) := by
      intro u z
      induction z generalizing u with
      | nil => simp [axisLe_refl]
      | cons c z ihz =>
        have h1 := ihz (u ++ [c])
        have h2 := hmono u c
        have heq : u ++ [c] ++ z = u ++ c :: z := by simp
        rw [heq] at h1
        exact axisLe_trans O h1 h2
    have hle1 : O.le (M (v ++ [b])) (M v) := hmono v b
    have hle2 : O.le (M v) (M (v ++ [b])) := by
      have h1 : O.le (val (v ++ b :: w)) (M (v ++ b :: w)) := hbound _ hmask
      have h2 : O.le (M (v ++ [b] ++ w)) (M (v ++ [b])) := hsub (v ++ [b]) w
      have heq : v ++ [b] ++ w = v ++ b :: w := by simp
      rw [heq] at h2
      rw [← hval]
      exact axisLe_trans O h1 h2
    have hMeq : M (v ++ [b]) = M v := axisLe_antisymm O hle1 hle2
    have hchild : att (v ++ [b]) = true := by
      apply ih (v ++ [b])
      · simpa [List.append_assoc] using hmask
      · rw [hMeq]; simpa [List.append_assoc] using hval
    cases b
    · exact (hloc v).2 (Or.inr (Or.inl ⟨hchild, hMeq⟩))
    · exact (hloc v).2 (Or.inr (Or.inr ⟨hchild, hMeq⟩))

/-- **Exact Büchi Characterization of Subtree Extremum Attainment**:
for any locally monotone extremum assignment `M` (upper-bounding all masked values),
`att v = true` truly characterizes `∃ w, mask (v ++ w) = true ∧ val (v ++ w) = M v` whenever
`(att, dir)` is locally valid and satisfies the Büchi non-chasing condition `AttainBuchi`. -/
theorem attainment_buchi_iff (val M : List Bool → X) (mask att : List Bool → Bool)
    (dir : List Bool → AttainDir)
    (hmono : ∀ v b, O.le (M (v ++ [b])) (M v))
    (hbound : ∀ v, mask v = true → O.le (val v) (M v))
    (hloc : LocalAttainValid val M mask att dir)
    (hbuchi : AttainBuchi dir) :
    ∀ v : List Bool, att v = true ↔ ∃ w : List Bool, mask (v ++ w) = true ∧ val (v ++ w) = M v := by
  intro v
  exact ⟨attainment_buchi_sound val M mask att dir hloc hbuchi v,
    fun ⟨w, hmask, hval⟩ => attainment_local_complete O val M mask att dir hmono hbound hloc v w hmask hval⟩

private theorem find_range_spec (k : Nat) (p : Nat → Bool) {d : Nat} (hdk : d < k) (hpd : p d = true) :
    ∃ m, (List.range k).find? p = some m ∧ p m = true ∧ ∀ j, j < m → p j = false := by
  have hmem_of_find : ∀ (xs : List Nat) (a : Nat), xs.find? p = some a → a ∈ xs := by
    intro xs a; induction xs with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro h; simp only [List.find?_cons] at h
      cases hx : p x <;> simp only [hx] at h
      · exact List.mem_cons_of_mem _ (ih h)
      · cases h; exact List.mem_cons_self ..
  have hbefore : ∀ (xs : List Nat) (a : Nat), xs.find? p = some a →
      ∀ i (hi : i < xs.length), (∀ j (hj : j < i), xs[j]'(Nat.lt_trans hj hi) ≠ a) →
        xs[i] ≠ a → p xs[i] = false := by
    intro xs a; induction xs with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro h i hi hprev hne; simp only [List.find?_cons] at h
      cases hx : p x <;> simp only [hx] at h
      · cases i with
        | zero => exact hx
        | succ m =>
          have hm : m < xs.length := by simp at hi; omega
          exact ih h m hm (fun j hj heq => hprev (j + 1) (Nat.succ_lt_succ hj) heq) hne
      · cases h
        cases i with
        | zero => exact False.elim (hne rfl)
        | succ m => exact False.elim (hprev 0 (Nat.succ_pos m) rfl)
  cases hf : (List.range k).find? p with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf d (List.mem_range.mpr hdk)
    simp [hpd] at this
  | some m =>
    refine ⟨m, rfl, List.find?_some hf, ?_⟩
    intro j hjm
    have hmk : m < k := List.mem_range.mp (hmem_of_find _ _ hf)
    have hjl : j < (List.range k).length := by simp; omega
    have := hbefore (List.range k) m hf j hjl
      (fun u hu heq => by simp [List.getElem_range] at heq; omega)
      (by simp [List.getElem_range]; omega)
    simpa [List.getElem_range] using this

private noncomputable def natMinOf (P : Nat → Prop) (h : ∃ d, P d) : Nat :=
  letI : DecidablePred P := fun n => Classical.propDecidable (P n)
  let d₀ := Classical.choose h
  match (List.range (d₀ + 1)).find? (fun d => decide (P d)) with
  | some m => m
  | none => d₀

private theorem natMinOf_spec (P : Nat → Prop) (h : ∃ d, P d) :
    P (natMinOf P h) ∧ ∀ d, P d → natMinOf P h ≤ d := by
  letI : DecidablePred P := fun n => Classical.propDecidable (P n)
  let d₀ := Classical.choose h
  have hd₀ : P d₀ := Classical.choose_spec h
  obtain ⟨m, hf, hpm, hmin⟩ := find_range_spec (d₀ + 1) (fun d => decide (P d))
    (Nat.lt_succ_self d₀) (decide_eq_true hd₀)
  have hval : natMinOf P h = m := by
    dsimp only [natMinOf]; rw [hf]
  rw [hval]
  refine ⟨of_decide_eq_true hpm, ?_⟩
  intro d hd
  exact Classical.byContradiction fun hlt => by
    have hdm : d < m := by omega
    have hf' := hmin d hdm
    rw [decide_eq_true hd] at hf'; cases hf'

/-- **Existence of Shortest-Witness Büchi Pointer**:
given any locally monotone extremum assignment `M`, there exists a `(att, dir)` pair
satisfying BOTH `LocalAttainValid` AND `AttainBuchi` (obtained by routing each node toward a
shortest witness in its subtree). -/
theorem exists_attainment_buchi (val M : List Bool → X) (mask : List Bool → Bool)
    (hmono : ∀ v b, O.le (M (v ++ [b])) (M v))
    (hbound : ∀ v, mask v = true → O.le (val v) (M v)) :
    ∃ (att : List Bool → Bool) (dir : List Bool → AttainDir),
      LocalAttainValid val M mask att dir ∧ AttainBuchi dir ∧
      (∀ v, att v = true ↔ ∃ w : List Bool, mask (v ++ w) = true ∧ val (v ++ w) = M v) := by
  classical
  let HasWit (v : List Bool) (d : Nat) : Prop :=
    ∃ w : List Bool, w.length = d ∧ mask (v ++ w) = true ∧ val (v ++ w) = M v
  let att : List Bool → Bool := fun v => decide (∃ d, HasWit v d)
  let minDepth (v : List Bool) (h : ∃ d, HasWit v d) : Nat := natMinOf (HasWit v) h
  let dir : List Bool → AttainDir := fun v =>
    if h : ∃ d, HasWit v d then
      match minDepth v h with
      | 0 => .here
      | d + 1 =>
        if decide (M (v ++ [false]) = M v ∧ HasWit (v ++ [false]) d) then .left else .right
    else .here
  -- Helper: any witness `b :: w` at `v` preserves `M (v ++ [b]) = M v`.
  have hM_step : ∀ v b w, mask (v ++ b :: w) = true → val (v ++ b :: w) = M v →
      M (v ++ [b]) = M v := by
    intro v b w hmask hval
    have hsub : ∀ u z, O.le (M (u ++ z)) (M u) := by
      intro u z
      induction z generalizing u with
      | nil => simp [axisLe_refl]
      | cons c z ihz =>
        have h1 := ihz (u ++ [c])
        have h2 := hmono u c
        have heq : u ++ [c] ++ z = u ++ c :: z := by simp
        rw [heq] at h1
        exact axisLe_trans O h1 h2
    have h1 := hmono v b
    have h2 : O.le (M v) (M (v ++ [b])) := by
      have ha : O.le (val (v ++ b :: w)) (M (v ++ b :: w)) := hbound _ hmask
      have hb : O.le (M (v ++ [b] ++ w)) (M (v ++ [b])) := hsub (v ++ [b]) w
      have heq : v ++ [b] ++ w = v ++ b :: w := by simp
      rw [heq] at hb; rw [← hval]
      exact axisLe_trans O ha hb
    exact axisLe_antisymm O h1 h2
  have hstep_dec : ∀ v (h : ∃ d, HasWit v d),
      (dir v = .here ∧ mask v = true ∧ val v = M v) ∨
      (dir v = .left ∧ M (v ++ [false]) = M v ∧
        ∃ hL : ∃ d, HasWit (v ++ [false]) d, minDepth (v ++ [false]) hL < minDepth v h) ∨
      (dir v = .right ∧ M (v ++ [true]) = M v ∧
        ∃ hR : ∃ d, HasWit (v ++ [true]) d, minDepth (v ++ [true]) hR < minDepth v h) := by
    intro v h
    have hspec : HasWit v (minDepth v h) := (natMinOf_spec (HasWit v) h).1
    obtain ⟨w, hwlen, hmask, hval⟩ := hspec
    cases hmd : minDepth v h with
    | zero =>
      rw [hmd] at hwlen
      cases w with
      | nil =>
        simp only [List.append_nil] at hmask hval
        left
        refine ⟨?_, hmask, hval⟩
        dsimp only [dir]; simp [h, hmd]
      | cons _ _ => simp at hwlen
    | succ d =>
      by_cases hL : M (v ++ [false]) = M v ∧ HasWit (v ++ [false]) d
      · right; left
        have hd_eq : dir v = .left := by
          dsimp only [dir]; simp [h, hmd, hL]
        have hexL : ∃ d', HasWit (v ++ [false]) d' := ⟨d, hL.2⟩
        have hlt : minDepth (v ++ [false]) hexL < d + 1 := by
          have hle : minDepth (v ++ [false]) hexL ≤ d := (natMinOf_spec (HasWit (v ++ [false])) hexL).2 d hL.2
          omega
        exact ⟨hd_eq, hL.1, hexL, hlt⟩
      · right; right
        have hd_eq : dir v = .right := by
          dsimp only [dir]; simp [h, hmd, hL]
        rw [hmd] at hwlen
        cases w with
        | nil => simp at hwlen
        | cons b w' =>
          have hlen' : w'.length = d := by simp at hwlen; exact hwlen
          have hMb : M (v ++ [b]) = M v := hM_step v b w' hmask hval
          have hwit_b : HasWit (v ++ [b]) d :=
            ⟨w', hlen', by simpa [List.append_assoc] using hmask,
              by rw [hMb]; simpa [List.append_assoc] using hval⟩
          cases b
          · exact False.elim (hL ⟨hMb, hwit_b⟩)
          · have hexR : ∃ d', HasWit (v ++ [true]) d' := ⟨d, hwit_b⟩
            have hlt : minDepth (v ++ [true]) hexR < d + 1 := by
              have hle : minDepth (v ++ [true]) hexR ≤ d := (natMinOf_spec (HasWit (v ++ [true])) hexR).2 d hwit_b
              omega
            exact ⟨hd_eq, hMb, hexR, hlt⟩
  have hloc : LocalAttainValid val M mask att dir := by
    intro v
    constructor
    · intro hattv
      have h : ∃ d, HasWit v d := of_decide_eq_true hattv
      rcases hstep_dec v h with ⟨hd, hm, hv⟩ | ⟨hd, hM, hL, _⟩ | ⟨hd, hM, hR, _⟩
      · exact Or.inl ⟨hd, hm, hv⟩
      · exact Or.inr (Or.inl ⟨hd, decide_eq_true hL, hM⟩)
      · exact Or.inr (Or.inr ⟨hd, decide_eq_true hR, hM⟩)
    · rintro (⟨hmask, hval⟩ | ⟨hattL, hML⟩ | ⟨hattR, hMR⟩)
      · exact decide_eq_true ⟨0, [], rfl, by simpa using hmask, by simpa using hval⟩
      · obtain ⟨d, w, hlen, hmask, hval⟩ := of_decide_eq_true hattL
        exact decide_eq_true ⟨d + 1, false :: w, by simp [hlen],
          by simpa [List.append_assoc] using hmask,
          by rw [← hML]; simpa [List.append_assoc] using hval⟩
      · obtain ⟨d, w, hlen, hmask, hval⟩ := of_decide_eq_true hattR
        exact decide_eq_true ⟨d + 1, true :: w, by simp [hlen],
          by simpa [List.append_assoc] using hmask,
          by rw [← hMR]; simpa [List.append_assoc] using hval⟩
  have hbuchi : AttainBuchi dir := by
    intro π k
    -- Strong induction on `minDepth` (if `att = false`, `dir = .here` immediately stops!).
    by_cases hk : ∃ d, HasWit (branchPrefix π k) d
    · have hstop : ∀ (r : Nat) (m : Nat) (hm : ∃ d, HasWit (branchPrefix π m) d),
          minDepth (branchPrefix π m) hm ≤ r →
          ∃ t, m ≤ t ∧ followsDir (dir (branchPrefix π t)) (π t) = false := by
        intro r
        induction r with
        | zero =>
          intro m hm hle
          rcases hstep_dec (branchPrefix π m) hm with ⟨hd, _, _⟩ | ⟨_, _, _, hlt⟩ | ⟨_, _, _, hlt⟩
          · exact ⟨m, Nat.le_refl m, by rw [hd]; rfl⟩
          · omega
          · omega
        | succ r ih =>
          intro m hm hle
          cases hfol : followsDir (dir (branchPrefix π m)) (π m)
          · exact ⟨m, Nat.le_refl m, hfol⟩
          · rcases hstep_dec (branchPrefix π m) hm with ⟨hd, _, _⟩ | ⟨hd, _, hL, hlt⟩ | ⟨hd, _, hR, hlt⟩
            · rw [hd] at hfol; cases hfol
            · cases hπ : π m
              · have hm1 : ∃ d, HasWit (branchPrefix π (m + 1)) d := by
                  simpa [branchPrefix, hπ] using hL
                have hle1 : minDepth (branchPrefix π (m + 1)) hm1 ≤ r := by
                  have heq : minDepth (branchPrefix π (m + 1)) hm1 =
                      minDepth (branchPrefix π m ++ [false]) hL := by
                    simp [minDepth, branchPrefix, hπ]
                  omega
                obtain ⟨t, hmt, ht⟩ := ih (m + 1) hm1 hle1
                exact ⟨t, by omega, ht⟩
              · rw [hd, hπ] at hfol; cases hfol
            · cases hπ : π m
              · rw [hd, hπ] at hfol; cases hfol
              · have hm1 : ∃ d, HasWit (branchPrefix π (m + 1)) d := by
                  simpa [branchPrefix, hπ] using hR
                have hle1 : minDepth (branchPrefix π (m + 1)) hm1 ≤ r := by
                  have heq : minDepth (branchPrefix π (m + 1)) hm1 =
                      minDepth (branchPrefix π m ++ [true]) hR := by
                    simp [minDepth, branchPrefix, hπ]
                  omega
                obtain ⟨t, hmt, ht⟩ := ih (m + 1) hm1 hle1
                exact ⟨t, by omega, ht⟩
      exact hstop (minDepth (branchPrefix π k) hk) k hk (Nat.le_refl _)
    · refine ⟨k, Nat.le_refl k, ?_⟩
      have hd : dir (branchPrefix π k) = .here := by dsimp only [dir]; simp [hk]
      rw [hd]; rfl
  refine ⟨att, dir, hloc, hbuchi, ?_⟩
  intro v
  dsimp only [att]
  rw [decide_eq_true_iff]
  exact ⟨fun ⟨_, w, _, hm, hv⟩ => ⟨w, hm, hv⟩, fun ⟨w, hm, hv⟩ => ⟨w.length, w, rfl, hm, hv⟩⟩

/-! ### Part 8: Strict-Inorder Density Criterion -/

/-- **Strict-Inorder Density Criterion**:
If `a : List Bool → X` is strictly increasing along `treeLt`, then a marked subset `S` of tree
nodes is dense in `(List Bool, treeLt)` if and only if for every `u` with `S u = true`, the strict
inorder suffix `{ v | treeLt u v ∧ S v = true }` has no minimum element under `a`. -/
theorem dense_subset_iff_no_suffix_min (a : List Bool → X) (S : List Bool → Bool)
    (ha_strict : ∀ u v, treeLt u v → O.lt (a u) (a v)) :
    (∀ u v, S u = true → S v = true → treeLt u v →
      ∃ w, S w = true ∧ treeLt u w ∧ treeLt w v) ↔
    (∀ u, S u = true →
      ¬ ∃ v, S v = true ∧ treeLt u v ∧ ∀ w, S w = true → treeLt u w → O.le (a v) (a w)) := by
  constructor
  · intro hdense u hu ⟨v, hv, huv, hmin⟩
    obtain ⟨w, hw, huw, hwv⟩ := hdense u v hu hv huv
    have hlt : O.lt (a w) (a v) := ha_strict w v hwv
    have hle : O.le (a v) (a w) := hmin w hw huw
    rcases hle with heq | hgt
    · rw [heq] at hlt; exact O.irrefl _ hlt
    · exact O.irrefl _ (O.trans hlt hgt)
  · intro hnomin u v hu hv huv
    have hnot : ¬ ∀ w, S w = true → treeLt u w → O.le (a v) (a w) :=
      fun hmin => hnomin u hu ⟨v, hv, huv, hmin⟩
    have hex : ∃ w, S w = true ∧ treeLt u w ∧ ¬ O.le (a v) (a w) := by
      exact Classical.byContradiction fun hno =>
        hnot fun w hw huw => Classical.byContradiction fun hle => hno ⟨w, hw, huw, hle⟩
    obtain ⟨w, hw, huw, hnle⟩ := hex
    refine ⟨w, hw, huw, ?_⟩
    rcases treeLt_total w v with rfl | hlt | hgt
    · exact False.elim (hnle (axisLe_refl O _))
    · exact hlt
    · exact False.elim (hnle (Or.inr (ha_strict v w hgt)))

end AxisExtrema

end FO2PO.TreeRegisters
