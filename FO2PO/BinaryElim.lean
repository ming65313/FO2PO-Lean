import FO2PO.ScottNormalForm
import FO2PO.Sparse
import FO2PO.Fibers
import FO2PO.ModelPrep
import FO2PO.Decision

import FO2PO.FiniteIndex

namespace FO2PO.BinaryElim

open FO2PO.Scott FO2PO.NormalForm

/-! ### 1. Occurring two-variable tuple patterns and bit-encoded types -/

/-- A tuple pattern of a relation symbol over the two variables `{x, y}`:
`argY[i] = false` means variable `x`, `argY[i] = true` means variable `y`. -/
structure Pattern (σ : Signature) where
  rel : Fin σ.length
  argY : List Bool
  deriving DecidableEq, Repr

namespace Pattern

def ofArgs {σ : Signature} (r : Fin σ.length) (args : Fin (σ.get r) → Var) : Pattern σ :=
  ⟨r, (List.finRange (σ.get r)).map (fun i => args i == .y)⟩

def flip {σ : Signature} (p : Pattern σ) : Pattern σ :=
  ⟨p.rel, p.argY.map (!·)⟩

theorem flip_flip {σ : Signature} (p : Pattern σ) : p.flip.flip = p := by
  cases p with | mk r xs =>
  simp only [flip, List.map_map]
  congr 1
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [ih]

def isMixed {σ : Signature} (p : Pattern σ) : Bool :=
  p.argY.contains false && p.argY.contains true

theorem isMixed_flip {σ : Signature} (p : Pattern σ) : p.flip.isMixed = p.isMixed := by
  cases p with | mk r xs =>
  simp only [flip, isMixed]
  have h1 : (xs.map (!·)).contains false = xs.contains true := by simp
  have h2 : (xs.map (!·)).contains true = xs.contains false := by simp
  rw [h1, h2, Bool.and_comm]

end Pattern

def collectPatsQF {σ : Signature} : QFFormula σ → List (Pattern σ)
  | .falsum | .eq .. | .lt .. => []
  | .rel r args =>
      let p := Pattern.ofArgs r args
      if p.isMixed then [p, p.flip] else []
  | .neg p => collectPatsQF p
  | .and p q => collectPatsQF p ++ collectPatsQF q

def dedup [DecidableEq α] : List α → List α
  | [] => []
  | a :: xs => if a ∈ xs then dedup xs else a :: dedup xs

theorem mem_dedup [DecidableEq α] {a : α} {xs : List α} : a ∈ dedup xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons b xs ih =>
    simp only [dedup]
    split
    · rename_i hmem
      rw [ih]
      exact ⟨List.mem_cons_of_mem _, fun h => by
        rcases List.mem_cons.mp h with rfl | h'
        · exact hmem
        · exact h'⟩
    · simp [ih]

theorem nodup_dedup [DecidableEq α] (xs : List α) : (dedup xs).Nodup := by
  induction xs with
  | nil => simp [dedup]
  | cons b xs ih =>
    simp only [dedup]
    split
    · exact ih
    · rename_i hn
      exact List.nodup_cons.mpr ⟨fun h => hn (mem_dedup.mp h), ih⟩

theorem length_dedup_le [DecidableEq α] (xs : List α) : (dedup xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dedup]
  | cons b xs ih =>
    simp only [dedup]
    split
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

def collectPats (S : ScottForm) : List (Pattern S.sig) :=
  dedup (collectPatsQF S.univ ++ S.obligations.flatMap collectPatsQF)

theorem collectPats_nodup (S : ScottForm) : (collectPats S).Nodup :=
  nodup_dedup _

private theorem collectPatsQF_flip_closed {σ : Signature} (q : QFFormula σ) :
    ∀ p ∈ collectPatsQF q, p.flip ∈ collectPatsQF q := by
  induction q with
  | falsum | eq | lt => simp [collectPatsQF]
  | rel r args =>
    intro p hp
    simp only [collectPatsQF] at hp ⊢
    split at hp
    · rename_i hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp [hm]
      · simp [hm, Pattern.flip_flip]
    · simp at hp
  | neg p ih => exact ih
  | and p q ip iq =>
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact List.mem_append_left _ (ip x h1)
    · exact List.mem_append_right _ (iq x h2)

theorem collectPats_flip_closed (S : ScottForm) {p : Pattern S.sig}
    (h : p ∈ collectPats S) : p.flip ∈ collectPats S := by
  rw [collectPats, mem_dedup] at h ⊢
  rcases List.mem_append.mp h with h1 | h2
  · exact List.mem_append_left _ (collectPatsQF_flip_closed S.univ p h1)
  · obtain ⟨β, hβ, hp⟩ := List.mem_flatMap.mp h2
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨β, hβ, collectPatsQF_flip_closed β p hp⟩)

/-! ### 2. Bitvector encoding of 1-types and 2-types -/

/-- Pack a Boolean function `Fin k → Bool` into `Fin (2 ^ k)`. -/
def packBits : (k : Nat) → (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, f =>
      let rest := packBits k (fun i => f i.castSucc)
      ⟨rest.val + if f (Fin.last k) then 2 ^ k else 0, by
        have hr := rest.isLt
        rw [Nat.pow_succ]
        cases f (Fin.last k) <;> simp <;> omega⟩

theorem testBit_packBits {k : Nat} (f : Fin k → Bool) (i : Fin k) :
    (packBits k f).val.testBit i.val = f i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    dsimp only [packBits]
    have hr := (packBits k (fun j => f j.castSucc)).isLt
    let r : Nat := (packBits k (fun j => f j.castSucc)).val
    have hbit : ∀ n : Nat, (1 &&& n != 0) = (n % 2 == 1) := by
      intro n
      rw [Nat.and_comm, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    by_cases hlast : i.val = k
    · have hi : i = Fin.last k := Fin.ext hlast
      subst hi
      cases hb : f (Fin.last k)
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        exact Nat.testBit_lt_two_pow hr
      · simp only [ite_true]
        change (r + 2 ^ k).testBit k = true
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hbit]
        have hdiv : (r + 2 ^ k) / 2 ^ k = 1 := by
          rw [Nat.add_div_right _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hr]
        rw [hdiv]; rfl
    · have hlt : i.val < k := by omega
      let j : Fin k := ⟨i.val, hlt⟩
      have hj : j.castSucc = i := Fin.ext rfl
      cases hb : f (Fin.last k)
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        simpa only [hj] using ih (fun m => f m.castSucc) j
      · simp only [ite_true]
        change (r + 2 ^ k).testBit i.val = f i
        have hdiv : (r + 2 ^ k) / 2 ^ i.val = r / 2 ^ i.val + 2 ^ (k - i.val) := by
          have hk : 2 ^ k = 2 ^ (k - i.val) * 2 ^ i.val := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
          rw [hk, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        have heven : 2 ^ (k - i.val) % 2 = 0 := by
          match hsub : k - i.val with
          | 0 => omega
          | m + 1 => rw [Nat.pow_succ]; omega
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hbit]
        have hmod : (r / 2 ^ i.val + 2 ^ (k - i.val)) % 2 = (r / 2 ^ i.val) % 2 := by omega
        rw [hmod, ← hbit, ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
        simpa only [hj] using ih (fun m => f m.castSucc) j

theorem fin_eq_of_testBit {k : Nat} {a b : Fin (2 ^ k)}
    (h : ∀ i : Fin k, a.val.testBit i.val = b.val.testBit i.val) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < k
  · exact h ⟨n, hn⟩
  · have hle : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt hle),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt hle)]

/-- Lookup the truth value of a pattern `p` in a bit-encoded 2-type `τ`. -/
def binBit {σ : Signature} (pats : List (Pattern σ)) (τ : Fin (2 ^ pats.length))
    (p : Pattern σ) : Bool :=
  match pats.findIdx? (· == p) with
  | some i => τ.val.testBit i
  | none => false

private theorem findIdx?_getElem_of_nodup [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (i : Fin xs.length) : xs.findIdx? (· == xs[i.val]'i.isLt) = some i.val := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | mk n hn =>
      cases n with
      | zero => simp [List.findIdx?_cons]
      | succ m =>
        have hm : m < xs.length := by simp at hn; omega
        have hne : (a == xs[m]'hm) = false := by
          cases h : (a == xs[m]'hm)
          · rfl
          · exact False.elim (hna ((beq_iff_eq ..).mp h ▸ List.getElem_mem hm))
        simp only [List.getElem_cons_succ, List.findIdx?_cons, hne, Bool.false_eq_true, ite_false]
        rw [ih hnd' ⟨m, hm⟩]
        rfl

theorem binBit_getElem {σ : Signature} {pats : List (Pattern σ)} (hnd : pats.Nodup)
    (τ : Fin (2 ^ pats.length)) (i : Fin pats.length) :
    binBit pats τ pats[i.val] = τ.val.testBit i.val := by
  unfold binBit
  rw [findIdx?_getElem_of_nodup hnd i]

/-- Flip a bit-encoded 2-type by swapping `x` and `y` in every pattern. -/
def flipBin {σ : Signature} (pats : List (Pattern σ)) (τ : Fin (2 ^ pats.length)) :
    Fin (2 ^ pats.length) :=
  packBits pats.length (fun i => binBit pats τ pats[i.val].flip)

theorem binBit_flipBin {σ : Signature} {pats : List (Pattern σ)} (hnd : pats.Nodup)
    (τ : Fin (2 ^ pats.length))
    {p : Pattern σ} (hp : p ∈ pats) :
    binBit pats (flipBin pats τ) p = binBit pats τ p.flip := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [binBit_getElem hnd (flipBin pats τ) ⟨i, hi⟩]
  unfold flipBin
  exact testBit_packBits _ ⟨i, hi⟩

theorem flipBin_flipBin {σ : Signature} {pats : List (Pattern σ)} (hnd : pats.Nodup)
    (hclosed : ∀ p ∈ pats, p.flip ∈ pats) (τ : Fin (2 ^ pats.length)) :
    flipBin pats (flipBin pats τ) = τ := by
  apply fin_eq_of_testBit
  intro i
  rw [← binBit_getElem hnd (flipBin pats (flipBin pats τ)) i,
      binBit_flipBin hnd _ (List.getElem_mem i.isLt),
      binBit_flipBin hnd _ (hclosed _ (List.getElem_mem i.isLt)),
      Pattern.flip_flip, binBit_getElem hnd τ i]

/-! ### 3. Order directions and Boolean evaluation of `QFFormula` on types -/

inductive Dir where
  | lt | gt | incomp
  deriving DecidableEq, Repr

namespace Dir

def flip : Dir → Dir
  | .lt => .gt
  | .gt => .lt
  | .incomp => .incomp

@[simp] theorem flip_flip (d : Dir) : d.flip.flip = d := by
  cases d <;> rfl

def all : List Dir := [.lt, .gt, .incomp]

theorem mem_all (d : Dir) : d ∈ all := by
  cases d <;> simp [all]

end Dir

/-- Evaluate a quantifier-free formula on the diagonal `(a, a)` of 1-type `u`. -/
def evalDiag {σ : Signature} (u : Fin (2 ^ σ.length)) : QFFormula σ → Bool
  | .falsum => false
  | .eq _ _ => true
  | .lt _ _ => false
  | .rel r _ => u.val.testBit r.val
  | .neg p => !evalDiag u p
  | .and p q => evalDiag u p && evalDiag u q

/-- Evaluate a quantifier-free formula on a distinct pair `(a, b)` with
1-types `u, v`, order direction `dir`, and 2-type `τ`. -/
def evalPair {σ : Signature} (pats : List (Pattern σ))
    (u v : Fin (2 ^ σ.length)) (dir : Dir) (τ : Fin (2 ^ pats.length)) : QFFormula σ → Bool
  | .falsum => false
  | .eq a b => a == b
  | .lt a b =>
      match a, b with
      | .x, .y => dir == .lt
      | .y, .x => dir == .gt
      | _, _ => false
  | .rel r args =>
      let p := Pattern.ofArgs r args
      if !p.argY.contains true then u.val.testBit r.val
      else if !p.argY.contains false then v.val.testBit r.val
      else binBit pats τ p
  | .neg p => !evalPair pats u v dir τ p
  | .and p q => evalPair pats u v dir τ p && evalPair pats u v dir τ q

/-- Zero-ary predicates must agree across all elements of a model. -/
def zeroAgree {σ : Signature} (u v : Fin (2 ^ σ.length)) : Bool :=
  (List.finRange σ.length).all fun r =>
    σ.get r != 0 || (u.val.testBit r.val == v.val.testBit r.val)

theorem zeroAgree_refl {σ : Signature} (u : Fin (2 ^ σ.length)) : zeroAgree u u = true := by
  simp [zeroAgree]

theorem zeroAgree_symm {σ : Signature} (u v : Fin (2 ^ σ.length)) :
    zeroAgree u v = zeroAgree v u := by
  simp only [zeroAgree]
  congr 1; funext r
  cases σ.get r == 0 <;> cases u.val.testBit r.val <;> cases v.val.testBit r.val <;> rfl

def validDiag (S : ScottForm) (u : Fin (2 ^ S.sig.length)) : Bool :=
  evalDiag u S.univ

def validPair (S : ScottForm) (pats : List (Pattern S.sig))
    (u v : Fin (2 ^ S.sig.length)) (dir : Dir) (τ : Fin (2 ^ pats.length)) : Bool :=
  zeroAgree u v &&
  evalPair pats u v dir τ S.univ &&
  evalPair pats v u dir.flip (flipBin pats τ) S.univ

theorem validPair_flip (S : ScottForm) {pats : List (Pattern S.sig)}
    (hnd : pats.Nodup) (hclosed : ∀ p ∈ pats, p.flip ∈ pats)
    (u v : Fin (2 ^ S.sig.length)) (dir : Dir) (τ : Fin (2 ^ pats.length)) :
    validPair S pats v u dir.flip (flipBin pats τ) = validPair S pats u v dir τ := by
  unfold validPair
  rw [zeroAgree_symm, Dir.flip_flip, flipBin_flipBin hnd hclosed]
  cases zeroAgree u v <;> cases evalPair pats u v dir τ S.univ <;>
    cases evalPair pats v u dir.flip (flipBin pats τ) S.univ <;> rfl

/-! ### 4. Sparse labels and branch parameters -/

inductive UStatus where
  | empty | king | ordinary
  deriving DecidableEq, Repr

def UStatus.all : List UStatus := [.empty, .king, .ordinary]

inductive KingTarget (U : Nat) where
  | self
  | king (r : Fin U)
  | ord (dir : Dir)
  deriving DecidableEq, Repr

def KingTarget.all (U : Nat) : List (KingTarget U) :=
  .self :: ((List.finRange U).map .king ++ Dir.all.map .ord)

inductive OrdTarget (U : Nat) where
  | self
  | king (r : Fin U) (dir : Dir)
  | ord (dir : Dir)
  deriving DecidableEq, Repr

def OrdTarget.all (U : Nat) : List (OrdTarget U) :=
  .self :: ((List.finRange U).flatMap (fun r => Dir.all.map (.king r)) ++ Dir.all.map .ord)

theorem KingTarget.mem_all {U : Nat} (t : KingTarget U) : t ∈ KingTarget.all U := by
  cases t with
  | self => simp [all]
  | king r => simp [all]
  | ord d => simp [all, Dir.mem_all d]

theorem OrdTarget.mem_all {U : Nat} (t : OrdTarget U) : t ∈ OrdTarget.all U := by
  cases t with
  | self => simp [all]
  | king r d => simp [all, Dir.mem_all d]
  | ord d => simp [all, Dir.mem_all d]

/-- Branch guess over original 1-types `Fin U`, obligations `Fin d`, and
occurring patterns `pats`. -/
structure BranchSpec (S : ScottForm) where
  status : Fin (2 ^ S.sig.length) → UStatus
  kingDir : Fin (2 ^ S.sig.length) → Fin (2 ^ S.sig.length) → Dir
  kingBin : Fin (2 ^ S.sig.length) → Fin (2 ^ S.sig.length) → Fin (2 ^ (collectPats S).length)
  kingObl : Fin (2 ^ S.sig.length) → Fin S.obligations.length → KingTarget (2 ^ S.sig.length)

def orientedKingDir {S : ScottForm} (B : BranchSpec S)
    (r₁ r₂ : Fin (2 ^ S.sig.length)) : Dir :=
  if r₁.val < r₂.val then B.kingDir r₁ r₂ else (B.kingDir r₂ r₁).flip

def orientedKingBin {S : ScottForm} (B : BranchSpec S)
    (r₁ r₂ : Fin (2 ^ S.sig.length)) : Fin (2 ^ (collectPats S).length) :=
  if r₁.val < r₂.val then B.kingBin r₁ r₂ else flipBin (collectPats S) (B.kingBin r₂ r₁)

theorem orientedKingDir_flip {S : ScottForm} (B : BranchSpec S)
    {r₁ r₂ : Fin (2 ^ S.sig.length)} (hne : r₁ ≠ r₂) :
    orientedKingDir B r₂ r₁ = (orientedKingDir B r₁ r₂).flip := by
  unfold orientedKingDir
  by_cases hlt : r₁.val < r₂.val
  · have hngt : ¬ r₂.val < r₁.val := by omega
    simp [hlt, hngt]
  · have hgt : r₂.val < r₁.val := by
      have : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
      omega
    simp [hlt, hgt]

theorem orientedKingBin_flip {S : ScottForm} (B : BranchSpec S)
    {r₁ r₂ : Fin (2 ^ S.sig.length)} (hne : r₁ ≠ r₂) :
    orientedKingBin B r₂ r₁ = flipBin (collectPats S) (orientedKingBin B r₁ r₂) := by
  unfold orientedKingBin
  by_cases hlt : r₁.val < r₂.val
  · have hngt : ¬ r₂.val < r₁.val := by omega
    simp [hlt, hngt]
  · have hgt : r₂.val < r₁.val := by
      have : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
      omega
    simp [hlt, hgt, flipBin_flipBin (collectPats_nodup S) (fun _ => collectPats_flip_closed S)]

/-- Sparse label for the B1–B10 normal form: either a singleton king type, or
an ordinary point carrying its original 1-type, 3-phase, obligation slot,
outbound choices for all `d` obligations, and at most one inbound king tag. -/
inductive Label (U d : Nat) where
  | king (r : Fin U)
  | ord (u : Fin U) (phase : Fin 3) (slot : Fin (d + 1))
        (out : List (OrdTarget U))
        (inbound : Option (Fin U × Fin d × Dir))
  deriving DecidableEq, Repr

def Label.orig {U d : Nat} : Label U d → Fin U
  | .king r => r
  | .ord u _ _ _ _ => u

def Label.isKing {U d : Nat} : Label U d → Bool
  | .king _ => true
  | .ord .. => false

def enumLists : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n + 1, xs => xs.flatMap fun a => (enumLists n xs).map (a :: ·)

theorem mem_enumLists {α : Type} {n : Nat} {xs : List α} {ys : List α} :
    ys ∈ enumLists n xs ↔ ys.length = n ∧ ∀ a ∈ ys, a ∈ xs := by
  induction n generalizing ys with
  | zero =>
    cases ys with
    | nil => simp [enumLists]
    | cons a ys => simp [enumLists]
  | succ n ih =>
    cases ys with
    | nil => simp [enumLists]
    | cons a ys =>
      simp only [enumLists, List.mem_flatMap, List.mem_map, List.cons.injEq,
        List.length_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨a', ha', ys', hys', rfl, rfl⟩
        obtain ⟨hlen, hall⟩ := ih.mp hys'
        exact ⟨congrArg Nat.succ hlen, ha', hall⟩
      · rintro ⟨hlen, ha, hall⟩
        exact ⟨a, ha, ys, ih.mpr ⟨Nat.succ.inj hlen, hall⟩, rfl, rfl⟩

/-- Check whether the king-only portion of branch `B` is locally consistent. -/
def validBranch (S : ScottForm) (B : BranchSpec S) : Bool :=
  let U := 2 ^ S.sig.length
  let pats := collectPats S
  let allU := List.finRange U
  let allD := List.finRange S.obligations.length
  let kings := allU.filter (fun r => B.status r == .king)
  allU.any (fun u => B.status u != .empty) &&
  kings.all (fun r => validDiag S r) &&
  kings.all (fun r₁ => kings.all fun r₂ =>
    !(r₁.val < r₂.val) || validPair S pats r₁ r₂ (B.kingDir r₁ r₂) (B.kingBin r₁ r₂)) &&
  kings.all (fun r => allD.all fun j =>
    match B.kingObl r j with
    | .self => evalDiag r S.obligations[j.val]
    | .king r' =>
        (B.status r' == .king) && (r' != r) &&
        evalPair pats r r' (orientedKingDir B r r') (orientedKingBin B r r') S.obligations[j.val]
    | .ord _ => true)

/-- Local 1-point validity of an ordinary label. -/
def validOrdLabel (S : ScottForm) (B : BranchSpec S)
    (u : Fin (2 ^ S.sig.length)) (out : List (OrdTarget (2 ^ S.sig.length)))
    (inb : Option (Fin (2 ^ S.sig.length) × Fin S.obligations.length × Dir)) : Bool :=
  let allD := List.finRange S.obligations.length
  (B.status u == .ordinary) &&
  validDiag S u &&
  (out.length == S.obligations.length) &&
  (allD.all fun j =>
    match out[j.val]? with
    | some .self => evalDiag u S.obligations[j.val]
    | some (.king r _) => B.status r == .king
    | some (.ord _) => true
    | none => false) &&
  (match inb with
   | none => true
   | some (r, j, dir) => (B.status r == .king) && (B.kingObl r j == .ord dir))

/-- All valid labels (kings and sparse ordinary labels) for a branch `B`. -/
def validLabels (S : ScottForm) (B : BranchSpec S) :
    List (Label (2 ^ S.sig.length) S.obligations.length) :=
  let U := 2 ^ S.sig.length
  let d := S.obligations.length
  let kings := (List.finRange U).filter (fun r => B.status r == .king)
  let ords := (List.finRange U).filter (fun u => B.status u == .ordinary)
  let kingLabels := kings.map Label.king
  let inbChoices : List (Option (Fin U × Fin d × Dir)) :=
    none :: kings.flatMap fun r =>
      (List.finRange d).filterMap fun j =>
        match B.kingObl r j with
        | .ord dir => some (some (r, j, dir))
        | _ => none
  let outChoices := enumLists d (OrdTarget.all U)
  let ordLabels := ords.flatMap fun u =>
    (List.finRange 3).flatMap fun ph =>
      (List.finRange (d + 1)).flatMap fun sl =>
        outChoices.flatMap fun out =>
          inbChoices.filterMap fun inb =>
            if validOrdLabel S B u out inb then some (.ord u ph sl out inb) else none
  kingLabels ++ ordLabels

/-- Whether a 2-type `τ` simultaneously satisfies `univ`, all outbound requests
from ordinary label `(u, out, inb)` to king `r`, and any inbound request from `r`. -/
def ordKingWitness (S : ScottForm) (u r : Fin (2 ^ S.sig.length))
    (out : List (OrdTarget (2 ^ S.sig.length)))
    (inb : Option (Fin (2 ^ S.sig.length) × Fin S.obligations.length × Dir))
    (dir : Dir) (τ : Fin (2 ^ (collectPats S).length)) : Bool :=
  let pats := collectPats S
  validPair S pats u r dir τ &&
  ((List.finRange S.obligations.length).all fun j =>
    match out[j.val]? with
    | some (.king r' dir') =>
        if r' == r then (dir' == dir) && evalPair pats u r dir τ S.obligations[j.val]
        else true
    | _ => true) &&
  (match inb with
   | some (r', j, dir') =>
       if r' == r then
         (dir'.flip == dir) && evalPair pats r u dir' (flipBin pats τ) S.obligations[j.val]
       else true
   | none => true)

def existsOrdKing (S : ScottForm) (u r : Fin (2 ^ S.sig.length))
    (out : List (OrdTarget (2 ^ S.sig.length)))
    (inb : Option (Fin (2 ^ S.sig.length) × Fin S.obligations.length × Dir))
    (dir : Dir) : Bool :=
  (List.finRange (2 ^ (collectPats S).length)).any (ordKingWitness S u r out inb dir)

def existsOrdOrd (S : ScottForm) (u v : Fin (2 ^ S.sig.length)) (dir : Dir) : Bool :=
  (List.finRange (2 ^ (collectPats S).length)).any (validPair S (collectPats S) u v dir)

def existsOrdObl (S : ScottForm) (u v : Fin (2 ^ S.sig.length)) (dir : Dir)
    (j : Fin S.obligations.length) : Bool :=
  let pats := collectPats S
  (List.finRange (2 ^ pats.length)).any fun τ =>
    validPair S pats u v dir τ && evalPair pats u v dir τ S.obligations[j.val]

def dirClauses {k : Nat} (c₁ c₂ : Fin k) (allowLt allowGt allowInc : Bool) : List (Clause k) :=
  (if allowLt then [] else [.b4 c₁ c₂]) ++
  (if allowGt then [] else [.b4 c₂ c₁]) ++
  (if allowInc then [] else [.b5b c₁ c₂])

def witnessClause {k : Nat} (c : Fin k) (dir : Dir) (targets : List (Fin k)) : Clause k :=
  match dir with
  | .lt => .b6 c targets
  | .gt => .b7 c targets
  | .incomp => .b8 c targets

def pairClausesAt (S : ScottForm) (B : BranchSpec S)
    (c₁ c₂ : Fin (validLabels S B).length) : List (Clause (validLabels S B).length) :=
  let labs := validLabels S B
  match labs[c₁.val], labs[c₂.val] with
  | .king r₁, .king r₂ =>
      if r₁ = r₂ then []
      else match orientedKingDir B r₁ r₂ with
        | .lt => [.b3 c₁ c₂]
        | .gt => [.b3 c₂ c₁]
        | .incomp => [.b2b c₁ c₂]
  | .ord u₁ _ _ out₁ inb₁, .king r₂ =>
      dirClauses c₁ c₂
        (existsOrdKing S u₁ r₂ out₁ inb₁ .lt)
        (existsOrdKing S u₁ r₂ out₁ inb₁ .gt)
        (existsOrdKing S u₁ r₂ out₁ inb₁ .incomp)
  | .king _, .ord .. => []  -- covered by the symmetric `(ord, king)` pair
  | .ord u₁ _ _ _ _, .ord u₂ _ _ _ _ =>
      if c₁ = c₂ then
        (if existsOrdOrd S u₁ u₁ .lt then [] else [.b2a c₁]) ++
        (if existsOrdOrd S u₁ u₁ .incomp then [] else [.b5a c₁])
      else
        dirClauses c₁ c₂
          (existsOrdOrd S u₁ u₂ .lt)
          (existsOrdOrd S u₁ u₂ .gt)
          (existsOrdOrd S u₁ u₂ .incomp)

def oblClausesAt (S : ScottForm) (B : BranchSpec S)
    (c : Fin (validLabels S B).length) (j : Fin S.obligations.length) :
    List (Clause (validLabels S B).length) :=
  let labs := validLabels S B
  let allC := List.finRange labs.length
  match labs[c.val] with
  | .king r =>
      match B.kingObl r j with
      | .ord dir =>
          let targets := allC.filter fun c' =>
            match labs[c'.val] with
            | .ord _ _ _ _ (some (r', j', dir')) =>
                (r' == r) && (j' == j) && (dir' == dir)
            | _ => false
          [witnessClause c dir targets]
      | _ => []
  | .ord u ph _ out _ =>
      match out[j.val]? with
      | some (.ord dir) =>
          let targets := allC.filter fun c' =>
            match labs[c'.val] with
            | .ord u' ph' sl' _ _ =>
                (ph' == Sparse.next ph) && (sl'.val == j.val + 1) &&
                existsOrdObl S u u' dir j
            | .king _ => false
          [witnessClause c dir targets]
      | _ => []

/-- Build the B1–B10 clauses for a valid branch `B`. -/
def buildClauses (S : ScottForm) (B : BranchSpec S) : List (Clause (validLabels S B).length) :=
  let labs := validLabels S B
  let allC := List.finRange labs.length
  let kingSelf := allC.flatMap fun c =>
    match labs[c.val] with
    | .king _ => [.b1 c, .b10 [c]]
    | .ord .. => []
  let pairClauses := allC.flatMap fun c₁ =>
    allC.flatMap fun c₂ => pairClausesAt S B c₁ c₂
  let oblClauses := allC.flatMap fun c =>
    (List.finRange S.obligations.length).flatMap fun j => oblClausesAt S B c j
  kingSelf ++ pairClauses ++ oblClauses

/-- Build the explicit B1–B10 normal form for a valid branch `B`. -/
abbrev buildInput (S : ScottForm) (B : BranchSpec S) : NormalForm.Input :=
  ⟨(validLabels S B).length, buildClauses S B⟩

/-! ### 5. Semantic bridge between `evalDiag`/`evalPair` and `QFFormula.Holds` -/

private theorem rel_const_x {σ : Signature} (M : Model σ) (e : Assignment M.Domain)
    (r : Fin σ.length) (args : Fin (σ.get r) → Var)
    (hx : (Pattern.ofArgs r args).argY.contains true = false) :
    (fun i => e (args i)) = (fun _ => e .x) := by
  funext i
  have hmem : (args i == .y) ∈ (Pattern.ofArgs r args).argY := by
    simp only [Pattern.ofArgs, List.mem_map]
    exact ⟨i, List.mem_finRange i, rfl⟩
  cases h : args i
  · rfl
  · exfalso
    rw [h] at hmem
    have ht : true ∈ (Pattern.ofArgs r args).argY := hmem
    have hc : (Pattern.ofArgs r args).argY.contains true = true := List.contains_iff_mem.mpr ht
    rw [hc] at hx; cases hx

private theorem rel_const_y {σ : Signature} (M : Model σ) (e : Assignment M.Domain)
    (r : Fin σ.length) (args : Fin (σ.get r) → Var)
    (hy : (Pattern.ofArgs r args).argY.contains false = false) :
    (fun i => e (args i)) = (fun _ => e .y) := by
  funext i
  have hmem : (args i == .y) ∈ (Pattern.ofArgs r args).argY := by
    simp only [Pattern.ofArgs, List.mem_map]
    exact ⟨i, List.mem_finRange i, rfl⟩
  cases h : args i
  · exfalso
    rw [h] at hmem
    have hf : false ∈ (Pattern.ofArgs r args).argY := hmem
    have hc : (Pattern.ofArgs r args).argY.contains false = true := List.contains_iff_mem.mpr hf
    rw [hc] at hy; cases hy
  · rfl

theorem evalDiag_iff {σ : Signature} (M : Model σ) (a : M.Domain)
    (u : Fin (2 ^ σ.length))
    (hu : ∀ r : Fin σ.length, u.val.testBit r.val = true ↔ M.rel r (fun _ => a))
    (q : QFFormula σ) :
    evalDiag u q = true ↔ QFFormula.Holds M (assignPair a a) q := by
  induction q with
  | falsum => simp [evalDiag, QFFormula.Holds]
  | eq v w => cases v <;> cases w <;> simp [evalDiag, QFFormula.Holds, assignPair]
  | lt v w =>
    cases v <;> cases w <;> simp [evalDiag, QFFormula.Holds, assignPair, M.irrefl a]
  | rel r args =>
    have heq : (fun i => assignPair a a (args i)) = (fun _ => a) := by
      funext i; cases args i <;> rfl
    simpa only [evalDiag, QFFormula.Holds, heq] using hu r
  | neg p ih =>
    simp only [evalDiag, QFFormula.Holds, Bool.not_eq_true']
    constructor
    · intro hf h; have := ih.mpr h; simp [hf] at this
    · intro hn; cases h : evalDiag u p
      · rfl
      · exact False.elim (hn (ih.mp h))
  | and p q ip iq =>
    simp only [evalDiag, QFFormula.Holds, Bool.and_eq_true]
    exact and_congr ip iq

def relDir {σ : Signature} (M : Model σ) (a b : M.Domain) (dir : Dir) : Prop :=
  match dir with
  | .lt => M.lt a b
  | .gt => M.lt b a
  | .incomp => a ≠ b ∧ ¬ M.lt a b ∧ ¬ M.lt b a

theorem evalPair_iff {σ : Signature} (M : Model σ) {a b : M.Domain} (hne : a ≠ b)
    (pats : List (Pattern σ))
    (u v : Fin (2 ^ σ.length)) (dir : Dir) (τ : Fin (2 ^ pats.length))
    (hu : ∀ r : Fin σ.length, u.val.testBit r.val = true ↔ M.rel r (fun _ => a))
    (hv : ∀ r : Fin σ.length, v.val.testBit r.val = true ↔ M.rel r (fun _ => b))
    (hdir : relDir M a b dir)
    (hτ : ∀ r (args : Fin (σ.get r) → Var),
      (Pattern.ofArgs r args).isMixed = true →
      Pattern.ofArgs r args ∈ pats →
      (binBit pats τ (Pattern.ofArgs r args) = true ↔ M.rel r (fun i => assignPair a b (args i))))
    (q : QFFormula σ)
    (hq : ∀ p ∈ collectPatsQF q, p ∈ pats) :
    evalPair pats u v dir τ q = true ↔ QFFormula.Holds M (assignPair a b) q := by
  induction q with
  | falsum => simp [evalPair, QFFormula.Holds]
  | eq v w =>
    cases v <;> cases w <;> simp [evalPair, QFFormula.Holds, assignPair, hne, Ne.symm hne]
  | lt v w =>
    cases v <;> cases w <;> cases dir <;>
      simp [evalPair, QFFormula.Holds, assignPair, relDir, M.irrefl] at hdir ⊢
    · exact hdir
    · exact fun h => M.irrefl a (M.trans h hdir)
    · exact hdir.2.1
    · exact fun h => M.irrefl b (M.trans h hdir)
    · exact hdir
    · exact hdir.2.2
  | rel r args =>
    simp only [evalPair, QFFormula.Holds]
    cases ht : (Pattern.ofArgs r args).argY.contains true
    · simp only [Bool.not_false, ite_true]
      rw [rel_const_x M (assignPair a b) r args ht]
      exact hu r
    · cases hf : (Pattern.ofArgs r args).argY.contains false
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
        rw [rel_const_y M (assignPair a b) r args hf]
        exact hv r
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have hmix : (Pattern.ofArgs r args).isMixed = true := by
          unfold Pattern.isMixed; rw [hf, ht]; rfl
        have hmem : Pattern.ofArgs r args ∈ pats :=
          hq _ (by simp [collectPatsQF, hmix])
        exact hτ r args hmix hmem
  | neg p ih =>
    have ih' := ih hq
    simp only [evalPair, QFFormula.Holds, Bool.not_eq_true']
    constructor
    · intro hf h; have := ih'.mpr h; simp [hf] at this
    · intro hn; cases h : evalPair pats u v dir τ p
      · rfl
      · exact False.elim (hn (ih'.mp h))
  | and p q ip iq =>
    have ip' := ip (fun x hx => hq x (List.mem_append_left _ hx))
    have iq' := iq (fun x hx => hq x (List.mem_append_right _ hx))
    simp only [evalPair, QFFormula.Holds, Bool.and_eq_true]
    exact and_congr ip' iq'

/-! ### 6. Soundness: rebuilding a `ScottForm` model from a sparse B1–B10 model -/

section Soundness

variable {S : ScottForm} {B : BranchSpec S}

private theorem mem_buildInput_kingSelf {c : Fin (validLabels S B).length}
    {r : Fin (2 ^ S.sig.length)} (hl : (validLabels S B)[c.val] = .king r) :
    Clause.b1 c ∈ (buildInput S B).clauses ∧ Clause.b10 [c] ∈ (buildInput S B).clauses := by
  constructor
  · apply List.mem_append_left; apply List.mem_append_left
    simp only [List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨c, by simp [hl]⟩
  · apply List.mem_append_left; apply List.mem_append_left
    simp only [List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨c, by simp [hl]⟩

private theorem mem_buildInput_pair {c₁ c₂ : Fin (validLabels S B).length}
    {cl : Clause (validLabels S B).length}
    (h : cl ∈ pairClausesAt S B c₁ c₂) :
    cl ∈ (buildInput S B).clauses := by
  apply List.mem_append_left; apply List.mem_append_right
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨c₁, c₂, h⟩

private theorem mem_buildInput_obl {c : Fin (validLabels S B).length}
    {j : Fin S.obligations.length} {cl : Clause (validLabels S B).length}
    (h : cl ∈ oblClausesAt S B c j) :
    cl ∈ (buildInput S B).clauses := by
  apply List.mem_append_right
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨c, j, h⟩

private theorem dirClauses_sound {k : Nat} {N : ColoredOrder k}
    {c₁ c₂ : Fin k} {aLt aGt aInc : Bool}
    (h : ∀ cl ∈ dirClauses c₁ c₂ aLt aGt aInc, NormalForm.Holds N cl)
    {x y : N.Domain} (hx : N.color x = c₁) (hy : N.color y = c₂) :
    (N.lt x y → aLt = true) ∧
    (N.lt y x → aGt = true) ∧
    (Incomparable N x y → aInc = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    cases ha : aLt
    · exfalso
      have hcl : Clause.b4 c₁ c₂ ∈ dirClauses c₁ c₂ aLt aGt aInc := by
        simp [dirClauses, ha]
      exact h _ hcl x y hx hy hlt
    · rfl
  · intro hlt
    cases ha : aGt
    · exfalso
      have hcl : Clause.b4 c₂ c₁ ∈ dirClauses c₁ c₂ aLt aGt aInc := by
        simp [dirClauses, ha]
      exact h _ hcl y x hy hx hlt
    · rfl
  · intro hinc
    cases ha : aInc
    · exfalso
      have hcl : Clause.b5b c₁ c₂ ∈ dirClauses c₁ c₂ aLt aGt aInc := by
        simp [dirClauses, ha]
      rcases h _ hcl x y hx hy with h1 | h2
      · exact hinc.2.1 h1
      · exact hinc.2.2 h2
    · rfl

private theorem validLabels_king_mem {r : Fin (2 ^ S.sig.length)}
    (hr : B.status r = .king) :
    Label.king r ∈ validLabels S B := by
  apply List.mem_append_left
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  exact ⟨r, by simp [hr], rfl⟩

private theorem validLabels_ord_valid {u : Fin (2 ^ S.sig.length)} {ph : Fin 3}
    {sl : Fin (S.obligations.length + 1)} {out inb}
    (h : Label.ord u ph sl out inb ∈ validLabels S B) :
    validOrdLabel S B u out inb = true := by
  rcases List.mem_append.mp h with hk | ho
  · simp only [List.mem_map] at hk
    rcases hk with ⟨_, _, hEq⟩; cases hEq
  · simp only [List.mem_flatMap, List.mem_filterMap] at ho
    rcases ho with ⟨_, _, _, _, _, _, _, _, _, _, hopt⟩
    split at hopt
    · cases hopt; assumption
    · simp at hopt

private theorem validLabels_king_status {r : Fin (2 ^ S.sig.length)}
    (h : Label.king r ∈ validLabels S B) : B.status r = .king := by
  rcases List.mem_append.mp h with hk | ho
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hk
    rcases hk with ⟨r', hr', hEq⟩
    cases hEq
    exact (beq_iff_eq ..).mp hr'
  · simp only [List.mem_flatMap, List.mem_filterMap] at ho
    rcases ho with ⟨_, _, _, _, _, _, _, _, _, _, hopt⟩
    split at hopt <;> simp at hopt

private noncomputable def orderDir {k : Nat} (N : ColoredOrder k) (x y : N.Domain) : Dir := by
  classical
  exact if N.lt x y then .lt else if N.lt y x then .gt else .incomp

private theorem orderDir_flip {k : Nat} (N : ColoredOrder k) {x y : N.Domain} :
    orderDir N y x = (orderDir N x y).flip := by
  classical
  unfold orderDir
  by_cases h1 : N.lt x y
  · have h2 : ¬ N.lt y x := asymmetric N h1
    simp [h1, h2, Dir.flip]
  · by_cases h2 : N.lt y x
    · simp [h1, h2, Dir.flip]
    · simp [h1, h2, Dir.flip]

private theorem orderDir_spec {k : Nat} (N : ColoredOrder k) {x y : N.Domain} (hne : x ≠ y) :
    (orderDir N x y = .lt ↔ N.lt x y) ∧
    (orderDir N x y = .gt ↔ N.lt y x) ∧
    (orderDir N x y = .incomp ↔ Incomparable N x y) := by
  classical
  unfold orderDir
  by_cases h1 : N.lt x y
  · have h2 : ¬ N.lt y x := asymmetric N h1
    simp [h1, h2, Incomparable]
  · by_cases h2 : N.lt y x
    · simp [h1, h2, Incomparable]
    · simp [h1, h2, Incomparable, hne]

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {xs : List α} (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hnd'⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact hna (hf b a hfb ▸ hb)

private theorem nodup_filter {α : Type} (p : α → Bool) {xs : List α} (hnd : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases p a
    · exact ih hnd'
    · exact List.nodup_cons.mpr ⟨fun h => hna (List.mem_filter.mp h).1, ih hnd'⟩

private theorem nodup_getElem_inj {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (heq : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons a xs ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ m =>
        have hm : m < xs.length := by simp at hj; omega
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hna (heq ▸ List.getElem_mem hm))
    | succ n =>
      cases j with
      | zero =>
        have hn : n < xs.length := by simp at hi; omega
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hna (heq.symm ▸ List.getElem_mem hn))
      | succ m =>
        have hn : n < xs.length := by simp at hi; omega
        have hm : m < xs.length := by simp at hj; omega
        exact congrArg Nat.succ (ih hnd' hn hm heq)

private theorem king_unique_color {r : Fin (2 ^ S.sig.length)}
    {c₁ c₂ : Fin (validLabels S B).length}
    (h1 : (validLabels S B)[c₁.val] = .king r)
    (h2 : (validLabels S B)[c₂.val] = .king r) : c₁ = c₂ := by
  let kings := (List.finRange (2 ^ S.sig.length)).filter (fun u => B.status u == .king)
  have hking_idx : ∀ c : Fin (validLabels S B).length,
      (validLabels S B)[c.val] = .king r → c.val < kings.length := by
    intro c hc
    by_cases hlt : c.val < kings.length
    · exact hlt
    · exfalso
      have hmem : Label.king r ∈ (validLabels S B).drop kings.length := by
        rw [← hc]
        have hlen_drop : c.val - kings.length < ((validLabels S B).drop kings.length).length := by
          simp; omega
        have hm := List.getElem_mem hlen_drop
        simp only [List.getElem_drop] at hm
        have hadd : kings.length + (c.val - kings.length) = c.val := by omega
        simpa [hadd] using hm
      have hdrop : (validLabels S B).drop kings.length =
          (((List.finRange (2 ^ S.sig.length)).filter (fun u => B.status u == .ordinary)).flatMap fun u =>
            (List.finRange 3).flatMap fun ph =>
              (List.finRange (S.obligations.length + 1)).flatMap fun sl =>
                (enumLists S.obligations.length (OrdTarget.all (2 ^ S.sig.length))).flatMap fun out =>
                  (none :: kings.flatMap fun r =>
                    (List.finRange S.obligations.length).filterMap fun j =>
                      match B.kingObl r j with
                      | .ord dir => some (some (r, j, dir))
                      | _ => none).filterMap fun inb =>
                    if validOrdLabel S B u out inb then some (.ord u ph sl out inb) else none) := by
        unfold validLabels
        have hkl : (kings.map (Label.king (d := S.obligations.length))).length = kings.length := by simp
        rw [← hkl, List.drop_left]
      rw [hdrop] at hmem
      simp only [List.mem_flatMap, List.mem_filterMap] at hmem
      rcases hmem with ⟨_, _, _, _, _, _, _, _, _, _, hopt⟩
      split at hopt <;> simp at hopt
  have hnd_kings : (kings.map (Label.king (d := S.obligations.length))).Nodup :=
    nodup_map_of_inj (fun _ _ h => by cases h; rfl)
      (nodup_filter _ (List.nodup_finRange _))
  have hi1 := hking_idx c₁ h1
  have hi2 := hking_idx c₂ h2
  have heq1 : (kings.map (Label.king (d := S.obligations.length)))[c₁.val]'(by simp [hi1]) = .king r := by
    rw [← h1]; unfold validLabels
    exact (List.getElem_append_left (by simpa [kings] using hi1)).symm
  have heq2 : (kings.map (Label.king (d := S.obligations.length)))[c₂.val]'(by simp [hi2]) = .king r := by
    rw [← h2]; unfold validLabels
    exact (List.getElem_append_left (by simpa [kings] using hi2)).symm
  exact Fin.ext (nodup_getElem_inj hnd_kings (by simp [hi1]) (by simp [hi2]) (heq1.trans heq2.symm))

theorem soundness (S : ScottForm) (B : BranchSpec S) (hvalid : validBranch S B = true) :
    Decision.NormalSat (buildInput S B) → ScottSat.{0} S := by
  classical
  rintro ⟨N, hN⟩
  have hvalid' :
      ((List.finRange (2 ^ S.sig.length)).any (fun u => B.status u != .empty) = true) ∧
      (∀ r, B.status r = .king → validDiag S r = true) ∧
      (∀ r₁ r₂, B.status r₁ = .king → B.status r₂ = .king → r₁.val < r₂.val →
        validPair S (collectPats S) r₁ r₂ (B.kingDir r₁ r₂) (B.kingBin r₁ r₂) = true) ∧
      (∀ r, B.status r = .king → ∀ j : Fin S.obligations.length,
        match B.kingObl r j with
        | .self => evalDiag r S.obligations[j.val] = true
        | .king r' => B.status r' = .king ∧ r' ≠ r ∧
            evalPair (collectPats S) r r' (orientedKingDir B r r') (orientedKingBin B r r')
              S.obligations[j.val] = true
        | .ord _ => True) := by
    unfold validBranch at hvalid
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter, List.mem_finRange,
      true_and, true_implies, beq_iff_eq] at hvalid
    rcases hvalid with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, fun r₁ r₂ hr₁ hr₂ hlt => ?_, fun r hr j => ?_⟩
    · have := h3 r₁ hr₁ r₂ hr₂
      simp [hlt] at this; exact this
    · have := h4 r hr j
      cases hko : B.kingObl r j with
      | self => simpa [hko] using this
      | king r' =>
        simp only [hko, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      | ord _ => trivial
  let lab (x : N.Domain) : Label (2 ^ S.sig.length) S.obligations.length :=
    (validLabels S B)[(N.color x).val]
  let uOf (x : N.Domain) : Fin (2 ^ S.sig.length) := (lab x).orig
  -- Check that every point's 1-type satisfies `validDiag`.
  have hdiag : ∀ x : N.Domain, validDiag S (uOf x) = true := by
    intro x
    cases hl : lab x with
    | king r =>
      have hr : B.status r = .king :=
        validLabels_king_status (hl ▸ List.getElem_mem (N.color x).isLt)
      simpa [uOf, hl, Label.orig] using hvalid'.2.1 r hr
    | ord u ph sl out inb =>
      have hmem : Label.ord u ph sl out inb ∈ validLabels S B := by
        rw [← hl]; exact List.getElem_mem (N.color x).isLt
      have hv := validLabels_ord_valid hmem
      simp only [validOrdLabel, Bool.and_eq_true] at hv
      simpa [uOf, hl, Label.orig] using hv.1.1.1.2
  -- Every king `r` exists uniquely in `N`.
  have hking_ex : ∀ r, B.status r = .king → ∃ x : N.Domain, lab x = .king r := by
    intro r hr
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (validLabels_king_mem hr)
    let c : Fin (validLabels S B).length := ⟨idx, hidx⟩
    obtain ⟨x, hx⟩ := hN _ (mem_buildInput_kingSelf (c := c) hget).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact ⟨x, by
      change (validLabels S B)[(N.color x).val] = _
      exact (congrArg (fun k : Fin (validLabels S B).length => (validLabels S B)[k.val]) hx).trans hget⟩
  have hking_uniq : ∀ r (x y : N.Domain), lab x = .king r → lab y = .king r → x = y := by
    intro r x y hx hy
    have hceq : N.color x = N.color y := king_unique_color hx hy
    exact hN _ (mem_buildInput_kingSelf (c := N.color x) hx).1 x y rfl hceq.symm
  -- For any ordinary point `x` and obligation `j` targeting `.ord dir`, pick a witness `ow x j`.
  let phaseOf (x : N.Domain) : Fin 3 :=
    match lab x with
    | .king _ => 0
    | .ord _ ph _ _ _ => ph
  let slotOf (x : N.Domain) : Nat :=
    match lab x with
    | .king _ => 0
    | .ord _ _ sl _ _ => sl.val
  have hord_wit_ex : ∀ (x : N.Domain) (u ph sl out inb) (j : Fin S.obligations.length) (dir : Dir),
      lab x = .ord u ph sl out inb → out[j.val]? = some (.ord dir) →
      ∃ y : N.Domain, ∃ u' ph' sl' out' inb',
        lab y = .ord u' ph' sl' out' inb' ∧
        ph' = Sparse.next ph ∧ sl'.val = j.val + 1 ∧
        existsOrdObl S u u' dir j = true ∧
        (match dir with | .lt => N.lt x y | .gt => N.lt y x | .incomp => Incomparable N x y) := by
    intro x u ph sl out inb j dir hx hout
    have hcl : witnessClause (N.color x) dir
        ((List.finRange (validLabels S B).length).filter fun c' =>
          match (validLabels S B)[c'.val] with
          | .ord u' ph' sl' _ _ =>
              (ph' == Sparse.next ph) && (sl'.val == j.val + 1) && existsOrdObl S u u' dir j
          | .king _ => false) ∈ (buildInput S B).clauses := by
      apply mem_buildInput_obl (c := N.color x) (j := j)
      unfold oblClausesAt
      dsimp only
      change _ ∈ match lab x with | .king _ => _ | .ord .. => _
      rw [hx]; simp [hout]
    cases dir
    · obtain ⟨y, hy, hlt⟩ := hN _ hcl x rfl
      simp only [List.mem_filter, List.mem_finRange, true_and] at hy
      cases hly : lab y with
      | king _ => change (match lab y with | .ord .. => _ | .king _ => false) = true at hy; simp [hly] at hy
      | ord u' ph' sl' out' inb' =>
        change (match lab y with | .ord .. => _ | .king _ => false) = true at hy
        simp only [hly, Bool.and_eq_true, beq_iff_eq] at hy
        exact ⟨y, u', ph', sl', out', inb', hly, hy.1.1, hy.1.2, hy.2, hlt⟩
    · obtain ⟨y, hy, hlt⟩ := hN _ hcl x rfl
      simp only [List.mem_filter, List.mem_finRange, true_and] at hy
      cases hly : lab y with
      | king _ => change (match lab y with | .ord .. => _ | .king _ => false) = true at hy; simp [hly] at hy
      | ord u' ph' sl' out' inb' =>
        change (match lab y with | .ord .. => _ | .king _ => false) = true at hy
        simp only [hly, Bool.and_eq_true, beq_iff_eq] at hy
        exact ⟨y, u', ph', sl', out', inb', hly, hy.1.1, hy.1.2, hy.2, hlt⟩
    · obtain ⟨y, hy, hinc⟩ := hN _ hcl x rfl
      simp only [List.mem_filter, List.mem_finRange, true_and] at hy
      cases hly : lab y with
      | king _ => change (match lab y with | .ord .. => _ | .king _ => false) = true at hy; simp [hly] at hy
      | ord u' ph' sl' out' inb' =>
        change (match lab y with | .ord .. => _ | .king _ => false) = true at hy
        simp only [hly, Bool.and_eq_true, beq_iff_eq] at hy
        exact ⟨y, u', ph', sl', out', inb', hly, hy.1.1, hy.1.2, hy.2, hinc⟩
  -- Selected ordinary-to-ordinary witness function (non-dependent on proofs for clean rewriting).
  let ordWitProp (x : N.Domain) (u : Fin (2 ^ S.sig.length)) (ph : Fin 3)
      (j : Fin S.obligations.length) (dir : Dir) (y : N.Domain) : Prop :=
    ∃ u' ph' sl' out' inb',
      lab y = .ord u' ph' sl' out' inb' ∧
      ph' = Sparse.next ph ∧ sl'.val = j.val + 1 ∧
      existsOrdObl S u u' dir j = true ∧
      (match dir with | .lt => N.lt x y | .gt => N.lt y x | .incomp => Incomparable N x y)
  let selOrd (x : N.Domain) (j : Fin S.obligations.length) : Option N.Domain :=
    match lab x with
    | .king _ => none
    | .ord u ph _ out _ =>
        match out[j.val]? with
        | some (.ord dir) =>
            if h : ∃ y, ordWitProp x u ph j dir y then some (Classical.choose h) else none
        | _ => none
  have hsel_spec : ∀ x j y, selOrd x j = some y →
      ∃ u ph sl out inb dir u' ph' sl' out' inb',
        lab x = .ord u ph sl out inb ∧ out[j.val]? = some (.ord dir) ∧
        lab y = .ord u' ph' sl' out' inb' ∧
        Sparse.Uses phaseOf slotOf x (j.val + 1) y ∧
        existsOrdObl S u u' dir j = true ∧
        x ≠ y ∧ orderDir N x y = dir := by
    intro x j y hs
    dsimp only [selOrd] at hs
    cases hx : lab x with
    | king _ => simp only [hx] at hs; cases hs
    | ord u ph sl out inb =>
      simp only [hx] at hs
      cases hout : out[j.val]? with
      | none => simp only [hout] at hs; cases hs
      | some tgt =>
        simp only [hout] at hs
        cases tgt with
        | self | king _ _ => cases hs
        | ord dir =>
          have hex_y : ∃ y, ordWitProp x u ph j dir y := hord_wit_ex x u ph sl out inb j dir hx hout
          simp only [hex_y, dite_true, Option.some.injEq] at hs
          subst hs
          obtain ⟨u', ph', sl', out', inb', hly, hph', hsl', hex, hrel⟩ := Classical.choose_spec hex_y
          have huses : Sparse.Uses phaseOf slotOf x (j.val + 1) (Classical.choose hex_y) := by
            constructor
            · dsimp only [phaseOf]; rw [hx, hly]; exact hph'
            · dsimp only [slotOf]; rw [hly]; exact hsl'
          have hne : x ≠ Classical.choose hex_y := by
            intro heq
            rw [← heq] at huses
            exact Sparse.same_point_no_request phaseOf slotOf huses
          have hdir : orderDir N x (Classical.choose hex_y) = dir := by
            have hds := orderDir_spec N hne
            cases dir
            · exact hds.1.mpr hrel
            · exact hds.2.1.mpr hrel
            · exact hds.2.2.mpr hrel
          exact ⟨u, ph, sl, out, inb, dir, u', ph', sl', out', inb', rfl, hout, hly, huses, hex, hne, hdir⟩
  -- Every distinct pair `(x, y)` has an allowed 2-type.
  have hordKing_ex : ∀ {x y : N.Domain} {u ph sl out inb r},
      lab x = .ord u ph sl out inb → lab y = .king r →
      ∃ τ, ordKingWitness S u r out inb (orderDir N x y) τ = true := by
    intro x y u ph sl out inb r hx hy
    have hne : x ≠ y := fun h => by rw [h, hy] at hx; cases hx
    have hdir_ok := dirClauses_sound (N := N) (c₁ := N.color x) (c₂ := N.color y)
      (fun cl hcl => hN cl (mem_buildInput_pair (by
        unfold pairClausesAt
        change cl ∈ match lab x, lab y with | .king _, .king _ => _ | .ord .., .king _ => _ | .king _, .ord .. => _ | .ord .., .ord .. => _
        rw [hx, hy]; exact hcl))) rfl rfl
    have hds := orderDir_spec N hne
    cases hd : orderDir N x y
    · exact List.any_eq_true.mp (hdir_ok.1 (hds.1.mp hd)) |>.imp fun τ h => h.2
    · exact List.any_eq_true.mp (hdir_ok.2.1 (hds.2.1.mp hd)) |>.imp fun τ h => h.2
    · exact List.any_eq_true.mp (hdir_ok.2.2 (hds.2.2.mp hd)) |>.imp fun τ h => h.2
  have hordOrd_ex : ∀ {x y : N.Domain} {u₁ ph₁ sl₁ out₁ inb₁ u₂ ph₂ sl₂ out₂ inb₂},
      lab x = .ord u₁ ph₁ sl₁ out₁ inb₁ → lab y = .ord u₂ ph₂ sl₂ out₂ inb₂ → x ≠ y →
      ∃ τ, validPair S (collectPats S) u₁ u₂ (orderDir N x y) τ = true := by
    intro x y u₁ ph₁ sl₁ out₁ inb₁ u₂ ph₂ sl₂ out₂ inb₂ hx hy hne
    by_cases hceq : N.color x = N.color y
    · have hu : u₁ = u₂ := by
        have : lab x = lab y :=
          congrArg (fun k : Fin (validLabels S B).length => (validLabels S B)[k.val]) hceq
        rw [hx, hy] at this; cases this; rfl
      subst hu
      have hds := orderDir_spec N hne
      cases hd : orderDir N x y
      · have hlt := hds.1.mp hd
        have hex : existsOrdOrd S u₁ u₁ .lt = true := by
          cases he : existsOrdOrd S u₁ u₁ .lt
          · exfalso
            have hcl : Clause.b2a (N.color x) ∈ (buildInput S B).clauses :=
              mem_buildInput_pair (c₁ := N.color x) (c₂ := N.color x) (by
                unfold pairClausesAt
                change _ ∈ match lab x, lab x with | .king _, .king _ => _ | .ord .., .king _ => _ | .king _, .ord .. => _ | .ord .., .ord .. => _
                rw [hx]; simp [he])
            exact (hN _ hcl x y rfl hceq.symm hne).2.1 hlt
          · rfl
        exact List.any_eq_true.mp hex |>.imp fun τ h => h.2
      · have hgt := hds.2.1.mp hd
        have hex : existsOrdOrd S u₁ u₁ .lt = true := by
          cases he : existsOrdOrd S u₁ u₁ .lt
          · exfalso
            have hcl : Clause.b2a (N.color x) ∈ (buildInput S B).clauses :=
              mem_buildInput_pair (c₁ := N.color x) (c₂ := N.color x) (by
                unfold pairClausesAt
                change _ ∈ match lab x, lab x with | .king _, .king _ => _ | .ord .., .king _ => _ | .king _, .ord .. => _ | .ord .., .ord .. => _
                rw [hx]; simp [he])
            exact (hN _ hcl y x hceq.symm rfl (Ne.symm hne)).2.1 hgt
          · rfl
        obtain ⟨τ, _, hτ⟩ := List.any_eq_true.mp hex
        exact ⟨flipBin (collectPats S) τ, by
          simpa [Dir.flip] using (validPair_flip S (collectPats_nodup S) (fun _ => collectPats_flip_closed S) u₁ u₁ .lt τ).trans hτ⟩
      · have hinc := hds.2.2.mp hd
        have hex : existsOrdOrd S u₁ u₁ .incomp = true := by
          cases he : existsOrdOrd S u₁ u₁ .incomp
          · exfalso
            have hcl : Clause.b5a (N.color x) ∈ (buildInput S B).clauses :=
              mem_buildInput_pair (c₁ := N.color x) (c₂ := N.color x) (by
                unfold pairClausesAt
                change _ ∈ match lab x, lab x with | .king _, .king _ => _ | .ord .., .king _ => _ | .king _, .ord .. => _ | .ord .., .ord .. => _
                rw [hx]; simp [he])
            rcases hN _ hcl x y rfl hceq.symm hne with h1 | h2
            · exact hinc.2.1 h1
            · exact hinc.2.2 h2
          · rfl
        exact List.any_eq_true.mp hex |>.imp fun τ h => h.2
    · have hdir_ok := dirClauses_sound (N := N) (c₁ := N.color x) (c₂ := N.color y)
        (fun cl hcl => hN cl (mem_buildInput_pair (by
          unfold pairClausesAt
          change cl ∈ match lab x, lab y with | .king _, .king _ => _ | .ord .., .king _ => _ | .king _, .ord .. => _ | .ord .., .ord .. => _
          rw [hx, hy]; simp only [hceq, ite_false]; exact hcl))) rfl rfl
      have hds := orderDir_spec N hne
      cases hd : orderDir N x y
      · exact List.any_eq_true.mp (hdir_ok.1 (hds.1.mp hd)) |>.imp fun τ h => h.2
      · exact List.any_eq_true.mp (hdir_ok.2.1 (hds.2.1.mp hd)) |>.imp fun τ h => h.2
      · exact List.any_eq_true.mp (hdir_ok.2.2 (hds.2.2.mp hd)) |>.imp fun τ h => h.2
  -- Get a linear extension of `N` solely to orient unselected ordinary unordered pairs canonically.
  obtain ⟨E⟩ := ModelPrep.exists_linearExtension N
  -- Define the symmetric 2-type assignment `pairBin x y` for all `x ≠ y` (non-dependent on `hx`/`hy`).
  let zeroBin : Fin (2 ^ (collectPats S).length) := ⟨0, Nat.pow_pos (by decide)⟩
  let pickOrdKing (u r : Fin (2 ^ S.sig.length)) (out : List (OrdTarget (2 ^ S.sig.length)))
      (inb : Option (Fin (2 ^ S.sig.length) × Fin S.obligations.length × Dir)) (dir : Dir) :
      Fin (2 ^ (collectPats S).length) :=
    if h : ∃ τ, ordKingWitness S u r out inb dir τ = true then Classical.choose h else zeroBin
  let pickOrdObl (u₁ u₂ : Fin (2 ^ S.sig.length)) (dir : Dir) (j : Fin S.obligations.length) :
      Fin (2 ^ (collectPats S).length) :=
    if h : existsOrdObl S u₁ u₂ dir j = true then
      Classical.choose (List.any_eq_true.mp h)
    else zeroBin
  let pickOrdOrd (u₁ u₂ : Fin (2 ^ S.sig.length)) (dir : Dir) :
      Fin (2 ^ (collectPats S).length) :=
    if h : ∃ τ, validPair S (collectPats S) u₁ u₂ dir τ = true then Classical.choose h else zeroBin
  let pairBin (x y : N.Domain) : Fin (2 ^ (collectPats S).length) :=
    if x = y then zeroBin
    else match lab x, lab y with
    | .king r₁, .king r₂ => orientedKingBin B r₁ r₂
    | .ord u _ _ out inb, .king r => pickOrdKing u r out inb (orderDir N x y)
    | .king r, .ord u _ _ out inb => flipBin (collectPats S) (pickOrdKing u r out inb (orderDir N y x))
    | .ord u₁ _ _ _ _, .ord u₂ _ _ _ _ =>
        if hfwd : ∃ j, selOrd x j = some y then
          pickOrdObl u₁ u₂ (orderDir N x y) (Classical.choose hfwd)
        else if hrev : ∃ j, selOrd y j = some x then
          flipBin (collectPats S) (pickOrdObl u₂ u₁ (orderDir N y x) (Classical.choose hrev))
        else if E.lt x y then
          pickOrdOrd u₁ u₂ (orderDir N x y)
        else
          flipBin (collectPats S) (pickOrdOrd u₂ u₁ (orderDir N y x))
  -- Prove symmetry `pairBin y x = flipBin (collectPats S) (pairBin x y)` for `x ≠ y`.
  have hpairBin_symm : ∀ {x y : N.Domain}, x ≠ y →
      pairBin y x = flipBin (collectPats S) (pairBin x y) := by
    intro x y hne
    have hne' : y ≠ x := Ne.symm hne
    dsimp only [pairBin]
    simp only [hne, hne', ite_false]
    cases hx : lab x with
    | king r₁ =>
      cases hy : lab y with
      | king r₂ =>
        have hrne : r₁ ≠ r₂ := fun h => hne (hking_uniq r₁ x y hx (h ▸ hy))
        exact orientedKingBin_flip B hrne
      | ord u₂ ph₂ sl₂ out₂ inb₂ =>
        simp only [flipBin_flipBin (collectPats_nodup S) (fun _ => collectPats_flip_closed S)]
    | ord u₁ ph₁ sl₁ out₁ inb₁ =>
      cases hy : lab y with
      | king r₂ => rfl
      | ord u₂ ph₂ sl₂ out₂ inb₂ =>
        by_cases hfwd : ∃ j, selOrd x j = some y
        · have hnrev : ¬ ∃ j, selOrd y j = some x := by
            rintro ⟨j₂, hj₂⟩
            obtain ⟨j₁, hj₁⟩ := hfwd
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hu1, _, _, _⟩ := hsel_spec x j₁ y hj₁
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hu2, _, _, _⟩ := hsel_spec y j₂ x hj₂
            exact Sparse.same_pair_no_reverse phaseOf slotOf hu1 hu2
          simp only [hfwd, hnrev, dite_true, dite_false]
        · by_cases hrev : ∃ j, selOrd y j = some x
          · simp only [hfwd, hrev, dite_true, dite_false,
              flipBin_flipBin (collectPats_nodup S) (fun _ => collectPats_flip_closed S)]
          · simp only [hfwd, hrev, dite_false]
            rcases E.total hne with hlt | hgt
            · have hngt : ¬ E.lt y x := fun h => E.irrefl x (E.trans hlt h)
              simp only [hlt, hngt, ite_true, ite_false]
            · have hnlt : ¬ E.lt x y := fun h => E.irrefl y (E.trans hgt h)
              simp only [hgt, hnlt, ite_true, ite_false,
                flipBin_flipBin (collectPats_nodup S) (fun _ => collectPats_flip_closed S)]
  -- Prove `validPair` holds for every distinct pair `(x, y)` with `pairBin x y`.
  have hpairBin_valid : ∀ {x y : N.Domain}, x ≠ y →
      validPair S (collectPats S) (uOf x) (uOf y) (orderDir N x y) (pairBin x y) = true := by
    intro x y hne
    have hflip := validPair_flip S (collectPats_nodup S) (fun _ => collectPats_flip_closed S)
    dsimp only [pairBin]
    simp only [hne, ite_false]
    cases hx : lab x with
    | king r₁ =>
      cases hy : lab y with
      | king r₂ =>
        have hrne : r₁ ≠ r₂ := fun h => hne (hking_uniq r₁ x y hx (h ▸ hy))
        have hr1 : B.status r₁ = .king :=
          validLabels_king_status (by rw [← hx]; exact List.getElem_mem (N.color x).isLt)
        have hr2 : B.status r₂ = .king :=
          validLabels_king_status (by rw [← hy]; exact List.getElem_mem (N.color y).isLt)
        have hdir : orderDir N x y = orientedKingDir B r₁ r₂ := by
          have hds := orderDir_spec N hne
          have hcl : (match orientedKingDir B r₁ r₂ with
              | .lt => Clause.b3 (N.color x) (N.color y)
              | .gt => Clause.b3 (N.color y) (N.color x)
              | .incomp => Clause.b2b (N.color x) (N.color y)) ∈ (buildInput S B).clauses :=
            mem_buildInput_pair (c₁ := N.color x) (c₂ := N.color y) (by
              unfold pairClausesAt
              change _ ∈ match lab x, lab y with | .king _, .king _ => _ | .ord .., .king _ => _ | .king _, .ord .. => _ | .ord .., .ord .. => _
              rw [hx, hy]; simp only [hrne, ite_false]
              cases orientedKingDir B r₁ r₂ <;> simp)
          cases hd : orientedKingDir B r₁ r₂
          · rw [hd] at hcl; exact hds.1.mpr (hN _ hcl x y rfl rfl)
          · rw [hd] at hcl; exact hds.2.1.mpr (hN _ hcl y x rfl rfl)
          · rw [hd] at hcl; exact hds.2.2.mpr (hN _ hcl x y rfl rfl)
        rw [hdir]
        simp only [uOf, hx, hy, Label.orig]
        unfold orientedKingDir orientedKingBin
        by_cases hlt : r₁.val < r₂.val
        · simp only [hlt, ite_true]
          exact hvalid'.2.2.1 r₁ r₂ hr1 hr2 hlt
        · have hgt : r₂.val < r₁.val := by
            have : r₁.val ≠ r₂.val := fun h => hrne (Fin.ext h)
            omega
          simp only [hlt, ite_false]
          rw [hflip]
          exact hvalid'.2.2.1 r₂ r₁ hr2 hr1 hgt
      | ord u₂ ph₂ sl₂ out₂ inb₂ =>
        simp only [uOf, hx, hy, Label.orig]
        have hex := hordKing_ex hy hx
        dsimp only [pickOrdKing]
        simp only [hex, dite_true]
        have hvp : validPair S (collectPats S) u₂ r₁ (orderDir N y x) (Classical.choose hex) = true :=
          (Bool.and_eq_true .. |>.mp (Bool.and_eq_true .. |>.mp (Classical.choose_spec hex)).1).1
        rw [← hflip, ← orderDir_flip] at hvp
        exact hvp
    | ord u₁ ph₁ sl₁ out₁ inb₁ =>
      cases hy : lab y with
      | king r₂ =>
        simp only [uOf, hx, hy, Label.orig]
        have hex := hordKing_ex hx hy
        dsimp only [pickOrdKing]
        simp only [hex, dite_true]
        exact (Bool.and_eq_true .. |>.mp (Bool.and_eq_true .. |>.mp (Classical.choose_spec hex)).1).1
      | ord u₂ ph₂ sl₂ out₂ inb₂ =>
        simp only [uOf, hx, hy, Label.orig]
        by_cases hfwd : ∃ j, selOrd x j = some y
        · simp only [hfwd, dite_true]
          have hex : existsOrdObl S u₁ u₂ (orderDir N x y) (Classical.choose hfwd) = true := by
            obtain ⟨u', _, _, _, _, dir', u'', _, _, _, _, hx', _, hy', _, hex', _, hd'⟩ :=
              hsel_spec x (Classical.choose hfwd) y (Classical.choose_spec hfwd)
            rw [hx] at hx'; cases hx'; rw [hy] at hy'; cases hy'; rw [hd']; exact hex'
          dsimp only [pickOrdObl]
          simp only [hex, dite_true]
          exact (Bool.and_eq_true .. |>.mp (Classical.choose_spec (List.any_eq_true.mp hex)).2).1
        · by_cases hrev : ∃ j, selOrd y j = some x
          · simp only [hfwd, hrev, dite_false, dite_true]
            have hex : existsOrdObl S u₂ u₁ (orderDir N y x) (Classical.choose hrev) = true := by
              obtain ⟨u', _, _, _, _, dir', u'', _, _, _, _, hy', _, hx', _, hex', _, hd'⟩ :=
                hsel_spec y (Classical.choose hrev) x (Classical.choose_spec hrev)
              rw [hy] at hy'; cases hy'; rw [hx] at hx'; cases hx'; rw [hd']; exact hex'
            dsimp only [pickOrdObl]
            simp only [hex, dite_true]
            have hvp := (Bool.and_eq_true .. |>.mp (Classical.choose_spec (List.any_eq_true.mp hex)).2).1
            rw [← hflip, ← orderDir_flip] at hvp
            exact hvp
          · simp only [hfwd, hrev, dite_false]
            by_cases hel : E.lt x y
            · simp only [hel, ite_true]
              have hex := hordOrd_ex hx hy hne
              dsimp only [pickOrdOrd]; simp only [hex, dite_true]
              exact Classical.choose_spec hex
            · simp only [hel, ite_false]
              have hex := hordOrd_ex hy hx (Ne.symm hne)
              dsimp only [pickOrdOrd]; simp only [hex, dite_true]
              have hvp := Classical.choose_spec hex
              rw [← hflip, ← orderDir_flip] at hvp
              exact hvp
  -- All elements in `N` agree on 0-ary predicates.
  have hzero_all : ∀ (a b : N.Domain) (r : Fin S.sig.length), S.sig.get r = 0 →
      (uOf a).val.testBit r.val = (uOf b).val.testBit r.val := by
    intro a b r h0
    by_cases hab : a = b
    · subst hab; rfl
    · have hvp := hpairBin_valid hab
      simp only [validPair, zeroAgree, Bool.and_eq_true, List.all_eq_true,
        List.mem_finRange, true_implies, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hvp
      rcases hvp.1.1 r with hne0 | heq
      · exact False.elim (hne0 h0)
      · exact heq
  -- Build the `FO2PO.Model S.sig` on `N.Domain`.
  let basePt : N.Domain := Classical.choice N.nonempty
  let M : Model.{0} S.sig := {
    Domain := N.Domain
    nonempty := N.nonempty
    lt := N.lt
    irrefl := N.irrefl
    trans := N.trans
    rel := fun r args =>
      if h0 : S.sig.get r = 0 then
        (uOf basePt).val.testBit r.val = true
      else
        let a := args ⟨0, Nat.pos_of_ne_zero h0⟩
        if ∀ i, args i = a then
          (uOf a).val.testBit r.val = true
        else
          match (List.finRange (S.sig.get r)).find? (fun i => decide (args i ≠ a)) with
          | none => False
          | some i₁ =>
            let b := args i₁
            if ∀ i, args i = a ∨ args i = b then
              binBit (collectPats S) (pairBin a b)
                ⟨r, (List.finRange (S.sig.get r)).map (fun i => decide (args i = b))⟩ = true
            else False
  }
  -- Verify `M` matches `uOf` on diagonals and `pairBin` on mixed 2-variable tuples.
  have hM_diag : ∀ (a : N.Domain) (r : Fin S.sig.length),
      (uOf a).val.testBit r.val = true ↔ M.rel r (fun _ => a) := by
    intro a r
    change _ ↔ (if h0 : S.sig.get r = 0 then _ else _)
    by_cases h0 : S.sig.get r = 0
    · simp only [h0, dite_true]
      rw [hzero_all a basePt r h0]
    · simp only [h0, dite_false, implies_true, ite_true]
  have hM_pair : ∀ {a b : N.Domain} (hne : a ≠ b) (r : Fin S.sig.length)
      (args : Fin (S.sig.get r) → Var),
      (Pattern.ofArgs r args).isMixed = true →
      Pattern.ofArgs r args ∈ collectPats S →
      (binBit (collectPats S) (pairBin a b) (Pattern.ofArgs r args) = true ↔
        M.rel r (fun i => assignPair a b (args i))) := by
    intro a b hne r args hmix hmem
    have hhasX : ∃ i, args i = .x := by
      have hf : false ∈ (Pattern.ofArgs r args).argY :=
        List.contains_iff_mem.mp (Bool.and_eq_true .. |>.mp hmix).1
      simp only [Pattern.ofArgs, List.mem_map, List.mem_finRange, true_and] at hf
      obtain ⟨i, hi⟩ := hf
      exact ⟨i, by cases h : args i <;> simp [h] at hi ⊢⟩
    have hhasY : ∃ i, args i = .y := by
      have ht : true ∈ (Pattern.ofArgs r args).argY :=
        List.contains_iff_mem.mp (Bool.and_eq_true .. |>.mp hmix).2
      simp only [Pattern.ofArgs, List.mem_map, List.mem_finRange, true_and] at ht
      obtain ⟨i, hi⟩ := ht
      exact ⟨i, by cases h : args i <;> simp [h] at hi ⊢⟩
    have h0 : S.sig.get r ≠ 0 := by
      obtain ⟨i, _⟩ := hhasX; exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    let i0 : Fin (S.sig.get r) := ⟨0, Nat.pos_of_ne_zero h0⟩
    change _ ↔ (if h0' : S.sig.get r = 0 then _ else _)
    simp only [h0, dite_false]
    rcases (match h : args i0 with | .x => Or.inl h | .y => Or.inr h) with harg0 | harg0
    · have hnconst : ¬ ∀ i, assignPair a b (args i) = assignPair a b (args i0) := by
        intro hall
        obtain ⟨iy, hiy⟩ := hhasY
        have := hall iy
        simp [harg0, hiy] at this
        exact hne this.symm
      dsimp only [i0] at hnconst
      simp only [hnconst, ite_false]
      have hfind_ex : ∃ i ∈ List.finRange (S.sig.get r),
          decide (assignPair a b (args i) ≠ assignPair a b (args i0)) = true := by
        obtain ⟨iy, hiy⟩ := hhasY
        exact ⟨iy, List.mem_finRange iy, by simp [harg0, hiy, Ne.symm hne]⟩
      cases hf : (List.finRange (S.sig.get r)).find?
          (fun i => decide (assignPair a b (args i) ≠ assignPair a b (args i0))) with
      | none =>
        exfalso
        obtain ⟨iy, hmem_y, hpred⟩ := hfind_ex
        have := List.find?_eq_none.mp hf iy hmem_y
        simp [hpred] at this
      | some i₁ =>
        have hi₁_ne : assignPair a b (args i₁) ≠ a := by
          have hpred := List.find?_some hf
          simp only [harg0, assignPair_x, decide_eq_true_eq] at hpred
          exact hpred
        have hi₁_eq : assignPair a b (args i₁) = b := by
          cases h1 : args i₁
          · simp [h1] at hi₁_ne
          · rfl
        have hall2 : ∀ i, assignPair a b (args i) = a ∨ assignPair a b (args i) = b := by
          intro i; cases args i <;> simp
        have harg0_val : assignPair a b (args ⟨0, Nat.pos_of_ne_zero h0⟩) = a := by
          change assignPair a b (args i0) = a; rw [harg0]; rfl
        dsimp only
        simp only [harg0_val, hi₁_eq, hall2, implies_true, ite_true]
        have hpat : (⟨r, (List.finRange (S.sig.get r)).map
            (fun i => decide (assignPair a b (args i) = b))⟩ : Pattern S.sig) =
            Pattern.ofArgs r args := by
          unfold Pattern.ofArgs; congr 1
          apply List.map_congr_left; intro i _
          cases args i <;> simp [assignPair, hne]
        rw [hpat]
    · have hnconst : ¬ ∀ i, assignPair a b (args i) = assignPair a b (args i0) := by
        intro hall
        obtain ⟨ix, hix⟩ := hhasX
        have := hall ix
        simp [harg0, hix] at this
        exact hne this
      dsimp only [i0] at hnconst
      simp only [hnconst, ite_false]
      have hfind_ex : ∃ i ∈ List.finRange (S.sig.get r),
          decide (assignPair a b (args i) ≠ assignPair a b (args i0)) = true := by
        obtain ⟨ix, hix⟩ := hhasX
        exact ⟨ix, List.mem_finRange ix, by simp [harg0, hix, hne]⟩
      cases hf : (List.finRange (S.sig.get r)).find?
          (fun i => decide (assignPair a b (args i) ≠ assignPair a b (args i0))) with
      | none =>
        exfalso
        obtain ⟨ix, hmem_x, hpred⟩ := hfind_ex
        have := List.find?_eq_none.mp hf ix hmem_x
        simp [hpred] at this
      | some i₁ =>
        have hi₁_ne : assignPair a b (args i₁) ≠ b := by
          have hpred := List.find?_some hf
          simp only [harg0, assignPair_y, decide_eq_true_eq] at hpred
          exact hpred
        have hi₁_eq : assignPair a b (args i₁) = a := by
          cases h1 : args i₁
          · rfl
          · simp [h1] at hi₁_ne
        have hall2 : ∀ i, assignPair a b (args i) = b ∨ assignPair a b (args i) = a := by
          intro i; cases args i <;> simp
        have harg0_val : assignPair a b (args ⟨0, Nat.pos_of_ne_zero h0⟩) = b := by
          change assignPair a b (args i0) = b; rw [harg0]; rfl
        dsimp only
        simp only [harg0_val, hi₁_eq, hall2, implies_true, ite_true]
        have hpat : (⟨r, (List.finRange (S.sig.get r)).map
            (fun i => decide (assignPair a b (args i) = a))⟩ : Pattern S.sig) =
            (Pattern.ofArgs r args).flip := by
          unfold Pattern.ofArgs Pattern.flip
          simp only [List.map_map]
          congr 1
          apply List.map_congr_left; intro i _
          simp only [Function.comp_apply]
          cases args i <;> simp [assignPair, Ne.symm hne]
        rw [hpat, hpairBin_symm hne,
            binBit_flipBin (collectPats_nodup S) _ (collectPats_flip_closed S hmem),
            Pattern.flip_flip]
  have hrelDir_orderDir : ∀ {a b : N.Domain} (hne : a ≠ b), relDir M a b (orderDir N a b) := by
    intro a b hne
    have hds := orderDir_spec N hne
    cases hd : orderDir N a b
    · exact hds.1.mp hd
    · exact hds.2.1.mp hd
    · exact hds.2.2.mp hd
  -- Finally verify `ScottModels S M`.
  refine ⟨M, ?_, ?_⟩
  · -- Universal matrix `S.univ`.
    intro a b
    by_cases hab : a = b
    · subst hab
      exact (evalDiag_iff M a (uOf a) (hM_diag a) S.univ).mp (hdiag a)
    · have hvp := hpairBin_valid hab
      have hev : evalPair (collectPats S) (uOf a) (uOf b) (orderDir N a b) (pairBin a b) S.univ = true :=
        (Bool.and_eq_true .. |>.mp (Bool.and_eq_true .. |>.mp hvp).1).2
      exact (evalPair_iff M hab (collectPats S) (uOf a) (uOf b) (orderDir N a b) (pairBin a b)
        (hM_diag a) (hM_diag b) (hrelDir_orderDir hab) (hM_pair hab) S.univ
        (fun p hp => by rw [collectPats, mem_dedup]; exact List.mem_append_left _ hp)).mp hev
  · -- Existential obligations `S.obligations`.
    intro β hβ a
    obtain ⟨j_val, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hβ
    let j : Fin S.obligations.length := ⟨j_val, hj_lt⟩
    have hβ_pats : ∀ p ∈ collectPatsQF S.obligations[j.val], p ∈ collectPats S := fun p hp => by
      rw [collectPats, mem_dedup]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨S.obligations[j.val], List.getElem_mem j.isLt, hp⟩)
    cases hla : lab a with
    | king r =>
      have hr : B.status r = .king :=
        validLabels_king_status (hla ▸ List.getElem_mem (N.color a).isLt)
      have hko := hvalid'.2.2.2 r hr j
      cases hkt : B.kingObl r j with
      | self =>
        rw [hkt] at hko
        refine ⟨a, (evalDiag_iff M a (uOf a) (hM_diag a) _).mp ?_⟩
        simpa [uOf, hla, Label.orig] using hko
      | king r' =>
        rw [hkt] at hko
        obtain ⟨hr', hne_r, hev⟩ := hko
        obtain ⟨b, hlb⟩ := hking_ex r' hr'
        have hne_ab : a ≠ b := fun h => hne_r (by rw [h, hlb] at hla; cases hla; rfl)
        have hdir : orderDir N a b = orientedKingDir B r r' := by
          have hds := orderDir_spec N hne_ab
          have hcl : (match orientedKingDir B r r' with
              | .lt => Clause.b3 (N.color a) (N.color b)
              | .gt => Clause.b3 (N.color b) (N.color a)
              | .incomp => Clause.b2b (N.color a) (N.color b)) ∈ (buildInput S B).clauses :=
            mem_buildInput_pair (c₁ := N.color a) (c₂ := N.color b) (by
              unfold pairClausesAt
              change _ ∈ match lab a, lab b with | .king _, .king _ => _ | .ord .., .king _ => _ | .king _, .ord .. => _ | .ord .., .ord .. => _
              rw [hla, hlb]; simp only [Ne.symm hne_r, ite_false]
              cases orientedKingDir B r r' <;> simp)
          cases hd : orientedKingDir B r r'
          · rw [hd] at hcl; exact hds.1.mpr (hN _ hcl a b rfl rfl)
          · rw [hd] at hcl; exact hds.2.1.mpr (hN _ hcl b a rfl rfl)
          · rw [hd] at hcl; exact hds.2.2.mpr (hN _ hcl a b rfl rfl)
        have hbin : pairBin a b = orientedKingBin B r r' := by
          dsimp only [pairBin]; simp only [hne_ab, ite_false, hla, hlb]
        refine ⟨b, (evalPair_iff M hne_ab (collectPats S) (uOf a) (uOf b) (orderDir N a b)
          (pairBin a b) (hM_diag a) (hM_diag b) (hrelDir_orderDir hne_ab) (hM_pair hne_ab) _
          hβ_pats).mp ?_⟩
        simpa [uOf, hla, hlb, Label.orig, hdir, hbin] using hev
      | ord dir =>
        have hcl : witnessClause (N.color a) dir
            ((List.finRange (validLabels S B).length).filter fun c' =>
              match (validLabels S B)[c'.val] with
              | .ord _ _ _ _ (some (r', j', dir')) => (r' == r) && (j' == j) && (dir' == dir)
              | _ => false) ∈ (buildInput S B).clauses := by
          apply mem_buildInput_obl (c := N.color a) (j := j)
          unfold oblClausesAt; dsimp only
          change _ ∈ match lab a with | .king _ => _ | .ord .. => _
          rw [hla]; simp [hkt]
        have hget_wit : ∃ b : N.Domain, ∃ u' ph' sl' out',
            lab b = .ord u' ph' sl' out' (some (r, j, dir)) ∧
            a ≠ b ∧ orderDir N a b = dir := by
          cases dir
          · obtain ⟨b, hb, hlt⟩ := hN _ hcl a rfl
            simp only [List.mem_filter, List.mem_finRange, true_and] at hb
            cases hlb : lab b with
            | king _ => simp only [lab] at hlb; simp [hlb] at hb
            | ord u' ph' sl' out' inb' =>
              cases inb' with
              | none => simp only [lab] at hlb; simp [hlb] at hb
              | some p =>
                rcases p with ⟨r', j', dir'⟩
                simp only [lab] at hlb
                simp only [hlb, Bool.and_eq_true, beq_iff_eq] at hb
                rcases hb with ⟨⟨rfl, rfl⟩, rfl⟩
                have hne_ab : a ≠ b := fun h => N.irrefl a (h ▸ hlt)
                exact ⟨b, u', ph', sl', out', hlb, hne_ab, (orderDir_spec N hne_ab).1.mpr hlt⟩
          · obtain ⟨b, hb, hlt⟩ := hN _ hcl a rfl
            simp only [List.mem_filter, List.mem_finRange, true_and] at hb
            cases hlb : lab b with
            | king _ => simp only [lab] at hlb; simp [hlb] at hb
            | ord u' ph' sl' out' inb' =>
              cases inb' with
              | none => simp only [lab] at hlb; simp [hlb] at hb
              | some p =>
                rcases p with ⟨r', j', dir'⟩
                simp only [lab] at hlb
                simp only [hlb, Bool.and_eq_true, beq_iff_eq] at hb
                rcases hb with ⟨⟨rfl, rfl⟩, rfl⟩
                have hne_ab : a ≠ b := fun h => N.irrefl a (h ▸ hlt)
                exact ⟨b, u', ph', sl', out', hlb, hne_ab, (orderDir_spec N hne_ab).2.1.mpr hlt⟩
          · obtain ⟨b, hb, hinc⟩ := hN _ hcl a rfl
            simp only [List.mem_filter, List.mem_finRange, true_and] at hb
            cases hlb : lab b with
            | king _ => simp only [lab] at hlb; simp [hlb] at hb
            | ord u' ph' sl' out' inb' =>
              cases inb' with
              | none => simp only [lab] at hlb; simp [hlb] at hb
              | some p =>
                rcases p with ⟨r', j', dir'⟩
                simp only [lab] at hlb
                simp only [hlb, Bool.and_eq_true, beq_iff_eq] at hb
                rcases hb with ⟨⟨rfl, rfl⟩, rfl⟩
                exact ⟨b, u', ph', sl', out', hlb, hinc.1, (orderDir_spec N hinc.1).2.2.mpr hinc⟩
        obtain ⟨b, u', ph', sl', out', hlb, hne_ab, hdir_ab⟩ := hget_wit
        have hex_ok := hordKing_ex hlb hla
        have hbin : pairBin a b = flipBin (collectPats S) (Classical.choose hex_ok) := by
          dsimp only [pairBin, pickOrdKing]
          simp only [hne_ab, ite_false, hla, hlb, hex_ok, dite_true]
        have hspec_inb : ∀ τ, ordKingWitness S u' r out' (some (r, j, dir)) (orderDir N b a) τ = true →
            evalPair (collectPats S) r u' dir (flipBin (collectPats S) τ) S.obligations[j.val] = true := by
          intro τ hw
          simp only [ordKingWitness, beq_self_eq_true, ite_true, Bool.and_eq_true] at hw
          exact hw.2.2
        have hev : evalPair (collectPats S) r u' dir (pairBin a b) S.obligations[j.val] = true := by
          rw [hbin]; exact hspec_inb _ (Classical.choose_spec hex_ok)
        refine ⟨b, (evalPair_iff M hne_ab (collectPats S) (uOf a) (uOf b) (orderDir N a b)
          (pairBin a b) (hM_diag a) (hM_diag b) (hrelDir_orderDir hne_ab) (hM_pair hne_ab) _
          hβ_pats).mp ?_⟩
        simpa [uOf, hla, hlb, Label.orig, hdir_ab] using hev
    | ord u ph sl out inb =>
      have hmem_a : Label.ord u ph sl out inb ∈ validLabels S B := by
        rw [← hla]; exact List.getElem_mem (N.color a).isLt
      have hv := validLabels_ord_valid hmem_a
      simp only [validOrdLabel, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        List.mem_finRange, true_implies] at hv
      have hlen : out.length = S.obligations.length := hv.1.1.2
      have hj_check := hv.1.2 j
      have hget_some : out[j.val]? = some (out[j.val]'(by omega)) := List.getElem?_eq_getElem (by omega)
      cases hout : out[j.val]? with
      | none => rw [hget_some] at hout; cases hout
      | some tgt =>
        cases tgt with
        | self =>
          rw [hout] at hj_check
          refine ⟨a, (evalDiag_iff M a (uOf a) (hM_diag a) _).mp ?_⟩
          simpa [uOf, hla, Label.orig] using hj_check
        | king r dir =>
          rw [hout] at hj_check
          obtain ⟨b, hlb⟩ := hking_ex r ((beq_iff_eq ..).mp hj_check)
          have hne_ab : a ≠ b := fun h => by rw [h, hlb] at hla; cases hla
          have hex_ok := hordKing_ex hla hlb
          have hbin : pairBin a b = Classical.choose hex_ok := by
            dsimp only [pairBin, pickOrdKing]
            simp only [hne_ab, ite_false, hla, hlb, hex_ok, dite_true]
          have hspec_out : ∀ τ, ordKingWitness S u r out inb (orderDir N a b) τ = true →
              evalPair (collectPats S) u r (orderDir N a b) τ S.obligations[j.val] = true := by
            intro τ hw
            simp only [ordKingWitness, Bool.and_eq_true, List.all_eq_true,
              List.mem_finRange, true_implies] at hw
            have hjj := hw.1.2 j
            simp only [hout, beq_self_eq_true, ite_true, Bool.and_eq_true] at hjj
            exact hjj.2
          have hev : evalPair (collectPats S) u r (orderDir N a b) (pairBin a b) S.obligations[j.val] = true := by
            rw [hbin]; exact hspec_out _ (Classical.choose_spec hex_ok)
          refine ⟨b, (evalPair_iff M hne_ab (collectPats S) (uOf a) (uOf b) (orderDir N a b)
            (pairBin a b) (hM_diag a) (hM_diag b) (hrelDir_orderDir hne_ab) (hM_pair hne_ab) _
            hβ_pats).mp ?_⟩
          simpa [uOf, hla, hlb, Label.orig] using hev
        | ord dir =>
          have hex_y : ∃ y, ordWitProp a u ph j dir y := hord_wit_ex a u ph sl out inb j dir hla hout
          let b := Classical.choose hex_y
          have hsel : selOrd a j = some b := by
            dsimp only [selOrd, b]
            simp only [hla, hout, hex_y, dite_true]
          have hsp := hsel_spec a j b hsel
          obtain ⟨u1, _, _, _, _, dir1, u', ph', sl', out', inb', hla1, _, hlb, huses, hex_obl, hne_ab, hdir_ab⟩ := hsp
          have hu_eq : u1 = u := by rw [hla] at hla1; cases hla1; rfl
          subst u1
          have hfwd : ∃ j', selOrd a j' = some b := ⟨j, hsel⟩
          have hj_eq : Classical.choose hfwd = j := by
            have hsp2 := hsel_spec a (Classical.choose hfwd) b (Classical.choose_spec hfwd)
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, huses2, _, _, _⟩ := hsp2
            have heq := Sparse.same_pair_same_direction phaseOf slotOf huses2 huses
            exact Fin.ext (by omega)
          have hex_obl' : existsOrdObl S u u' (orderDir N a b) (Classical.choose hfwd) = true := by
            rw [hj_eq, hdir_ab]; exact hex_obl
          have hbin_ev : evalPair (collectPats S) u u' (orderDir N a b) (pairBin a b) S.obligations[j.val] = true := by
            dsimp only [pairBin, pickOrdObl]
            simp only [hne_ab, ite_false, hla, hlb, hfwd, dite_true, hex_obl']
            have hev2 := (Bool.and_eq_true .. |>.mp (Classical.choose_spec (List.any_eq_true.mp hex_obl')).2).2
            simpa only [hj_eq] using hev2
          refine ⟨b, (evalPair_iff M hne_ab (collectPats S) (uOf a) (uOf b) (orderDir N a b)
            (pairBin a b) (hM_diag a) (hM_diag b) (hrelDir_orderDir hne_ab) (hM_pair hne_ab) _
            hβ_pats).mp ?_⟩
          simpa [uOf, hla, hlb, Label.orig] using hbin_ev

end Soundness

/-! ### 7. Completeness: finite fiber cloning into a sparse B1–B10 model -/

section Completeness

private noncomputable def modelUnary {σ : Signature} (M : Model.{0} σ) (a : M.Domain) :
    Fin (2 ^ σ.length) := by
  classical
  exact packBits σ.length (fun r => decide (M.rel r (fun _ => a)))

private theorem modelUnary_bit {σ : Signature} (M : Model.{0} σ) (a : M.Domain)
    (r : Fin σ.length) :
    (modelUnary M a).val.testBit r.val = true ↔ M.rel r (fun _ => a) := by
  classical
  unfold modelUnary
  rw [testBit_packBits]
  simp

private noncomputable def modelBin {σ : Signature} (M : Model.{0} σ) (pats : List (Pattern σ))
    (a b : M.Domain) : Fin (2 ^ pats.length) := by
  classical
  exact packBits pats.length fun i =>
    let p := pats[i.val]
    decide (M.rel p.rel (fun k => if p.argY[k.val]?.getD false then b else a))

private theorem modelBin_bit {σ : Signature} (M : Model.{0} σ) {pats : List (Pattern σ)}
    (hnd : pats.Nodup) (a b : M.Domain) (r : Fin σ.length) (args : Fin (σ.get r) → Var)
    (hmem : Pattern.ofArgs r args ∈ pats) :
    binBit pats (modelBin M pats a b) (Pattern.ofArgs r args) = true ↔
      M.rel r (fun i => assignPair a b (args i)) := by
  classical
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  rw [← hget, binBit_getElem hnd (modelBin M pats a b) ⟨idx, hidx⟩]
  unfold modelBin
  rw [testBit_packBits]
  dsimp only
  rw [decide_eq_true_eq]
  have hrel : pats[idx].rel = r := by rw [hget]; rfl
  have hfn : ∀ (h : pats[idx].rel = r),
      M.rel pats[idx].rel (fun k => if pats[idx].argY[k.val]?.getD false then b else a) ↔
      M.rel r (fun i => assignPair a b (args i)) := by
    intro h
    have hargY : pats[idx].argY = (List.finRange (σ.get r)).map (fun i => args i == .y) := by
      rw [hget]; rfl
    subst h
    have heq : (fun k : Fin (σ.get pats[idx].rel) =>
        if pats[idx].argY[k.val]?.getD false then b else a) =
        (fun i => assignPair a b (args i)) := by
      funext k
      rw [hargY, List.getElem?_map, List.getElem?_eq_getElem (by simp)]
      simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.map_some, Option.getD_some]
      cases args k <;> rfl
    rw [heq]
  exact hfn hrel

private theorem modelBin_flip {σ : Signature} (M : Model.{0} σ) {pats : List (Pattern σ)}
    (hnd : pats.Nodup) (hclosed : ∀ p ∈ pats, p.flip ∈ pats)
    (hlen : ∀ p ∈ pats, p.argY.length = σ.get p.rel) (a b : M.Domain) :
    flipBin pats (modelBin M pats a b) = modelBin M pats b a := by
  classical
  apply fin_eq_of_testBit
  intro i
  rw [← binBit_getElem hnd (flipBin pats (modelBin M pats a b)) i,
      binBit_flipBin hnd _ (List.getElem_mem i.isLt),
      ← binBit_getElem hnd (modelBin M pats b a) i]
  have hflip_mem : pats[i.val].flip ∈ pats := hclosed _ (List.getElem_mem i.isLt)
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hflip_mem
  rw [← hget, binBit_getElem hnd (modelBin M pats a b) ⟨j, hj⟩,
      binBit_getElem hnd (modelBin M pats b a) i]
  unfold modelBin
  rw [testBit_packBits, testBit_packBits]
  dsimp only
  have hpi : pats[i.val].argY.length = σ.get pats[i.val].rel := hlen _ (List.getElem_mem i.isLt)
  have heq : pats[j] = pats[i.val].flip := hget
  have hrel : pats[j].rel = pats[i.val].rel := by rw [heq]; rfl
  have hprop : M.rel pats[j].rel (fun k => if pats[j].argY[k.val]?.getD false then b else a) ↔
      M.rel pats[i.val].rel (fun k => if pats[i.val].argY[k.val]?.getD false then a else b) := by
    have hargY : pats[j].argY = pats[i.val].argY.map (!·) := by rw [heq]; rfl
    generalize hpr : pats[j].rel = rj at hrel ⊢
    subst hrel
    have hf : (fun k : Fin (σ.get pats[i.val].rel) => if pats[j].argY[k.val]?.getD false then b else a) =
        (fun k => if pats[i.val].argY[k.val]?.getD false then a else b) := by
      funext k
      have hk : k.val < pats[i.val].argY.length := by rw [hpi]; exact k.isLt
      rw [hargY, List.getElem?_map, List.getElem?_eq_getElem hk]
      cases pats[i.val].argY[k.val]'hk <;> rfl
    rw [hf]
  exact congrArg (fun P => @decide P (Classical.propDecidable P)) (propext hprop)

private theorem collectPats_argY_len (S : ScottForm) :
    ∀ p ∈ collectPats S, p.argY.length = S.sig.get p.rel := by
  have hqf : ∀ (q : QFFormula S.sig), ∀ p ∈ collectPatsQF q, p.argY.length = S.sig.get p.rel := by
    intro q
    induction q with
    | falsum | eq | lt => simp [collectPatsQF]
    | rel r args =>
      intro p hp
      simp only [collectPatsQF] at hp
      split at hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp [Pattern.ofArgs, Pattern.flip]
      · simp at hp
    | neg p ih => exact ih
    | and p q ip iq =>
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact ip x h1
      · exact iq x h2
  intro p hp
  rw [collectPats, mem_dedup] at hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact hqf S.univ p h1
  · obtain ⟨β, _, hβ⟩ := List.mem_flatMap.mp h2
    exact hqf β p hβ

private noncomputable def modelDir {σ : Signature} (M : Model.{0} σ) (a b : M.Domain) : Dir := by
  classical
  exact if M.lt a b then .lt else if M.lt b a then .gt else .incomp

private theorem modelDir_rel {σ : Signature} (M : Model.{0} σ) {a b : M.Domain} (hne : a ≠ b) :
    relDir M a b (modelDir M a b) := by
  classical
  unfold modelDir relDir
  by_cases h1 : M.lt a b
  · simp [h1]
  · by_cases h2 : M.lt b a
    · simp [h1, h2]
    · simp [h1, h2, hne]

private theorem modelDir_flip {σ : Signature} (M : Model.{0} σ) (a b : M.Domain) :
    modelDir M b a = (modelDir M a b).flip := by
  classical
  unfold modelDir
  by_cases h1 : M.lt a b
  · have h2 : ¬ M.lt b a := fun h => M.irrefl a (M.trans h1 h)
    simp [h1, h2, Dir.flip]
  · by_cases h2 : M.lt b a
    · simp [h1, h2, Dir.flip]
    · simp [h1, h2, Dir.flip]

private def optIdx {U d : Nat} : Option (Fin U × Fin d × Dir) → Nat
  | none => 0
  | some (r, j, dir) => 1 + (r.val * d + j.val) * 3 + (match dir with | .lt => 0 | .gt => 1 | .incomp => 2)

private theorem optIdx_inj {U d : Nat} {x y : Option (Fin U × Fin d × Dir)}
    (h : optIdx x = optIdx y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some p => rcases p with ⟨r, j, dir⟩; dsimp only [optIdx] at h; omega
  | some p =>
    cases y with
    | none => rcases p with ⟨r, j, dir⟩; dsimp only [optIdx] at h; omega
    | some q =>
      rcases p with ⟨r1, j1, d1⟩; rcases q with ⟨r2, j2, d2⟩
      simp only [optIdx] at h
      have hd_eq : d1 = d2 := by
        cases d1 <;> cases d2 <;> first | rfl | (dsimp only at h; omega)
      subst hd_eq
      have hp_eq : r1.val * d + j1.val = r2.val * d + j2.val := by
        cases d1 <;> simp at h <;> omega
      have hj1 := j1.isLt; have hj2 := j2.isLt
      have hr_eq : r1 = r2 := Fin.ext (by
        have h1 : (r1.val * d + j1.val) / d = r1.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj1, Nat.add_zero]
        have h2 : (r2.val * d + j2.val) / d = r2.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj2, Nat.add_zero]
        rw [← h1, ← h2, hp_eq])
      subst hr_eq
      have hj_eq : j1 = j2 := Fin.ext (by omega)
      subst hj_eq; rfl

private def fibIdx {U d : Nat} (t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir)) : Nat :=
  (optIdx t.2.2 * (d + 1) + t.2.1.val) * 3 + t.1.val

private theorem fibIdx_inj {U d : Nat} {t₁ t₂ : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir)}
    (h : fibIdx t₁ = fibIdx t₂) : t₁ = t₂ := by
  rcases t₁ with ⟨p1, s1, o1⟩; rcases t₂ with ⟨p2, s2, o2⟩
  simp only [fibIdx] at h
  have hp1 := p1.isLt; have hp2 := p2.isLt
  have hs1 := s1.isLt; have hs2 := s2.isLt
  have hp_eq : p1 = p2 := Fin.ext (by omega)
  subst hp_eq
  have hmid : optIdx o1 * (d + 1) + s1.val = optIdx o2 * (d + 1) + s2.val := by omega
  have hs_eq : s1 = s2 := Fin.ext (by
    have h1 : (optIdx o1 * (d + 1) + s1.val) % (d + 1) = s1.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs1]
    have h2 : (optIdx o2 * (d + 1) + s2.val) % (d + 1) = s2.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs2]
    rw [← h1, ← h2, hmid])
  subst hs_eq
  have ho_eq : o1 = o2 := optIdx_inj (by
    have h1 : optIdx o1 * (d + 1) = optIdx o2 * (d + 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) h1)
  subst ho_eq; rfl

set_option maxHeartbeats 400000 in
theorem completeness (S : ScottForm) :
    ScottSat.{0} S → ∃ B : BranchSpec S, validBranch S B = true ∧ Decision.NormalSat (buildInput S B) := by
  classical
  rintro ⟨M, huniv, hobl⟩
  let U := 2 ^ S.sig.length
  let d := S.obligations.length
  let pats := collectPats S
  have hnd := collectPats_nodup S
  have hpats_cl : ∀ p ∈ pats, p.flip ∈ pats := fun _ => collectPats_flip_closed S
  have hlen := collectPats_argY_len S
  let status : Fin U → UStatus := fun u =>
    if ¬ ∃ a : M.Domain, modelUnary M a = u then .empty
    else if ∀ a b : M.Domain, modelUnary M a = u → modelUnary M b = u → a = b then .king
    else .ordinary
  have hking_ex_M : ∀ r, status r = .king → ∃ a : M.Domain, modelUnary M a = r := by
    intro r hr
    unfold status at hr
    by_cases he : ¬ ∃ a : M.Domain, modelUnary M a = r
    · simp [he] at hr
    · exact Classical.not_not.mp he
  have hking_uniq_M : ∀ r, status r = .king → ∀ a b, modelUnary M a = r → modelUnary M b = r → a = b := by
    intro r hr
    unfold status at hr
    by_cases he : ¬ ∃ a : M.Domain, modelUnary M a = r
    · simp [he] at hr
    · simp only [he, ite_false] at hr
      split at hr
      · assumption
      · cases hr
  let kingPt (r : Fin U) (hr : status r = .king) : M.Domain :=
    Classical.choose (hking_ex_M r hr)
  have hkingPt_u : ∀ r (hr : status r = .king), modelUnary M (kingPt r hr) = r :=
    fun r hr => Classical.choose_spec (hking_ex_M r hr)
  -- Pick a witness `wit a j` in `M` for every point `a` and obligation `j`.
  let wit (a : M.Domain) (j : Fin d) : M.Domain :=
    Classical.choose (hobl S.obligations[j.val] (List.getElem_mem j.isLt) a)
  have hwit_holds : ∀ a (j : Fin d),
      QFFormula.Holds M (assignPair a (wit a j)) S.obligations[j.val] :=
    fun a j => Classical.choose_spec (hobl S.obligations[j.val] (List.getElem_mem j.isLt) a)
  -- Build the branch specification `B` extracted from `M`.
  let B : BranchSpec S := {
    status := status
    kingDir := fun r₁ r₂ =>
      if h : status r₁ = .king ∧ status r₂ = .king then
        modelDir M (kingPt r₁ h.1) (kingPt r₂ h.2)
      else .incomp
    kingBin := fun r₁ r₂ =>
      if h : status r₁ = .king ∧ status r₂ = .king then
        modelBin M pats (kingPt r₁ h.1) (kingPt r₂ h.2)
      else ⟨0, Nat.pow_pos (by decide)⟩
    kingObl := fun r j =>
      if hr : status r = .king then
        let a := kingPt r hr
        let b := wit a j
        if b = a then .self
        else if status (modelUnary M b) = .king then .king (modelUnary M b)
        else .ord (modelDir M a b)
      else .self
  }
  -- Helper: `validPair` holds for any distinct `a ≠ b` in `M`.
  have hvp_M : ∀ {a b : M.Domain}, a ≠ b →
      validPair S pats (modelUnary M a) (modelUnary M b) (modelDir M a b) (modelBin M pats a b) = true := by
    intro a b hne
    have hzero : zeroAgree (modelUnary M a) (modelUnary M b) = true := by
      simp only [zeroAgree, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
        bne_iff_ne, beq_iff_eq]
      intro r
      by_cases h0 : S.sig.get r = 0
      · right
        have hfn : (fun _ : Fin (S.sig.get r) => a) = (fun _ => b) := by
          funext i; exact False.elim (Nat.not_lt_zero i.val (h0 ▸ i.isLt))
        have hiff : M.rel r (fun _ => a) ↔ M.rel r (fun _ => b) := by rw [hfn]
        cases h1 : (modelUnary M a).val.testBit r.val <;> cases h2 : (modelUnary M b).val.testBit r.val
        · rfl
        · exact False.elim (by have := (modelUnary_bit M a r).mpr (hiff.mpr ((modelUnary_bit M b r).mp h2)); simp [h1] at this)
        · exact False.elim (by have := (modelUnary_bit M b r).mpr (hiff.mp ((modelUnary_bit M a r).mp h1)); simp [h2] at this)
        · rfl
      · exact Or.inl h0
    have hu1 : evalPair pats (modelUnary M a) (modelUnary M b) (modelDir M a b)
        (modelBin M pats a b) S.univ = true :=
      (evalPair_iff M hne pats _ _ _ _ (modelUnary_bit M a) (modelUnary_bit M b)
        (modelDir_rel M hne) (fun r args _ hm => modelBin_bit M hnd a b r args hm) S.univ
        (fun p hp => by rw [show pats = collectPats S from rfl, collectPats, mem_dedup]; exact List.mem_append_left _ hp)).mpr
        (huniv a b)
    have hu2 : evalPair pats (modelUnary M b) (modelUnary M a) (modelDir M a b).flip
        (flipBin pats (modelBin M pats a b)) S.univ = true := by
      rw [← modelDir_flip, modelBin_flip M hnd hpats_cl hlen]
      exact (evalPair_iff M (Ne.symm hne) pats _ _ _ _ (modelUnary_bit M b) (modelUnary_bit M a)
        (modelDir_rel M (Ne.symm hne)) (fun r args _ hm => modelBin_bit M hnd b a r args hm) S.univ
        (fun p hp => by rw [show pats = collectPats S from rfl, collectPats, mem_dedup]; exact List.mem_append_left _ hp)).mpr
        (huniv b a)
    simp [validPair, hzero, hu1, hu2]
  have hvd_M : ∀ a : M.Domain, validDiag S (modelUnary M a) = true := fun a =>
    (evalDiag_iff M a (modelUnary M a) (modelUnary_bit M a) S.univ).mpr (huniv a a)
  have hbeta_M : ∀ {a b : M.Domain} (hne : a ≠ b) (j : Fin d),
      QFFormula.Holds M (assignPair a b) S.obligations[j.val] →
      evalPair pats (modelUnary M a) (modelUnary M b) (modelDir M a b) (modelBin M pats a b)
        S.obligations[j.val] = true := by
    intro a b hne j hholds
    exact (evalPair_iff M hne pats _ _ _ _ (modelUnary_bit M a) (modelUnary_bit M b)
      (modelDir_rel M hne) (fun r args _ hm => modelBin_bit M hnd a b r args hm) S.obligations[j.val]
      (fun p hp => by
        rw [show pats = collectPats S from rfl, collectPats, mem_dedup]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem j.isLt, hp⟩))).mpr hholds
  have hkingDir_eq : ∀ {r₁ r₂ : Fin U} (h1 : status r₁ = .king) (h2 : status r₂ = .king)
      (hne : r₁ ≠ r₂), orientedKingDir B r₁ r₂ = modelDir M (kingPt r₁ h1) (kingPt r₂ h2) := by
    intro r₁ r₂ h1 h2 hne
    unfold orientedKingDir
    by_cases hlt : r₁.val < r₂.val
    · simp [B, hlt, h1, h2]
    · simp only [B, hlt, ite_false, h1, h2, and_self, dite_true]
      rw [modelDir_flip, Dir.flip_flip]
  have hkingBin_eq : ∀ {r₁ r₂ : Fin U} (h1 : status r₁ = .king) (h2 : status r₂ = .king)
      (hne : r₁ ≠ r₂), orientedKingBin B r₁ r₂ = modelBin M pats (kingPt r₁ h1) (kingPt r₂ h2) := by
    intro r₁ r₂ h1 h2 hne
    unfold orientedKingBin
    by_cases hlt : r₁.val < r₂.val
    · simp [B, hlt, h1, h2]
    · simp only [B, hlt, ite_false, h1, h2, and_self, dite_true]
      exact modelBin_flip M hnd hpats_cl hlen _ _
  -- Check `validBranch S B = true`.
  have hvalidB : validBranch S B = true := by
    unfold validBranch
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_filter,
      List.mem_finRange, true_and, true_implies, beq_iff_eq, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨a0⟩ := M.nonempty
      refine ⟨modelUnary M a0, fun he => ?_⟩
      change status (modelUnary M a0) = .empty at he
      unfold status at he
      split at he
      · rename_i hne; exact hne ⟨a0, rfl⟩
      · split at he <;> cases he
    · intro r hr
      have := hvd_M (kingPt r hr)
      rwa [hkingPt_u r hr] at this
    · intro r₁ hr₁ r₂ hr₂
      by_cases hlt : r₁.val < r₂.val
      · right
        have hne_pt : kingPt r₁ hr₁ ≠ kingPt r₂ hr₂ := fun h => by
          have := congrArg (modelUnary M) h
          rw [hkingPt_u r₁ hr₁, hkingPt_u r₂ hr₂] at this
          have := congrArg Fin.val this; omega
        dsimp only [B] at hr₁ hr₂ ⊢
        simp only [hr₁, hr₂, and_self, dite_true]
        simpa [hkingPt_u r₁ hr₁, hkingPt_u r₂ hr₂] using hvp_M hne_pt
      · left; simp [hlt]
    · intro r hr j
      dsimp only [B] at hr ⊢
      simp only [hr, dite_true]
      by_cases hself : wit (kingPt r hr) j = kingPt r hr
      · simp only [hself, ite_true]
        have hh := hwit_holds (kingPt r hr) j
        rw [hself] at hh
        simpa [hkingPt_u r hr] using (evalDiag_iff M (kingPt r hr) (modelUnary M (kingPt r hr))
          (modelUnary_bit M _) S.obligations[j.val]).mpr hh
      · simp only [hself, ite_false]
        by_cases hwk : status (modelUnary M (wit (kingPt r hr) j)) = .king
        · simp only [hwk, ite_true, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, bne_iff_ne]
          have hne_r : modelUnary M (wit (kingPt r hr) j) ≠ r := fun heq =>
            hself (hking_uniq_M r hr _ _ heq (hkingPt_u r hr))
          have hpt : kingPt (modelUnary M (wit (kingPt r hr) j)) hwk = wit (kingPt r hr) j :=
            hking_uniq_M _ hwk _ _ (hkingPt_u _ hwk) rfl
          refine ⟨hne_r, ?_⟩
          rw [hkingDir_eq hr hwk (Ne.symm hne_r), hkingBin_eq hr hwk (Ne.symm hne_r), hpt]
          simpa [hkingPt_u r hr] using hbeta_M (Ne.symm hself) j (hwit_holds (kingPt r hr) j)
        · simp [hwk]
  -- Now construct the finite-fiber B1–B10 model over `M`!
  -- Outbound choices of any point `a` in `M`.
  let outOf (a : M.Domain) : List (OrdTarget U) :=
    (List.finRange d).map fun j =>
      let b := wit a j
      if b = a then .self
      else if status (modelUnary M b) = .king then .king (modelUnary M b) (modelDir M a b)
      else .ord (modelDir M a b)
  -- For an ordinary point `a`, check if `a` can serve as an inbound tag `inb`.
  let validInb (a : M.Domain) (inb : Option (Fin U × Fin d × Dir)) : Prop :=
    match inb with
    | none => True
    | some (r, j, dir) =>
        ∃ hr : status r = .king, wit (kingPt r hr) j = a ∧ B.kingObl r j = .ord dir
  -- Fiber type for each `a : M.Domain`.
  let FiberPoint (a : M.Domain) : Type :=
    if status (modelUnary M a) = .king then Unit
    else { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb a t.2.2 }
  -- Base ColoredOrder on `M.Domain` (1-color dummy, since we recolor after `Fibers.sum`).
  let Mbase : ColoredOrder.{0} 1 := {
    Domain := M.Domain
    nonempty := M.nonempty
    color := fun _ => ⟨0, by decide⟩
    lt := M.lt
    irrefl := M.irrefl
    trans := M.trans
  }
  let F : Fibers.{0, 0} Mbase := {
    Point := FiberPoint
    nonempty := fun a => by
      by_cases hk : status (modelUnary M a) = .king
      · change Nonempty (if status (modelUnary M a) = .king then Unit else _)
        simp only [hk, ite_true]; exact ⟨()⟩
      · change Nonempty (if status (modelUnary M a) = .king then Unit else _)
        simp only [hk, ite_false]; exact ⟨⟨(0, ⟨0, Nat.succ_pos _⟩, none), trivial⟩⟩
    lt := fun a p q =>
      if hk : status (modelUnary M a) = .king then False
      else if existsOrdOrd S (modelUnary M a) (modelUnary M a) .incomp then False
      else
        fibIdx (cast (by simp [FiberPoint, hk]) p :
          { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb a t.2.2 }).1 <
        fibIdx (cast (by simp [FiberPoint, hk]) q :
          { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb a t.2.2 }).1
    irrefl := fun a p => by
      by_cases hk : status (modelUnary M a) = .king
      · simp [hk]
      · by_cases hi : existsOrdOrd S (modelUnary M a) (modelUnary M a) .incomp
        · simp [hk, hi]
        · simp only [hk, hi, dite_false, Bool.false_eq_true, ite_false]; exact Nat.lt_irrefl _
    trans := fun a {p q r} hpq hqr => by
      by_cases hk : status (modelUnary M a) = .king
      · simp [hk] at hpq
      · by_cases hi : existsOrdOrd S (modelUnary M a) (modelUnary M a) .incomp
        · simp [hk, hi] at hpq
        · simp only [hk, hi, dite_false, Bool.false_eq_true, ite_false] at hpq hqr ⊢
          exact Nat.lt_trans hpq hqr
  }
  -- Assign a label in `validLabels S B` to every point in `F.sum.Domain`.
  let labOfPt (p : F.sum.Domain) : Label U d :=
    if hk : status (modelUnary M p.1) = .king then
      .king (modelUnary M p.1)
    else
      let t := (cast (by simp [F, FiberPoint, hk]) p.2 :
        { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb p.1 t.2.2 }).1
      .ord (modelUnary M p.1) t.1 t.2.1 (outOf p.1) t.2.2
  have hlab_mem : ∀ p : F.sum.Domain, labOfPt p ∈ validLabels S B := by
    intro p
    dsimp only [labOfPt]
    by_cases hk : status (modelUnary M p.1) = .king
    · simp only [hk, dite_true]
      exact validLabels_king_mem hk
    · simp only [hk, dite_false]
      have hord : status (modelUnary M p.1) = .ordinary := by
        unfold status at hk ⊢
        have hex : ∃ a, modelUnary M a = modelUnary M p.1 := ⟨p.1, rfl⟩
        have hne_ex : ¬ (¬ ∃ a, modelUnary M a = modelUnary M p.1) := fun hn => hn hex
        simp only [hne_ex, ite_false] at hk ⊢
        split at hk
        · exact False.elim (hk rfl)
        · rename_i hnu
          rw [ite_eq_right_iff]; exact fun h => False.elim (hnu h)
      let tsub : { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb p.1 t.2.2 } :=
        cast (by simp [F, FiberPoint, hk]) p.2
      have hval : validOrdLabel S B (modelUnary M p.1) (outOf p.1) tsub.1.2.2 = true := by
        unfold validOrdLabel
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies]
        refine ⟨⟨⟨⟨hord, hvd_M p.1⟩, by simp [outOf, d]⟩, fun j => ?_⟩, ?_⟩
        · have hget : (outOf p.1)[j.val]? = some (
              if wit p.1 j = p.1 then .self
              else if status (modelUnary M (wit p.1 j)) = .king then
                .king (modelUnary M (wit p.1 j)) (modelDir M p.1 (wit p.1 j))
              else .ord (modelDir M p.1 (wit p.1 j))) := by
            unfold outOf
            rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [d] : j.val < (List.finRange d).length)]
            simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.map_some]
          rw [hget]
          by_cases hs : wit p.1 j = p.1
          · simp only [hs, ite_true]
            have hh := hwit_holds p.1 j; rw [hs] at hh
            exact (evalDiag_iff M p.1 (modelUnary M p.1) (modelUnary_bit M p.1) _).mpr hh
          · simp only [hs, ite_false]
            by_cases hwk : status (modelUnary M (wit p.1 j)) = .king
            · simp [B, hwk]
            · simp [hwk]
        · cases hinb : tsub.1.2.2 with
          | none => rfl
          | some q =>
            rcases q with ⟨r, j, dir⟩
            have hvi := tsub.2
            rw [hinb] at hvi
            obtain ⟨hr, _, hko⟩ := hvi
            have hBst : B.status r = .king := hr
            simp [hBst, hko]
      apply List.mem_append_right
      simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        List.mem_filterMap]
      refine ⟨modelUnary M p.1, by simp [B, hord], tsub.1.1, tsub.1.2.1, outOf p.1, ?_, tsub.1.2.2, ?_, ?_⟩
      · exact mem_enumLists.mpr ⟨by simp [outOf, d], fun x _ => OrdTarget.mem_all x⟩
      · cases hinb : tsub.1.2.2 with
        | none => exact List.mem_cons_self ..
        | some q =>
          rcases q with ⟨r, j, dir⟩
          have hvi := tsub.2; rw [hinb] at hvi
          obtain ⟨hr, _, hko⟩ := hvi
          apply List.mem_cons_of_mem
          simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, List.mem_filterMap]
          have hBst : B.status r = .king := hr
          exact ⟨r, by simp [hBst], j, by simp [hko]⟩
      · simp [hval, tsub]
  let colorOfPt (p : F.sum.Domain) : Fin (validLabels S B).length :=
    ⟨Classical.choose (List.mem_iff_getElem.mp (hlab_mem p)),
     (Classical.choose_spec (List.mem_iff_getElem.mp (hlab_mem p))).1⟩
  have hcolor_get : ∀ p, (validLabels S B)[(colorOfPt p).val] = labOfPt p :=
    fun p => (Classical.choose_spec (List.mem_iff_getElem.mp (hlab_mem p))).2
  let N : ColoredOrder.{0} (validLabels S B).length := {
    Domain := F.sum.Domain
    nonempty := F.sum.nonempty
    color := colorOfPt
    lt := F.sum.lt
    irrefl := F.sum.irrefl
    trans := F.sum.trans
  }
  -- Helper: when `p.1 ≠ q.1`, `N.lt p q ↔ M.lt p.1 q.1`.
  have hlt_diff : ∀ {p q : N.Domain}, p.1 ≠ q.1 → (N.lt p q ↔ M.lt p.1 q.1) :=
    fun h => F.between_fibers h
  have hinc_diff : ∀ {p q : N.Domain}, Incomparable Mbase p.1 q.1 → Incomparable N p q :=
    fun h => F.incomparable_lifts h
  -- Helper: `ordKingWitness` holds for any ordinary point `a` and king `r` in `M`.
  have hordKing_M : ∀ {a : M.Domain} (hna : status (modelUnary M a) ≠ .king)
      {r : Fin U} (hr : status r = .king) (inb : Option (Fin U × Fin d × Dir))
      (hvi : validInb a inb),
      ordKingWitness S (modelUnary M a) r (outOf a) inb
        (modelDir M a (kingPt r hr)) (modelBin M pats a (kingPt r hr)) = true := by
    intro a hna r hr inb hvi
    have hne : a ≠ kingPt r hr := fun h => hna (by rw [h, hkingPt_u r hr]; exact hr)
    unfold ordKingWitness
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [hkingPt_u r hr] using hvp_M hne
    · intro j
      have hget : (outOf a)[j.val]? = some (
          if wit a j = a then .self
          else if status (modelUnary M (wit a j)) = .king then
            .king (modelUnary M (wit a j)) (modelDir M a (wit a j))
          else .ord (modelDir M a (wit a j))) := by
        unfold outOf
        rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [d] : j.val < (List.finRange d).length)]
        simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.map_some]
      rw [hget]
      by_cases hs : wit a j = a
      · simp [hs]
      · simp only [hs, ite_false]
        by_cases hwk : status (modelUnary M (wit a j)) = .king
        · simp only [hwk, ite_true]
          by_cases heq : modelUnary M (wit a j) = r
          · have hpt : wit a j = kingPt r hr := hking_uniq_M r hr _ _ heq (hkingPt_u r hr)
            simp only [heq, beq_self_eq_true, ite_true, Bool.and_eq_true, beq_iff_eq]
            rw [hpt]
            refine ⟨rfl, ?_⟩
            have hh := hwit_holds a j; rw [hpt] at hh
            simpa [hkingPt_u r hr] using hbeta_M hne j hh
          · simp [heq]
        · simp [hwk]
    · cases inb with
      | none => rfl
      | some q =>
        rcases q with ⟨r', j, dir'⟩
        by_cases heq : r' = r
        · subst r'
          obtain ⟨hr', hwit, hko⟩ := hvi
          have hdir' : dir' = modelDir M (kingPt r hr) a := by
            dsimp only [B] at hko
            simp only [hr, dite_true, hwit, hne, hna, ite_false] at hko
            cases hko; rfl
          simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, beq_iff_eq]
          refine ⟨by rw [hdir', modelDir_flip, Dir.flip_flip], ?_⟩
          rw [modelBin_flip M hnd hpats_cl hlen, hdir']
          have hh := hwit_holds (kingPt r hr) j; rw [hwit] at hh
          simpa [hkingPt_u r hr] using hbeta_M (Ne.symm hne) j hh
        · simp [heq]
  have hlab_of_color : ∀ {p : N.Domain} {c : Fin (validLabels S B).length},
      N.color p = c → labOfPt p = (validLabels S B)[c.val] := by
    intro p c hc
    rw [← hcolor_get p]
    change (validLabels S B)[(N.color p).val] = _
    cases hc; rfl
  -- Helper: `labOfPt p = .king r` iff `p.1 = kingPt r hr`.
  have hpt_king : ∀ {p : N.Domain} {r : Fin U}, labOfPt p = .king r →
      ∃ hr : status r = .king, p.1 = kingPt r hr := by
    intro p r hp
    dsimp only [labOfPt] at hp
    split at hp
    · rename_i hk
      cases hp
      exact ⟨hk, hking_uniq_M _ hk _ _ rfl (hkingPt_u _ hk)⟩
    · cases hp
  -- Helper: `labOfPt p = .ord u ph sl out inb` gives `u = modelUnary M p.1`, `out = outOf p.1`, etc.
  have hpt_ord : ∀ {p : N.Domain} {u ph sl out inb}, labOfPt p = .ord u ph sl out inb →
      status (modelUnary M p.1) ≠ .king ∧ modelUnary M p.1 = u ∧ outOf p.1 = out ∧ validInb p.1 inb := by
    intro p u ph sl out inb hp
    dsimp only [labOfPt] at hp
    split at hp
    · cases hp
    · rename_i hnk
      cases hp
      exact ⟨hnk, rfl, rfl, (cast (by simp [F, FiberPoint, hnk]) p.2 :
        { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb p.1 t.2.2 }).2⟩
  -- Prove `Models (buildInput S B) N`.
  refine ⟨B, hvalidB, N, ?_⟩
  intro cl hcl
  dsimp only [buildInput, buildClauses] at hcl
  rcases List.mem_append.mp hcl with h12 | hoblCl
  · rcases List.mem_append.mp h12 with hkingSelf | hpairCl
    · -- King uniqueness (`b1`) and existence (`b10`).
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at hkingSelf
      rcases hkingSelf with ⟨c, hc⟩
      cases hlc : (validLabels S B)[c.val] with
      | ord _ _ _ _ _ => simp [hlc] at hc
      | king r =>
        simp only [hlc, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · intro p q hp hq
          have hlp : labOfPt p = .king r := (hlab_of_color hp).trans hlc
          have hlq : labOfPt q = .king r := (hlab_of_color hq).trans hlc
          obtain ⟨hr, hp1⟩ := hpt_king hlp
          obtain ⟨_, hq1⟩ := hpt_king hlq
          have h1 : p.1 = q.1 := hp1.trans hq1.symm
          rcases p with ⟨a, pa⟩; rcases q with ⟨b, qb⟩
          dsimp at h1; subst b
          have hk : status (modelUnary M a) = .king := by
            have : a = kingPt r hr := hp1
            rw [this, hkingPt_u r hr]; exact hr
          have hU : F.Point a = Unit := by simp [F, FiberPoint, hk]
          have hpeq : pa = qb := by
            have : ∀ {α : Type} (h : α = Unit) (x y : α), x = y := fun h x y => by subst h; cases x; cases y; rfl
            exact this hU pa qb
          rw [hpeq]
        · have hr : status r = .king := validLabels_king_status (hlc ▸ List.getElem_mem c.isLt)
          let a := kingPt r hr
          have hka : status (modelUnary M a) = .king := by rw [hkingPt_u r hr]; exact hr
          let pa : F.Point a := cast (by simp [F, FiberPoint, hka]) ()
          refine ⟨⟨a, pa⟩, List.mem_cons.mpr (Or.inl ?_)⟩
          apply king_unique_color (r := r) _ hlc
          change (validLabels S B)[(colorOfPt ⟨a, pa⟩).val] = .king r
          rw [hcolor_get ⟨a, pa⟩]
          dsimp only [labOfPt]
          simp only [a, hkingPt_u r hr, hr, dite_true]
    · -- Pairwise universal constraints.
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at hpairCl
      rcases hpairCl with ⟨c₁, c₂, hcl⟩
      unfold pairClausesAt at hcl
      cases hlc1 : (validLabels S B)[c₁.val] with
      | king r₁ =>
        cases hlc2 : (validLabels S B)[c₂.val] with
        | ord _ _ _ _ _ => simp [hlc1, hlc2] at hcl
        | king r₂ =>
          simp only [hlc1, hlc2] at hcl
          split at hcl
          · simp at hcl
          · rename_i hne_r
            have hr1 : status r₁ = .king := validLabels_king_status (hlc1 ▸ List.getElem_mem c₁.isLt)
            have hr2 : status r₂ = .king := validLabels_king_status (hlc2 ▸ List.getElem_mem c₂.isLt)
            have hne_pt : kingPt r₁ hr1 ≠ kingPt r₂ hr2 := fun h =>
              hne_r (by rw [← hkingPt_u r₁ hr1, ← hkingPt_u r₂ hr2, h])
            have hmd := hkingDir_eq hr1 hr2 hne_r
            have hrel := modelDir_rel M hne_pt
            cases hd : orientedKingDir B r₁ r₂
            · simp only [hd, List.mem_cons, List.not_mem_nil, or_false] at hcl
              subst hcl
              intro p q hp hq
              obtain ⟨_, hp1⟩ := hpt_king ((hlab_of_color hp).trans hlc1)
              obtain ⟨_, hq1⟩ := hpt_king ((hlab_of_color hq).trans hlc2)
              rw [hlt_diff (by rw [hp1, hq1]; exact hne_pt), hp1, hq1]
              rw [← hmd, hd] at hrel; exact hrel
            · simp only [hd, List.mem_cons, List.not_mem_nil, or_false] at hcl
              subst hcl
              intro q p hq hp
              obtain ⟨_, hp1⟩ := hpt_king ((hlab_of_color hp).trans hlc1)
              obtain ⟨_, hq1⟩ := hpt_king ((hlab_of_color hq).trans hlc2)
              rw [hlt_diff (by rw [hp1, hq1]; exact Ne.symm hne_pt), hp1, hq1]
              rw [← hmd, hd] at hrel; exact hrel
            · simp only [hd, List.mem_cons, List.not_mem_nil, or_false] at hcl
              subst hcl
              intro p q hp hq
              obtain ⟨_, hp1⟩ := hpt_king ((hlab_of_color hp).trans hlc1)
              obtain ⟨_, hq1⟩ := hpt_king ((hlab_of_color hq).trans hlc2)
              rw [← hmd, hd] at hrel
              exact hinc_diff (by simpa [Mbase, Incomparable, relDir, hp1, hq1] using hrel)
      | ord u₁ ph₁ sl₁ out₁ inb₁ =>
        cases hlc2 : (validLabels S B)[c₂.val] with
        | king r₂ =>
          simp only [hlc1, hlc2] at hcl
          have hr2 : status r₂ = .king := validLabels_king_status (hlc2 ▸ List.getElem_mem c₂.isLt)
          have hdir_fail : ∀ (p q : N.Domain), N.color p = c₁ → N.color q = c₂ →
              ∃ hne : p.1 ≠ q.1, existsOrdKing S u₁ r₂ out₁ inb₁ (modelDir M p.1 q.1) = true := by
            intro p q hp hq
            obtain ⟨hnk, hu1, hout1, hvi1⟩ := hpt_ord ((hlab_of_color hp).trans hlc1)
            obtain ⟨_, hq1⟩ := hpt_king ((hlab_of_color hq).trans hlc2)
            have hne : p.1 ≠ q.1 := fun h => hnk (by rw [h, hq1, hkingPt_u r₂ hr2]; exact hr2)
            refine ⟨hne, List.any_eq_true.mpr ⟨modelBin M pats p.1 (kingPt r₂ hr2),
              List.mem_finRange _, ?_⟩⟩
            have hw := hordKing_M hnk hr2 inb₁ hvi1
            simpa only [hu1, hout1, hq1] using hw
          simp only [dirClauses, List.mem_append] at hcl
          rcases hcl with (h1 | h2) | h3
          · split at h1
            · simp at h1
            · rename_i hna
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; subst h1
              intro p q hp hq hlt
              obtain ⟨hne, hex⟩ := hdir_fail p q hp hq
              have hltM : M.lt p.1 q.1 := (hlt_diff hne).mp hlt
              have hmd : modelDir M p.1 q.1 = .lt := by simp [modelDir, hltM]
              rw [hmd] at hex; exact hna hex
          · split at h2
            · simp at h2
            · rename_i hna
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; subst h2
              intro q p hq hp hlt
              obtain ⟨hne, hex⟩ := hdir_fail p q hp hq
              have hltM : M.lt q.1 p.1 := (hlt_diff (Ne.symm hne)).mp hlt
              have hnlt : ¬ M.lt p.1 q.1 := fun h => M.irrefl _ (M.trans h hltM)
              have hmd : modelDir M p.1 q.1 = .gt := by simp [modelDir, hnlt, hltM]
              rw [hmd] at hex; exact hna hex
          · split at h3
            · simp at h3
            · rename_i hna
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; subst h3
              intro p q hp hq
              obtain ⟨hne, hex⟩ := hdir_fail p q hp hq
              by_cases h1 : M.lt p.1 q.1
              · exact Or.inl ((hlt_diff hne).mpr h1)
              · by_cases h2 : M.lt q.1 p.1
                · exact Or.inr ((hlt_diff (Ne.symm hne)).mpr h2)
                · exfalso
                  have hmd : modelDir M p.1 q.1 = .incomp := by simp [modelDir, h1, h2]
                  rw [hmd] at hex; exact hna hex
        | ord u₂ ph₂ sl₂ out₂ inb₂ =>
          simp only [hlc1, hlc2] at hcl
          by_cases hceq : c₁ = c₂
          · subst hceq
            simp only [ite_true, List.mem_append] at hcl
            rcases hcl with h1 | h2
            · split at h1
              · simp at h1
              · rename_i hna
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; subst h1
                intro p q hp hq hne
                have hno_lt : ∀ x y : N.Domain, N.color x = c₁ → N.color y = c₁ → ¬ N.lt x y := by
                  intro x y hx hy hlt
                  obtain ⟨hnkx, hux, _, _⟩ := hpt_ord ((hlab_of_color hx).trans hlc1)
                  obtain ⟨_, huy, _, _⟩ := hpt_ord ((hlab_of_color hy).trans hlc1)
                  by_cases hxy : x.1 = y.1
                  · rcases hlt with hMlt | ⟨heq, hFlt⟩
                    · exact M.irrefl _ (hxy ▸ hMlt)
                    · -- Inside fiber: `existsOrdOrd u₁ u₁ .incomp` MUST be true!
                      have hord : status u₁ = .ordinary := by
                        have hv := validLabels_ord_valid (hlc1 ▸ List.getElem_mem c₁.isLt)
                        simp only [validOrdLabel, Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1.1.1.1
                      have htwo : ∃ a b : M.Domain, modelUnary M a = u₁ ∧ modelUnary M b = u₁ ∧ a ≠ b := by
                        unfold status at hord
                        split at hord
                        · cases hord
                        · split at hord
                          · cases hord
                          · rename_i hne_ex hnot_uniq
                            exact Classical.byContradiction fun hno =>
                              hnot_uniq fun a b ha hb => Classical.byContradiction fun hne => hno ⟨a, b, ha, hb, hne⟩
                      obtain ⟨a, b, ha, hb, hab⟩ := htwo
                      have hincM : modelDir M a b = .incomp := by
                        cases hmd : modelDir M a b
                        · exfalso; apply hna
                          exact List.any_eq_true.mpr ⟨modelBin M pats a b, List.mem_finRange _, by
                            simpa [ha, hb, hmd] using hvp_M hab⟩
                        · exfalso; apply hna
                          have hmd' : modelDir M b a = .lt := by rw [modelDir_flip, hmd]; rfl
                          exact List.any_eq_true.mpr ⟨modelBin M pats b a, List.mem_finRange _, by
                            simpa [ha, hb, hmd'] using hvp_M (Ne.symm hab)⟩
                        · rfl
                      have hex_inc : existsOrdOrd S (modelUnary M y.1) (modelUnary M y.1) .incomp = true := by
                        rw [huy]
                        exact List.any_eq_true.mpr ⟨modelBin M pats a b, List.mem_finRange _, by
                          simpa [ha, hb, hincM] using hvp_M hab⟩
                      have hnky : status (modelUnary M y.1) ≠ .king := by rw [huy, ← hux]; exact hnkx
                      simp [F, hnky, hex_inc] at hFlt
                  · have hltM : M.lt x.1 y.1 := (hlt_diff hxy).mp hlt
                    have hmd : modelDir M x.1 y.1 = .lt := by simp [modelDir, hltM]
                    apply hna
                    exact List.any_eq_true.mpr ⟨modelBin M pats x.1 y.1, List.mem_finRange _, by
                      simpa [hux, huy, hmd] using hvp_M hxy⟩
                exact ⟨hne, hno_lt p q hp hq, hno_lt q p hq hp⟩
            · split at h2
              · simp at h2
              · rename_i hna
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; subst h2
                intro p q hp hq hne
                obtain ⟨hnk1, hu1, _, _⟩ := hpt_ord ((hlab_of_color hp).trans hlc1)
                obtain ⟨_, hu2, _, _⟩ := hpt_ord ((hlab_of_color hq).trans hlc1)
                by_cases h1 : p.1 = q.1
                · rcases p with ⟨a, pa⟩; rcases q with ⟨b, qb⟩
                  dsimp at h1; subst b
                  have hni : existsOrdOrd S (modelUnary M a) (modelUnary M a) .incomp = false := by
                    rw [hu1]
                    cases he : existsOrdOrd S u₁ u₁ .incomp
                    · rfl
                    · exact False.elim (hna he)
                  let tp := (cast (by simp [F, FiberPoint, hnk1]) pa :
                    { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb a t.2.2 })
                  let tq := (cast (by simp [F, FiberPoint, hnk1]) qb :
                    { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb a t.2.2 })
                  have hne_idx : fibIdx tp.1 ≠ fibIdx tq.1 := by
                    intro heq
                    apply hne
                    have hteq : tp = tq := Subtype.ext (fibIdx_inj heq)
                    have hpeq : pa = qb := by
                      have := congrArg (cast (by simp [F, FiberPoint, hnk1] :
                        { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb a t.2.2 } = F.Point a)) hteq
                      simpa [tp, tq] using this
                    rw [hpeq]
                  rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
                  · exact Or.inl (Or.inr ⟨rfl, by simp [F, hnk1, hni]; exact hlt⟩)
                  · exact Or.inr (Or.inr ⟨rfl, by simp [F, hnk1, hni]; exact hgt⟩)
                · by_cases hlt : M.lt p.1 q.1
                  · exact Or.inl ((hlt_diff h1).mpr hlt)
                  · by_cases hgt : M.lt q.1 p.1
                    · exact Or.inr ((hlt_diff (Ne.symm h1)).mpr hgt)
                    · exfalso; apply hna
                      have hmd : modelDir M p.1 q.1 = .incomp := by simp [modelDir, hlt, hgt]
                      exact List.any_eq_true.mpr ⟨modelBin M pats p.1 q.1, List.mem_finRange _, by
                        simpa [hu1, hu2, hmd] using hvp_M h1⟩
          · -- Distinct ordinary labels `c₁ ≠ c₂`.
            simp only [hceq, ite_false, dirClauses, List.mem_append] at hcl
            have hdiff_fail : ∀ (p q : N.Domain), N.color p = c₁ → N.color q = c₂ →
                (p.1 ≠ q.1 → existsOrdOrd S u₁ u₂ (modelDir M p.1 q.1) = true) := by
              intro p q hp hq hne1
              obtain ⟨_, hu1, _, _⟩ := hpt_ord ((hlab_of_color hp).trans hlc1)
              obtain ⟨_, hu2, _, _⟩ := hpt_ord ((hlab_of_color hq).trans hlc2)
              exact List.any_eq_true.mpr ⟨modelBin M pats p.1 q.1, List.mem_finRange _, by
                simpa [hu1, hu2] using hvp_M hne1⟩
            have hsame_fiber_ok : ∀ (p q : N.Domain), N.color p = c₁ → N.color q = c₂ → p.1 = q.1 →
                u₁ = u₂ ∧ (∀ hlt : N.lt p q ∨ N.lt q p, existsOrdOrd S u₁ u₁ .lt = true) ∧
                  (∀ hinc : Incomparable N p q, existsOrdOrd S u₁ u₁ .incomp = true) := by
              intro p q hp hq h1
              obtain ⟨hnk1, hu1, _, _⟩ := hpt_ord ((hlab_of_color hp).trans hlc1)
              obtain ⟨_, hu2, _, _⟩ := hpt_ord ((hlab_of_color hq).trans hlc2)
              have hueq : u₁ = u₂ := by rw [← hu1, h1, hu2]
              have hord : status u₁ = .ordinary := by
                have hv := validLabels_ord_valid (hlc1 ▸ List.getElem_mem c₁.isLt)
                simp only [validOrdLabel, Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1.1.1.1
              have htwo : ∃ a b : M.Domain, modelUnary M a = u₁ ∧ modelUnary M b = u₁ ∧ a ≠ b := by
                unfold status at hord
                split at hord
                · cases hord
                · split at hord
                  · cases hord
                  · rename_i _ hnot_uniq
                    exact Classical.byContradiction fun hno =>
                      hnot_uniq fun a b ha hb => Classical.byContradiction fun hne => hno ⟨a, b, ha, hb, hne⟩
              refine ⟨hueq, ?_, ?_⟩
              · intro hlt
                have hni : existsOrdOrd S u₁ u₁ .incomp = false := by
                  cases he : existsOrdOrd S u₁ u₁ .incomp
                  · rfl
                  · exfalso
                    rcases hlt with (hMlt | ⟨_, hFlt⟩) | (hMlt | ⟨_, hFlt⟩)
                    · exact M.irrefl _ (h1 ▸ hMlt)
                    · have hnk2 : status (modelUnary M q.1) ≠ .king := h1 ▸ hnk1
                      have he2 : existsOrdOrd S (modelUnary M q.1) (modelUnary M q.1) .incomp = true := by
                        rw [hu2, ← hueq]; exact he
                      simp [F, hnk2, he2] at hFlt
                    · exact M.irrefl _ (h1 ▸ hMlt)
                    · have he1 : existsOrdOrd S (modelUnary M p.1) (modelUnary M p.1) .incomp = true := by
                        rw [hu1]; exact he
                      simp [F, hnk1, he1] at hFlt
                obtain ⟨a, b, ha, hb, hab⟩ := htwo
                cases hmd : modelDir M a b
                · exact List.any_eq_true.mpr ⟨modelBin M pats a b, List.mem_finRange _, by
                    simpa [ha, hb, hmd] using hvp_M hab⟩
                · have hmd' : modelDir M b a = .lt := by rw [modelDir_flip, hmd]; rfl
                  exact List.any_eq_true.mpr ⟨modelBin M pats b a, List.mem_finRange _, by
                    simpa [ha, hb, hmd'] using hvp_M (Ne.symm hab)⟩
                · exfalso
                  have hex : existsOrdOrd S u₁ u₁ .incomp = true :=
                    List.any_eq_true.mpr ⟨modelBin M pats a b, List.mem_finRange _, by
                      simpa [ha, hb, hmd] using hvp_M hab⟩
                  simp [hex] at hni
              · intro hinc
                cases he : existsOrdOrd S u₁ u₁ .incomp
                · exfalso
                  have hni : existsOrdOrd S (modelUnary M p.1) (modelUnary M p.1) .incomp = false := by
                    rw [hu1]; exact he
                  rcases p with ⟨a, pa⟩; rcases q with ⟨b, qb⟩
                  dsimp at h1; subst b
                  let tp := (cast (by simp [F, FiberPoint, hnk1]) pa :
                    { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb a t.2.2 })
                  let tq := (cast (by simp [F, FiberPoint, hnk1]) qb :
                    { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb a t.2.2 })
                  have hne_idx : fibIdx tp.1 ≠ fibIdx tq.1 := by
                    intro heq; apply hinc.1
                    have hteq : tp = tq := Subtype.ext (fibIdx_inj heq)
                    have hpeq : pa = qb := by
                      have := congrArg (cast (by simp [F, FiberPoint, hnk1] :
                        { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb a t.2.2 } = F.Point a)) hteq
                      simpa [tp, tq] using this
                    rw [hpeq]
                  rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
                  · exact hinc.2.1 (Or.inr ⟨rfl, by simp [F, hnk1, hni]; exact hlt⟩)
                  · exact hinc.2.2 (Or.inr ⟨rfl, by simp [F, hnk1, hni]; exact hgt⟩)
                · rfl
            rcases hcl with (h1 | h2) | h3
            · split at h1
              · simp at h1
              · rename_i hna
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; subst h1
                intro p q hp hq hlt
                by_cases h1 : p.1 = q.1
                · obtain ⟨hueq, hlt_ok, _⟩ := hsame_fiber_ok p q hp hq h1
                  exact hna (hueq ▸ hlt_ok (Or.inl hlt))
                · have hltM : M.lt p.1 q.1 := (hlt_diff h1).mp hlt
                  have hex := hdiff_fail p q hp hq h1
                  have hmd : modelDir M p.1 q.1 = .lt := by simp [modelDir, hltM]
                  rw [hmd] at hex; exact hna hex
            · split at h2
              · simp at h2
              · rename_i hna
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; subst h2
                intro q p hq hp hlt
                by_cases h1 : p.1 = q.1
                · obtain ⟨hueq, hlt_ok, _⟩ := hsame_fiber_ok p q hp hq h1
                  have hex_lt : existsOrdOrd S u₁ u₁ .lt = true := hlt_ok (Or.inr hlt)
                  obtain ⟨τ, _, hτ⟩ := List.any_eq_true.mp hex_lt
                  have hgt : existsOrdOrd S u₁ u₂ .gt = true := by
                    rw [← hueq]
                    exact List.any_eq_true.mpr ⟨flipBin pats τ, List.mem_finRange _, by
                      simpa [Dir.flip] using (validPair_flip S hnd hpats_cl u₁ u₁ .lt τ).trans hτ⟩
                  exact hna hgt
                · have hltM : M.lt q.1 p.1 := (hlt_diff (Ne.symm h1)).mp hlt
                  have hnlt : ¬ M.lt p.1 q.1 := fun h => M.irrefl _ (M.trans h hltM)
                  have hex := hdiff_fail p q hp hq h1
                  have hmd : modelDir M p.1 q.1 = .gt := by simp [modelDir, hnlt, hltM]
                  rw [hmd] at hex; exact hna hex
            · split at h3
              · simp at h3
              · rename_i hna
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; subst h3
                intro p q hp hq
                by_cases h1 : p.1 = q.1
                · have hne_pq : p ≠ q := fun heq => hceq (hp.symm.trans (heq ▸ hq))
                  exact Classical.byContradiction fun hnc => by
                    have hinc : Incomparable N p q :=
                      ⟨hne_pq, fun h => hnc (Or.inl h), fun h => hnc (Or.inr h)⟩
                    obtain ⟨hueq, _, hinc_ok⟩ := hsame_fiber_ok p q hp hq h1
                    exact hna (hueq ▸ hinc_ok hinc)
                · by_cases hlt : M.lt p.1 q.1
                  · exact Or.inl ((hlt_diff h1).mpr hlt)
                  · by_cases hgt : M.lt q.1 p.1
                    · exact Or.inr ((hlt_diff (Ne.symm h1)).mpr hgt)
                    · exfalso
                      have hex := hdiff_fail p q hp hq h1
                      have hmd : modelDir M p.1 q.1 = .incomp := by simp [modelDir, hlt, hgt]
                      rw [hmd] at hex; exact hna hex
  · -- Existential witness clauses.
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hoblCl
    rcases hoblCl with ⟨c, j, hcl⟩
    unfold oblClausesAt at hcl
    dsimp only at hcl
    cases hlc : (validLabels S B)[c.val] with
    | king r =>
      simp only [hlc] at hcl
      cases hko : B.kingObl r j with
      | self | king _ => simp [hko] at hcl
      | ord dir =>
        simp only [hko, List.mem_cons, List.not_mem_nil, or_false] at hcl
        subst hcl
        have hr : status r = .king := validLabels_king_status (hlc ▸ List.getElem_mem c.isLt)
        let a := kingPt r hr
        let b := wit a j
        have hba : b ≠ a ∧ status (modelUnary M b) ≠ .king ∧ modelDir M a b = dir := by
          dsimp only [B] at hko
          simp only [hr, dite_true] at hko
          change (if b = a then KingTarget.self else if status (modelUnary M b) = .king then KingTarget.king (modelUnary M b) else KingTarget.ord (modelDir M a b)) = KingTarget.ord dir at hko
          by_cases hs : b = a
          · simp [hs] at hko
          · simp only [hs, ite_false] at hko
            by_cases hwk : status (modelUnary M b) = .king
            · simp [hwk] at hko
            · simp only [hwk, ite_false] at hko
              cases hko; exact ⟨hs, hwk, rfl⟩
        have hvi_b : validInb b (some (r, j, dir)) := ⟨hr, rfl, hko⟩
        let qb : F.Point b := cast (by simp [F, FiberPoint, hba.2.1])
          (⟨(0, ⟨0, Nat.succ_pos _⟩, some (r, j, dir)), hvi_b⟩ :
            { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb b t.2.2 })
        let q : N.Domain := ⟨b, qb⟩
        have hq_lab : labOfPt q = .ord (modelUnary M b) 0 ⟨0, Nat.succ_pos _⟩ (outOf b) (some (r, j, dir)) := by
          dsimp only [labOfPt, q, qb]
          simp only [hba.2.1, dite_false, cast_cast, cast_eq]
        have hq_mem : N.color q ∈ (List.finRange (validLabels S B).length).filter fun c' =>
            match (validLabels S B)[c'.val] with
            | .ord _ _ _ _ (some (r', j', dir')) => (r' == r) && (j' == j) && (dir' == dir)
            | _ => false := by
          simp only [List.mem_filter, List.mem_finRange, true_and]
          dsimp only [N]
          rw [hcolor_get q, hq_lab]; simp
        have hrel := modelDir_rel M (Ne.symm hba.1)
        rw [hba.2.2] at hrel
        cases dir
        · intro p hp
          obtain ⟨_, hp1⟩ := hpt_king ((hlab_of_color hp).trans hlc)
          exact ⟨q, hq_mem, (hlt_diff (hp1.symm ▸ Ne.symm hba.1)).mpr (hp1.symm ▸ hrel)⟩
        · intro p hp
          obtain ⟨_, hp1⟩ := hpt_king ((hlab_of_color hp).trans hlc)
          exact ⟨q, hq_mem, (hlt_diff (hp1.symm ▸ hba.1)).mpr (hp1.symm ▸ hrel)⟩
        · intro p hp
          obtain ⟨_, hp1⟩ := hpt_king ((hlab_of_color hp).trans hlc)
          exact ⟨q, hq_mem, hinc_diff (by simpa [Mbase, Incomparable, relDir, hp1] using hrel)⟩
    | ord u ph sl out inb =>
      simp only [hlc] at hcl
      cases hout : out[j.val]? with
      | none => simp [hout] at hcl
      | some tgt =>
        cases tgt with
        | self | king _ _ => simp [hout] at hcl
        | ord dir =>
          simp only [hout, List.mem_cons, List.not_mem_nil, or_false] at hcl
          subst hcl
          have hmake_wit : ∀ p : N.Domain, N.color p = c →
              ∃ q : N.Domain,
                N.color q ∈ ((List.finRange (validLabels S B).length).filter fun c' =>
                  match (validLabels S B)[c'.val] with
                  | .ord u' ph' sl' _ _ =>
                      (ph' == Sparse.next ph) && (sl'.val == j.val + 1) && existsOrdObl S u u' dir j
                  | .king _ => false) ∧
                (match dir with | .lt => N.lt p q | .gt => N.lt q p | .incomp => Incomparable N p q) := by
            intro p hp
            obtain ⟨_, hup, houtp, _⟩ := hpt_ord ((hlab_of_color hp).trans hlc)
            let b := wit p.1 j
            have hget : (outOf p.1)[j.val]? = some (
                if b = p.1 then .self
                else if status (modelUnary M b) = .king then
                  .king (modelUnary M b) (modelDir M p.1 b)
                else .ord (modelDir M p.1 b)) := by
              unfold outOf
              rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [d] : j.val < (List.finRange d).length)]
              simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.map_some, b]
            rw [houtp, hout] at hget
            have hba : b ≠ p.1 ∧ status (modelUnary M b) ≠ .king ∧ modelDir M p.1 b = dir := by
              by_cases hs : b = p.1
              · simp [hs] at hget
              · simp only [hs, ite_false] at hget
                by_cases hwk : status (modelUnary M b) = .king
                · simp [hwk] at hget
                · simp only [hwk, ite_false, Option.some.injEq] at hget
                  cases hget; exact ⟨hs, hwk, rfl⟩
            let qb : F.Point b := cast (by simp [F, FiberPoint, hba.2.1])
              (⟨(Sparse.next ph, ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, none), trivial⟩ :
                { t : Fin 3 × Fin (d + 1) × Option (Fin U × Fin d × Dir) // validInb b t.2.2 })
            let q : N.Domain := ⟨b, qb⟩
            have hq_lab : labOfPt q = .ord (modelUnary M b) (Sparse.next ph)
                ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (outOf b) none := by
              dsimp only [labOfPt, q, qb]
              simp only [hba.2.1, dite_false, cast_cast, cast_eq]
            have hex_obl : existsOrdObl S u (modelUnary M b) dir j = true := by
              refine List.any_eq_true.mpr ⟨modelBin M pats p.1 b, List.mem_finRange _, ?_⟩
              simp only [Bool.and_eq_true]
              refine ⟨by simpa [hup, hba.2.2] using hvp_M (Ne.symm hba.1), ?_⟩
              simpa [hup, hba.2.2] using hbeta_M (Ne.symm hba.1) j (hwit_holds p.1 j)
            have hq_mem : N.color q ∈ (List.finRange (validLabels S B).length).filter fun c' =>
                match (validLabels S B)[c'.val] with
                | .ord u' ph' sl' _ _ =>
                    (ph' == Sparse.next ph) && (sl'.val == j.val + 1) && existsOrdObl S u u' dir j
                | .king _ => false := by
              simp only [List.mem_filter, List.mem_finRange, true_and]
              dsimp only [N]
              rw [hcolor_get q, hq_lab]; simp [hex_obl]
            have hrel := modelDir_rel M (Ne.symm hba.1)
            rw [hba.2.2] at hrel
            refine ⟨q, hq_mem, ?_⟩
            cases dir
            · exact (hlt_diff (Ne.symm hba.1)).mpr hrel
            · exact (hlt_diff hba.1).mpr hrel
            · exact hinc_diff (by simpa [Mbase, Incomparable, relDir] using hrel)
          cases dir
          · exact hmake_wit
          · exact hmake_wit
          · exact hmake_wit

end Completeness

/-! ### 8. Finite branch enumeration and executable `Decision.Reduction Sat NormalSat` -/

def enumFuncs [DecidableEq α] : List α → List β → β → List (α → β)
  | [], _, d => [fun _ => d]
  | a :: xs, vals, d =>
      (enumFuncs xs vals d).flatMap fun f =>
        vals.map fun v => fun x => if x = a then v else f x

theorem enumFuncs_covers [DecidableEq α] (xs : List α) (vals : List β) (d : β)
    (g : α → β) (hg : ∀ x ∈ xs, g x ∈ vals) :
    ∃ f ∈ enumFuncs xs vals d, ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => exact ⟨fun _ => d, by simp [enumFuncs], by simp⟩
  | cons a xs ih =>
    obtain ⟨f, hf, hag⟩ := ih (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    refine ⟨fun x => if x = a then g a else f x, ?_, ?_⟩
    · simp only [enumFuncs, List.mem_flatMap, List.mem_map]
      exact ⟨f, hf, g a, hg a (List.mem_cons_self ..), rfl⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · by_cases hxa : x = a
        · subst hxa; simp
        · simp [hxa, hag x hx']

def enumSpecs (S : ScottForm) : List (BranchSpec S) :=
  let U := 2 ^ S.sig.length
  let d := S.obligations.length
  let allU := List.finRange U
  let allPairs := allU.flatMap fun r₁ => allU.filterMap fun r₂ =>
    if r₁.val < r₂.val then some (r₁, r₂) else none
  let allUD := allU.flatMap fun r => (List.finRange d).map (r, ·)
  let allBins := List.finRange (2 ^ (collectPats S).length)
  let statusList := enumFuncs allU UStatus.all .empty
  let dirList := enumFuncs allPairs Dir.all .incomp
  let binList := enumFuncs allPairs allBins ⟨0, Nat.pow_pos (by decide)⟩
  let oblList := enumFuncs allUD (KingTarget.all U) .self
  statusList.flatMap fun st =>
    dirList.flatMap fun kd =>
      binList.flatMap fun kb =>
        oblList.map fun ko =>
          { status := st
            kingDir := fun r₁ r₂ => kd (r₁, r₂)
            kingBin := fun r₁ r₂ => kb (r₁, r₂)
            kingObl := fun r j => ko (r, j) }

def elimBranches (S : ScottForm) : List NormalForm.Input :=
  ((enumSpecs S).filter (validBranch S)).map (buildInput S)

private theorem enumSpecs_covers (S : ScottForm) (B : BranchSpec S) :
    ∃ B' ∈ enumSpecs S,
      B'.status = B.status ∧
      (∀ r₁ r₂, r₁.val < r₂.val → B'.kingDir r₁ r₂ = B.kingDir r₁ r₂) ∧
      (∀ r₁ r₂, r₁.val < r₂.val → B'.kingBin r₁ r₂ = B.kingBin r₁ r₂) ∧
      B'.kingObl = B.kingObl := by
  let U := 2 ^ S.sig.length
  let d := S.obligations.length
  let allU := List.finRange U
  let allPairs := allU.flatMap fun r₁ => allU.filterMap fun r₂ =>
    if r₁.val < r₂.val then some (r₁, r₂) else none
  let allUD := allU.flatMap fun r => (List.finRange d).map (r, ·)
  let allBins := List.finRange (2 ^ (collectPats S).length)
  obtain ⟨st, hst_m, hst_e⟩ := enumFuncs_covers allU UStatus.all .empty B.status
    (fun x _ => by cases B.status x <;> simp [UStatus.all])
  obtain ⟨kd, hkd_m, hkd_e⟩ := enumFuncs_covers allPairs Dir.all .incomp (fun p => B.kingDir p.1 p.2)
    (fun _ _ => Dir.mem_all _)
  obtain ⟨kb, hkb_m, hkb_e⟩ := enumFuncs_covers allPairs allBins ⟨0, Nat.pow_pos (by decide)⟩
    (fun p => B.kingBin p.1 p.2) (fun _ _ => List.mem_finRange _)
  obtain ⟨ko, hko_m, hko_e⟩ := enumFuncs_covers allUD (KingTarget.all U) .self
    (fun p => B.kingObl p.1 p.2) (fun _ _ => KingTarget.mem_all _)
  refine ⟨⟨st, fun r₁ r₂ => kd (r₁, r₂), fun r₁ r₂ => kb (r₁, r₂), fun r j => ko (r, j)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · unfold enumSpecs
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨st, hst_m, kd, hkd_m, kb, hkb_m, ko, hko_m, rfl⟩
  · funext x; exact hst_e x (List.mem_finRange x)
  · intro r₁ r₂ hlt
    exact hkd_e (r₁, r₂) (by
      simp only [allPairs, allU, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
      exact ⟨r₁, r₂, by simp [hlt]⟩)
  · intro r₁ r₂ hlt
    exact hkb_e (r₁, r₂) (by
      simp only [allPairs, allU, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
      exact ⟨r₁, r₂, by simp [hlt]⟩)
  · funext r j
    exact hko_e (r, j) (by
      simp only [allUD, allU, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      exact ⟨r, j, rfl⟩)

private theorem orientedKingDir_congr {S : ScottForm} {B₁ B₂ : BranchSpec S}
    (h : ∀ r₁ r₂, r₁.val < r₂.val → B₁.kingDir r₁ r₂ = B₂.kingDir r₁ r₂)
    {r₁ r₂ : Fin (2 ^ S.sig.length)} (hne : r₁ ≠ r₂) :
    orientedKingDir B₁ r₁ r₂ = orientedKingDir B₂ r₁ r₂ := by
  unfold orientedKingDir
  by_cases hlt : r₁.val < r₂.val
  · simp only [hlt, ite_true]; exact h r₁ r₂ hlt
  · have hgt : r₂.val < r₁.val := by
      have : r₁.val ≠ r₂.val := fun he => hne (Fin.ext he)
      omega
    simp only [hlt, ite_false]; rw [h r₂ r₁ hgt]

private theorem orientedKingBin_congr {S : ScottForm} {B₁ B₂ : BranchSpec S}
    (h : ∀ r₁ r₂, r₁.val < r₂.val → B₁.kingBin r₁ r₂ = B₂.kingBin r₁ r₂)
    {r₁ r₂ : Fin (2 ^ S.sig.length)} (hne : r₁ ≠ r₂) :
    orientedKingBin B₁ r₁ r₂ = orientedKingBin B₂ r₁ r₂ := by
  unfold orientedKingBin
  by_cases hlt : r₁.val < r₂.val
  · simp only [hlt, ite_true]; exact h r₁ r₂ hlt
  · have hgt : r₂.val < r₁.val := by
      have : r₁.val ≠ r₂.val := fun he => hne (Fin.ext he)
      omega
    simp only [hlt, ite_false]; rw [h r₂ r₁ hgt]

private theorem all_congr_mem {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = g x) : xs.all f = xs.all g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.all_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem validBranch_congr {S : ScottForm} {B₁ B₂ : BranchSpec S}
    (hst : B₁.status = B₂.status)
    (hkd : ∀ r₁ r₂, r₁.val < r₂.val → B₁.kingDir r₁ r₂ = B₂.kingDir r₁ r₂)
    (hkb : ∀ r₁ r₂, r₁.val < r₂.val → B₁.kingBin r₁ r₂ = B₂.kingBin r₁ r₂)
    (hko : B₁.kingObl = B₂.kingObl) :
    validBranch S B₁ = validBranch S B₂ := by
  unfold validBranch
  dsimp only
  rw [hst, hko]
  congr 1
  · congr 1
    apply all_congr_mem; intro r₁ _
    apply all_congr_mem; intro r₂ _
    by_cases hlt : r₁.val < r₂.val
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_or]
      rw [hkd r₁ r₂ hlt, hkb r₁ r₂ hlt]
    · simp [hlt]
  · apply all_congr_mem; intro r _
    apply all_congr_mem; intro j _
    cases B₂.kingObl r j with
    | self | ord _ => rfl
    | king r' =>
      by_cases hne : r' = r
      · simp [hne]
      · dsimp only
        rw [orientedKingDir_congr hkd (Ne.symm hne), orientedKingBin_congr hkb (Ne.symm hne)]

private theorem validLabels_congr {S : ScottForm} {B₁ B₂ : BranchSpec S}
    (hst : B₁.status = B₂.status) (hko : B₁.kingObl = B₂.kingObl) :
    validLabels S B₁ = validLabels S B₂ := by
  unfold validLabels validOrdLabel
  rw [hst, hko]

private theorem buildInput_congr {S : ScottForm} {B₁ B₂ : BranchSpec S}
    (hst : B₁.status = B₂.status)
    (hkd : ∀ r₁ r₂, r₁.val < r₂.val → B₁.kingDir r₁ r₂ = B₂.kingDir r₁ r₂)
    (hko : B₁.kingObl = B₂.kingObl) :
    buildInput S B₁ = buildInput S B₂ := by
  have hlab : validLabels S B₁ = validLabels S B₂ := validLabels_congr hst hko
  have hflat : ∀ {α β : Type} (xs : List α) (f g : α → List β),
      (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g := by
    intro α β xs f g h
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.flatMap_cons]
      rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  have hgen : ∀ (L : List (Label (2 ^ S.sig.length) S.obligations.length))
      (h1 : validLabels S B₁ = L) (h2 : validLabels S B₂ = L),
      buildInput S B₁ = buildInput S B₂ := by
    intro L h1 h2
    -- Rewrite both `buildInput` values into `Input` with colors `L.length` by `subst`-free transport.
    have hcl_eq : ∀ (B : BranchSpec S) (hB : validLabels S B = L),
        buildInput S B = ⟨L.length,
          ((List.finRange L.length).flatMap fun c =>
            match L[c.val] with | .king _ => [.b1 c, .b10 [c]] | .ord .. => []) ++
          ((List.finRange L.length).flatMap fun c₁ =>
            (List.finRange L.length).flatMap fun c₂ =>
              match L[c₁.val], L[c₂.val] with
              | .king r₁, .king r₂ =>
                  if r₁ = r₂ then []
                  else match orientedKingDir B r₁ r₂ with
                    | .lt => [.b3 c₁ c₂]
                    | .gt => [.b3 c₂ c₁]
                    | .incomp => [.b2b c₁ c₂]
              | .ord u₁ _ _ out₁ inb₁, .king r₂ =>
                  dirClauses c₁ c₂
                    (existsOrdKing S u₁ r₂ out₁ inb₁ .lt)
                    (existsOrdKing S u₁ r₂ out₁ inb₁ .gt)
                    (existsOrdKing S u₁ r₂ out₁ inb₁ .incomp)
              | .king _, .ord .. => []
              | .ord u₁ _ _ _ _, .ord u₂ _ _ _ _ =>
                  if c₁ = c₂ then
                    (if existsOrdOrd S u₁ u₁ .lt then [] else [.b2a c₁]) ++
                    (if existsOrdOrd S u₁ u₁ .incomp then [] else [.b5a c₁])
                  else
                    dirClauses c₁ c₂
                      (existsOrdOrd S u₁ u₂ .lt)
                      (existsOrdOrd S u₁ u₂ .gt)
                      (existsOrdOrd S u₁ u₂ .incomp)) ++
          ((List.finRange L.length).flatMap fun c =>
            (List.finRange S.obligations.length).flatMap fun j =>
              match L[c.val] with
              | .king r =>
                  match B.kingObl r j with
                  | .ord dir =>
                      let targets := (List.finRange L.length).filter fun c' =>
                        match L[c'.val] with
                        | .ord _ _ _ _ (some (r', j', dir')) =>
                            (r' == r) && (j' == j) && (dir' == dir)
                        | _ => false
                      [witnessClause c dir targets]
                  | _ => []
              | .ord u ph _ out _ =>
                  match out[j.val]? with
                  | some (.ord dir) =>
                      let targets := (List.finRange L.length).filter fun c' =>
                        match L[c'.val] with
                        | .ord u' ph' sl' _ _ =>
                            (ph' == Sparse.next ph) && (sl'.val == j.val + 1) &&
                            existsOrdObl S u u' dir j
                        | .king _ => false
                      [witnessClause c dir targets]
                  | _ => [])⟩ := by
      intro B hB
      cases hB
      rfl
    rw [hcl_eq B₁ h1, hcl_eq B₂ h2]
    congr 1
    congr 1
    · congr 1
      apply hflat; intro c₁ _
      apply hflat; intro c₂ _
      cases L[c₁.val] with
      | king r₁ =>
        cases L[c₂.val] with
        | king r₂ =>
          by_cases heq : r₁ = r₂
          · simp [heq]
          · simp only [heq, ite_false]
            rw [orientedKingDir_congr hkd heq]
        | ord _ _ _ _ _ => rfl
      | ord _ _ _ _ _ => cases L[c₂.val] <;> rfl
    · apply hflat; intro c _
      apply hflat; intro j _
      cases L[c.val] with
      | king r => rw [hko]
      | ord _ _ _ _ _ => rfl
  exact hgen (validLabels S B₂) hlab rfl

/-- Executable finite disjunctive reduction from `ScottForm` to explicit B1–B10 normal forms. -/
def scottReduction : Decision.Reduction ScottSat.{0} Decision.NormalSat where
  branches := elimBranches
  correct S := by
    constructor
    · intro hsat
      obtain ⟨B, hval, hnsat⟩ := completeness S hsat
      obtain ⟨B', hmem, hst, hkd, hkb, hko⟩ := enumSpecs_covers S B
      refine ⟨buildInput S B', ?_, ?_⟩
      · simp only [elimBranches, List.mem_map, List.mem_filter]
        exact ⟨B', ⟨hmem, by rw [validBranch_congr hst hkd hkb hko]; exact hval⟩, rfl⟩
      · rw [buildInput_congr hst hkd hko]; exact hnsat
    · rintro ⟨I, hmem, hnsat⟩
      simp only [elimBranches, List.mem_map, List.mem_filter] at hmem
      rcases hmem with ⟨B, ⟨_, hval⟩, rfl⟩
      exact soundness S B hval hnsat

/-- Complete executable finite disjunctive reduction from original arbitrary-arity
`FO2PO` sentences (`Decision.Sat`) to explicit B1–B10 normal forms (`Decision.NormalSat`). -/
def normalize : Decision.Reduction Decision.Sat Decision.NormalSat where
  branches i := elimBranches (scottify i.2)
  correct i := (satisfiable_scottify i.2).trans (scottReduction.correct (scottify i.2))

/-! ### 9. Single-exponential label count and double-exponential branch count bounds -/

private theorem sum_map_le {α : Type} (xs : List α) (f : α → Nat) (m : Nat)
    (h : ∀ x ∈ xs, f x ≤ m) : (xs.map f).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem enumLists_length {α : Type} (n : Nat) (xs : List α) :
    (enumLists n xs).length = xs.length ^ n := by
  induction n with
  | zero => simp [enumLists]
  | succ n ih =>
    simp only [enumLists, List.length_flatMap, List.length_map, ih]
    have hconst : ∀ (ys : List α) (m : Nat), (ys.map fun _ => m).sum = ys.length * m := by
      intro ys m; induction ys with
      | nil => simp
      | cons _ ys ih' => simp [ih', Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hconst, Nat.pow_succ']

theorem enumFuncs_length [DecidableEq α] (xs : List α) (vals : List β) (d : β) :
    (enumFuncs xs vals d).length = vals.length ^ xs.length := by
  induction xs with
  | nil => simp [enumFuncs]
  | cons a xs ih =>
    simp only [enumFuncs, List.length_flatMap, List.length_map, List.length_cons]
    have hconst : ∀ (ys : List (α → β)) (m : Nat), (ys.map fun _ => m).sum = ys.length * m := by
      intro ys m; induction ys with
      | nil => simp
      | cons _ ys ih' => simp [ih', Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hconst, ih, Nat.pow_succ]

theorem ordTarget_all_length (U : Nat) : (OrdTarget.all U).length = 3 * U + 4 := by
  unfold OrdTarget.all
  simp only [List.length_cons, List.length_append, List.length_flatMap, List.length_map,
    Dir.all, List.length_nil]
  have hconst : ∀ (ys : List (Fin U)), (ys.map fun _ => 3).sum = ys.length * 3 := by
    intro ys; induction ys with
    | nil => simp
    | cons _ ys ih => simp [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [hconst, List.length_finRange]; omega

/-- Single-exponential upper bound on the number of colors in every emitted
B1–B10 branch: polynomial in `U = 2 ^ sig.length` times `(3U + 4)^d`. -/
theorem validLabels_length_le (S : ScottForm) (B : BranchSpec S) :
    let U := 2 ^ S.sig.length
    let d := S.obligations.length
    (validLabels S B).length ≤
      U + U * (3 * ((d + 1) * ((3 * U + 4) ^ d * (1 + U * d)))) := by
  intro U d
  unfold validLabels
  dsimp only
  rw [List.length_append, List.length_map]
  have hkings_le : ((List.finRange U).filter (fun r => B.status r == .king)).length ≤ U :=
    Nat.le_trans (List.length_filter_le ..) (by simp)
  have hords_le : ((List.finRange U).filter (fun u => B.status u == .ordinary)).length ≤ U :=
    Nat.le_trans (List.length_filter_le ..) (by simp)
  have hinb_le : (none :: ((List.finRange U).filter (fun r => B.status r == .king)).flatMap fun r =>
      (List.finRange d).filterMap fun j =>
        match B.kingObl r j with
        | .ord dir => some (some (r, j, dir))
        | _ => none).length ≤ 1 + U * d := by
    simp only [List.length_cons, List.length_flatMap]
    have h1 := sum_map_le ((List.finRange U).filter (fun r => B.status r == .king))
      (fun r => ((List.finRange d).filterMap fun j =>
        match B.kingObl r j with
        | .ord dir => some (some (r, j, dir))
        | _ => none).length) d
      (fun r _ => Nat.le_trans (List.length_filterMap_le ..) (by simp))
    have h2 : ((List.finRange U).filter (fun r => B.status r == .king)).length * d ≤ U * d :=
      Nat.mul_le_mul_right d hkings_le
    omega
  have hout_len : (enumLists d (OrdTarget.all U)).length = (3 * U + 4) ^ d := by
    rw [enumLists_length, ordTarget_all_length]
  apply Nat.add_le_add hkings_le
  rw [List.length_flatMap]
  refine Nat.le_trans (sum_map_le _ _ (3 * ((d + 1) * ((3 * U + 4) ^ d * (1 + U * d)))) ?_)
    (Nat.mul_le_mul_right _ hords_le)
  intro u _
  rw [List.length_flatMap]
  refine Nat.le_trans (sum_map_le _ _ ((d + 1) * ((3 * U + 4) ^ d * (1 + U * d))) ?_)
    (by simp)
  intro ph _
  rw [List.length_flatMap]
  refine Nat.le_trans (sum_map_le _ _ ((3 * U + 4) ^ d * (1 + U * d)) ?_)
    (by simp [d])
  intro sl _
  rw [List.length_flatMap]
  refine Nat.le_trans (sum_map_le _ _ (1 + U * d) ?_)
    (by rw [hout_len]; exact Nat.le_refl _)
  intro out _
  exact Nat.le_trans (List.length_filterMap_le ..) hinb_le

theorem kingTarget_all_length (U : Nat) : (KingTarget.all U).length = U + 4 := by
  unfold KingTarget.all
  simp only [List.length_cons, List.length_append, List.length_map, List.length_finRange,
    Dir.all, List.length_nil]

private theorem funcIndex_covers [DecidableEq α] (keys : List α) (vals : List β) (fallback : β) (f : α → β) :
    (FiniteIndex.assign (.ofList vals) fallback keys).Covers f ↔ f ∈ enumFuncs keys vals fallback := by
  induction keys generalizing f with
  | nil => simp [FiniteIndex.assign, FiniteIndex.ofList_covers, enumFuncs]
  | cons key keys ih =>
    simp only [FiniteIndex.assign_cons_covers, FiniteIndex.ofList_covers, ih, enumFuncs,
      List.mem_flatMap, List.mem_map]
    exact ⟨fun ⟨tail, entry, ht, he, eq⟩ => ⟨tail, ht, entry, he, eq⟩,
      fun ⟨tail, ht, entry, he, eq⟩ => ⟨tail, entry, ht, he, eq⟩⟩

/-- Random access to the unfiltered normalization candidates. Each component
decodes the numeric assignments to its own keys. -/
def specIndex (S : ScottForm) : FiniteIndex (BranchSpec S) :=
  let U := 2 ^ S.sig.length
  let d := S.obligations.length
  let allU := List.finRange U
  let allPairs := allU.flatMap fun r₁ => allU.filterMap fun r₂ =>
    if r₁.val < r₂.val then some (r₁, r₂) else none
  let allUD := allU.flatMap fun r => (List.finRange d).map (r, ·)
  let allBins := List.finRange (2 ^ (collectPats S).length)
  let status := FiniteIndex.assign (.ofList UStatus.all) .empty allU
  let dir := FiniteIndex.assign (.ofList Dir.all) .incomp allPairs
  let bins := FiniteIndex.assign (.ofList allBins) ⟨0, Nat.pow_pos (by decide)⟩ allPairs
  let obligations := FiniteIndex.assign (.ofList (KingTarget.all U)) .self allUD
  (status.prod (dir.prod (bins.prod obligations))).map fun (st, kd, kb, ko) =>
    ⟨st, fun a b => kd (a, b), fun a b => kb (a, b), fun a j => ko (a, j)⟩

theorem specIndex_covers (S : ScottForm) (B : BranchSpec S) :
    (specIndex S).Covers B ↔ B ∈ enumSpecs S := by
  simp only [specIndex, enumSpecs, FiniteIndex.map_covers, FiniteIndex.prod_covers_components,
    funcIndex_covers, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨st, kd, kb, ko⟩, ⟨hs, hd, hb, ho⟩, h⟩
    exact ⟨st, hs, kd, hd, kb, hb, ko, ho, h⟩
  · rintro ⟨st, hs, kd, hd, kb, hb, ko, ho, h⟩
    exact ⟨(st, kd, kb, ko), ⟨hs, hd, hb, ho⟩, h⟩

theorem specIndex_count (S : ScottForm) : (specIndex S).count = (enumSpecs S).length := by
  have foldLength {α : Type} (xs : List α) (v : Nat) : (xs.map fun _ => v).sum = xs.length * v := by
    induction xs with
    | nil => simp
    | cons _ xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  simp only [specIndex, enumSpecs, FiniteIndex.map, FiniteIndex.prod, FiniteIndex.assign_count,
    FiniteIndex.ofList, List.length_flatMap, List.length_map, foldLength, enumFuncs_length]

/-- Double-exponential upper bound on the number of unfiltered candidates:
`3^U * 3^(U^2) * (2^|pats|)^(U^2) * (U + 4)^(U * d)` where `U = 2^|sig|`. -/
theorem enumSpecs_length_le (S : ScottForm) :
    let U := 2 ^ S.sig.length
    let d := S.obligations.length
    let P := 2 ^ (collectPats S).length
    (enumSpecs S).length ≤
      3 ^ U * (3 ^ (U * U) * (P ^ (U * U) * (U + 4) ^ (U * d))) := by
  intro U d P
  unfold enumSpecs
  dsimp only
  have hconst : ∀ {α : Type} (ys : List α) (m : Nat), (ys.map fun _ => m).sum = ys.length * m := by
    intro α ys m; induction ys with
    | nil => simp
    | cons _ ys ih => simp [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hpairs_le : ((List.finRange U).map fun r₁ => ((List.finRange U).filterMap fun r₂ =>
      if r₁.val < r₂.val then some (r₁, r₂) else none).length).sum ≤ U * U := by
    refine Nat.le_trans (sum_map_le _ _ U ?_) (by simp)
    intro r₁ _
    exact Nat.le_trans (List.length_filterMap_le ..) (by simp)
  simp only [List.length_flatMap, List.length_map, hconst, enumFuncs_length,
    List.length_finRange, kingTarget_all_length]
  have hust : UStatus.all.length = 3 := rfl
  have hdir : Dir.all.length = 3 := rfl
  rw [hust, hdir]
  have h3 := Nat.pow_le_pow_right (n := 3) (by decide) hpairs_le
  have hP := Nat.pow_le_pow_right (n := P) (Nat.pow_pos (by decide)) hpairs_le
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 (Nat.mul_le_mul_right _ hP))

theorem elimBranches_length_le (S : ScottForm) :
    let U := 2 ^ S.sig.length
    let d := S.obligations.length
    let P := 2 ^ (collectPats S).length
    (elimBranches S).length ≤
      3 ^ U * (3 ^ (U * U) * (P ^ (U * U) * (U + 4) ^ (U * d))) := by
  dsimp only
  unfold elimBranches
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) (enumSpecs_length_le S)

end FO2PO.BinaryElim
