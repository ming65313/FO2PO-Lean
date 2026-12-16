import FO2PO.Fibers
import FO2PO.CountableModels
import FO2PO.Extraction
import FO2PO.OrbitPairs

namespace FO2PO.ModelPrep

open FO2PO.NormalForm

universe u

/-! ### Part 1: Zorn's Lemma for chain-union-closed families and Szpilrajn's theorem -/

section Zorn

variable {α : Type u}

private def Sub (A B : α → Prop) : Prop := ∀ ⦃x⦄, A x → B x
private def SSub (A B : α → Prop) : Prop := Sub A B ∧ A ≠ B

private theorem sub_refl (A : α → Prop) : Sub A A := fun _ h => h
private theorem sub_trans {A B C : α → Prop} (h1 : Sub A B) (h2 : Sub B C) : Sub A C :=
  fun _ h => h2 (h1 h)
private theorem sub_antisymm {A B : α → Prop} (h1 : Sub A B) (h2 : Sub B A) : A = B :=
  funext fun _ => propext ⟨fun h => h1 h, fun h => h2 h⟩

private def IsChain (C : (α → Prop) → Prop) : Prop :=
  ∀ ⦃A B⦄, C A → C B → Sub A B ∨ Sub B A

private def unionWith (base : α → Prop) (C : (α → Prop) → Prop) (x : α) : Prop :=
  base x ∨ ∃ A, C A ∧ A x

private theorem base_sub_union (base : α → Prop) (C : (α → Prop) → Prop) :
    Sub base (unionWith base C) := fun _ h => Or.inl h

private theorem mem_sub_union (base : α → Prop) {C : (α → Prop) → Prop} {A : α → Prop}
    (hA : C A) : Sub A (unionWith base C) := fun _ h => Or.inr ⟨A, hA, h⟩

private theorem union_sub {base : α → Prop} {C : (α → Prop) → Prop} {B : α → Prop}
    (hb : Sub base B) (hC : ∀ A, C A → Sub A B) : Sub (unionWith base C) B := by
  rintro x (hx | ⟨A, hA, hx⟩)
  · exact hb hx
  · exact hC A hA hx

/-- Zorn's lemma for a family of subsets above `base` closed under unions of chains. -/
theorem zorn_subset (ℱ : (α → Prop) → Prop) (base : α → Prop)
    (hbase : ℱ base)
    (habove : ∀ A, ℱ A → Sub base A)
    (hchain : ∀ C, IsChain C → (∀ A, C A → ℱ A) → ℱ (unionWith base C)) :
    ∃ M, ℱ M ∧ ∀ A, ℱ A → Sub M A → A = M := by
  classical
  exact Classical.byContradiction fun hnoMax => by
    have hstep : ∀ A, ℱ A → ∃ B, ℱ B ∧ SSub A B := by
      intro A hA
      exact Classical.byContradiction fun hno =>
        hnoMax ⟨A, hA, fun B hB hAB =>
          Classical.byContradiction fun hne => hno ⟨B, hB, hAB, Ne.symm hne⟩⟩
    let f : (α → Prop) → (α → Prop) := fun A =>
      if h : ℱ A then Classical.choose (hstep A h) else A
    have hf_mem : ∀ {A}, ℱ A → ℱ (f A) := fun {A} hA => by
      simp only [f, hA, dite_true]; exact (Classical.choose_spec (hstep A hA)).1
    have hf_ssub : ∀ {A}, ℱ A → SSub A (f A) := fun {A} hA => by
      simp only [f, hA, dite_true]; exact (Classical.choose_spec (hstep A hA)).2
    -- A conforming sub-family contains `base`, is closed under `f`, and under chain unions.
    let Conforming (K : (α → Prop) → Prop) : Prop :=
      (∀ A, K A → ℱ A) ∧ K base ∧ (∀ A, K A → K (f A)) ∧
      (∀ C, IsChain C → (∀ A, C A → K A) → K (unionWith base C))
    -- `U` is the least conforming family.
    let U : (α → Prop) → Prop := fun A => ∀ K, Conforming K → K A
    have hU_sub_F : ∀ A, U A → ℱ A := fun A hA =>
      hA ℱ ⟨fun _ h => h, hbase, fun _ h => hf_mem h, hchain⟩
    have hU_base : U base := fun _ hK => hK.2.1
    have hU_f : ∀ A, U A → U (f A) := fun A hA K hK => hK.2.2.1 A (hA K hK)
    have hU_chain : ∀ C, IsChain C → (∀ A, C A → U A) → U (unionWith base C) :=
      fun C hC hCU K hK => hK.2.2.2 C hC (fun A hA => hCU A hA K hK)
    -- Normal elements split `U` cleanly around `f c`.
    let Normal (c : α → Prop) : Prop :=
      U c ∧ ∀ x, U x → SSub x c → Sub (f x) c
    have hsplit : ∀ c, Normal c → ∀ x, U x → Sub x c ∨ Sub (f c) x := by
      intro c hc x hx
      let Bc : (α → Prop) → Prop := fun y => U y ∧ (Sub y c ∨ Sub (f c) y)
      have hBc_conf : Conforming Bc := by
        refine ⟨fun y hy => hU_sub_F y hy.1, ⟨hU_base, Or.inl (habove c (hU_sub_F c hc.1))⟩, ?_, ?_⟩
        · rintro y ⟨hyU, hyc | hcy⟩
          · refine ⟨hU_f y hyU, ?_⟩
            by_cases heq : y = c
            · subst heq; exact Or.inr (sub_refl _)
            · exact Or.inl (hc.2 y hyU ⟨hyc, heq⟩)
          · exact ⟨hU_f y hyU, Or.inr (sub_trans hcy (hf_ssub (hU_sub_F y hyU)).1)⟩
        · intro C hC hCB
          refine ⟨hU_chain C hC (fun y hy => (hCB y hy).1), ?_⟩
          by_cases hall : ∀ y, C y → Sub y c
          · exact Or.inl (union_sub (habove c (hU_sub_F c hc.1)) hall)
          · have hex : ∃ y, C y ∧ ¬ Sub y c :=
              Classical.byContradiction fun hno =>
                hall fun y hy => Classical.byContradiction fun hns => hno ⟨y, hy, hns⟩
            obtain ⟨y, hyC, hns⟩ := hex
            rcases (hCB y hyC).2 with hyc | hcy
            · exact False.elim (hns hyc)
            · exact Or.inr (sub_trans hcy (mem_sub_union base hyC))
      exact (hx Bc hBc_conf).2
    -- Every element of `U` is normal.
    have hN_conf : Conforming Normal := by
      refine ⟨fun c hc => hU_sub_F c hc.1, ?_, ?_, ?_⟩
      · refine ⟨hU_base, fun x hx hss => ?_⟩
        exact False.elim (hss.2 (sub_antisymm hss.1 (habove x (hU_sub_F x hx))))
      · intro c hc
        refine ⟨hU_f c hc.1, fun x hx hss => ?_⟩
        rcases hsplit c hc x hx with hxc | hfcx
        · by_cases heq : x = c
          · subst heq; exact sub_refl _
          · exact sub_trans (hc.2 x hx ⟨hxc, heq⟩) (hf_ssub (hU_sub_F c hc.1)).1
        · exact False.elim (hss.2 (sub_antisymm hss.1 hfcx))
      · intro C hC hCN
        refine ⟨hU_chain C hC (fun c hc => (hCN c hc).1), fun x hx hss => ?_⟩
        have hex : ∃ c, C c ∧ ¬ Sub c x :=
          Classical.byContradiction fun hno =>
            hss.2 (sub_antisymm hss.1 (union_sub (habove x (hU_sub_F x hx))
              fun c hc => Classical.byContradiction fun hns => hno ⟨c, hc, hns⟩))
        obtain ⟨c, hcC, hns⟩ := hex
        rcases hsplit c (hCN c hcC) x hx with hxc | hfcx
        · have hne : x ≠ c := fun h => hns (h ▸ sub_refl _)
          exact sub_trans ((hCN c hcC).2 x hx ⟨hxc, hne⟩) (mem_sub_union base hcC)
        · exact False.elim (hns (sub_trans (hf_ssub (hU_sub_F c (hCN c hcC).1)).1 hfcx))
    have hU_chain_all : IsChain U := by
      intro A B hA hB
      rcases hsplit A (hA Normal hN_conf) B hB with hBA | hfAB
      · exact Or.inr hBA
      · exact Or.inl (sub_trans (hf_ssub (hU_sub_F A hA)).1 hfAB)
    let M := unionWith base U
    have hMU : U M := hU_chain U hU_chain_all (fun _ h => h)
    have hfMU : U (f M) := hU_f M hMU
    have hfM_sub_M : Sub (f M) M := mem_sub_union base hfMU
    have hss := hf_ssub (hU_sub_F M hMU)
    exact hss.2 (sub_antisymm hss.1 hfM_sub_M)

end Zorn

/-- Szpilrajn's linear extension theorem: every strict partial order admits a
total strict linear extension. -/
theorem exists_linearExtension {k : Nat} (M : ColoredOrder.{u} k) :
    Nonempty (LinearExtension M) := by
  classical
  let base : M.Domain × M.Domain → Prop := fun p => M.lt p.1 p.2
  let ℱ : (M.Domain × M.Domain → Prop) → Prop := fun R =>
    (∀ x, ¬ R (x, x)) ∧
    (∀ x y z, R (x, y) → R (y, z) → R (x, z)) ∧
    (∀ p, base p → R p)
  have hbase : ℱ base := ⟨M.irrefl, fun _ _ _ => M.trans, fun _ h => h⟩
  have hchain : ∀ C, IsChain C → (∀ R, C R → ℱ R) → ℱ (unionWith base C) := by
    intro C hC hCF
    refine ⟨?_, ?_, fun _ h => Or.inl h⟩
    · rintro x (h | ⟨R, hR, hx⟩)
      · exact M.irrefl x h
      · exact (hCF R hR).1 x hx
    · intro x y z hxy hyz
      rcases hxy with h1 | ⟨R1, hR1, h1⟩
      · rcases hyz with h2 | ⟨R2, hR2, h2⟩
        · exact Or.inl (M.trans h1 h2)
        · exact Or.inr ⟨R2, hR2, (hCF R2 hR2).2.1 x y z ((hCF R2 hR2).2.2 _ h1) h2⟩
      · rcases hyz with h2 | ⟨R2, hR2, h2⟩
        · exact Or.inr ⟨R1, hR1, (hCF R1 hR1).2.1 x y z h1 ((hCF R1 hR1).2.2 _ h2)⟩
        · rcases hC hR1 hR2 with h12 | h21
          · exact Or.inr ⟨R2, hR2, (hCF R2 hR2).2.1 x y z (h12 h1) h2⟩
          · exact Or.inr ⟨R1, hR1, (hCF R1 hR1).2.1 x y z h1 (h21 h2)⟩
  obtain ⟨R, hRF, hmax⟩ := zorn_subset ℱ base hbase (fun _ hR => hR.2.2) hchain
  refine ⟨{
    lt := fun x y => R (x, y)
    irrefl := hRF.1
    trans := fun {x y z} => hRF.2.1 x y z
    extendsOrder := fun {x y} h => hRF.2.2 (x, y) h
    total := fun {x y} hne => Classical.byContradiction fun hneither => by
      have hxy : ¬ R (x, y) := fun h => hneither (Or.inl h)
      have hyx : ¬ R (y, x) := fun h => hneither (Or.inr h)
      let R' : M.Domain × M.Domain → Prop := fun p =>
        R p ∨ (p.1 = x ∨ R (p.1, x)) ∧ (y = p.2 ∨ R (y, p.2))
      have hR'_mem : ℱ R' := by
        refine ⟨?_, ?_, fun p hp => Or.inl (hRF.2.2 p hp)⟩
        · rintro a (ha | ⟨hax, hya⟩)
          · exact hRF.1 a ha
          · rcases hax with rfl | hax <;> rcases hya with rfl | hya
            · exact hne rfl
            · exact hyx hya
            · exact hyx hax
            · exact hyx (hRF.2.1 y a x hya hax)
        · intro a b c hab hbc
          rcases hab with h1 | ⟨hax, hyb⟩ <;> rcases hbc with h2 | ⟨hbx, hyc⟩
          · exact Or.inl (hRF.2.1 a b c h1 h2)
          · refine Or.inr ⟨Or.inr ?_, hyc⟩
            rcases hbx with rfl | hbx
            · exact h1
            · exact hRF.2.1 a b x h1 hbx
          · refine Or.inr ⟨hax, Or.inr ?_⟩
            rcases hyb with rfl | hyb
            · exact h2
            · exact hRF.2.1 y b c hyb h2
          · exact Or.inr ⟨hax, hyc⟩
      have heq : R' = R := hmax R' hR'_mem (fun _ h => Or.inl h)
      have hxy' : R' (x, y) := Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
      rw [heq] at hxy'
      exact hxy hxy'
  }⟩

/-! ### Part 2: Countable dense linear order without endpoints on `List Bool` -/

/-- The inorder on finite binary paths (`false < [] < true`), forming a
countable dense strict linear order without endpoints. -/
def treeLt : List Bool → List Bool → Prop
  | [], [] => False
  | [], false :: _ => False
  | [], true :: _ => True
  | false :: _, [] => True
  | true :: _, [] => False
  | false :: _, true :: _ => True
  | true :: _, false :: _ => False
  | false :: xs, false :: ys => treeLt xs ys
  | true :: xs, true :: ys => treeLt xs ys

theorem treeLt_irrefl (xs : List Bool) : ¬ treeLt xs xs := by
  induction xs with
  | nil => exact fun h => h
  | cons b xs ih => cases b <;> exact ih

theorem treeLt_trans {xs ys zs : List Bool} (h1 : treeLt xs ys) (h2 : treeLt ys zs) :
    treeLt xs zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases h1
    | cons by_ ys' =>
      cases by_
      · cases h1
      · cases zs with
        | nil => cases h2
        | cons bz zs' =>
          cases bz
          · cases h2
          · trivial
  | cons bx xs' ih =>
    cases bx
    · cases ys with
      | nil =>
        cases zs with
        | nil => cases h2
        | cons bz zs' =>
          cases bz
          · cases h2
          · trivial
      | cons by_ ys' =>
        cases by_
        · cases zs with
          | nil => trivial
          | cons bz zs' =>
            cases bz
            · exact ih h1 h2
            · trivial
        · cases zs with
          | nil => cases h2
          | cons bz zs' =>
            cases bz
            · cases h2
            · trivial
    · cases ys with
      | nil => cases h1
      | cons by_ ys' =>
        cases by_
        · cases h1
        · cases zs with
          | nil => cases h2
          | cons bz zs' =>
            cases bz
            · cases h2
            · exact ih h1 h2

theorem treeLt_total (xs ys : List Bool) : xs = ys ∨ treeLt xs ys ∨ treeLt ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inl rfl
    | cons b ys' =>
      cases b
      · exact Or.inr (Or.inr trivial)
      · exact Or.inr (Or.inl trivial)
  | cons bx xs' ih =>
    cases ys with
    | nil =>
      cases bx
      · exact Or.inr (Or.inl trivial)
      · exact Or.inr (Or.inr trivial)
    | cons by_ ys' =>
      cases bx <;> cases by_
      · rcases ih ys' with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl trivial)
      · exact Or.inr (Or.inr trivial)
      · rcases ih ys' with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

theorem treeLt_append_false (xs : List Bool) : treeLt (xs ++ [false]) xs := by
  induction xs with
  | nil => trivial
  | cons b xs ih => cases b <;> exact ih

theorem treeLt_append_true (xs : List Bool) : treeLt xs (xs ++ [true]) := by
  induction xs with
  | nil => trivial
  | cons b xs ih => cases b <;> exact ih

theorem treeLt_no_min (xs : List Bool) : ∃ ys, treeLt ys xs :=
  ⟨xs ++ [false], treeLt_append_false xs⟩

theorem treeLt_no_max (xs : List Bool) : ∃ ys, treeLt xs ys :=
  ⟨xs ++ [true], treeLt_append_true xs⟩

theorem treeLt_dense {xs ys : List Bool} (h : treeLt xs ys) :
    ∃ zs, treeLt xs zs ∧ treeLt zs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => cases h
    | cons b ys' =>
      cases b
      · cases h
      · exact ⟨true :: (ys' ++ [false]), trivial, treeLt_append_false ys'⟩
  | cons bx xs' ih =>
    cases bx
    · cases ys with
      | nil => exact ⟨false :: (xs' ++ [true]), treeLt_append_true xs', trivial⟩
      | cons by_ ys' =>
        cases by_
        · obtain ⟨zs', h1, h2⟩ := ih h
          exact ⟨false :: zs', h1, h2⟩
        · exact ⟨[], trivial, trivial⟩
    · cases ys with
      | nil => cases h
      | cons by_ ys' =>
        cases by_
        · cases h
        · obtain ⟨zs', h1, h2⟩ := ih h
          exact ⟨true :: zs', h1, h2⟩

/-- `List Bool` equipped with `treeLt` as an `OrbitPairs.AxisOrder`. -/
def treeAxisOrder : OrbitPairs.AxisOrder (List Bool) where
  lt := treeLt
  irrefl := treeLt_irrefl
  trans := treeLt_trans
  total := treeLt_total

/-- Explicit bijection between `List Bool` and `Nat`, witnessing countability
of the dense binary-tree order. -/
def treeCode : List Bool → Nat
  | [] => 0
  | false :: xs => 2 * treeCode xs + 1
  | true :: xs => 2 * treeCode xs + 2

def treeDecode (n : Nat) : List Bool :=
  match n with
  | 0 => []
  | k + 1 =>
    if k % 2 == 0 then false :: treeDecode (k / 2)
    else true :: treeDecode (k / 2)
termination_by n
decreasing_by all_goals omega

theorem treeDecode_treeCode (xs : List Bool) : treeDecode (treeCode xs) = xs := by
  induction xs with
  | nil => simp [treeCode, treeDecode]
  | cons b xs ih =>
    cases b
    · unfold treeCode treeDecode
      have hmod : (2 * treeCode xs) % 2 = 0 := by omega
      have hdiv : (2 * treeCode xs) / 2 = treeCode xs := by omega
      simp [hmod, hdiv, ih]
    · unfold treeCode treeDecode
      have hmod : (2 * treeCode xs + 1) % 2 = 1 := by omega
      have hdiv : (2 * treeCode xs + 1) / 2 = treeCode xs := by omega
      simp [hmod, hdiv, ih]

theorem treeCode_treeDecode (n : Nat) : treeCode (treeDecode n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [treeDecode, treeCode]
    | succ k =>
      unfold treeDecode
      by_cases hmod : k % 2 = 0
      · simp only [hmod, beq_self_eq_true, ite_true, treeCode]
        rw [ih (k / 2) (by omega)]
        omega
      · have hmod1 : k % 2 = 1 := by omega
        simp only [hmod1, show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ite_false, treeCode]
        rw [ih (k / 2) (by omega)]
        omega

/-! ### Part 3: Densification of protected chains -/

/-- A color is chain-regular when it is empty, a singleton, or forms a dense
strict linear order without endpoints. -/
def ColorRegular {k : Nat} (M : ColoredOrder.{u} k) (t : Fin k) : Prop :=
  (∀ x y : M.Domain, M.color x = t → M.color y = t → x = y) ∨
  ((∀ x, M.color x = t → ∃ y, M.color y = t ∧ M.lt y x) ∧
   (∀ x, M.color x = t → ∃ y, M.color y = t ∧ M.lt x y) ∧
   (∀ x y, M.color x = t → M.color y = t → M.lt x y →
      ∃ z, M.color z = t ∧ M.lt x z ∧ M.lt z y))

/-- Every protected color of `J` is empty, singleton, or dense without endpoints. -/
def DenseProtectedChains (J : NormalForm.Input) (M : ColoredOrder.{u} J.colors) : Prop :=
  ∀ t, chainSpecified J t → ColorRegular M t

private def shouldExpand (J : NormalForm.Input) (M : ColoredOrder.{u} J.colors)
    (t : Fin J.colors) : Prop :=
  chainSpecified J t ∧ ∃ a b : M.Domain, M.color a = t ∧ M.color b = t ∧ a ≠ b

private noncomputable def densifyFibers (J : NormalForm.Input)
    (M : ColoredOrder.{u} J.colors) : Fibers.{u, u} M := by
  classical
  refine {
    Point := fun a =>
      if shouldExpand J M (M.color a) then ULift.{u} (List Bool) else ULift.{u} Unit
    nonempty := fun a => by
      by_cases h : shouldExpand J M (M.color a)
      · simp only [h, ite_true]; exact ⟨ULift.up []⟩
      · simp only [h, ite_false]; exact ⟨ULift.up ()⟩
    lt := fun a p q =>
      if h : shouldExpand J M (M.color a) then
        treeLt (cast (by simp [h]) p : ULift.{u} (List Bool)).down
               (cast (by simp [h]) q : ULift.{u} (List Bool)).down
      else False
    irrefl := fun a p => by
      by_cases h : shouldExpand J M (M.color a)
      · simp only [h, dite_true]; exact treeLt_irrefl _
      · simp only [h, dite_false]; exact fun hf => hf
    trans := fun a {p q r} hpq hqr => by
      by_cases h : shouldExpand J M (M.color a)
      · simp only [h, dite_true] at hpq hqr ⊢
        exact treeLt_trans hpq hqr
      · simp only [h, dite_false] at hpq
  }

/-- Replace every point of a protected color having at least two elements with
a `List Bool` dense chain without endpoints. -/
noncomputable def densify (J : NormalForm.Input) (M : ColoredOrder.{u} J.colors) :
    ColoredOrder.{u} J.colors :=
  (densifyFibers J M).sum

private theorem not_shouldExpand_of_b1 {J : NormalForm.Input} {M : ColoredOrder.{u} J.colors}
    (hM : Models J M) {t : Fin J.colors} (h : Clause.b1 t ∈ J.clauses) :
    ¬ shouldExpand J M t := by
  rintro ⟨_, a, b, ha, hb, hne⟩
  exact hne (hM _ h a b ha hb)

private theorem not_shouldExpand_of_b2a {J : NormalForm.Input} {M : ColoredOrder.{u} J.colors}
    (hM : Models J M) {t : Fin J.colors} (h : Clause.b2a t ∈ J.clauses) :
    ¬ shouldExpand J M t := by
  rintro ⟨hcs, a, b, ha, hb, hne⟩
  rcases hcs with hb5a | hb1
  · have hinc := hM _ h a b ha hb hne
    rcases hM _ hb5a a b ha hb hne with hlt | hlt
    · exact hinc.2.1 hlt
    · exact hinc.2.2 hlt
  · exact hne (hM _ hb1 a b ha hb)

private theorem not_shouldExpand_of_b4_self {J : NormalForm.Input} {M : ColoredOrder.{u} J.colors}
    (hM : Models J M) {t : Fin J.colors} (h : Clause.b4 t t ∈ J.clauses) :
    ¬ shouldExpand J M t := by
  rintro ⟨hcs, a, b, ha, hb, hne⟩
  rcases hcs with hb5a | hb1
  · rcases hM _ hb5a a b ha hb hne with hlt | hlt
    · exact hM _ h a b ha hb hlt
    · exact hM _ h b a hb ha hlt
  · exact hne (hM _ hb1 a b ha hb)

private theorem eq_of_ulift_unit {α : Type u} (h : α = ULift.{u} Unit) (x y : α) : x = y := by
  subst h
  cases x with | up ux =>
  cases y with | up uy =>
  cases ux; cases uy; rfl

private theorem densify_fiber_eq_unit {J : NormalForm.Input} {M : ColoredOrder.{u} J.colors}
    {a : M.Domain} (h : ¬ shouldExpand J M (M.color a)) :
    (densifyFibers J M).Point a = ULift.{u} Unit := by
  classical
  change (if shouldExpand J M (M.color a) then ULift.{u} (List Bool) else ULift.{u} Unit) = _
  simp [h]

private theorem densify_fiber_eq_list {J : NormalForm.Input} {M : ColoredOrder.{u} J.colors}
    {a : M.Domain} (h : shouldExpand J M (M.color a)) :
    (densifyFibers J M).Point a = ULift.{u} (List Bool) := by
  classical
  change (if shouldExpand J M (M.color a) then ULift.{u} (List Bool) else ULift.{u} Unit) = _
  simp [h]

private theorem densify_fiber_lt_iff {J : NormalForm.Input} {M : ColoredOrder.{u} J.colors}
    {a : M.Domain} (h : shouldExpand J M (M.color a))
    (p q : (densifyFibers J M).Point a) :
    (densifyFibers J M).lt a p q ↔
      treeLt (cast (densify_fiber_eq_list h) p).down (cast (densify_fiber_eq_list h) q).down := by
  classical
  change (if h' : shouldExpand J M (M.color a) then _ else False) ↔ _
  simp only [h, dite_true]
  exact Iff.rfl

private theorem densify_no_fiber_lt {J : NormalForm.Input} {M : ColoredOrder.{u} J.colors}
    {a : M.Domain} (h : ¬ shouldExpand J M (M.color a))
    (p q : (densifyFibers J M).Point a) : ¬ (densifyFibers J M).lt a p q := by
  classical
  change ¬ (if h' : shouldExpand J M (M.color a) then _ else False)
  simp [h]

theorem densify_models {J : NormalForm.Input} {M : ColoredOrder.{u} J.colors}
    (hM : Models J M) : Models J (densify J M) := by
  intro cl hcl
  have hclM := hM cl hcl
  cases cl with
  | b1 t =>
    intro p q hp hq
    have h1 : p.1 = q.1 := hclM p.1 q.1 hp hq
    rcases p with ⟨a, pa⟩; rcases q with ⟨b, qb⟩
    dsimp at h1; subst b
    have hns : ¬ shouldExpand J M (M.color a) :=
      hp.symm ▸ not_shouldExpand_of_b1 hM hcl
    rw [eq_of_ulift_unit (densify_fiber_eq_unit hns) pa qb]
  | b2a t =>
    intro p q hp hq hne
    have hns : ¬ shouldExpand J M (M.color p.1) :=
      hp.symm ▸ not_shouldExpand_of_b2a hM hcl
    have hne1 : p.1 ≠ q.1 := by
      intro h1
      apply hne
      rcases p with ⟨a, pa⟩; rcases q with ⟨b, qb⟩
      dsimp at h1; subst b
      rw [eq_of_ulift_unit (densify_fiber_eq_unit hns) pa qb]
    exact Fibers.incomparable_lifts (densifyFibers J M) (hclM p.1 q.1 hp hq hne1)
  | b2b t s =>
    intro p q hp hq
    have hinc := hclM p.1 q.1 hp hq
    exact Fibers.incomparable_lifts (densifyFibers J M) hinc
  | b3 t s =>
    intro p q hp hq
    exact Or.inl (hclM p.1 q.1 hp hq)
  | b4 t s =>
    intro p q hp hq hlt
    rcases hlt with h | ⟨heq, hlt_f⟩
    · exact hclM p.1 q.1 hp hq h
    · have hts : t = s := hp.symm.trans ((congrArg M.color heq).trans hq)
      subst hts
      have hns : ¬ shouldExpand J M (M.color q.1) :=
        hq.symm ▸ not_shouldExpand_of_b4_self hM hcl
      exact densify_no_fiber_lt hns _ _ hlt_f
  | b5a t =>
    intro p q hp hq hne
    by_cases h1 : p.1 = q.1
    · rcases p with ⟨a, pa⟩; rcases q with ⟨b, qb⟩
      dsimp at h1; subst b
      by_cases hexp : shouldExpand J M (M.color a)
      · let x := (cast (densify_fiber_eq_list hexp) pa).down
        let y := (cast (densify_fiber_eq_list hexp) qb).down
        rcases treeLt_total x y with hxy | hxy | hyx
        · exfalso
          apply hne
          have hcast : cast (densify_fiber_eq_list hexp) pa =
              cast (densify_fiber_eq_list hexp) qb := by
            cases hx : cast (densify_fiber_eq_list hexp) pa
            cases hy : cast (densify_fiber_eq_list hexp) qb
            have hdn : x = y := hxy
            dsimp [x, y] at hdn
            rw [hx, hy] at hdn
            exact congrArg ULift.up hdn
          have hpq : pa = qb := by
            have := congrArg (cast (densify_fiber_eq_list hexp).symm) hcast
            simpa using this
          rw [hpq]
        · exact Or.inl (Or.inr ⟨rfl, (densify_fiber_lt_iff hexp pa qb).mpr hxy⟩)
        · exact Or.inr (Or.inr ⟨rfl, (densify_fiber_lt_iff hexp qb pa).mpr hyx⟩)
      · exfalso
        exact hne (by rw [eq_of_ulift_unit (densify_fiber_eq_unit hexp) pa qb])
    · exact (hclM p.1 q.1 hp hq h1).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
  | b5b t s =>
    intro p q hp hq
    exact (hclM p.1 q.1 hp hq).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
  | b6 t targets =>
    intro p hp
    obtain ⟨b, hb, hlt⟩ := hclM p.1 hp
    obtain ⟨qb⟩ := (densifyFibers J M).nonempty b
    exact ⟨⟨b, qb⟩, hb, Or.inl hlt⟩
  | b7 t targets =>
    intro p hp
    obtain ⟨b, hb, hlt⟩ := hclM p.1 hp
    obtain ⟨qb⟩ := (densifyFibers J M).nonempty b
    exact ⟨⟨b, qb⟩, hb, Or.inl hlt⟩
  | b8 t targets =>
    intro p hp
    obtain ⟨b, hb, hinc⟩ := hclM p.1 hp
    obtain ⟨qb⟩ := (densifyFibers J M).nonempty b
    exact ⟨⟨b, qb⟩, hb, Fibers.incomparable_lifts (densifyFibers J M) hinc⟩
  | b9 allowed =>
    intro p
    exact hclM p.1
  | b10 targets =>
    obtain ⟨a, ha⟩ := hclM
    obtain ⟨pa⟩ := (densifyFibers J M).nonempty a
    exact ⟨⟨a, pa⟩, ha⟩

theorem densify_regular {J : NormalForm.Input} {M : ColoredOrder.{u} J.colors} :
    DenseProtectedChains J (densify J M) := by
  classical
  intro t hcs
  by_cases htwo : ∃ a b : M.Domain, M.color a = t ∧ M.color b = t ∧ a ≠ b
  · right
    have hexp : shouldExpand J M t := ⟨hcs, htwo⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, pa⟩ ha
      have hae : shouldExpand J M (M.color a) := ha.symm ▸ hexp
      let x := (cast (densify_fiber_eq_list hae) pa).down
      let pa' : (densifyFibers J M).Point a :=
        cast (densify_fiber_eq_list hae).symm (ULift.up (x ++ [false]))
      refine ⟨⟨a, pa'⟩, ha, Or.inr ⟨rfl, (densify_fiber_lt_iff hae pa' pa).mpr ?_⟩⟩
      simpa [pa', x] using treeLt_append_false x
    · rintro ⟨a, pa⟩ ha
      have hae : shouldExpand J M (M.color a) := ha.symm ▸ hexp
      let x := (cast (densify_fiber_eq_list hae) pa).down
      let pa' : (densifyFibers J M).Point a :=
        cast (densify_fiber_eq_list hae).symm (ULift.up (x ++ [true]))
      refine ⟨⟨a, pa'⟩, ha, Or.inr ⟨rfl, (densify_fiber_lt_iff hae pa pa').mpr ?_⟩⟩
      simpa [pa', x] using treeLt_append_true x
    · rintro ⟨a, pa⟩ ⟨b, qb⟩ ha hb hlt
      have hae : shouldExpand J M (M.color a) := ha.symm ▸ hexp
      rcases hlt with hltM | ⟨heq, hltF⟩
      · let x := (cast (densify_fiber_eq_list hae) pa).down
        let pa' : (densifyFibers J M).Point a :=
          cast (densify_fiber_eq_list hae).symm (ULift.up (x ++ [true]))
        refine ⟨⟨a, pa'⟩, ha, Or.inr ⟨rfl, (densify_fiber_lt_iff hae pa pa').mpr ?_⟩, Or.inl hltM⟩
        simpa [pa', x] using treeLt_append_true x
      · dsimp at heq; subst b
        have hltT := (densify_fiber_lt_iff hae pa qb).mp hltF
        obtain ⟨z, hz1, hz2⟩ := treeLt_dense hltT
        let pz : (densifyFibers J M).Point a :=
          cast (densify_fiber_eq_list hae).symm (ULift.up z)
        refine ⟨⟨a, pz⟩, ha,
          Or.inr ⟨rfl, (densify_fiber_lt_iff hae pa pz).mpr (by simpa [pz] using hz1)⟩,
          Or.inr ⟨rfl, (densify_fiber_lt_iff hae pz qb).mpr (by simpa [pz] using hz2)⟩⟩
  · left
    rintro ⟨a, pa⟩ ⟨b, qb⟩ ha hb
    have h1 : a = b := Classical.byContradiction fun hne => htwo ⟨a, b, ha, hb, hne⟩
    subst b
    have hns : ¬ shouldExpand J M (M.color a) := fun h => htwo (ha ▸ h.2)
    rw [eq_of_ulift_unit (densify_fiber_eq_unit hns) pa qb]

/-! ### Part 4: Bridge into `Extraction.extract` -/

/-- Any satisfiable protected-entanglement normal form admits a model whose
protected chains are empty, singleton, or dense without endpoints, together
with a linear extension and its extracted `ProfileCertificate`. -/
theorem protected_sat_iff_dense_with_extension (J : NormalForm.Input) :
    NormalForm.Satisfiable.{u} J ↔
      ∃ M : ColoredOrder.{u} J.colors,
        Models J M ∧ DenseProtectedChains J M ∧ Nonempty (LinearExtension M) := by
  constructor
  · rintro ⟨M, hM⟩
    let M' := densify J M
    exact ⟨M', densify_models hM, densify_regular, exists_linearExtension M'⟩
  · rintro ⟨M, hM, _, _⟩
    exact ⟨M, hM⟩

/-- Extract a `ProfileCertificate` from any satisfiable protected-entanglement
normal form, with every protected chain regular (empty, singleton, or dense
without endpoints). -/
theorem protected_sat_iff_certificate (J : NormalForm.Input)
    (hprot : ProtectedEntanglement J) :
    NormalForm.Satisfiable.{u} J ↔
      ∃ (M : ColoredOrder.{u} J.colors) (hM : Models J M),
        DenseProtectedChains J M ∧
        Nonempty (ProfileCertificate J M.Domain (Fin J.colors)
          (fun t => (LinearExtension.protectedChain hM t).Point)) := by
  constructor
  · intro hsat
    obtain ⟨M, hM, hreg, ⟨E⟩⟩ := (protected_sat_iff_dense_with_extension J).mp hsat
    exact ⟨M, hM, hreg, ⟨E.extract hM hprot⟩⟩
  · rintro ⟨M, _, _, ⟨cert⟩⟩
    exact cert.satisfiable


private def decodePair : List Bool → Nat × Nat
  | [] => (0, 0)
  | false :: rest => (0, treeCode rest)
  | true :: rest => let p := decodePair rest; (p.1 + 1, p.2)

private theorem decodePair_encode (a b : Nat) :
    decodePair (List.replicate a true ++ false :: treeDecode b) = (a, b) := by
  induction a with
  | zero => simp [decodePair, treeCode_treeDecode]
  | succ a ih => simp [List.replicate_succ, decodePair, ih]

private def enumerateSigma {X : Type u} {Y : X → Type v}
    (E : Enumeration X) (fiber : ∀ x, Enumeration (Y x)) : Enumeration (Sigma Y) where
  get n :=
    let (a, b) := decodePair (treeDecode n)
    ⟨E.get a, (fiber (E.get a)).get b⟩
  covers := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := E.covers x
    obtain ⟨b, rfl⟩ := (fiber (E.get a)).covers y
    refine ⟨treeCode (List.replicate a true ++ false :: treeDecode b), ?_⟩
    have hp : decodePair (treeDecode (treeCode (List.replicate a true ++ false :: treeDecode b))) =
        (a, b) := by
      rw [treeDecode_treeCode, decodePair_encode]
    exact congrArg (fun p : Nat × Nat =>
      (⟨E.get p.1, (fiber (E.get p.1)).get p.2⟩ : Sigma Y)) hp

noncomputable def densifyEnumeration {I : NormalForm.Input} {M : ColoredOrder.{u} I.colors}
    (E : Enumeration M.Domain) : Enumeration (densify I M).Domain :=
  enumerateSigma E fun x => by
    classical
    by_cases hx : shouldExpand I M (M.color x)
    · rw [densify_fiber_eq_list hx]
      exact ⟨fun n => ULift.up (treeDecode n),
        fun y => ⟨treeCode y.down, by simp only [treeDecode_treeCode, ULift.up_down]⟩⟩
    · rw [densify_fiber_eq_unit hx]
      exact ⟨fun _ => ULift.up (), fun y => ⟨0, by cases y; rfl⟩⟩

/-- The profile representation can be extracted from a countable model
whose protected chains have already been made regular. -/
theorem protected_sat_iff_enumerated_certificate (I : NormalForm.Input) (hprot : ProtectedEntanglement I) :
    NormalForm.Satisfiable.{u} I ↔
      ∃ (M : ColoredOrder.{u} I.colors) (hM : Models I M),
        Nonempty (Enumeration M.Domain) ∧ DenseProtectedChains I M ∧
        Nonempty (ProfileCertificate I M.Domain (Fin I.colors)
          (fun t => (LinearExtension.protectedChain hM t).Point)) := by
  constructor
  · intro h
    obtain ⟨M, hM, ⟨E⟩⟩ := (satisfiable_iff_enumerated I).mp h
    let M' := densify I M
    have hM' := densify_models hM
    obtain ⟨ext⟩ := exists_linearExtension M'
    exact ⟨M', hM', ⟨densifyEnumeration E⟩, densify_regular, ⟨ext.extract hM' hprot⟩⟩
  · rintro ⟨M, hM, _, _, _⟩
    exact ⟨M, hM⟩

end FO2PO.ModelPrep
