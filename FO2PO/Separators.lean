import FO2PO.Extraction
import FO2PO.ModelPrep

namespace FO2PO.Separators

open FO2PO.NormalForm FO2PO.Reconstruction FO2PO.Cuts FO2PO.OrbitPairs

universe u v w z

/-! ### 1. Protected chain profile monotonicity and `2k + 1` profile bound -/

/-- The set of colors realized strictly above `a` in `M`. -/
def aboveSet {k : Nat} (M : ColoredOrder.{u} k) (a : M.Domain) (t : Fin k) : Prop :=
  ∃ b, M.color b = t ∧ M.lt a b

/-- The set of colors realized strictly below `a` in `M`. -/
def belowSet {k : Nat} (M : ColoredOrder.{u} k) (a : M.Domain) (t : Fin k) : Prop :=
  ∃ b, M.color b = t ∧ M.lt b a

theorem aboveSet_anti {k : Nat} (M : ColoredOrder.{u} k) {a b : M.Domain}
    (h : M.lt a b) : Included (aboveSet M b) (aboveSet M a) := by
  rintro t ⟨c, hc, hbc⟩
  exact ⟨c, hc, M.trans h hbc⟩

theorem belowSet_mono {k : Nat} (M : ColoredOrder.{u} k) {a b : M.Domain}
    (h : M.lt a b) : Included (belowSet M a) (belowSet M b) := by
  rintro t ⟨c, hc, hca⟩
  exact ⟨c, hc, M.trans hca h⟩

/-- Monotone integer index in `Fin (2k + 1)` tracking how many color bits have switched
along a chain: `|belowSet a| + (k - |aboveSet a|)`. -/
noncomputable def profileIndex {k : Nat} (M : ColoredOrder.{u} k) (a : M.Domain) :
    Fin (2 * k + 1) := by
  classical
  let bCount := ((List.finRange k).filter (fun t => decide (belowSet M a t))).length
  let naCount := ((List.finRange k).filter (fun t => decide (¬ aboveSet M a t))).length
  refine ⟨bCount + naCount, ?_⟩
  have hb : bCount ≤ k := Nat.le_trans (List.length_filter_le ..) (by simp)
  have hna : naCount ≤ k := Nat.le_trans (List.length_filter_le ..) (by simp)
  omega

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

theorem profileIndex_mono {k : Nat} (M : ColoredOrder.{u} k) {a b : M.Domain}
    (h : M.lt a b) : (profileIndex M a).val ≤ (profileIndex M b).val := by
  classical
  dsimp only [profileIndex]
  have h1 := filter_length_le_of_imp (List.finRange k)
    (fun t => decide (belowSet M a t)) (fun t => decide (belowSet M b t))
    (fun t _ ht => decide_eq_true (belowSet_mono M h (of_decide_eq_true ht)))
  have h2 := filter_length_le_of_imp (List.finRange k)
    (fun t => decide (¬ aboveSet M a t)) (fun t => decide (¬ aboveSet M b t))
    (fun t _ ht => decide_eq_true (fun hab => of_decide_eq_true ht (aboveSet_anti M h hab)))
  omega

theorem profileIndex_strict {k : Nat} (M : ColoredOrder.{u} k) {a b : M.Domain}
    (h : M.lt a b)
    (hne : ¬ ((∀ t, aboveSet M a t ↔ aboveSet M b t) ∧ (∀ t, belowSet M a t ↔ belowSet M b t))) :
    (profileIndex M a).val < (profileIndex M b).val := by
  classical
  dsimp only [profileIndex]
  have h1 := filter_length_le_of_imp (List.finRange k)
    (fun t => decide (belowSet M a t)) (fun t => decide (belowSet M b t))
    (fun t _ ht => decide_eq_true (belowSet_mono M h (of_decide_eq_true ht)))
  have h2 := filter_length_le_of_imp (List.finRange k)
    (fun t => decide (¬ aboveSet M a t)) (fun t => decide (¬ aboveSet M b t))
    (fun t _ ht => decide_eq_true (fun hab => of_decide_eq_true ht (aboveSet_anti M h hab)))
  by_cases hbelow : ∀ t, belowSet M a t ↔ belowSet M b t
  · have habove : ¬ ∀ t, aboveSet M a t ↔ aboveSet M b t := fun ha => hne ⟨ha, hbelow⟩
    have hex : ∃ t : Fin k, aboveSet M a t ∧ ¬ aboveSet M b t :=
      Classical.byContradiction fun hno => habove fun t =>
        ⟨fun ha => Classical.byContradiction fun hnb => hno ⟨t, ha, hnb⟩,
         fun hb => aboveSet_anti M h hb⟩
    obtain ⟨t, hat, hnbt⟩ := hex
    have h2lt := filter_length_lt_of_strict (List.finRange k)
      (fun t => decide (¬ aboveSet M a t)) (fun t => decide (¬ aboveSet M b t))
      (fun s _ hs => decide_eq_true (fun hab => of_decide_eq_true hs (aboveSet_anti M h hab)))
      ⟨t, List.mem_finRange t, decide_eq_false (fun hn => hn hat), decide_eq_true hnbt⟩
    omega
  · have hex : ∃ t : Fin k, ¬ belowSet M a t ∧ belowSet M b t :=
      Classical.byContradiction fun hno => hbelow fun t =>
        ⟨fun ha => belowSet_mono M h ha,
         fun hb => Classical.byContradiction fun hna => hno ⟨t, hna, hb⟩⟩
    obtain ⟨t, hnat, hbt⟩ := hex
    have h1lt := filter_length_lt_of_strict (List.finRange k)
      (fun t => decide (belowSet M a t)) (fun t => decide (belowSet M b t))
      (fun s _ hs => decide_eq_true (belowSet_mono M h (of_decide_eq_true hs)))
      ⟨t, List.mem_finRange t, decide_eq_false hnat, decide_eq_true hbt⟩
    omega

/-- Along any chain `S` in `M`, two points with the same `profileIndex` must have the
exact same `(aboveSet, belowSet)` profile. Hence at most `2k + 1` distinct profiles
occur on any protected chain. -/
theorem same_profile_of_profileIndex_eq {k : Nat} {M : ColoredOrder.{u} k} (S : Chain M)
    {a b : M.Domain} (ha : S.mem a) (hb : S.mem b)
    (heq : profileIndex M a = profileIndex M b) :
    (∀ t, aboveSet M a t ↔ aboveSet M b t) ∧ (∀ t, belowSet M a t ↔ belowSet M b t) := by
  have hval : (profileIndex M a).val = (profileIndex M b).val := congrArg Fin.val heq
  rcases S.total ha hb with rfl | hab | hba
  · exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · exact Classical.byContradiction fun hne =>
      Nat.ne_of_lt (profileIndex_strict M hab hne) hval
  · exact Classical.byContradiction fun hne =>
      Nat.ne_of_lt (profileIndex_strict M hba fun ⟨ha', hb'⟩ =>
        hne ⟨fun t => (ha' t).symm, fun t => (hb' t).symm⟩) hval.symm

private theorem nodup_fin_length_le {n : Nat} {xs : List (Fin n)} (hnd : xs.Nodup) :
    xs.length ≤ n := by
  have hsub : ∀ x ∈ xs, x ∈ List.finRange n := fun x _ => List.mem_finRange x
  have hlen : ∀ (ys zs : List (Fin n)), ys.Nodup → (∀ x ∈ ys, x ∈ zs) → ys.length ≤ zs.length := by
    intro ys
    induction ys with
    | nil => intros; simp
    | cons a ys ih =>
      intro zs hnd' hsub'
      obtain ⟨hna, hnd_tail⟩ := List.nodup_cons.mp hnd'
      let zs' := zs.filter (· != a)
      have hsub_tail : ∀ x ∈ ys, x ∈ zs' := by
        intro x hx
        refine List.mem_filter.mpr ⟨hsub' x (List.mem_cons_of_mem _ hx), ?_⟩
        simp only [bne_iff_ne]
        exact fun heq => hna (heq ▸ hx)
      have hlt_zs : zs'.length < zs.length := by
        have hmem_a : a ∈ zs := hsub' a (List.mem_cons_self ..)
        dsimp only [zs']
        clear ih hsub_tail hsub' hnd_tail hna hnd'
        induction zs with
        | nil => cases hmem_a
        | cons b zs ihz =>
          simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hmem_a with rfl | hm
          · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
            have := List.length_filter_le (p := (· != a)) (l := zs)
            omega
          · have hlt := ihz hm
            cases (b != a) <;> simp <;> omega
      have htail_le := ih zs' hnd_tail hsub_tail
      simp only [List.length_cons]; omega
  simpa using hlen xs (List.finRange n) hnd hsub

/-- Any list of points on a chain `S` having pairwise distinct `(aboveSet, belowSet)`
profiles has length at most `2k + 1`. -/
theorem chain_distinct_profiles_le {k : Nat} {M : ColoredOrder.{u} k} (S : Chain M)
    (pts : List M.Domain)
    (hmem : ∀ a ∈ pts, S.mem a)
    (hdist : pts.Pairwise fun a b =>
      ¬ ((∀ t, aboveSet M a t ↔ aboveSet M b t) ∧ (∀ t, belowSet M a t ↔ belowSet M b t))) :
    pts.length ≤ 2 * k + 1 := by
  have hnd : (pts.map (profileIndex M)).Nodup := by
    induction pts with
    | nil => simp
    | cons a pts ih =>
      obtain ⟨hrel, htail⟩ := List.pairwise_cons.mp hdist
      refine List.nodup_cons.mpr ⟨fun hdup => ?_, ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) htail⟩
      obtain ⟨b, hb, hpeq⟩ := List.mem_map.mp hdup
      exact hrel b hb (same_profile_of_profileIndex_eq S (hmem a (List.mem_cons_self ..))
        (hmem b (List.mem_cons_of_mem _ hb)) hpeq.symm)
  simpa [List.length_map] using nodup_fin_length_le hnd

/-! ### 2. Exact rectangle-separator characterization of `F ⊆ Q` -/

section RectangleSeparators

variable {D : Type u} {C : Type v} {I : Type w} {Axis : I → Type z}

/-- Left side of the B3 rectangle for `(p, r)`: points `x` with `p ∈ {color x} ∪ above x`. -/
def RectLeft (B : Data D C I Axis) (p : C) (x : D) : Prop :=
  B.afterTypes x p

/-- Right side of the B3 rectangle for `(p, r)`: points `y` with `r ∈ {color y} ∪ below y`. -/
def RectRight (B : Data D C I Axis) (r : C) (y : D) : Prop :=
  B.beforeTypes y r

theorem F_iff_rect (B : Data D C I Axis) (x y : D) :
    B.F x y ↔ ∃ p r, B.forced p r ∧ RectLeft B p x ∧ RectRight B r y :=
  ⟨fun ⟨p, r, hx, hy, hpr⟩ => ⟨p, r, hpr, hx, hy⟩,
   fun ⟨p, r, hpr, hx, hy⟩ => ⟨p, r, hx, hy, hpr⟩⟩

/-- Single-point separator data for one B3 rectangle `X_p × Y_r`, separating all four
components of `Q = P ∧ M ∧ W ∧ precedes` into independent left-only and right-only checks. -/
structure RectSep (B : Data D C I Axis) (p r : C) where
  /-- Type-propagation separators `A_{pr}` and `B_{pr}` for `P`. -/
  sepAbove : C → Prop
  sepBelow : C → Prop
  /-- Cut-monotonicity separators `L_i` and `U_i` for `M`. -/
  sepLo : (i : I) → Axis i → Prop
  sepHi : (i : I) → Axis i → Prop
  /-- Endpoint-association separators for `W`: `W_left` separates anchored `hi x` from `lo y`;
  `W_right` separates `hi x` from anchored `lo y`. -/
  sepWLeft : (i : I) → Axis i → Prop
  sepWRight : (i : I) → Axis i → Prop
  /-- Precedence separator cut on `D` (downward closed under `precedes`). -/
  sepPrec : D → Prop
  sepPrec_closed : ∀ ⦃u v⦄, B.precedes u v → sepPrec v → sepPrec u
  /-- Single-point checks on the left side `X_p`. -/
  leftOk : ∀ x, RectLeft B p x →
    Included sepAbove (B.above x) ∧
    Included (B.beforeTypes x) sepBelow ∧
    (∀ i, Included (B.lo x i) (sepLo i) ∧ Included (B.hi x i) (sepHi i)) ∧
    (∀ i, B.anchor x = some i → Included (B.hi x i) (sepWLeft i)) ∧
    (∀ i, Included (B.hi x i) (sepWRight i)) ∧
    sepPrec x
  /-- Single-point checks on the right side `Y_r`. -/
  rightOk : ∀ y, RectRight B r y →
    Included (B.afterTypes y) sepAbove ∧
    Included sepBelow (B.below y) ∧
    (∀ i, Included (sepLo i) (B.lo y i) ∧ Included (sepHi i) (B.hi y i)) ∧
    (∀ i, Included (sepWLeft i) (B.lo y i)) ∧
    (∀ i, B.anchor y = some i → Included (sepWRight i) (B.lo y i)) ∧
    ¬ sepPrec y

/-- A rectangle `(p, r)` is separated if either side is empty or it admits a `RectSep`. -/
def RectSeparated (B : Data D C I Axis) (p r : C) : Prop :=
  (∀ x, ¬ RectLeft B p x) ∨ (∀ y, ¬ RectRight B r y) ∨ Nonempty (RectSep B p r)

/-- Soundness of rectangle separators: if `(p, r)` is separated, every pair `(x, y)` in
`X_p × Y_r` satisfies `B.Q x y`. -/
theorem rect_Q_of_separated (B : Data D C I Axis)
    (htotal : ∀ x y : D, x = y ∨ B.precedes x y ∨ B.precedes y x)
    {p r : C} (hsep : RectSeparated B p r) :
    ∀ x y, RectLeft B p x → RectRight B r y → B.Q x y := by
  intro x y hx hy
  rcases hsep with hL | hR | hS
  · exact False.elim (hL x hx)
  · exact False.elim (hR y hy)
  · obtain ⟨S⟩ := hS
    obtain ⟨hP1x, hP2x, hMx, hWLx, hWRx, hPx⟩ := S.leftOk x hx
    obtain ⟨hP1y, hP2y, hMy, hWLy, hWRy, hPy⟩ := S.rightOk y hy
    refine ⟨⟨hP1y.trans hP1x, hP2x.trans hP2y⟩,
      fun i => ⟨(hMx i).1.trans (hMy i).1, (hMx i).2.trans (hMy i).2⟩,
      ⟨fun i ha => (hWLx i ha).trans (hWLy i), fun i ha => (hWRx i).trans (hWRy i ha)⟩, ?_⟩
    rcases htotal x y with rfl | hxy | hyx
    · exact False.elim (hPy hPx)
    · exact hxy
    · exact False.elim (hPy (S.sepPrec_closed hyx hPx))

/-- Completeness of rectangle separators: whenever every pair in `X_p × Y_r` satisfies
`B.Q x y`, taking unions on the left side yields an explicit `RectSep B p r`. -/
theorem rect_separated_of_Q (B : Data D C I Axis) {p r : C}
    (hQ : ∀ x y, RectLeft B p x → RectRight B r y → B.Q x y) :
    RectSeparated B p r := by
  right; right
  refine ⟨{
    sepAbove := fun c => ∃ y, RectRight B r y ∧ B.afterTypes y c
    sepBelow := fun c => ∃ x, RectLeft B p x ∧ B.beforeTypes x c
    sepLo := fun i s => ∃ x, RectLeft B p x ∧ B.lo x i s
    sepHi := fun i s => ∃ x, RectLeft B p x ∧ B.hi x i s
    sepWLeft := fun i s => ∃ x, RectLeft B p x ∧ B.anchor x = some i ∧ B.hi x i s
    sepWRight := fun i s => ∃ x, RectLeft B p x ∧ B.hi x i s
    sepPrec := fun z => ∃ x, RectLeft B p x ∧ (z = x ∨ B.precedes z x)
    sepPrec_closed := by
      rintro u v huv ⟨x, hx, hvx | hvx⟩
      · exact ⟨x, hx, Or.inr (hvx ▸ huv)⟩
      · exact ⟨x, hx, Or.inr (B.precedes_trans huv hvx)⟩
    leftOk := by
      intro x hx
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro c ⟨y, hy, hcy⟩
        exact (hQ x y hx hy).1.1 hcy
      · intro c hcx
        exact ⟨x, hx, hcx⟩
      · intro i
        exact ⟨fun {_} hs => ⟨x, hx, hs⟩, fun {_} hs => ⟨x, hx, hs⟩⟩
      · intro i ha s hs
        exact ⟨x, hx, ha, hs⟩
      · intro i s hs
        exact ⟨x, hx, hs⟩
      · exact ⟨x, hx, Or.inl rfl⟩
    rightOk := by
      intro y hy
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hcy
        exact ⟨y, hy, hcy⟩
      · rintro c ⟨x, hx, hcx⟩
        exact (hQ x y hx hy).1.2 hcx
      · intro i
        refine ⟨?_, ?_⟩
        · rintro s ⟨x, hx, hs⟩
          exact (hQ x y hx hy).2.1 i |>.1 hs
        · rintro s ⟨x, hx, hs⟩
          exact (hQ x y hx hy).2.1 i |>.2 hs
      · rintro i s ⟨x, hx, ha, hs⟩
        exact (hQ x y hx hy).2.2.1.1 i ha hs
      · rintro i ha s ⟨x, hx, hs⟩
        exact (hQ x y hx hy).2.2.1.2 i ha hs
      · rintro ⟨x, hx, rfl | hyx⟩
        · exact B.precedes_irrefl y (hQ y y hx hy).2.2.2
        · exact B.precedes_irrefl x (B.precedes_trans (hQ x y hx hy).2.2.2 hyx)
  }⟩

/-- Exact equivalence: `F ⊆ Q` holds if and only if every forced B3 rectangle `(p, r)`
admits single-point separator constants. -/
theorem forcedSound_iff_separators (B : Data D C I Axis)
    (htotal : ∀ x y : D, x = y ∨ B.precedes x y ∨ B.precedes y x) :
    (∀ {x y}, B.F x y → B.Q x y) ↔ ∀ p r, B.forced p r → RectSeparated B p r := by
  constructor
  · intro hF p r hpr
    exact rect_separated_of_Q B (fun x y hx hy => hF ⟨p, r, hx, hy, hpr⟩)
  · intro hsep x y ⟨p, r, hx, hy, hpr⟩
    exact rect_Q_of_separated B htotal (hsep p r hpr) x y hx hy

/-- When every `B.lo x i` and `B.hi x i` is an initial segment of an axis chain `S i`,
the canonical union separator produced by `rect_separated_of_Q` has initial-segment cuts
on every axis. -/
theorem rect_separated_initial_cuts {k : Nat} {M : ColoredOrder.{u} k}
    (S : (i : I) → Chain M)
    (B : Data D C I (fun i => (S i).Point))
    (hlo : ∀ x i, (S i).Initial (B.lo x i))
    (hhi : ∀ x i, (S i).Initial (B.hi x i))
    {p r : C} (hQ : ∀ x y, RectLeft B p x → RectRight B r y → B.Q x y) :
    ∃ sep : RectSep B p r,
      ∀ i, (S i).Initial (sep.sepLo i) ∧ (S i).Initial (sep.sepHi i) ∧
           (S i).Initial (sep.sepWLeft i) ∧ (S i).Initial (sep.sepWRight i) := by
  refine ⟨{
    sepAbove := fun c => ∃ y, RectRight B r y ∧ B.afterTypes y c
    sepBelow := fun c => ∃ x, RectLeft B p x ∧ B.beforeTypes x c
    sepLo := fun i s => ∃ x, RectLeft B p x ∧ B.lo x i s
    sepHi := fun i s => ∃ x, RectLeft B p x ∧ B.hi x i s
    sepWLeft := fun i s => ∃ x, RectLeft B p x ∧ B.anchor x = some i ∧ B.hi x i s
    sepWRight := fun i s => ∃ x, RectLeft B p x ∧ B.hi x i s
    sepPrec := fun z => ∃ x, RectLeft B p x ∧ (z = x ∨ B.precedes z x)
    sepPrec_closed := by
      rintro u v huv ⟨x, hx, hvx | hvx⟩
      · exact ⟨x, hx, Or.inr (hvx ▸ huv)⟩
      · exact ⟨x, hx, Or.inr (B.precedes_trans huv hvx)⟩
    leftOk := by
      intro x hx
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro c ⟨y, hy, hcy⟩; exact (hQ x y hx hy).1.1 hcy
      · intro c hcx; exact ⟨x, hx, hcx⟩
      · intro i; exact ⟨fun {_} hs => ⟨x, hx, hs⟩, fun {_} hs => ⟨x, hx, hs⟩⟩
      · intro i ha s hs; exact ⟨x, hx, ha, hs⟩
      · intro i s hs; exact ⟨x, hx, hs⟩
      · exact ⟨x, hx, Or.inl rfl⟩
    rightOk := by
      intro y hy
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hcy; exact ⟨y, hy, hcy⟩
      · rintro c ⟨x, hx, hcx⟩; exact (hQ x y hx hy).1.2 hcx
      · intro i
        exact ⟨fun {_} ⟨x, hx, hs⟩ => (hQ x y hx hy).2.1 i |>.1 hs,
               fun {_} ⟨x, hx, hs⟩ => (hQ x y hx hy).2.1 i |>.2 hs⟩
      · rintro i s ⟨x, hx, ha, hs⟩; exact (hQ x y hx hy).2.2.1.1 i ha hs
      · rintro i ha s ⟨x, hx, hs⟩; exact (hQ x y hx hy).2.2.1.2 i ha hs
      · rintro ⟨x, hx, rfl | hyx⟩
        · exact B.precedes_irrefl y (hQ y y hx hy).2.2.2
        · exact B.precedes_irrefl x (B.precedes_trans (hQ x y hx hy).2.2.2 hyx)
  }, ?_⟩
  intro i
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro s t hst ⟨x, hx, ht⟩; exact ⟨x, hx, hlo x i hst ht⟩
  · rintro s t hst ⟨x, hx, ht⟩; exact ⟨x, hx, hhi x i hst ht⟩
  · rintro s t hst ⟨x, hx, ha, ht⟩; exact ⟨x, hx, ha, hhi x i hst ht⟩
  · rintro s t hst ⟨x, hx, ht⟩; exact ⟨x, hx, hhi x i hst ht⟩

/-! ### 3. Strict/weak threshold separator on any Dedekind-complete cut order -/

/-- On the Dedekind-complete linear order `S.Cut` of initial segments of a chain `S`,
every pair of sets `(L, R)` satisfying `∀ a ∈ L, ∀ b ∈ R, a < b` is separated by a single
cut `c : S.Cut` plus one Boolean `strictLeft` indicating which side is strict. -/
theorem cutOrder_strict_separator {k : Nat} {M : ColoredOrder.{u} k} (S : Chain M)
    (L R : S.Cut → Prop) :
    (∀ a b, L a → R b → S.cutOrder.lt a b) ↔
    ∃ (c : S.Cut) (strictLeft : Bool),
      (∀ a, L a → if strictLeft then S.cutOrder.lt a c else S.cutOrder.le a c) ∧
      (∀ b, R b → if strictLeft then S.cutOrder.le c b else S.cutOrder.lt c b) := by
  classical
  constructor
  · intro hlt
    -- Let `c` be the supremum (union) of all cuts in `L`.
    let c : S.Cut := ⟨fun s => ∃ a, L a ∧ a.1 s, by
      rintro s t hst ⟨a, ha, hat⟩
      exact ⟨a, ha, a.2 hst hat⟩⟩
    have hc_ge : ∀ a, L a → S.cutOrder.le a c := by
      intro a ha
      have hinc : Included a.1 c.1 := fun {_} hs => ⟨a, ha, hs⟩
      rcases S.cutOrder.total a c with heq | h | h
      · exact Or.inl heq
      · exact Or.inr h
      · exact False.elim (h.2.elim fun t ⟨hta, hnt⟩ => hnt (hinc hta))
    have hc_le : ∀ b, R b → S.cutOrder.le c b := by
      intro b hb
      have hinc : Included c.1 b.1 := by
        rintro s ⟨a, ha, has⟩
        exact (hlt a b ha hb).1 has
      rcases S.cutOrder.total c b with heq | h | h
      · exact Or.inl heq
      · exact Or.inr h
      · exact False.elim (h.2.elim fun t ⟨htc, hnb⟩ => hnb (hinc htc))
    by_cases hRc : R c
    · -- `c ∈ R`, so every `a ∈ L` satisfies `a < c`, and every `b ∈ R` satisfies `c ≤ b`.
      refine ⟨c, true, ?_, ?_⟩
      · intro a ha; exact hlt a c ha hRc
      · intro b hb; exact hc_le b hb
    · -- `c ∉ R`, so every `a ∈ L` satisfies `a ≤ c`, and every `b ∈ R` satisfies `c < b`.
      refine ⟨c, false, ?_, ?_⟩
      · intro a ha; exact hc_ge a ha
      · intro b hb
        rcases hc_le b hb with rfl | hcb
        · exact False.elim (hRc hb)
        · exact hcb
  · rintro ⟨c, strictLeft, hL, hR⟩ a b ha hb
    cases strictLeft
    · exact S.cutOrder.lt_of_le_lt (hL a ha) (hR b hb)
    · exact S.cutOrder.lt_of_lt_le (hL a ha) (hR b hb)

end RectangleSeparators

end FO2PO.Separators
