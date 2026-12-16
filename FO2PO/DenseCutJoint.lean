import FO2PO.CutPairCheck

/-! Finite representatives for joint cut tests on dense marked axes. -/
namespace FO2PO.DenseCutJoint

open ModelPrep CutOrbits OrbitPairs CutSlots CutIntervalExtrema
open FreeOrbitProjections (PairCell)

private inductive Tag where
  | before | through | irrational
  deriving DecidableEq

private def tagOf : CutKind → Tag
  | .throughPoint => .through
  | .irrational => .irrational
  | _ => .before

private def tagRank : Tag → Nat
  | .before => 0
  | .through => 1
  | .irrational => 2

private structure Block where
  point : List Bool
  irrational : TreeCut
  spacer : TreeCut
  kind : CutKind.irrational.matches irrational
  through_lt : treeCutOrder.lt (TreeCut.through point) irrational
  irr_lt : treeCutOrder.lt irrational spacer

private def Block.at (B : Block) : Tag → TreeCut
  | .before => TreeCut.before B.point
  | .through => TreeCut.through B.point
  | .irrational => B.irrational

private theorem Block.at_le_irr (B : Block) (t : Tag) : treeCutOrder.le (B.at t) B.irrational := by
  cases t
  · exact Or.inr (treeCutOrder.trans (treeCut_before_lt_through B.point) B.through_lt)
  · exact Or.inr B.through_lt
  · exact Or.inl rfl

private theorem Block.before_le_at (B : Block) (t : Tag) :
    treeCutOrder.le (TreeCut.before B.point) (B.at t) := by
  cases t
  · exact Or.inl rfl
  · exact Or.inr (treeCut_before_lt_through B.point)
  · exact Or.inr (treeCutOrder.trans (treeCut_before_lt_through B.point) B.through_lt)

private theorem Block.kind_at (B : Block) (k : CutKind) (h₀ : k ≠ .empty) (h₁ : k ≠ .full) :
    k.matches (B.at (tagOf k)) := by
  cases k
  · exact (h₀ rfl).elim
  · exact (h₁ rfl).elim
  · exact ⟨B.point, rfl⟩
  · exact ⟨B.point, rfl⟩
  · exact B.kind

private theorem Block.lt_iff (B : Block) (a b : Tag) :
    treeCutOrder.lt (B.at a) (B.at b) ↔ tagRank a < tagRank b := by
  have bt := treeCut_before_lt_through B.point
  have bi := treeCutOrder.trans bt B.through_lt
  have notReverse {A C : TreeCut} (h : treeCutOrder.lt A C) : ¬ treeCutOrder.lt C A :=
    fun ha => treeCutOrder.irrefl A (treeCutOrder.trans h ha)
  cases a <;> cases b <;>
    simp [Block.at, tagRank, treeCutOrder.irrefl, bt, bi, B.through_lt, notReverse bt,
      notReverse bi, notReverse B.through_lt]

private theorem Block.adj_iff (B : Block) (a b : Tag) :
    treeCutOrder.Gap .adjacent (B.at a) (B.at b) ↔ a = .before ∧ b = .through := by
  constructor
  · intro h
    obtain ⟨p, hp, hq⟩ := treeCut_adjacent_iff.mp h
    have ha : a = .before := by
      cases a
      · rfl
      · exact (treeCut_before_ne_through p B.point hp.symm).elim
      · exact (B.kind.2.2.1 p hp).elim
    have hb : b = .through := by
      cases b
      · exact (treeCut_before_ne_through B.point p hq).elim
      · rfl
      · exact (B.kind.2.2.2 p hq).elim
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    exact treeCut_adjacent_iff.mpr ⟨B.point, rfl, rfl⟩

private structure Blocks (L R : TreeCut) (n : Nat) where
  block : Fin n → Block
  lower : ∀ i, treeCutOrder.lt L (TreeCut.before (block i).point)
  upper : ∀ i, treeCutOrder.lt (block i).spacer R
  ordered : ∀ i j : Fin n, i.val < j.val →
    treeCutOrder.lt (block i).spacer (TreeCut.before (block j).point)

private theorem between_of_strict_not_adjacent {A B : TreeCut} (h : treeCutOrder.lt A B)
    (hna : ¬ treeCutOrder.Gap .adjacent A B) : treeCutOrder.Between A B :=
  Classical.byContradiction (fun hn => hna ⟨h, hn⟩)

private theorem blocks_exist (L R : TreeCut) (h : treeCutOrder.Between L R) (n : Nat) :
    Nonempty (Blocks L R n) := by
  induction n generalizing L R with
  | zero => exact ⟨⟨Fin.elim0, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i)⟩⟩
  | succ n ih =>
    obtain ⟨a, b, hLa, hab, hbR⟩ := point_window h
    obtain ⟨C, hk, ha, hb⟩ := irrational_between_points hab
    have through : treeCutOrder.lt (TreeCut.through a) C := by
      rcases (treeCut_mem_iff_through_le C a).mp ha with he | hl
      · exact (hk.2.2.2 a he.symm).elim
      · exact hl
    have spacer : treeCutOrder.lt C (TreeCut.through b) :=
      treeCutOrder.lt_of_le_lt ((treeCut_not_mem_iff_le_before C b).mp hb) (treeCut_before_lt_through b)
    have tail : treeCutOrder.Between (TreeCut.through b) R := by
      apply between_of_strict_not_adjacent hbR
      rintro hadj
      obtain ⟨p, he, _⟩ := treeCut_adjacent_iff.mp hadj
      exact treeCut_before_ne_through p b he.symm
    obtain ⟨D⟩ := ih _ _ tail
    let first : Block := ⟨a, C, TreeCut.through b, hk, through, spacer⟩
    refine ⟨⟨Fin.cases first D.block, ?_, ?_, ?_⟩⟩
    · intro i
      refine Fin.cases hLa (fun j => ?_) i
      exact treeCutOrder.trans (treeCutOrder.trans hLa (treeCut_before_lt_through a))
        (treeCutOrder.trans (treeCut_through_lt_through_iff.mpr hab) (D.lower j))
    · intro i
      exact Fin.cases hbR D.upper i
    · intro i j
      refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
      · refine Fin.cases (fun h : (0 : Fin (n + 1)).val < 0 => (Nat.not_lt_zero _ h).elim)
          (fun j _ => D.lower j) j
      · refine Fin.cases (fun h : i.succ.val < 0 => (Nat.not_lt_zero _ h).elim)
          (fun j h => D.ordered i j (by simpa only [Fin.val_succ, Nat.succ_lt_succ_iff] using h)) j

private theorem Blocks.inside {L R : TreeCut} {n : Nat} (D : Blocks L R n) (i : Fin n) (a : Tag) :
    treeCutOrder.lt L ((D.block i).at a) ∧ treeCutOrder.lt ((D.block i).at a) R :=
  ⟨treeCutOrder.lt_of_lt_le (D.lower i) ((D.block i).before_le_at a),
    treeCutOrder.trans (treeCutOrder.lt_of_le_lt ((D.block i).at_le_irr a) (D.block i).irr_lt) (D.upper i)⟩

private theorem Blocks.between {L R : TreeCut} {n : Nat} (D : Blocks L R n)
    {i j : Fin n} (h : i.val < j.val) (a b : Tag) :
    treeCutOrder.Between ((D.block i).at a) ((D.block j).at b) :=
  ⟨(D.block i).spacer, treeCutOrder.lt_of_le_lt ((D.block i).at_le_irr a) (D.block i).irr_lt,
    treeCutOrder.lt_of_lt_le (D.ordered i j h) ((D.block j).before_le_at b)⟩

/-- The first cut in the two-element block of a tree point. All other cuts
are their own block representatives. -/
private noncomputable def base (A : TreeCut) : TreeCut := by
  classical
  exact if h : ∃ p, A = TreeCut.through p then TreeCut.before (Classical.choose h) else A

private theorem base_through (p : List Bool) : base (TreeCut.through p) = TreeCut.before p := by
  classical
  unfold base
  have h : ∃ t, TreeCut.through p = TreeCut.through t := ⟨p, rfl⟩
  rw [dite_eq_left h]
  exact congrArg TreeCut.before (treeCut_through_inj (Classical.choose_spec h)).symm

private theorem base_before (p : List Bool) : base (TreeCut.before p) = TreeCut.before p := by
  classical
  exact dite_eq_right (fun ⟨t, ht⟩ => treeCut_before_ne_through p t ht)

private theorem base_status (A : TreeCut) :
    base A = A ∨ treeCutOrder.Gap .adjacent (base A) A := by
  classical
  by_cases h : ∃ p, A = TreeCut.through p
  · obtain ⟨p, rfl⟩ := h
    exact Or.inr (base_through p ▸ treeCut_adjacent_iff.mpr ⟨p, rfl, rfl⟩)
  · exact Or.inl (dite_eq_right h)

private theorem base_not_through (A : TreeCut) (p : List Bool) : base A ≠ TreeCut.through p := by
  classical
  by_cases h : ∃ u, A = TreeCut.through u
  · obtain ⟨t, rfl⟩ := h
    rw [base_through]
    exact treeCut_before_ne_through t p
  · rw [show base A = A from dite_eq_right h]
    exact fun he => h ⟨p, he⟩

private theorem base_equal_of_adjacent {A B : TreeCut} (h : treeCutOrder.Gap .adjacent A B) :
    base A = base B := by
  obtain ⟨p, rfl, rfl⟩ := treeCut_adjacent_iff.mp h
  rw [base_before, base_through]

private theorem strict_of_base_lt {A B : TreeCut} (h : treeCutOrder.lt (base A) (base B)) :
    treeCutOrder.lt A B := by
  have hAB : treeCutOrder.lt A (base B) := by
    rcases base_status A with he | ha
    · exact he ▸ h
    · rcases treeCutOrder.total A (base B) with he | hl | hr
      · obtain ⟨p, _, hp⟩ := treeCut_adjacent_iff.mp ha
        exact (base_not_through B p (he.symm.trans hp)).elim
      · exact hl
      · exact (ha.2 ⟨base B, h, hr⟩).elim
  rcases base_status B with he | hb
  · exact he ▸ hAB
  · exact treeCutOrder.trans hAB hb.1

private theorem same_base_cases {A B : TreeCut} (h : base A = base B) :
    A = B ∨ treeCutOrder.Gap .adjacent A B ∨ treeCutOrder.Gap .adjacent B A := by
  rcases base_status A with ha | ha <;> rcases base_status B with hb | hb
  · exact Or.inl (ha.symm.trans (h.trans hb))
  · exact Or.inr (Or.inl ((h.symm.trans ha) ▸ hb))
  · exact Or.inr (Or.inr ((h.trans hb) ▸ ha))
  · obtain ⟨p, hp, hp'⟩ := treeCut_adjacent_iff.mp ha
    obtain ⟨t, ht, ht'⟩ := treeCut_adjacent_iff.mp hb
    have he : p = t := treeCut_before_inj (hp.symm.trans (h.trans ht))
    exact Or.inl (hp'.trans (he ▸ ht'.symm))

private noncomputable def smaller {n : Nat} (A : Fin n → TreeCut) (i j : Fin n) : Bool := by
  classical exact decide (treeCutOrder.lt (base (A j)) (base (A i)))

private theorem smaller_true {n : Nat} (A : Fin n → TreeCut) (i j : Fin n) :
    smaller A i j = true ↔ treeCutOrder.lt (base (A j)) (base (A i)) :=
  by classical exact decide_eq_true_iff

private noncomputable def rank {n : Nat} (A : Fin n → TreeCut) (i : Fin n) : Fin n :=
  ⟨((List.finRange n).filter (smaller A i)).length, by
    have h : ((List.finRange n).filter (smaller A i)).length < (List.finRange n).length :=
      List.length_filter_lt_length_iff_exists.mpr
        ⟨i, List.mem_finRange i, fun h => treeCutOrder.irrefl _ ((smaller_true A i i).mp h)⟩
    simpa only [List.length_finRange] using h⟩

private theorem rank_strict {n : Nat} (A : Fin n → TreeCut) (i j : Fin n)
    (h : treeCutOrder.lt (base (A i)) (base (A j))) : (rank A i).val < (rank A j).val := by
  let xs := List.finRange n
  let p := smaller A i
  let q := smaller A j
  have he : (xs.filter q).filter p = xs.filter p := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    cases hp : p a
    · rfl
    · have hq : q a = true := (smaller_true A j a).mpr
        (treeCutOrder.trans ((smaller_true A i a).mp hp) h)
      simp only [hq, Bool.and_self]
  have hs : List.Sublist (xs.filter p) (xs.filter q) := he ▸ List.filter_sublist
  apply Classical.byContradiction
  intro hn
  change ¬ (xs.filter p).length < (xs.filter q).length at hn
  have eq := hs.eq_of_length_le (Nat.le_of_not_gt hn)
  have hi : i ∈ xs.filter q := List.mem_filter.mpr ⟨List.mem_finRange i, (smaller_true A j i).mpr h⟩
  exact treeCutOrder.irrefl _ ((smaller_true A i i).mp (List.mem_filter.mp (eq.symm ▸ hi)).2)

private theorem rank_equal {n : Nat} (A : Fin n → TreeCut) (i j : Fin n)
    (h : base (A i) = base (A j)) : rank A i = rank A j := by
  apply Fin.ext
  change ((List.finRange n).filter (smaller A i)).length = ((List.finRange n).filter (smaller A j)).length
  congr 1
  apply List.filter_congr
  intro v _
  apply Bool.eq_iff_iff.mpr
  rw [smaller_true, smaller_true, h]

private theorem rank_lt_iff {n : Nat} (A : Fin n → TreeCut) (i j : Fin n) :
    (rank A i).val < (rank A j).val ↔ treeCutOrder.lt (base (A i)) (base (A j)) := by
  refine ⟨?_, rank_strict A i j⟩
  intro h
  rcases treeCutOrder.total (base (A i)) (base (A j)) with he | hl | hr
  · exact (Nat.lt_irrefl _ (rank_equal A i j he ▸ h)).elim
  · exact hl
  · exact (Nat.lt_asymm h (rank_strict A j i hr)).elim

private theorem rank_eq_iff {n : Nat} (A : Fin n → TreeCut) (i j : Fin n) :
    rank A i = rank A j ↔ base (A i) = base (A j) := by
  refine ⟨?_, rank_equal A i j⟩
  intro h
  rcases treeCutOrder.total (base (A i)) (base (A j)) with he | hl | hr
  · exact he
  · exact (Nat.lt_irrefl _ (h ▸ rank_strict A i j hl)).elim
  · exact (Nat.lt_irrefl _ (h ▸ rank_strict A j i hr)).elim

private theorem adjacent_kinds {A B : TreeCut} (h : treeCutOrder.Gap .adjacent A B) :
    cutKindOf A = .beforePoint ∧ cutKindOf B = .throughPoint := by
  obtain ⟨p, hp, ht⟩ := treeCut_adjacent_iff.mp h
  exact ⟨cutKindOf_eq_iff.mpr ⟨p, hp⟩, cutKindOf_eq_iff.mpr ⟨p, ht⟩⟩

private theorem local_rank_lt_iff {n : Nat} (A : Fin n → TreeCut) (i j : Fin n) :
    ((rank A i).val < (rank A j).val ∨ rank A i = rank A j ∧
      tagRank (tagOf (cutKindOf (A i))) < tagRank (tagOf (cutKindOf (A j)))) ↔
      treeCutOrder.lt (A i) (A j) := by
  rw [rank_lt_iff, rank_eq_iff]
  rcases treeCutOrder.total (base (A i)) (base (A j)) with he | h | h
  · simp [he, treeCutOrder.irrefl]
    rcases same_base_cases he with e | forward | reverse
    · simp [e, treeCutOrder.irrefl]
    · obtain ⟨hk, hk'⟩ := adjacent_kinds forward
      simp [hk, hk', tagRank, tagOf, forward.1]
    · obtain ⟨hk, hk'⟩ := adjacent_kinds reverse
      have hn : ¬ treeCutOrder.lt (A i) (A j) := fun h => treeCutOrder.irrefl _ (treeCutOrder.trans h reverse.1)
      simp [hk, hk', tagRank, tagOf, hn]
  · simp [h, strict_of_base_lt h]
  · have hn : ¬ treeCutOrder.lt (base (A i)) (base (A j)) :=
      fun h' => treeCutOrder.irrefl _ (treeCutOrder.trans h h')
    have he : base (A i) ≠ base (A j) := fun e => treeCutOrder.irrefl _ (e ▸ h)
    have hm : ¬ treeCutOrder.lt (A i) (A j) :=
      fun h' => treeCutOrder.irrefl _ (treeCutOrder.trans (strict_of_base_lt h) h')
    simp [hn, he, hm]

private theorem local_rank_adj_iff {n : Nat} (A : Fin n → TreeCut) (i j : Fin n) :
    (rank A i = rank A j ∧ cutKindOf (A i) = .beforePoint ∧ cutKindOf (A j) = .throughPoint) ↔
      treeCutOrder.Gap .adjacent (A i) (A j) := by
  rw [rank_eq_iff]
  constructor
  · rintro ⟨he, hi, hj⟩
    obtain ⟨x, hx⟩ := cutKindOf_eq_iff.mp hi
    obtain ⟨y, hy⟩ := cutKindOf_eq_iff.mp hj
    have hxy : x = y := by
      rw [hx, hy, base_before, base_through] at he
      exact treeCut_before_inj he
    exact treeCut_adjacent_iff.mpr ⟨x, hx, hxy ▸ hy⟩
  · intro h
    exact ⟨base_equal_of_adjacent h, adjacent_kinds h⟩

private def earlier (S U : CutSlot c) (a b : Fin n) : Bool :=
  if S.slot = U.slot then
    decide (S.slot.val % 2 = 0 ∧
      (a.val < b.val ∨ a = b ∧ tagRank (tagOf S.kind) < tagRank (tagOf U.kind)))
  else decide (S.slot.val < U.slot.val)

private def adjacent (T : CutPairCheck.Table c) (S U : CutSlot c) (a b : Fin n) : Bool :=
  if S.slot = U.slot then
    decide (S.slot.val % 2 = 0 ∧ a = b ∧ S.kind = .beforePoint ∧ U.kind = .throughPoint)
  else T.namedGap S U

private def gapTest (T : CutPairCheck.Table c) (S U : CutSlot c) (a b : Fin n) :
    AxisOrder.GapKind → Bool
  | .equal => !earlier S U a b && !earlier U S b a
  | .adjacent => adjacent T S U a b
  | .withInterior => earlier S U a b && !adjacent T S U a b

private structure Agreement {c n : Nat} (T : CutPairCheck.Table c) (cs : Fin c → TreeCut)
    (S : Fin n → CutSlot c) (r : Fin n → Fin n) (A : Fin n → TreeCut) : Prop where
  slots : ∀ i, cutSlotOf cs (A i) = S i
  strict : ∀ i j, earlier (S i) (S j) (r i) (r j) = true ↔ treeCutOrder.lt (A i) (A j)
  adjacent : ∀ i j, adjacent T (S i) (S j) (r i) (r j) = true ↔
    treeCutOrder.Gap .adjacent (A i) (A j)

private theorem lt_position_iff {cs : Fin c → TreeCut} (sorted : StrictSorted cs)
    {A B : TreeCut} {S U : CutSlot c} (ha : cutSlotOf cs A = S) (hb : cutSlotOf cs B = U)
    (ne : S.slot ≠ U.slot) : S.slot.val < U.slot.val ↔ treeCutOrder.lt A B := by
  constructor
  · intro h
    exact lt_of_position_lt sorted (by rwa [ha, hb])
  · intro h
    rcases Nat.lt_trichotomy S.slot.val U.slot.val with hlt | he | hgt
    · exact hlt
    · exact (ne (Fin.ext he)).elim
    · have hBA : treeCutOrder.lt B A := lt_of_position_lt sorted (by rwa [ha, hb])
      exact (treeCutOrder.irrefl _ (treeCutOrder.trans h hBA)).elim

private theorem agreement_of_local {T : CutPairCheck.Table c} {cs : Fin c → TreeCut}
    (hT : T.Represents cs) (sorted : StrictSorted cs) (paired : Paired cs)
    (S : Fin n → CutSlot c) (r : Fin n → Fin n) (A : Fin n → TreeCut)
    (slots : ∀ i, cutSlotOf cs (A i) = S i)
    (lt : ∀ i j, (S i).slot = (S j).slot → (S i).slot.val % 2 = 0 →
      (((r i).val < (r j).val ∨ r i = r j ∧ tagRank (tagOf (S i).kind) < tagRank (tagOf (S j).kind)) ↔
        treeCutOrder.lt (A i) (A j)))
    (adj : ∀ i j, (S i).slot = (S j).slot → (S i).slot.val % 2 = 0 →
      ((r i = r j ∧ (S i).kind = .beforePoint ∧ (S j).kind = .throughPoint) ↔
        treeCutOrder.Gap .adjacent (A i) (A j))) : Agreement T cs S r A := by
  refine ⟨slots, ?_, ?_⟩
  · intro i j
    by_cases pos : (S i).slot = (S j).slot
    · by_cases even : (S i).slot.val % 2 = 0
      · rw [earlier, ite_eq_left pos]
        simpa only [even, true_and, decide_eq_true_eq] using lt i j pos even
      · have he := CutPairCheck.same_odd_singleton sorted (slots i) (slots j) pos even
        rw [earlier, ite_eq_left pos]
        simp [even, he, treeCutOrder.irrefl]
    · simpa only [earlier, pos, ite_false, decide_eq_true_eq] using
        lt_position_iff sorted (slots i) (slots j) pos
  · intro i j
    by_cases pos : (S i).slot = (S j).slot
    · by_cases even : (S i).slot.val % 2 = 0
      · rw [adjacent, ite_eq_left pos]
        simpa only [even, true_and, decide_eq_true_eq] using adj i j pos even
      · have he := CutPairCheck.same_odd_singleton sorted (slots i) (slots j) pos even
        rw [adjacent, ite_eq_left pos]
        simp [even, he, AxisOrder.Gap, treeCutOrder.irrefl]
    · simpa only [adjacent, pos, ite_false] using
        CutPairCheck.namedGap_iff hT sorted paired (slots i) (slots j) pos

private theorem Agreement.gap {T : CutPairCheck.Table c} {cs : Fin c → TreeCut}
    {S : Fin n → CutSlot c} {r : Fin n → Fin n} {A : Fin n → TreeCut}
    (H : Agreement T cs S r A) (i j : Fin n) (g : AxisOrder.GapKind) :
    gapTest T (S i) (S j) (r i) (r j) g = true ↔ treeCutOrder.Gap g (A i) (A j) := by
  cases g with
  | adjacent => exact H.adjacent i j
  | equal =>
    simp only [gapTest, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      H.strict, AxisOrder.Gap]
    constructor
    · intro h
      rcases treeCutOrder.total (A i) (A j) with e | a | b
      · exact e
      · exact (h.1 a).elim
      · exact (h.2 b).elim
    · intro h
      rw [h]
      exact ⟨treeCutOrder.irrefl _, treeCutOrder.irrefl _⟩
  | withInterior =>
    simp only [gapTest, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      H.strict, H.adjacent, AxisOrder.Gap]
    exact ⟨fun h => between_of_strict_not_adjacent h.1 h.2,
      fun ⟨C, h₁, h₂⟩ => ⟨treeCutOrder.trans h₁ h₂, fun h => h.2 ⟨C, h₁, h₂⟩⟩⟩

private theorem Agreement.le {T : CutPairCheck.Table c} {cs : Fin c → TreeCut}
    {S : Fin n → CutSlot c} {r : Fin n → Fin n} {A : Fin n → TreeCut}
    (H : Agreement T cs S r A) (i j : Fin n) :
    (!earlier (S j) (S i) (r j) (r i)) = true ↔ treeCutOrder.le (A i) (A j) := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, H.strict]
  constructor
  · intro h
    rcases treeCutOrder.total (A i) (A j) with he | hlt | hgt
    · exact Or.inl he
    · exact Or.inr hlt
    · exact (h hgt).elim
  · rintro (he | hl) h
    · exact treeCutOrder.irrefl _ (he ▸ h)
    · exact treeCutOrder.irrefl _ (treeCutOrder.trans hl h)

private theorem exists_ranks {T : CutPairCheck.Table c} {cs : Fin c → TreeCut}
    (hT : T.Represents cs) (sorted : StrictSorted cs) (paired : Paired cs)
    (S : Fin n → CutSlot c) (A : Fin n → TreeCut) (slots : ∀ i, cutSlotOf cs (A i) = S i) :
    ∃ r, Agreement T cs S r A := by
  have kinds (i : Fin n) : (S i).kind = cutKindOf (A i) := (congrArg CutSlot.kind (slots i)).symm
  refine ⟨rank A, agreement_of_local hT sorted paired S (rank A) A slots ?_ ?_⟩
  · intro i j _ _
    simpa only [kinds] using local_rank_lt_iff A i j
  · intro i j _ _
    simpa only [kinds] using local_rank_adj_iff A i j

private theorem open_data {T : CutPairCheck.Table c} {cs : Fin c → TreeCut}
    (hT : T.Represents cs) (sorted : StrictSorted cs) (paired : Paired cs) (S : CutSlot c)
    (valid : T.validSlot S = true) (even : S.slot.val % 2 = 0) :
    treeCutOrder.Between (lower cs S.slot) (upper cs S.slot) ∧
      S.kind ≠ .empty ∧ S.kind ≠ .full ∧ S.adjBelow = false ∧ S.adjAbove = false :=
  (open_realizable_iff cs sorted paired S even).mp ((CutPairCheck.Table.validSlot_iff hT sorted paired S).mp valid)

private theorem tagOf_before_iff {a : CutKind} (he : a ≠ .empty) (hf : a ≠ .full) :
    tagOf a = .before ↔ a = .beforePoint := by
  cases a <;> simp_all [tagOf]

private theorem tagOf_through_iff {a : CutKind} :
    tagOf a = .through ↔ a = .throughPoint := by
  cases a <;> simp [tagOf]

private theorem blocks_lt_iff {L R : TreeCut} {n : Nat} (B : Blocks L R n)
    (a b : Fin n) (t u : Tag) :
    (a.val < b.val ∨ a = b ∧ tagRank t < tagRank u) ↔
      treeCutOrder.lt ((B.block a).at t) ((B.block b).at u) := by
  rcases Nat.lt_trichotomy a.val b.val with h | h | h
  · obtain ⟨X, h₁, h₂⟩ := B.between h t u
    simp [h, treeCutOrder.trans h₁ h₂]
  · have e := Fin.ext h
    subst b
    simp [((B.block a).lt_iff t u)]
  · obtain ⟨X, h₁, h₂⟩ := B.between h u t
    have hn : ¬ treeCutOrder.lt ((B.block a).at t) ((B.block b).at u) :=
      fun e => treeCutOrder.irrefl _ (treeCutOrder.trans e (treeCutOrder.trans h₁ h₂))
    have e : a ≠ b := fun e => Nat.lt_irrefl _ (e ▸ h)
    simp [e, Nat.not_lt_of_ge (Nat.le_of_lt h), hn]

private theorem blocks_adj_iff {L R : TreeCut} {n : Nat} (B : Blocks L R n)
    (a b : Fin n) (t u : Tag) :
    (a = b ∧ t = .before ∧ u = .through) ↔
      treeCutOrder.Gap .adjacent ((B.block a).at t) ((B.block b).at u) := by
  rcases Nat.lt_trichotomy a.val b.val with h | h | h
  · have e : a ≠ b := fun e => Nat.lt_irrefl _ (e ▸ h)
    simp only [e, false_and, false_iff]
    exact fun hadj => hadj.2 (B.between h t u)
  · have e := Fin.ext h
    subst b
    simpa only [true_and] using ((B.block a).adj_iff t u).symm
  · have e : a ≠ b := fun e => Nat.lt_irrefl _ (e ▸ h)
    simp only [e, false_and, false_iff]
    rintro ⟨hlt, _⟩
    obtain ⟨Z, h₁, h₂⟩ := B.between h u t
    exact treeCutOrder.irrefl _ (treeCutOrder.trans hlt (treeCutOrder.trans h₁ h₂))

private theorem exists_cuts {T : CutPairCheck.Table c} {cs : Fin c → TreeCut}
    (hT : T.Represents cs) (sorted : StrictSorted cs) (paired : Paired cs)
    (S : Fin n → CutSlot c) (r : Fin n → Fin n) (valid : ∀ i, T.validSlot (S i) = true) :
    ∃ A, Agreement T cs S r A := by
  classical
  have data (i : Fin n) (h : (S i).slot.val % 2 = 0) := open_data hT sorted paired (S i) (valid i) h
  let build (p : Fin (2 * c + 1)) (h : treeCutOrder.Between (lower cs p) (upper cs p)) :=
    Classical.choice (blocks_exist _ _ h n)
  have occ (i : Fin n) := (CutPairCheck.Table.validSlot_iff hT sorted paired (S i)).mp (valid i)
  let A (i : Fin n) :=
    if even : (S i).slot.val % 2 = 0 then
      ((build (S i).slot (data i even).1).block (r i)).at (tagOf (S i).kind)
    else Classical.choose (occ i)
  have slots (i : Fin n) : cutSlotOf cs (A i) = S i := by
    by_cases h : (S i).slot.val % 2 = 0
    · rw [show A i = ((build (S i).slot (data i h).1).block (r i)).at (tagOf (S i).kind) by
        dsimp only [A]; rw [dite_eq_left h]]
      obtain ⟨_, he, hf, hb, ha⟩ := data i h
      let B := build (S i).slot (data i h).1
      exact (open_slot_iff cs sorted paired _ (S i) h).mpr
        ⟨B.inside (r i) _, (B.block (r i)).kind_at _ he hf, hb, ha⟩
    · simpa only [A, dite_eq_right h] using Classical.choose_spec (occ i)
  have localValues (i j : Fin n) (pos : (S i).slot = (S j).slot) (hi : (S i).slot.val % 2 = 0) :
      ∃ B : Blocks (lower cs (S i).slot) (upper cs (S i).slot) n,
        A i = (B.block (r i)).at (tagOf (S i).kind) ∧
        A j = (B.block (r j)).at (tagOf (S j).kind) := by
    refine ⟨build (S i).slot (data i hi).1, ?_, ?_⟩
    · simp only [A, dite_eq_left hi]
    · have hj : (S j).slot.val % 2 = 0 := pos ▸ hi
      simp only [A, dite_eq_left hj]
      have align (u v : Fin (2 * c + 1)) (e : u = v)
          (hu : treeCutOrder.Between (lower cs u) (upper cs u))
          (hv : treeCutOrder.Between (lower cs v) (upper cs v)) (l : Fin n) :
          (build u hu).block l = (build v hv).block l := by
        cases e
        rfl
      rw [align _ _ pos.symm (data j hj).1 (data i hi).1]
  refine ⟨A, agreement_of_local hT sorted paired S r A slots ?_ ?_⟩
  · intro i j pos even
    obtain ⟨B, ha, hb⟩ := localValues i j pos even
    rw [ha, hb]
    exact blocks_lt_iff B _ _ _ _
  · intro i j pos even
    obtain ⟨B, ha, hb⟩ := localValues i j pos even
    rw [ha, hb, ← blocks_adj_iff B]
    obtain ⟨_, h₀, h₁, _, _⟩ := data i even
    rw [tagOf_before_iff h₀ h₁, tagOf_through_iff]

inductive Relation where
  | ordered | overlaps | before | covers
  deriving DecidableEq

def Relation.Holds (rel : Relation) (a b x y : TreeCut) : Prop :=
  match rel with
  | .ordered => treeCutOrder.le a x ∧ treeCutOrder.le b y
  | .overlaps => treeCutOrder.le a y ∧ treeCutOrder.le x b
  | .before => treeCutOrder.le b x
  | .covers => treeCutOrder.le x a ∧ treeCutOrder.le b y

private def four (v₀ v₁ v₂ v₃ : α) (i : Fin 4) : α :=
  match i.val with
  | 0 => v₀
  | 1 => v₁
  | 2 => v₂
  | _ => v₃

private def checkRelation (rel : Relation) (lt : Fin 4 → Fin 4 → Bool) : Bool :=
  match rel with
  | .ordered => !lt 2 0 && !lt 3 1
  | .overlaps => !lt 3 0 && !lt 1 2
  | .before => !lt 2 1
  | .covers => !lt 0 2 && !lt 3 1

private theorem checkRelation_iff {T : CutPairCheck.Table c} {cs : Fin c → TreeCut}
    {S : Fin 4 → CutSlot c} {r : Fin 4 → Fin 4} {A : Fin 4 → TreeCut}
    (H : Agreement T cs S r A) (rel : Relation) :
    checkRelation rel (fun i j => earlier (S i) (S j) (r i) (r j)) = true ↔
      rel.Holds (A 0) (A 1) (A 2) (A 3) := by
  cases rel <;> simp only [checkRelation, Relation.Holds, Bool.and_eq_true, H.le]

private def slots (d e : PairOrbit c) : Fin 4 → CutSlot c :=
  four d.loSlot d.hiSlot e.loSlot e.hiSlot

private def checkRanks (T : CutPairCheck.Table c) (rel : Relation) (d e : PairOrbit c)
    (r : Fin 4 → Fin 4) : Bool :=
  (gapTest T d.loSlot d.hiSlot (r 0) (r 1) d.gap &&
    gapTest T e.loSlot e.hiSlot (r 2) (r 3) e.gap) &&
    checkRelation rel (fun i j => earlier (slots d e i) (slots d e j) (r i) (r j))

/-- Test joint realizability by enumerating the 4^4 block ranks of the
four endpoints. Ranks are interpreted relative to each named-cut slot. -/
def check (T : CutPairCheck.Table c) (rel : Relation) (d e : PairOrbit c) : Bool :=
  (List.finRange 4).all (fun i => T.validSlot (slots d e i)) &&
    (List.finRange (4 ^ 4)).any (fun code => checkRanks T rel d e (TreeRegisters.rankOfCode 4 code))

private theorem checkRanks_iff {T : CutPairCheck.Table c} {cs : Fin c → TreeCut}
    {d e : PairOrbit c} {r : Fin 4 → Fin 4} {A : Fin 4 → TreeCut}
    (H : Agreement T cs (slots d e) r A) (rel : Relation) :
    checkRanks T rel d e r = true ↔
      PairCell cs d (A 0) (A 1) ∧ PairCell cs e (A 2) (A 3) ∧
        rel.Holds (A 0) (A 1) (A 2) (A 3) := by
  have d₀ : cutSlotOf cs (A 0) = d.loSlot := H.slots 0
  have d₁ : cutSlotOf cs (A 1) = d.hiSlot := H.slots 1
  have e₀ : cutSlotOf cs (A 2) = e.loSlot := H.slots 2
  have e₁ : cutSlotOf cs (A 3) = e.hiSlot := H.slots 3
  change ((gapTest T (slots d e 0) (slots d e 1) (r 0) (r 1) d.gap &&
    gapTest T (slots d e 2) (slots d e 3) (r 2) (r 3) e.gap) && _) = true ↔ _
  simp only [Bool.and_eq_true, H.gap, checkRelation_iff H rel, CutPairCheck.pairCell_iff,
    d₀, d₁, e₀, e₁, true_and, and_assoc]

/-- The executable check is equivalent to the existence of two jointly
realized pairs of cuts satisfying both of the required comparisons. -/
theorem check_iff {T : CutPairCheck.Table c} {cs : Fin c → TreeCut}
    (hT : T.Represents cs) (sorted : StrictSorted cs) (paired : Paired cs)
    (rel : Relation) (d e : PairOrbit c) :
    check T rel d e = true ↔ ∃ a b x y,
      PairCell cs d a b ∧ PairCell cs e x y ∧ rel.Holds a b x y := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    true_implies, true_and]
  constructor
  · rintro ⟨hvalid, code, hc⟩
    obtain ⟨A, hA⟩ := exists_cuts hT sorted paired (slots d e) (TreeRegisters.rankOfCode 4 code) hvalid
    exact ⟨A 0, A 1, A 2, A 3, (checkRanks_iff hA rel).mp hc⟩
  · rintro ⟨a, b, x, y, hd, he, hr⟩
    let A : Fin 4 → TreeCut := four a b x y
    obtain ⟨ha, hb, _⟩ := (CutPairCheck.pairCell_iff cs d a b).mp hd
    obtain ⟨hx, hy, _⟩ := (CutPairCheck.pairCell_iff cs e x y).mp he
    have hslots (i : Fin 4) : cutSlotOf cs (A i) = slots d e i := by
      have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
      rcases h with h | h | h | h
      · simpa only [A, slots, four, h] using ha
      · simpa only [A, slots, four, h] using hb
      · simpa only [A, slots, four, h] using hx
      · simpa only [A, slots, four, h] using hy
    obtain ⟨r, H⟩ := exists_ranks hT sorted paired (slots d e) A hslots
    refine ⟨fun i => (CutPairCheck.Table.validSlot_iff hT sorted paired _).mpr ⟨A i, hslots i⟩,
      TreeRegisters.codeOfRank 4 r, ?_⟩
    have hdec : TreeRegisters.rankOfCode 4 (TreeRegisters.codeOfRank 4 r) = r :=
      funext (TreeRegisters.rankOfCode_codeOfRank 4 r)
    rw [hdec]
    exact (checkRanks_iff H rel).mpr ⟨hd, he, hr⟩

end FO2PO.DenseCutJoint
