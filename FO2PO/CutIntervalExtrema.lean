import FO2PO.FreeOrbitProjections

/-! Interior cut kinds are dense away from the two cuts at one point. -/
namespace FO2PO.CutIntervalExtrema

open ModelPrep TreeRegisters CutOrbits OrbitPairs FreeOrbitBounds TreeQueries

private abbrev Node := List Bool

private structure Span where
  lo : Node
  hi : Node
  nonempty : treeLt lo hi

private structure Refinement (s : Span) (x : Node) where
  span : Span
  above : treeLt s.lo span.lo
  below : treeLt span.hi s.hi
  avoids : treeLt x span.lo ∨ treeLt span.hi x

private def refineSpan (s : Span) (x : Node) : Refinement s x := by
  let m := treeMid s.lo s.hi s.nonempty
  by_cases hm : treeLtB m.val x = true
  · let a := treeMid s.lo m.val m.property.1
    exact ⟨⟨a.val, m.val, a.property.2⟩, a.property.1, m.property.2,
      Or.inr ((treeLtB_eq_true _ _).mp hm)⟩
  · let a := treeMid m.val s.hi m.property.2
    let b := treeMid a.val s.hi a.property.2
    have hxm : treeAxisOrder.le x m.val := by
      rcases treeLt_total x m.val with he | hl | hl
      · exact Or.inl he
      · exact Or.inr hl
      · exact (hm ((treeLtB_eq_true _ _).mpr hl)).elim
    exact ⟨⟨a.val, b.val, b.property.1⟩,
      treeLt_trans m.property.1 a.property.1, b.property.2,
      Or.inl (treeAxisOrder.lt_of_le_lt hxm a.property.1)⟩

private def nested (initial : Span) (n : Nat) : Span :=
  Nat.rec initial (fun i s => (refineSpan s (treeDecode i)).span) n

private theorem lo_step (initial : Span) (n : Nat) :
    treeLt (nested initial n).lo (nested initial (n + 1)).lo :=
  (refineSpan (nested initial n) (treeDecode n)).above

private theorem hi_step (initial : Span) (n : Nat) :
    treeLt (nested initial (n + 1)).hi (nested initial n).hi :=
  (refineSpan (nested initial n) (treeDecode n)).below

private theorem lo_mono (s : Span) {n m : Nat} (h : n ≤ m) :
    treeAxisOrder.le (nested s n).lo (nested s m).lo := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ ih => exact Or.inr (treeAxisOrder.lt_of_le_lt ih (lo_step s _))

private theorem hi_mono (s : Span) {n m : Nat} (h : n ≤ m) :
    treeAxisOrder.le (nested s m).hi (nested s n).hi := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ ih => exact Or.inr (treeAxisOrder.lt_of_lt_le (hi_step s _) ih)

private theorem cross (s : Span) (n m : Nat) : treeLt (nested s n).lo (nested s m).hi := by
  rcases Nat.le_total n m with h | h
  · exact treeAxisOrder.lt_of_le_lt (lo_mono s h) (nested s m).nonempty
  · exact treeAxisOrder.lt_of_lt_le (nested s n).nonempty (hi_mono s h)

private def limitCut (s : Span) : TreeCut :=
  ⟨fun x => ∃ n, treeLt x (nested s n).lo, fun _ _ hxy ⟨n, hy⟩ => ⟨n, treeLt_trans hxy hy⟩⟩

private theorem lower_mem (s : Span) (n : Nat) : (limitCut s).val (nested s n).lo :=
  ⟨n + 1, lo_step s n⟩

private theorem upper_not_mem (s : Span) (n : Nat) : ¬ (limitCut s).val (nested s n).hi := by
  rintro ⟨m, hm⟩
  exact treeLt_irrefl _ (treeLt_trans hm (cross s m n))

/-- Between two distinct tree points there is a cut with neither a last
member nor a first nonmember. Each refinement excludes the next tree
point in the enumeration. -/
theorem irrational_between_points {a b : Node} (hab : treeLt a b) :
    ∃ A : TreeCut, CutKind.irrational.matches A ∧ A.val a ∧ ¬ A.val b := by
  let s : Span := ⟨a, b, hab⟩
  let A := limitCut s
  have hlo : A.val a := lower_mem s 0
  have hhi : ¬ A.val b := upper_not_mem s 0
  refine ⟨A, ⟨⟨a, hlo⟩, ⟨b, hhi⟩, ?_, ?_⟩, hlo, hhi⟩
  · intro p he
    have hp : ¬ A.val p := by
      rw [he]
      exact treeLt_irrefl p
    let n := treeCode p
    have hav := (refineSpan (nested s n) (treeDecode n)).avoids
    change treeLt (treeDecode n) (nested s (n + 1)).lo ∨
      treeLt (nested s (n + 1)).hi (treeDecode n) at hav
    rw [show treeDecode n = p from treeDecode_treeCode p] at hav
    rcases hav with h | h
    · exact hp ⟨n + 1, h⟩
    · have hm : A.val (nested s (n + 1)).hi := by rw [he]; exact h
      exact upper_not_mem s (n + 1) hm
  · intro p he
    have hp : A.val p := by rw [he]; exact Or.inl rfl
    obtain ⟨n, hn⟩ := hp
    have hm : (TreeCut.through p).val (nested s n).lo := he ▸ lower_mem s n
    rcases hm with heq | h
    · exact treeLt_irrefl _ (heq ▸ hn)
    · exact treeLt_irrefl _ (treeLt_trans hn h)

/-- Any interval with an interior cut contains a smaller interval
bounded by the cuts at distinct tree points. -/
theorem point_window {L R : TreeCut} (h : treeCutOrder.Between L R) :
    ∃ a b, treeCutOrder.lt L (TreeCut.before a) ∧ treeLt a b ∧
      treeCutOrder.lt (TreeCut.through b) R := by
  obtain ⟨M, ⟨_, x, hxM, hxL⟩, ⟨_, y, hyR, hyM⟩⟩ := h
  have hxy : treeLt x y := by
    rcases treeLt_total x y with he | hlt | hgt
    · exact (hyM (he ▸ hxM)).elim
    · exact hlt
    · exact (hyM (M.property hgt hxM)).elim
  obtain ⟨a, hxa, hay⟩ := treeLt_dense hxy
  obtain ⟨b, hab, hby⟩ := treeLt_dense hay
  exact ⟨a, b,
    treeCutOrder.lt_of_le_lt ((treeCut_not_mem_iff_le_before L x).mp hxL)
      (treeCut_before_lt_before_iff.mpr hxa), hab,
    treeCutOrder.lt_of_lt_le (treeCut_through_lt_through_iff.mpr hby)
      ((treeCut_mem_iff_through_le R y).mp hyR)⟩

/-- Before, through and irrational cuts all occur strictly inside
every nonadjacent cut interval. -/
theorem interior_kind {L R : TreeCut} (h : treeCutOrder.Between L R)
    (k : CutKind) (hneEmpty : k ≠ .empty) (hneFull : k ≠ .full) :
    ∃ A, treeCutOrder.lt L A ∧ treeCutOrder.lt A R ∧ k.matches A := by
  obtain ⟨a, b, hLa, hab, hbR⟩ := point_window h
  have habCuts := treeCut_through_lt_through_iff.mpr hab
  cases k with
  | empty => exact (hneEmpty rfl).elim
  | full => exact (hneFull rfl).elim
  | beforePoint =>
    exact ⟨_, hLa, treeCutOrder.trans (treeCut_before_lt_through a)
      (treeCutOrder.trans habCuts hbR), a, rfl⟩
  | throughPoint =>
    exact ⟨_, treeCutOrder.trans hLa (treeCut_before_lt_through a),
      treeCutOrder.trans habCuts hbR, a, rfl⟩
  | irrational =>
    obtain ⟨A, hA, ha, hb⟩ := irrational_between_points hab
    exact ⟨A, treeCutOrder.lt_of_lt_le (treeCutOrder.trans hLa (treeCut_before_lt_through a))
      ((treeCut_mem_iff_through_le A a).mp ha),
      treeCutOrder.lt_of_le_lt ((treeCut_not_mem_iff_le_before A b).mp hb)
        (treeCutOrder.trans (treeCut_before_lt_through b) hbR), hA⟩

private theorem between_of_not_adjacent {L R : TreeCut} (h : treeCutOrder.lt L R)
    (hna : ¬ treeCutOrder.Gap .adjacent L R) : treeCutOrder.Between L R :=
  Classical.byContradiction (fun hn => hna ⟨h, hn⟩)

/-- The tails of a bounded interval still admit all interior kinds when
the named upper endpoint has no adjacent predecessor cut. -/
theorem cofinal_kind {L R Z : TreeCut} (hLR : treeCutOrder.lt L R)
    (hZ : treeCutOrder.lt Z R) (hR : ∀ p, R ≠ TreeCut.through p)
    (k : CutKind) (hneEmpty : k ≠ .empty) (hneFull : k ≠ .full) :
    ∃ A, treeCutOrder.lt L A ∧ treeCutOrder.lt A R ∧ k.matches A ∧ treeCutOrder.lt Z A := by
  let B := treeCutOrder.high L Z
  have hb : treeCutOrder.lt B R := treeCutOrder.high_select (P := fun C => treeCutOrder.lt C R) hLR hZ
  have hbetween := between_of_not_adjacent hb (fun ha => by
    obtain ⟨p, _, hp⟩ := treeCut_adjacent_iff.mp ha
    exact hR p hp)
  obtain ⟨A, hBA, hAR, hk⟩ := interior_kind hbetween k hneEmpty hneFull
  exact ⟨A, treeCutOrder.lt_of_le_lt (treeCutOrder.left_le_high L Z) hBA, hAR, hk,
    treeCutOrder.lt_of_le_lt (treeCutOrder.right_le_high L Z) hBA⟩

/-- The lower tails admit all interior kinds when the lower endpoint
has no adjacent successor cut. -/
theorem coinitial_kind {L R Z : TreeCut} (hLR : treeCutOrder.lt L R)
    (hZ : treeCutOrder.lt L Z) (hL : ∀ p, L ≠ TreeCut.before p)
    (k : CutKind) (hneEmpty : k ≠ .empty) (hneFull : k ≠ .full) :
    ∃ A, treeCutOrder.lt L A ∧ treeCutOrder.lt A R ∧ k.matches A ∧ treeCutOrder.lt A Z := by
  let B := treeCutOrder.low R Z
  have hb : treeCutOrder.lt L B := treeCutOrder.low_select (P := fun C => treeCutOrder.lt L C) hLR hZ
  have hbetween := between_of_not_adjacent hb (fun ha => by
    obtain ⟨p, hp, _⟩ := treeCut_adjacent_iff.mp ha
    exact hL p hp)
  obtain ⟨A, hLA, hAB, hk⟩ := interior_kind hbetween k hneEmpty hneFull
  exact ⟨A, hLA, treeCutOrder.lt_of_lt_le hAB (treeCutOrder.low_le_left R Z), hk,
    treeCutOrder.lt_of_lt_le hAB (treeCutOrder.low_le_right R Z)⟩

theorem exact_interval {L R : TreeCut} (hLR : treeCutOrder.lt L R)
    (hL : ∀ p, L ≠ TreeCut.before p) (hR : ∀ p, R ≠ TreeCut.through p)
    (k : CutKind) (hneEmpty : k ≠ .empty) (hneFull : k ≠ .full) (upper : Bool) :
    ExactBound (direction upper) (fun A => treeCutOrder.lt L A ∧ treeCutOrder.lt A R ∧ k.matches A)
      ⟨if upper then R else L, false⟩ := by
  cases upper
  · refine ⟨fun A h => Or.inr h.1, ?_, ?_⟩
    · intro z hz
      rcases treeCutOrder.total L z with he | hlt | hgt
      · exact Or.inl he
      · obtain ⟨A, hLA, hAR, hk, hAz⟩ := coinitial_kind hLR hlt hL k hneEmpty hneFull
        have hh := hz A ⟨hLA, hAR, hk⟩
        exact (treeCutOrder.irrefl _ (treeCutOrder.lt_of_lt_le hAz
          (hh.elim (fun h => Or.inl h.symm) Or.inr))).elim
      · exact Or.inr hgt
    · exact ⟨fun h => Bool.noConfusion h, fun h => (treeCutOrder.irrefl _ h.1).elim⟩
  · refine ⟨fun A h => Or.inr h.2.1, ?_, ?_⟩
    · intro z hz
      rcases treeCutOrder.total R z with he | hlt | hgt
      · exact Or.inl he
      · exact Or.inr hlt
      · obtain ⟨A, hLA, hAR, hk, hzA⟩ := cofinal_kind hLR hgt hR k hneEmpty hneFull
        exact (treeCutOrder.irrefl _ (treeCutOrder.lt_of_lt_le hzA (hz A ⟨hLA, hAR, hk⟩))).elim
    · exact ⟨fun h => Bool.noConfusion h, fun h => (treeCutOrder.irrefl _ h.2.1).elim⟩

end FO2PO.CutIntervalExtrema
