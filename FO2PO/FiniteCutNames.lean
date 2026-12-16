import FO2PO.CutSlots

/-! Extend finitely many required cuts to a sorted, paired name table. -/
namespace FO2PO.FiniteCutNames

open CutOrbits CutSlots CutIntervalExtrema OrbitPairs ModelPrep

private theorem common_member (cuts : List TreeCut) :
    ∃ p, ∀ C ∈ cuts, (∃ x, C.val x) → C.val p := by
  classical
  induction cuts with
  | nil => exact ⟨[], by simp⟩
  | cons C rest ih =>
    obtain ⟨p, hp⟩ := ih
    by_cases present : ∃ x, C.val x
    · obtain ⟨x, hx⟩ := present
      let q := treeAxisOrder.low x p
      have qC : C.val q := by
        rcases (show treeAxisOrder.le q x from treeAxisOrder.low_le_left x p) with e | lt
        · rw [e]; exact hx
        · exact C.property lt hx
      refine ⟨q, ?_⟩
      intro D hd nonempty
      rcases List.mem_cons.mp hd with rfl | hd
      · exact qC
      have dp := hp D hd nonempty
      rcases (show treeAxisOrder.le q p from treeAxisOrder.low_le_right x p) with e | lt
      · rw [e]; exact dp
      · exact D.property lt dp
    · refine ⟨p, fun D hd h => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact (present h).elim
      · exact hp D hd h

private theorem fresh_irrational (cuts : List TreeCut) :
    ∃ C, CutKind.irrational.matches C ∧ C ∉ cuts := by
  obtain ⟨p, hp⟩ := common_member cuts
  obtain ⟨q, hq⟩ := treeLt_no_min p
  obtain ⟨C, kind, hCq, hCp⟩ := irrational_between_points hq
  exact ⟨C, kind, fun hm => hCp (hp C hm ⟨q, hCq⟩)⟩

private noncomputable def withMate (C : TreeCut) : List TreeCut := by
  classical
  exact if h : ∃ p, C = TreeCut.before p then
    [TreeCut.before (Classical.choose h), TreeCut.through (Classical.choose h)]
    else if h : ∃ p, C = TreeCut.through p then
      [TreeCut.through (Classical.choose h), TreeCut.before (Classical.choose h)]
    else [C]

private theorem withMate_self (C : TreeCut) : C ∈ withMate C := by
  classical
  unfold withMate
  split
  · rename_i h
    exact List.mem_cons.mpr (Or.inl (Classical.choose_spec h))
  · split
    · rename_i h
      exact List.mem_cons.mpr (Or.inl (Classical.choose_spec h))
    · simp

private theorem withMate_length (C : TreeCut) : (withMate C).length ≤ 2 := by
  classical
  unfold withMate
  split
  · simp
  · split <;> simp

private theorem withMate_pair (C : TreeCut) (p : List Bool) :
    (TreeCut.before p ∈ withMate C ↔ TreeCut.through p ∈ withMate C) := by
  classical
  unfold withMate
  split
  · rename_i h
    let q := Classical.choose h
    change TreeCut.before p ∈ [TreeCut.before q, TreeCut.through q] ↔
      TreeCut.through p ∈ [TreeCut.before q, TreeCut.through q]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun e => Or.inr (congrArg TreeCut.through (treeCut_before_inj
      (e.elim id (fun bad => (treeCut_before_ne_through p q bad).elim)))),
      fun e => Or.inl (congrArg TreeCut.before (treeCut_through_inj
        (e.elim (fun bad => (treeCut_before_ne_through q p bad.symm).elim) id)))⟩
  · rename_i notBefore
    split
    · rename_i h
      let q := Classical.choose h
      change TreeCut.before p ∈ [TreeCut.through q, TreeCut.before q] ↔
        TreeCut.through p ∈ [TreeCut.through q, TreeCut.before q]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun e => Or.inl (congrArg TreeCut.through (treeCut_before_inj
        (e.elim (fun bad => (treeCut_before_ne_through p q bad).elim) id))),
        fun e => Or.inr (congrArg TreeCut.before (treeCut_through_inj
          (e.elim id (fun bad => (treeCut_before_ne_through q p bad.symm).elim))))⟩
    · rename_i notThrough
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun e => (notBefore ⟨p, e.symm⟩).elim, fun e => (notThrough ⟨p, e.symm⟩).elim⟩

private def HasMates (cuts : List TreeCut) : Prop :=
  ∀ p, TreeCut.before p ∈ cuts ↔ TreeCut.through p ∈ cuts

private theorem extend_mates (cuts : List TreeCut) (h : HasMates cuts) (n : Nat) (nd : cuts.Nodup) :
    ∃ more : List TreeCut, more.Nodup ∧ more.length = cuts.length + n ∧
      (∀ c ∈ cuts, c ∈ more) ∧ HasMates more := by
  induction n generalizing cuts with
  | zero => exact ⟨cuts, nd, by simp, fun _ a => a, h⟩
  | succ n ih =>
    obtain ⟨new, irr, unused⟩ := fresh_irrational cuts
    have next : HasMates (new :: cuts) := by
      intro p
      simp only [List.mem_cons]
      exact ⟨fun e => e.elim (fun eq => (irr.2.2.1 p eq.symm).elim) (fun hm => Or.inr ((h p).mp hm)),
        fun e => e.elim (fun eq => (irr.2.2.2 p eq.symm).elim) (fun hm => Or.inr ((h p).mpr hm))⟩
    obtain ⟨more, hn, length, contains, mates⟩ := ih (new :: cuts) next (List.nodup_cons.mpr ⟨unused, nd⟩)
    exact ⟨more, hn, by rw [length, List.length_cons]; omega,
      fun c hm => contains c (List.mem_cons_of_mem _ hm), mates⟩

theorem compact {X : Type} (xs : List X) :
    ∃ ys : List X, ys.Nodup ∧ ys.length ≤ xs.length ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  classical
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons a xs ih =>
    obtain ⟨ys, nd, size, covers⟩ := ih
    by_cases h : a ∈ ys
    · have h' : a ∈ xs := (covers a).mp h
      refine ⟨ys, nd, Nat.le_trans size (by simp), fun x => (covers x).trans ?_⟩
      simp only [List.mem_cons]
      exact ⟨Or.inr, fun hz => hz.elim (fun e => e ▸ h') id⟩
    · exact ⟨a :: ys, List.nodup_cons.mpr ⟨h, nd⟩, by simpa using size,
        fun x => by simp only [List.mem_cons, covers]⟩

theorem sort_names {X : Type} (O : AxisOrder X) (xs : List X) (nodup : xs.Nodup)
    (size : xs.length = c) :
    ∃ names : Fin c → X, (∀ i j, i.val < j.val → O.lt (names i) (names j)) ∧
      ∀ x, x ∈ xs ↔ ∃ i, names i = x := by
  classical
  let le (a b : X) := decide (O.le a b)
  let sorted := xs.mergeSort le
  have perm : sorted.Perm xs := List.mergeSort_perm _ _
  have length : sorted.length = c := perm.length_eq.trans size
  have ordered : sorted.Pairwise fun a b => O.le a b := by
    simpa only [le, decide_eq_true_eq] using List.pairwise_mergeSort
      (le := le) (fun a b c x y => decide_eq_true (by
        rcases of_decide_eq_true x with e | lt
        · exact e ▸ of_decide_eq_true y
        · exact Or.inr (O.lt_of_lt_le lt (of_decide_eq_true y))))
      (fun a b => (Bool.or_eq_true _ _).mpr ((O.le_total a b).imp decide_eq_true decide_eq_true)) xs
  let names (i : Fin c) := sorted[i.val]'(by rw [length]; exact i.isLt)
  refine ⟨names, ?_, fun x => ?_⟩
  · intro i j lt
    have hi : i.val < sorted.length := by rw [length]; exact i.isLt
    have hj : j.val < sorted.length := by rw [length]; exact j.isLt
    rcases ordered.rel_getElem_of_lt hi hj lt with eq | strict
    · exact (Nat.ne_of_lt lt (((perm.nodup_iff).mpr nodup).getElem_inj.mp eq)).elim
    · exact strict
  · constructor
    · intro hm
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((List.Perm.mem_iff perm).mpr hm)
      exact ⟨⟨i, length ▸ hi⟩, e⟩
    · rintro ⟨i, rfl⟩
      exact (List.Perm.mem_iff perm).mp (List.getElem_mem (by rw [length]; exact i.isLt))

/-- Padding and sorting in an order with arbitrarily many distinct values. -/
theorem exists_sorted_names {X : Type} (O : AxisOrder X) (fresh : ∀ xs : List X, ∃ x, x ∉ xs)
    (required : List X) (size : required.length ≤ c) :
    ∃ names : Fin c → X, (∀ i j, i.val < j.val → O.lt (names i) (names j)) ∧
      ∀ x ∈ required, ∃ i, names i = x := by
  have extend (xs : List X) (nd : xs.Nodup) (n : Nat) :
      ∃ ys : List X, ys.Nodup ∧ ys.length = xs.length + n ∧ ∀ x ∈ xs, x ∈ ys := by
    induction n generalizing xs with
    | zero => exact ⟨xs, nd, by simp, fun _ h => h⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := fresh xs
      obtain ⟨ys, dup, len, includes⟩ := ih (x :: xs) (List.nodup_cons.mpr ⟨hx, nd⟩)
      exact ⟨ys, dup, by rw [len, List.length_cons]; omega, fun z hz => includes z (List.mem_cons_of_mem _ hz)⟩
  obtain ⟨xs, nd, len, same⟩ := compact required
  obtain ⟨ys, dup, lenY, covers⟩ := extend xs nd (c - xs.length)
  obtain ⟨names, sorted, located⟩ := sort_names (c := c) O ys dup (by omega)
  exact ⟨names, sorted, fun x hx => (located x).mp (covers x ((same x).mpr hx))⟩

/-- The two endpoints and at most one mate per required cut suffice before
padding. Irrational cuts can fill any remaining slots without adding mates. -/
theorem exists_paired_names (required : List TreeCut) (c : Nat) (room : 2 + 2 * required.length ≤ c) :
    ∃ names : Fin c → TreeCut, StrictSorted names ∧ Paired names ∧
      ∀ C ∈ required, ∃ i, names i = C := by
  classical
  let cuts := TreeCut.empty :: TreeCut.full :: required.flatMap withMate
  have size (xs : List TreeCut) : (xs.flatMap withMate).length ≤ 2 * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := withMate_length x
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have hCut (C : TreeCut) (hm : C ∈ required) : C ∈ cuts := by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨C, hm, withMate_self C⟩))
  have sides (p : List Bool) : TreeCut.before p ∈ cuts ↔ TreeCut.through p ∈ cuts := by
    simp only [cuts, List.mem_cons, treeCut_before_ne_empty, treeCut_before_ne_full,
      treeCut_through_ne_empty, treeCut_through_ne_full, false_or, List.mem_flatMap]
    exact exists_congr fun C => and_congr_right fun _ => withMate_pair C p
  obtain ⟨unique, nd, length, same⟩ := compact cuts
  have limit : unique.length ≤ c := by
    have h := size required
    change unique.length ≤ (required.flatMap withMate).length + 1 + 1 at length
    omega
  obtain ⟨all, allNd, total, contains, mates⟩ := extend_mates unique
    (fun p => (same _).trans ((sides p).trans (same _).symm)) (c - unique.length) nd
  have finalLen : all.length = c := by omega
  obtain ⟨names, ordered, located⟩ := sort_names treeCutOrder all allNd finalLen
  exact ⟨names, ordered, ⟨(located _).mp (contains _ ((same _).mpr (by simp [cuts]))),
    (located _).mp (contains _ ((same _).mpr (by simp [cuts]))),
    fun p h => (located _).mp ((mates p).mpr ((located _).mpr h)),
    fun p h => (located _).mp ((mates p).mp ((located _).mpr h))⟩,
    fun C h => (located _).mp (contains _ ((same _).mpr (hCut C h)))⟩

end FO2PO.FiniteCutNames
