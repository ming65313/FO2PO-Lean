import FO2PO.PrecedenceSlots

/-! Factorization and unary projections of the free-profile orbits. -/
namespace FO2PO.FreeOrbitProjections

open CutOrbits OrbitPairs FreeOrbitBounds

/-- Both cuts realize the specified finite description of an ordered pair. -/
def PairCell (cs : Fin c → TreeCut) (o : PairOrbit c) (lo hi : TreeCut) : Prop :=
  treeCutOrder.le lo hi ∧ pairOrbitOf cs lo hi = o

/-- Fixing the descriptor amounts to fixing the finite labels, one
cut-pair cell per axis, and a precedence slot. -/
theorem profile_iff {k q c : Nat} (K : AxisConstants q c)
    (o : FreeOrbit k q c) (x : FreeProfile k q) :
    freeOrbitOf K x = o ↔
      x.color = o.color ∧ x.above = o.above ∧ x.below = o.below ∧
        (∀ i, PairCell (K.axisConsts i) (o.axisOrbit i) (x.lo i) (x.hi i)) ∧
        precSlotOf K.precConsts x.prec = o.precSlot := by
  constructor
  · intro h
    exact ⟨congrArg FreeOrbit.color h, congrArg FreeOrbit.above h, congrArg FreeOrbit.below h,
      fun i => ⟨x.lo_le_hi i, congrArg (fun d => d.axisOrbit i) h⟩, congrArg FreeOrbit.precSlot h⟩
  · rintro ⟨hc, ha, hb, hAxis, hPrec⟩
    have he : (fun i => pairOrbitOf (K.axisConsts i) (x.lo i) (x.hi i)) = o.axisOrbit :=
      funext fun i => (hAxis i).2
    unfold freeOrbitOf
    rw [hc, ha, hb, he, hPrec]

private def assemble {k q c : Nat} (o : FreeOrbit k q c) (p : List Bool)
    (lo hi : Fin q → TreeCut) (h : ∀ i, treeCutOrder.le (lo i) (hi i)) :
    FreeProfile k q := ⟨o.color, o.above, o.below, lo, hi, h, p⟩

/-- Checking whether a finite description has a representative separates
into its independent axes. -/
theorem occupied_iff {k q c : Nat} (K : AxisConstants q c) (o : FreeOrbit k q c) :
    (∃ x, freeOrbitOf K x = o) ↔
      (∃ p, precSlotOf K.precConsts p = o.precSlot) ∧
        (∀ i, ∃ l u, PairCell (K.axisConsts i) (o.axisOrbit i) l u) := by
  constructor
  · rintro ⟨x, hx⟩
    have hr := (profile_iff K o x).mp hx
    exact ⟨⟨x.prec, hr.2.2.2.2⟩, fun i => ⟨x.lo i, x.hi i, hr.2.2.2.1 i⟩⟩
  · rintro ⟨⟨p, hp⟩, hs⟩
    classical
    let l (i : Fin q) := Classical.choose (hs i)
    let u (i : Fin q) := Classical.choose (Classical.choose_spec (hs i))
    have hcell (i : Fin q) : PairCell (K.axisConsts i) (o.axisOrbit i) (l i) (u i) :=
      Classical.choose_spec (Classical.choose_spec (hs i))
    let x := assemble o p l u (fun i => (hcell i).1)
    exact ⟨x, (profile_iff K o x).mpr ⟨rfl, rfl, rfl, hcell, hp⟩⟩

private theorem moveCut {k q c : Nat} (K : AxisConstants q c) (x : FreeProfile k q)
    (i : Fin q) (fromLower : Bool) (A : TreeCut)
    (h : cutSlotOf (K.axisConsts i) (if fromLower then x.lo i else x.hi i) =
      cutSlotOf (K.axisConsts i) A) :
    ∃ y, freeOrbitOf K y = freeOrbitOf K x ∧ (if fromLower then y.lo i else y.hi i) = A := by
  classical
  let old := if fromLower then x.lo i else x.hi i
  have he : pairOrbitOf (K.axisConsts i) old old = pairOrbitOf (K.axisConsts i) A A := by
    have hs : cutSlotOf (K.axisConsts i) old = cutSlotOf (K.axisConsts i) A := h
    simp only [pairOrbitOf, ite_true, hs]
  obtain ⟨f, hf, hmap, _⟩ := exists_aut_of_samePairOrbit (K.axisSorted i)
    (Or.inl rfl) (Or.inl rfl) he
  let F : MultiAuto q := ⟨fun j => if j = i then f else OrderAuto.id, OrderAuto.id⟩
  have hF : F.Fixes K := by
    constructor
    · intro j r
      by_cases hj : j = i
      · subst j
        simpa [F] using hf r
      · simp [F, hj, OrderAuto.actCut, OrderAuto.id]
    · intro j
      rfl
  refine ⟨F.act x, freeOrbit_act_of_fixes hF x, ?_⟩
  cases fromLower <;> simpa [F, MultiAuto.act, old] using hmap

/-- In an occupied free orbit the projection of the lower cut fills its
whole unary slot. -/
theorem lo_projection_iff {k q c : Nat} (K : AxisConstants q c) (o : FreeOrbit k q c)
    (occupied : ∃ x, freeOrbitOf K x = o) (i : Fin q) (A : TreeCut) :
    Projection K o (fun x => x.lo i) A ↔
      cutSlotOf (K.axisConsts i) A = (o.axisOrbit i).loSlot := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact congrArg (fun d => (d.axisOrbit i).loSlot) hx
  · intro h
    obtain ⟨x, hx⟩ := occupied
    have hs : cutSlotOf (K.axisConsts i) (x.lo i) = (o.axisOrbit i).loSlot :=
      congrArg (fun d => (d.axisOrbit i).loSlot) hx
    obtain ⟨y, hy, hA⟩ := moveCut K x i true A (hs.trans h.symm)
    exact ⟨y, hy.trans hx, hA⟩

/-- In an occupied free orbit the projection of the upper cut fills its
whole unary slot. -/
theorem hi_projection_iff {k q c : Nat} (K : AxisConstants q c) (o : FreeOrbit k q c)
    (occupied : ∃ x, freeOrbitOf K x = o) (i : Fin q) (A : TreeCut) :
    Projection K o (fun x => x.hi i) A ↔
      cutSlotOf (K.axisConsts i) A = (o.axisOrbit i).hiSlot := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact congrArg (fun d => (d.axisOrbit i).hiSlot) hx
  · intro h
    obtain ⟨x, hx⟩ := occupied
    have hs : cutSlotOf (K.axisConsts i) (x.hi i) = (o.axisOrbit i).hiSlot :=
      congrArg (fun d => (d.axisOrbit i).hiSlot) hx
    obtain ⟨y, hy, hA⟩ := moveCut K x i false A (hs.trans h.symm)
    exact ⟨y, hy.trans hx, hA⟩

/-- Odd slot numbers designate individual named cuts. This depends on
the slot number alone, independently of kind and adjacency flags. -/
theorem named_slot_iff {c : Nat} (cs : Fin c → TreeCut) (sorted : StrictSorted cs)
    (A : TreeCut) (j : Fin c) :
    (cutSlotOf cs A).slot.val = 2 * j.val + 1 ↔ A = cs j := by
  classical
  let below (i : Fin c) : Bool := decide (treeCutOrder.lt (cs i) A)
  let n := ((List.finRange c).filter below).length
  let named := (List.finRange c).any fun i => decide (cs i = A)
  have hn : n ≤ c := by
    simpa [n] using (List.length_filter_le (p := below) (l := List.finRange c))
  have before (i : Fin c) : treeCutOrder.lt (cs i) A ↔ i.val < n := by
    have first := filter_finRange_downward c below (by
      intro a b hab hb
      exact decide_eq_true (treeCutOrder.trans (sorted a b hab) (of_decide_eq_true hb))) i
    simpa [below, n] using first
  have value : (cutSlotOf cs A).slot.val = 2 * n + (if named then 1 else 0) := by
    dsimp only [cutSlotOf]
    change (if h : named = true then (⟨2 * n + 1, _⟩ : Fin (2 * c + 1))
      else ⟨2 * n, _⟩).val = _
    split <;> simp_all
  have named_iff : named = true ↔ ∃ i, A = cs i := by
    simp only [named, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  have count_at (i : Fin c) (he : A = cs i) : n = i.val := by
    have hni : n ≤ i.val := by
      apply Nat.le_of_not_gt
      intro h
      have hlt := (before i).mpr h
      rw [he] at hlt
      exact treeCutOrder.irrefl _ hlt
    apply Nat.le_antisymm hni
    apply Nat.le_of_not_gt
    intro hi
    let x : Fin c := ⟨n, Nat.lt_trans hi i.isLt⟩
    have hlt : treeCutOrder.lt (cs x) A := by
      rw [he]
      exact sorted x i hi
    have hnlt : n < n := (before x).mp hlt
    exact (Nat.lt_irrefl _ hnlt)
  constructor
  · intro h
    cases he : named
    · simp only [he, Bool.false_eq_true, ite_false, Nat.add_zero] at value
      omega
    · obtain ⟨i, hi⟩ := named_iff.mp he
      have hni := count_at i hi
      simp only [he, ite_true] at value
      have hij : i = j := Fin.ext (by omega)
      exact hij ▸ hi
  · intro he
    have hnEq := count_at j he
    have hNamed := named_iff.mpr ⟨j, he⟩
    simpa only [hNamed, ite_true, hnEq] using value

open TreeQueries in
/-- A unary projection at a named slot consists of that cut alone, so the
extremum in either direction is attained. -/
theorem exactNamed {c : Nat} (cs : Fin c → TreeCut) (sorted : StrictSorted cs)
    (S : CutSlot c) (j : Fin c) (named : S.slot.val = 2 * j.val + 1)
    (present : ∃ A, cutSlotOf cs A = S) (upper : Bool) :
    ExactBound (direction upper) (fun A => cutSlotOf cs A = S) ⟨cs j, true⟩ := by
  have unique (A : TreeCut) (h : cutSlotOf cs A = S) : A = cs j :=
    (named_slot_iff cs sorted A j).mp ((congrArg (fun s => s.slot.val) h).trans named)
  obtain ⟨A, hA⟩ := present
  have hSlot : cutSlotOf cs (cs j) = S := unique A hA ▸ hA
  refine ⟨fun B hB => Or.inl (unique B hB), fun z hz => hz _ hSlot, ?_⟩
  exact ⟨fun _ => hSlot, fun _ => rfl⟩

open TreeQueries in
theorem exactLoNamed {k q c : Nat} (K : AxisConstants q c) (o : FreeOrbit k q c)
    (occupied : ∃ x, freeOrbitOf K x = o) (i : Fin q) (j : Fin c)
    (named : (o.axisOrbit i).loSlot.slot.val = 2 * j.val + 1) (upper : Bool) :
    ExactBound (direction upper) (Projection K o (fun x => x.lo i)) ⟨K.axisConsts i j, true⟩ := by
  have h := funext (fun A => propext (lo_projection_iff K o occupied i A))
  rw [h]
  obtain ⟨x, hx⟩ := occupied
  exact exactNamed _ (K.axisSorted i) _ j named ⟨x.lo i, congrArg (fun o => (o.axisOrbit i).loSlot) hx⟩ upper

open TreeQueries in
theorem exactHiNamed {k q c : Nat} (K : AxisConstants q c) (o : FreeOrbit k q c)
    (occupied : ∃ x, freeOrbitOf K x = o) (i : Fin q) (j : Fin c)
    (named : (o.axisOrbit i).hiSlot.slot.val = 2 * j.val + 1) (upper : Bool) :
    ExactBound (direction upper) (Projection K o (fun x => x.hi i)) ⟨K.axisConsts i j, true⟩ := by
  have h := funext (fun A => propext (hi_projection_iff K o occupied i A))
  rw [h]
  obtain ⟨x, hx⟩ := occupied
  exact exactNamed _ (K.axisSorted i) _ j named ⟨x.hi i, congrArg (fun o => (o.axisOrbit i).hiSlot) hx⟩ upper

/-- Decode the index of a named cut from the odd slot number. -/
def namedIndex {c : Nat} (s : CutSlot c) : Option (Fin c) :=
  if h : s.slot.val % 2 = 1 then
    some ⟨s.slot.val / 2, by have := s.slot.isLt; omega⟩
  else none

theorem namedIndex_iff {c : Nat} (cs : Fin c → TreeCut) (sorted : StrictSorted cs)
    (A : TreeCut) (j : Fin c) :
    namedIndex (cutSlotOf cs A) = some j ↔ A = cs j := by
  rw [← named_slot_iff cs sorted A j]
  by_cases h : (cutSlotOf cs A).slot.val % 2 = 1
  · simp only [namedIndex, h, dite_true, Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [namedIndex, h, dite_false, reduceCtorEq, false_iff]
    omega

/-- Every precedence slot has a representative, so nonemptiness only
requires realizing the prescribed cut-pair cell on each cut axis. -/
theorem occupied_iff_axes {k q c : Nat} (K : AxisConstants q c) (o : FreeOrbit k q c) :
    (∃ x, freeOrbitOf K x = o) ↔ ∀ i, ∃ l u, PairCell (K.axisConsts i) (o.axisOrbit i) l u := by
  rw [occupied_iff]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  let p := PrecedenceSlots.cellPoint K.precConsts K.precSorted o.precSlot
  exact ⟨p.val, (PrecedenceSlots.cell_iff _ K.precSorted _ _).mpr p.property⟩

end FO2PO.FreeOrbitProjections
