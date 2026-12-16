import FO2PO.ProtectedAnchorPlan

/-! Exact one-sided comparisons against the cuts of an occupied free orbit. -/
namespace FO2PO.ProtectedFreeComparisonPlan

open TreeRegisters TreeQueryCompiler ModelPrep TreeQueries OrbitPairs CutOrbits CutSlots FreeOrbitProjections
open ProtectedCutPlan MixedFreeOrbits Reconstruction MixedProtectedBounds

variable {s r m c k n : Nat} {axes : Fin m → Axis s r c} {q : Node → Fin s}

private theorem same_position {cs : Fin c → TreeCut} (sorted : StrictSorted cs)
    (paired : Paired cs) (x : TreeCut) {S : CutSlot c}
    (occupied : ∃ y, cutSlotOf cs y = S)
    (pos : (cutSlotOf cs x).slot = S.slot) (upper : Bool) :
    ∃ y, cutSlotOf cs y = S ∧ (direction upper treeCutOrder).le x y := by
  have H := exactSummary cs sorted paired S occupied upper
  apply (H.admits_iff true x).mp
  by_cases odd : S.slot.val % 2 = 1
  · let j : Fin c := ⟨S.slot.val / 2, by have := S.slot.isLt; omega⟩
    have index : namedIndex S = some j := by simp [namedIndex, odd, j]
    have hx : x = cs j := (named_slot_iff cs sorted x j).mp (by
      rw [pos]
      dsimp [j]
      omega)
    exact Or.inr ⟨rfl, by simpa only [CutSlots.summary, index] using hx, by simp [CutSlots.summary, index]⟩
  · have even : S.slot.val % 2 = 0 := by omega
    have inside := (open_position_iff cs sorted paired x S.slot even).mp pos
    have index : namedIndex S = none := by simp [namedIndex, odd]
    cases upper
    · exact Or.inl (by simpa [CutSlots.summary, index, FreeOrbitBounds.direction, orientedOrder] using inside.1)
    · exact Or.inl (by simpa [CutSlots.summary, index, FreeOrbitBounds.direction, orientedOrder] using inside.2)

private theorem dense_bound_iff {cs : Fin c → TreeCut} (sorted : StrictSorted cs) (paired : Paired cs)
    (upper : Bool) (x : TreeCut) (S : CutSlot c) (occupied : ∃ y, cutSlotOf cs y = S) :
    (if upper then (cutSlotOf cs x).slot.val ≤ S.slot.val else S.slot.val ≤ (cutSlotOf cs x).slot.val) ↔
      ∃ y, cutSlotOf cs y = S ∧ (direction upper treeCutOrder).le x y := by
  simp only [direction_le]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := occupied
    by_cases equal : (cutSlotOf cs x).slot = S.slot
    · obtain ⟨z, hz, h⟩ := same_position sorted paired x ⟨y, hy⟩ equal upper
      exact ⟨z, hz, (direction_le upper _ _).mp h⟩
    · have different : (cutSlotOf cs x).slot.val ≠ S.slot.val := fun e => equal (Fin.ext e)
      cases upper
      · simp only [Bool.false_eq_true, ite_false] at h ⊢
        have lt : (cutSlotOf cs y).slot.val < (cutSlotOf cs x).slot.val := by rw [hy]; omega
        exact ⟨y, hy, Or.inr (lt_of_position_lt sorted lt)⟩
      · simp only [ite_true] at h ⊢
        have lt : (cutSlotOf cs x).slot.val < (cutSlotOf cs y).slot.val := by rw [hy]; omega
        exact ⟨y, hy, Or.inr (lt_of_position_lt sorted lt)⟩
  · rintro ⟨y, hy, h⟩
    cases upper
    · simp only [Bool.false_eq_true, ite_false] at h ⊢
      apply Nat.le_of_not_gt
      intro bad
      have lt : (cutSlotOf cs x).slot.val < (cutSlotOf cs y).slot.val := by rw [hy]; omega
      exact treeCutOrder.irrefl _ (treeCutOrder.lt_of_le_lt h (lt_of_position_lt sorted lt))
    · simp only [ite_true] at h ⊢
      apply Nat.le_of_not_gt
      intro bad
      have lt : (cutSlotOf cs y).slot.val < (cutSlotOf cs x).slot.val := by rw [hy]; omega
      exact treeCutOrder.irrefl _ (treeCutOrder.lt_of_le_lt h (lt_of_position_lt sorted lt))

private theorem pair_projection {cs : Fin c → TreeCut} (sorted : StrictSorted cs)
    {pc : Fin c → Node} (ps : PrecedenceSlots.Sorted pc) (d : PairOrbit c)
    (occupied : ∃ l u, PairCell cs d l u) (hi : Bool) (y : TreeCut)
    (hy : cutSlotOf cs y = if hi then d.hiSlot else d.loSlot) :
    ∃ l u, PairCell cs d l u ∧ (if hi then u else l) = y := by
  let K : AxisConstants 1 c := ⟨fun _ => cs, fun _ => sorted, pc, ps⟩
  let o : FreeOrbit 1 1 c := ⟨0, fun _ => false, fun _ => false, fun _ => d, ⟨0, by omega⟩⟩
  have existsOrbit := (occupied_iff_axes K o).mpr (fun _ => occupied)
  have project (f : FreeProfile 1 1 → TreeCut)
      (h : FreeOrbitBounds.Projection K o f y ↔
        cutSlotOf cs y = if hi then d.hiSlot else d.loSlot)
      (hf : ∀ x, f x = (if hi then x.hi 0 else x.lo 0)) :
      ∃ l u, PairCell cs d l u ∧ (if hi then u else l) = y := by
    obtain ⟨x, hx, he⟩ := h.mpr hy
    exact ⟨x.lo 0, x.hi 0, ((profile_iff K o x).mp hx).2.2.2.1 0, (hf x).symm.trans he⟩
  cases hi
  · exact project (fun x => x.lo 0) (lo_projection_iff K o existsOrbit 0 y) (fun _ => rfl)
  · exact project (fun x => x.hi 0) (hi_projection_iff K o existsOrbit 0 y) (fun _ => rfl)

private theorem dense_pair_bound {cs : Fin c → TreeCut} (sorted : StrictSorted cs) (paired : Paired cs)
    {pc : Fin c → Node} (ps : PrecedenceSlots.Sorted pc) (d : PairOrbit c)
    (occupied : ∃ l u, PairCell cs d l u) (upper hi : Bool) (x : TreeCut) :
    (if upper then (cutSlotOf cs x).slot.val ≤ (if hi then d.hiSlot else d.loSlot).slot.val
      else (if hi then d.hiSlot else d.loSlot).slot.val ≤ (cutSlotOf cs x).slot.val) ↔
      ∃ l u, PairCell cs d l u ∧ (direction upper treeCutOrder).le x (if hi then u else l) := by
  have slot (l u : TreeCut) (h : PairCell cs d l u) :
      cutSlotOf cs (if hi then u else l) = if hi then d.hiSlot else d.loSlot := by
    obtain ⟨hl, hu, _⟩ := (CutPairCheck.pairCell_iff ..).mp h
    cases hi <;> assumption
  have occupiedSlot : ∃ y, cutSlotOf cs y = if hi then d.hiSlot else d.loSlot := by
    obtain ⟨l, u, h⟩ := occupied
    exact ⟨_, slot l u h⟩
  rw [dense_bound_iff sorted paired upper x _ occupiedSlot]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨l, u, hcell, he⟩ := pair_projection sorted ps d occupied hi y hy
    exact ⟨l, u, hcell, he.symm ▸ h⟩
  · rintro ⟨l, u, hcell, h⟩
    exact ⟨_, slot l u hcell, h⟩

private theorem dense_both_bounds {cs : Fin c → TreeCut} (sorted : StrictSorted cs) (paired : Paired cs)
    {pc : Fin c → Node} (ps : PrecedenceSlots.Sorted pc) (d : PairOrbit c)
    (occupied : ∃ l u, PairCell cs d l u) (upper : Bool) (x y : TreeCut) :
    ((if upper then (cutSlotOf cs x).slot.val ≤ d.loSlot.slot.val else d.loSlot.slot.val ≤ (cutSlotOf cs x).slot.val) ∧
      (if upper then (cutSlotOf cs y).slot.val ≤ d.hiSlot.slot.val else d.hiSlot.slot.val ≤ (cutSlotOf cs y).slot.val)) ↔
      ∃ l u, PairCell cs d l u ∧ (direction upper treeCutOrder).le x l ∧
        (direction upper treeCutOrder).le y u := by
  have loBound := dense_pair_bound sorted paired ps d occupied upper false x
  have hiBound := dense_pair_bound sorted paired ps d occupied upper true y
  simp only [Bool.false_eq_true, ite_false, ite_true] at loBound hiBound
  rw [loBound, hiBound]
  constructor
  · rintro ⟨lo, hi⟩
    simp only [CutPairCheck.pairCell_iff] at lo hi ⊢
    cases upper
    · simp only [direction_le, Bool.false_eq_true, ite_false] at lo hi ⊢
      have hl : ∃ l u, cutSlotOf cs l = d.loSlot ∧ cutSlotOf cs u = d.hiSlot ∧
          treeCutOrder.Gap d.gap l u ∧ treeCutOrder.le l x := by
        obtain ⟨l, u, hc, h⟩ := lo
        exact ⟨l, u, hc.1, hc.2.1, hc.2.2, h⟩
      have hu : ∃ l u, cutSlotOf cs l = d.loSlot ∧ cutSlotOf cs u = d.hiSlot ∧
          treeCutOrder.Gap d.gap l u ∧ treeCutOrder.le u y := by
        obtain ⟨l, u, hc, h⟩ := hi
        exact ⟨l, u, hc.1, hc.2.1, hc.2.2, h⟩
      obtain ⟨l, u, a, b, g, h, j⟩ := treeCutOrder.pair_upper_bounds hl hu
      exact ⟨l, u, ⟨a, b, g⟩, h, j⟩
    · simp only [direction_le, ite_true] at lo hi ⊢
      have hl : ∃ l u, cutSlotOf cs l = d.loSlot ∧ cutSlotOf cs u = d.hiSlot ∧
          treeCutOrder.Gap d.gap l u ∧ treeCutOrder.le x l := by
        obtain ⟨l, u, hc, h⟩ := lo
        exact ⟨l, u, hc.1, hc.2.1, hc.2.2, h⟩
      have hu : ∃ l u, cutSlotOf cs l = d.loSlot ∧ cutSlotOf cs u = d.hiSlot ∧
          treeCutOrder.Gap d.gap l u ∧ treeCutOrder.le y u := by
        obtain ⟨l, u, hc, h⟩ := hi
        exact ⟨l, u, hc.1, hc.2.1, hc.2.2, h⟩
      obtain ⟨l, u, a, b, g, h, j⟩ := treeCutOrder.pair_lower_bounds hl hu
      exact ⟨l, u, ⟨a, b, g⟩, h, j⟩
  · rintro ⟨l, u, h, a, b⟩
    exact ⟨⟨l, u, h, a⟩, ⟨l, u, h, b⟩⟩

/-- Position on a dense axis, or membership of the marked point on a finite axis. -/
noncomputable def cutPosition (I : Interpretation axes q) (i : Fin m)
    (A : Cut (axes i).labels q) : Nat := by
  classical
  exact if h : (axes i).shape = .dense then
    (cutSlotOf (I.constants i h) (pull (I.presentation i h) A)).slot.val
  else (decide (∃ a, A.val a)).toNat

private theorem finite_position (I : Interpretation axes q) (i : Fin m) (one b : Bool)
    (hs : (axes i).shape = if one then .singleton else .empty)
    (hv : FiniteCutAxis.validCut one b = true)
    (A : Cut (axes i).labels q) (h : A.val = FiniteCutAxis.decode (axes i).labels q b) :
    cutPosition I i A = b.toNat := by
  classical
  cases b
  · cases one <;> simp [cutPosition, hs, h, FiniteCutAxis.decode]
  · have he : one = true := by simpa [FiniteCutAxis.validCut] using hv
    subst one
    have H := (Axis.finiteDiagram (I.checked i) (one := true) hs).shape
    obtain ⟨u, hu⟩ := H.present.mp rfl
    have occupied : ∃ a, A.val a := ⟨⟨u, hu⟩, by simp [h, FiniteCutAxis.decode]⟩
    simp [cutPosition, hs, occupied]

private theorem finiteCutLevel (A : Axis s r c) (one b lo hi : Bool)
    (hs : A.shape = if one then .singleton else .empty) (g : AxisOrder.GapKind) :
    cutLevel A (if b then (finitePair lo hi g).hiSlot else (finitePair lo hi g).loSlot) =
      (if b then hi else lo).toNat := by
  cases one <;> cases b <;> cases lo <;> cases hi <;> simp [cutLevel, hs, finitePair]

def within (upper : Bool) (source target : Nat) : Prop :=
  if upper then source ≤ target else target ≤ source

instance (upper : Bool) (source target : Nat) : Decidable (within upper source target) := by
  unfold within
  infer_instance

private theorem finite_bound {I : Interpretation axes q} (i : Fin m) (one : Bool)
    (hs : (axes i).shape = if one then .singleton else .empty)
    (upper hi : Bool) (x : Cut (axes i).labels q) {d : PairOrbit c} {l u : Cut (axes i).labels q}
    (cell : I.cell i d l u) :
    within upper (cutPosition I i x) (cutLevel (axes i) (if hi then d.hiSlot else d.loSlot)) ↔
      (direction upper (cutOrder (axes i).labels q)).le x (if hi then u else l) := by
  let H := (Axis.finiteDiagram (I.checked i) hs).shape
  obtain ⟨a, b, g, hp, rfl, al, bu⟩ := (I.finite_cell_iff i one hs d l u).mp cell
  obtain ⟨j, hj, hx⟩ := H.exists_code x.val
  have xCode := finite_position I i one j hs hj x hx.symm
  have codes := (H.mem_pairs_iff a b g).mp hp
  let v := if hi then b else a
  have valid : FiniteCutAxis.validCut one v = true := by
    cases hi
    · exact codes.1
    · exact codes.2.1
  have yCode : (if hi then u else l).val = FiniteCutAxis.decode (axes i).labels q v := by
    cases hi <;> assumption
  rw [xCode, finiteCutLevel (axes i) one hi a b hs, direction_le]
  change within upper j.toNat v.toNat ↔ _
  cases upper
  · simp only [within, Bool.false_eq_true, ite_false, cutOrder_le_iff, yCode, hx.symm]
    rw [← MixedOrbitPruning.decode_included H v j valid]
    cases v <;> cases j <;> decide
  · simp only [within, ite_true, cutOrder_le_iff, yCode, hx.symm]
    rw [← MixedOrbitPruning.decode_included H j v hj]
    cases v <;> cases j <;> decide

private theorem dense_cutLevel (A : Axis s r c) (hs : A.shape = .dense) (S : CutSlot c) :
    cutLevel A S = S.slot.val := by simp [cutLevel, hs]

/-- A single positional bound is equivalent to existence of a pair in the
occupied target cell satisfying the corresponding cut inclusion. -/
theorem axis_bound_iff (I : Interpretation axes q) {pc : Fin c → Node}
    (ps : PrecedenceSlots.Sorted pc) (i : Fin m) (d : PairOrbit c)
    (occupied : ∃ l u, I.cell i d l u) (upper hi : Bool) (x : Cut (axes i).labels q) :
    within upper (cutPosition I i x) (cutLevel (axes i) (if hi then d.hiSlot else d.loSlot)) ↔
      ∃ l u, I.cell i d l u ∧ (direction upper (cutOrder (axes i).labels q)).le x (if hi then u else l) := by
  have finite (one : Bool) (hs : (axes i).shape = if one then .singleton else .empty) :
      within upper (cutPosition I i x) (cutLevel (axes i) (if hi then d.hiSlot else d.loSlot)) ↔
        ∃ l u, I.cell i d l u ∧ (direction upper (cutOrder (axes i).labels q)).le x (if hi then u else l) := by
    constructor
    · intro h
      obtain ⟨l, u, cell⟩ := occupied
      exact ⟨l, u, cell, (finite_bound i one hs upper hi x cell).mp h⟩
    · rintro ⟨l, u, cell, h⟩
      exact (finite_bound i one hs upper hi x cell).mpr h
  cases hs : (axes i).shape with
  | empty => exact finite false hs
  | singleton => exact finite true hs
  | dense =>
    let E := I.presentation i hs
    obtain ⟨sorted, paired, _⟩ := NamedCutProjection.pairedCuts E (I.named i hs)
    have inhabited : ∃ l u, PairCell (I.constants i hs) d l u := by
      obtain ⟨l, u, hc⟩ := occupied
      exact ⟨pull E l, pull E u, (I.cell_dense i hs d l u) ▸ hc⟩
    have dir (y : Cut (axes i).labels q) :
        (direction upper treeCutOrder).le (pull E x) (pull E y) ↔
          (direction upper (cutOrder (axes i).labels q)).le x y := by
      cases upper <;> simp only [direction_le, Bool.false_eq_true, ite_false, ite_true, cutOrder_le_iff, pull_le_iff]
    have h := dense_pair_bound sorted paired ps d inhabited upper hi (pull E x)
    rw [cutPosition, dite_eq_left hs, dense_cutLevel _ hs]
    refine h.trans ⟨?_, ?_⟩
    · rintro ⟨l, u, hc, ha⟩
      refine ⟨push E l, push E u, ?_, ?_⟩
      · rw [I.cell_dense i hs]
        change PairCell (I.constants i hs) d (pull E (push E l)) (pull E (push E u))
        rw [pull_push, pull_push]
        exact hc
      · apply (dir _).mp
        cases hi <;> simpa only [Bool.false_eq_true, ite_false, ite_true, pull_push] using ha
    · rintro ⟨l, u, hc, ha⟩
      refine ⟨pull E l, pull E u, (I.cell_dense i hs d l u) ▸ hc, ?_⟩
      cases hi <;> exact (dir _).mpr ha

/-- The two same-direction comparisons are jointly realized by one pair. -/
theorem axis_both_bounds_iff (I : Interpretation axes q) {pc : Fin c → Node}
    (ps : PrecedenceSlots.Sorted pc) (i : Fin m) (d : PairOrbit c)
    (occupied : ∃ l u, I.cell i d l u) (upper : Bool) (x y : Cut (axes i).labels q) :
    (within upper (cutPosition I i x) (cutLevel (axes i) d.loSlot) ∧
      within upper (cutPosition I i y) (cutLevel (axes i) d.hiSlot)) ↔
      ∃ l u, I.cell i d l u ∧ (direction upper (cutOrder (axes i).labels q)).le x l ∧
        (direction upper (cutOrder (axes i).labels q)).le y u := by
  have finite (one : Bool) (hs : (axes i).shape = if one then .singleton else .empty) :
      (within upper (cutPosition I i x) (cutLevel (axes i) d.loSlot) ∧
        within upper (cutPosition I i y) (cutLevel (axes i) d.hiSlot)) ↔
        ∃ l u, I.cell i d l u ∧ (direction upper (cutOrder (axes i).labels q)).le x l ∧
          (direction upper (cutOrder (axes i).labels q)).le y u := by
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨l, u, cell⟩ := occupied
      exact ⟨l, u, cell, (finite_bound i one hs upper false x cell).mp a,
        (finite_bound i one hs upper true y cell).mp b⟩
    · rintro ⟨l, u, cell, a, b⟩
      exact ⟨(finite_bound i one hs upper false x cell).mpr a,
        (finite_bound i one hs upper true y cell).mpr b⟩
  cases hs : (axes i).shape with
  | empty => exact finite false hs
  | singleton => exact finite true hs
  | dense =>
    let E := I.presentation i hs
    obtain ⟨sorted, paired, _⟩ := NamedCutProjection.pairedCuts E (I.named i hs)
    have inhabited : ∃ l u, PairCell (I.constants i hs) d l u := by
      obtain ⟨l, u, hc⟩ := occupied
      exact ⟨pull E l, pull E u, (I.cell_dense i hs d l u) ▸ hc⟩
    have dir (a b : Cut (axes i).labels q) :
        (direction upper treeCutOrder).le (pull E a) (pull E b) ↔
          (direction upper (cutOrder (axes i).labels q)).le a b := by
      cases upper <;> simp only [direction_le, Bool.false_eq_true, ite_false, ite_true, cutOrder_le_iff, pull_le_iff]
    have h := dense_both_bounds sorted paired ps d inhabited upper (pull E x) (pull E y)
    simp only [cutPosition, dite_eq_left hs, dense_cutLevel _ hs, within]
    refine h.trans ⟨?_, ?_⟩
    · rintro ⟨l, u, hc, h₁, h₂⟩
      refine ⟨push E l, push E u, ?_, (dir _ _).mp ?_, (dir _ _).mp ?_⟩
      · rw [I.cell_dense i hs]
        change PairCell (I.constants i hs) d (pull E (push E l)) (pull E (push E u))
        rw [pull_push, pull_push]
        exact hc
      · simpa only [pull_push] using h₁
      · simpa only [pull_push] using h₂
    · rintro ⟨l, u, hc, h₁, h₂⟩
      exact ⟨pull E l, pull E u, (I.cell_dense i hs d l u) ▸ hc,
        (dir _ _).mpr h₁, (dir _ _).mpr h₂⟩

open MixedProtectedWitnesses (Family Point)
open MixedOrbitPruning (typeCheck typeCheck_iff TypeCompatible cutRelation CutPair)
open ProtectedFreeWitnesses (ordered axisRelation ordered_iff_Q Target)
open NormalForm (Clause)

/-- A directed source comparison needs only cut positions and the
precedence slot in addition to the type labels. -/
structure Source (k m c : Nat) where
  color : Fin k
  above : Fin k → Bool
  below : Fin k → Bool
  lo : Fin m → Nat
  hi : Fin m → Nat
  prec : Fin (2 * c + 1)

noncomputable def Source.ofProfile (I : Interpretation axes q) (pc : Fin c → Node)
    (x : Profile k axes q) : Source k m c :=
  ⟨x.color, x.above, x.below, fun j => cutPosition I j (x.lo j),
    fun j => cutPosition I j (x.hi j), precSlotOf pc x.prec⟩

def axisCheck (A : Axis s r c) (upper anchor : Bool) (lo hi : Nat) (d : PairOrbit c) : Bool :=
  if anchor then
    if upper then decide (within true hi (cutLevel A d.loSlot))
    else decide (within false lo (cutLevel A d.hiSlot))
  else decide (within upper lo (cutLevel A d.loSlot) ∧ within upper hi (cutLevel A d.hiSlot))

private theorem axisCheck_iff (I : Interpretation axes q) {pc : Fin c → Node}
    (ps : PrecedenceSlots.Sorted pc) (i j : Fin m) (d : PairOrbit c)
    (occupied : ∃ l u, I.cell j d l u) (upper : Bool) (x y : Cut (axes j).labels q) :
    axisCheck (axes j) upper (j == i) (cutPosition I j x) (cutPosition I j y) d = true ↔
      ∃ l u, I.cell j d l u ∧ (if upper then cutRelation (axisRelation i j) (x, y) (l, u)
        else cutRelation (axisRelation i j) (l, u) (x, y)) := by
  by_cases eq : j = i
  · subst j
    cases upper
    · simpa [axisCheck, axisRelation, cutRelation, direction_le, cutOrder_le_iff] using
        axis_bound_iff I ps i d occupied false true x
    · simpa [axisCheck, axisRelation, cutRelation, direction_le, cutOrder_le_iff] using
        axis_bound_iff I ps i d occupied true false y
  · have h : (j == i) = false := beq_eq_false_iff_ne.mpr eq
    cases upper
    · have both := axis_both_bounds_iff I ps j d occupied false x y
      simp only [direction_le] at both
      simp only [Bool.false_eq_true, ite_false, cutOrder_le_iff] at both
      simpa [axisCheck, h, axisRelation, eq, cutRelation, CutPair.ordered] using both
    · have both := axis_both_bounds_iff I ps j d occupied true x y
      simp only [direction_le] at both
      simp only [ite_true, cutOrder_le_iff] at both
      simpa [axisCheck, h, axisRelation, eq, cutRelation, CutPair.ordered] using both

def comparison (axes : Fin m → Axis s r c) (upper : Bool) (i : Fin m)
    (x : Source k m c) (d : FreeOrbit k m c) : Bool :=
  (if upper then typeCheck x.color d.color x.above x.below d.above d.below
    else typeCheck d.color x.color d.above d.below x.above x.below) &&
  ((List.finRange m).all fun j => axisCheck (axes j) upper (j == i) (x.lo j) (x.hi j) (d.axisOrbit j)) &&
  (if upper then PrecedenceSlots.mayPrecede x.prec d.precSlot else PrecedenceSlots.mayPrecede d.precSlot x.prec)

private theorem comparison_iff {I : Interpretation axes q} {pc : Fin c → Node}
    (ps : PrecedenceSlots.Sorted pc) (upper : Bool) (i : Fin m) (x : Profile k axes q)
    (d : FreeOrbit k m c) (occupied : ∃ y, Realizes I pc y d) :
    comparison axes upper i (Source.ofProfile I pc x) d = true ↔
      ∃ y, Realizes I pc y d ∧ (if upper then ordered i x y else ordered i y x) := by
  classical
  let R (j : Fin m) (l u : Cut (axes j).labels q) :=
    if upper then cutRelation (axisRelation i j) (x.lo j, x.hi j) (l, u)
    else cutRelation (axisRelation i j) (l, u) (x.lo j, x.hi j)
  have loc (j : Fin m) :=
    axisCheck_iff I ps i j (d.axisOrbit j) (by
      obtain ⟨y, hy⟩ := occupied
      exact ⟨y.lo j, y.hi j, hy.cells j⟩) upper (x.lo j) (x.hi j)
  simp only [comparison, Source.ofProfile, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, PrecedenceSlots.mayCompare_iff pc ps, loc]
  constructor
  · rintro ⟨⟨types, cuts⟩, p, hp, cmp⟩
    have each (j : Fin m) : ∃ l u, I.cell j (d.axisOrbit j) l u ∧ R j l u := cuts j
    let lo (j : Fin m) := Classical.choose (each j)
    let hi (j : Fin m) := Classical.choose (Classical.choose_spec (each j))
    have cell (j : Fin m) : I.cell j (d.axisOrbit j) (lo j) (hi j) ∧ R j (lo j) (hi j) :=
      Classical.choose_spec (Classical.choose_spec (each j))
    let y : Profile k axes q := ⟨d.color, d.above, d.below, lo, hi,
      fun j => I.cell_included j (cell j).1, p⟩
    refine ⟨y, ⟨rfl, rfl, rfl, fun j => (cell j).1, hp⟩, ?_⟩
    cases upper
    · exact ⟨(typeCheck_iff ..).mp types, fun j => (cell j).2, cmp⟩
    · exact ⟨(typeCheck_iff ..).mp types, fun j => (cell j).2, cmp⟩
  · rintro ⟨y, hy, h⟩
    cases upper
    · exact ⟨⟨(typeCheck_iff ..).mpr (by simpa only [hy.color, hy.above, hy.below] using h.1),
        fun j => ⟨y.lo j, y.hi j, hy.cells j, h.2.1 j⟩⟩, y.prec, hy.prec, h.2.2⟩
    · exact ⟨⟨(typeCheck_iff ..).mpr (by simpa only [hy.color, hy.above, hy.below] using h.1),
        fun j => ⟨y.lo j, y.hi j, hy.cells j, h.2.1 j⟩⟩, y.prec, hy.prec, h.2.2⟩

def test (axes : Fin m → Axis s r c) (i : Fin m) (source : Source k m c)
    (cl : Clause k) (d : FreeOrbit k m c) : Bool :=
  match cl with
  | .b6 _ targets => targets.contains d.color && comparison axes true i source d
  | .b7 _ targets => targets.contains d.color && comparison axes false i source d
  | _ => false

theorem test_iff {I : Interpretation axes q} {pc : Fin c → Node} (ps : PrecedenceSlots.Sorted pc)
    (F : Family k axes q) (forced : Fin k → Fin k → Prop) (i : Fin m) (a : Point axes q i)
    (upper : Bool) (src : Fin k) (targets : List (Fin k))
    (d : FreeOrbit k m c) (occupied : ∃ y, Realizes I pc y d) :
    let cl := if upper then Clause.b6 src targets else Clause.b7 src targets
    test axes i (Source.ofProfile I pc (F.profile i a)) cl d = true ↔
      ∃ y, Realizes I pc y d ∧ Target F forced i a cl y := by
  have goal (P : Profile k axes q → Prop) :
      (d.color ∈ targets ∧ ∃ y, Realizes I pc y d ∧ P y) ↔
        ∃ y, Realizes I pc y d ∧ y.color ∈ targets ∧ P y := by
    exact ⟨fun ⟨hc, y, hy, h⟩ => ⟨y, hy, hy.color ▸ hc, h⟩,
      fun ⟨y, hy, hc, h⟩ => ⟨hy.color ▸ hc, y, hy, h⟩⟩
  have forward (y : Profile k axes q) :
      ordered i (F.profile i a) y ↔ (F.data forced).Q (.inr ⟨i, a⟩) (.inl y) :=
    ordered_iff_Q F forced i (.inr ⟨i, a⟩) (.inl y) (Or.inl ⟨rfl, rfl⟩)
  have backward (y : Profile k axes q) :
      ordered i y (F.profile i a) ↔ (F.data forced).Q (.inl y) (.inr ⟨i, a⟩) :=
    ordered_iff_Q F forced i (.inl y) (.inr ⟨i, a⟩) (Or.inr ⟨rfl, rfl⟩)
  cases upper
  · simp only [Bool.false_eq_true, ite_false, test, Target, Bool.and_eq_true, List.contains_iff_mem]
    rw [comparison_iff ps false i (F.profile i a) d occupied]
    simpa only [Bool.false_eq_true, ite_false, backward] using
      goal (fun y => (F.data forced).Q (.inl y) (.inr ⟨i, a⟩))
  · simp only [ite_true, test, Target, Bool.and_eq_true, List.contains_iff_mem]
    rw [comparison_iff ps true i (F.profile i a) d occupied]
    simpa only [ite_true, forward] using
      goal (fun y => (F.data forced).Q (.inr ⟨i, a⟩) (.inl y))

open ProtectedTargetPlan (Layout View)

/-- The precedence position can be read from strict and equal comparisons
with the named precedence values. -/
def readPrecedence (less equal : Fin c → Bool) : Fin (2 * c + 1) :=
  let p := 2 * ((List.finRange c).filter less).length + (if (List.finRange c).any equal then 1 else 0)
  ⟨p % (2 * c + 1), Nat.mod_lt _ (by omega)⟩

theorem readPrecedence_eq (pc : Fin c → Node) (p : Node) (less equal : Fin c → Bool)
    (lt : ∀ j, less j = true ↔ treeLt (pc j) p) (eq : ∀ j, equal j = true ↔ pc j = p) :
    readPrecedence less equal = precSlotOf pc p := by
  have hlt : less = fun j => treeLtB (pc j) p :=
    funext fun i => Bool.eq_iff_iff.mpr ((lt i).trans (treeLtB_eq_true _ _).symm)
  have heq : equal = fun j => pc j == p := funext fun i => Bool.eq_iff_iff.mpr ((eq i).trans beq_iff_eq.symm)
  apply Fin.ext
  change (2 * ((List.finRange c).filter less).length + (if (List.finRange c).any equal then 1 else 0)) %
    (2 * c + 1) = _
  rw [hlt, heq]
  change PrecedenceSlots.slotCode pc p % (2 * c + 1) = _
  rw [PrecedenceSlots.slotCode_correct, Nat.mod_eq_of_lt (precSlotOf pc p).isLt]

private def readPosition (axes : Fin m → Axis s r c)
    (bits : Fin (ProtectedComparisonPlan.Slots m c n) → Bool) (finite : Fin m → Bool → Bool)
    (i : Fin m) (hi : Bool) : Nat :=
  if (axes i).shape = .dense then
    (ProtectedAnchorPlan.readCutSlot (axes i).kind .empty
      (fun j => bits (ProtectedComparisonPlan.cutIndex n i j hi true))
      (fun j => bits (ProtectedComparisonPlan.cutIndex n i j hi false))).slot.val
  else (finite i hi).toNat

/-- Read the B6/B7 source positions. The comparisons to named cuts are
shared with the protected-target checker. -/
def readSource (axes : Fin m → Axis s r c) (T : MixedProtectedWitnesses.Table k m c n) (t : Fin n)
    (bits : Fin (ProtectedComparisonPlan.Slots m c n) → Bool)
    (finite : Fin m → Bool → Bool) (less equal : Fin c → Bool) : Source k m c :=
  ⟨T.colors (T.label t).axis, (T.label t).above, (T.label t).below,
    fun i => readPosition axes bits finite i false, fun i => readPosition axes bits finite i true,
    readPrecedence less equal⟩

theorem readSource_eq {V : Node → Fin r → Node} {L : Layout s r m c n}
    {T : MixedProtectedWitnesses.Table k m c n} {F : Family k axes q} {I : Interpretation axes q}
    {pc : Fin c → Node} {bits : Node → Fin (ProtectedComparisonPlan.Slots m c n) → Bool}
    (P : ProtectedComparisonPlan.Projection L T axes q V bits) (W : View L T axes q V F)
    (i : Fin m) (a : Point axes q i) (finite : Fin m → Bool → Bool) (less equal : Fin c → Bool)
    (finiteCorrect : ∀ j hi, (axes j).shape ≠ .dense → (finite j hi = true ↔
      ∃ u, (if hi then (F.profile i a).hi j else (F.profile i a).lo j).val u))
    (lessCorrect : ∀ j, less j = true ↔ treeLt (pc j) (F.profile i a).prec)
    (equalCorrect : ∀ j, equal j = true ↔ pc j = (F.profile i a).prec) :
    readSource axes T (W.tag i a) (bits a.val) finite less equal = Source.ofProfile I pc (F.profile i a) := by
  classical
  have reading (j : Fin m) (hi : Bool) :
      readPosition axes (bits a.val) finite j hi =
        cutPosition I j (if hi then (F.profile i a).hi j else (F.profile i a).lo j) := by
    let A := if hi then (F.profile i a).hi j else (F.profile i a).lo j
    by_cases dense : (axes j).shape = .dense
    · let E := I.presentation j dense
      obtain ⟨sorted, paired, table⟩ := NamedCutProjection.pairedCuts E (I.named j dense)
      let ex := fun u => bits a.val (ProtectedComparisonPlan.cutIndex n j u hi true)
      let df := fun u => bits a.val (ProtectedComparisonPlan.cutIndex n j u hi false)
      have slot := ProtectedAnchorPlan.readCutSlot_eq table sorted paired (pull E A)
        (cutKindOf (pull E A)) (cutKindOf_matches _) ex df
        (fun u => ((ProtectedComparisonPlan.cut_bits (I := I) P W i a j u hi).1).trans
          (pull_le_iff E A (I.namedCut j u)).symm)
        (fun u => ((ProtectedComparisonPlan.cut_bits (I := I) P W i a j u hi).2).trans
          (pull_le_iff E (I.namedCut j u) A).symm)
      change readPosition axes (bits a.val) finite j hi = cutPosition I j A
      unfold readPosition cutPosition
      rw [ite_eq_left dense, dite_eq_left dense]
      change (ProtectedAnchorPlan.readCutSlot _ .empty ex df).slot.val = (cutSlotOf (NamedCutProjection.cuts E _) (pull E A)).slot.val
      rw [← slot]
      unfold ProtectedAnchorPlan.readCutSlot
      split <;> rfl
    · have flag : finite j hi = decide (∃ u, A.val u) :=
        Bool.eq_iff_iff.mpr ((finiteCorrect j hi dense).trans decide_eq_true_iff.symm)
      change readPosition axes (bits a.val) finite j hi = cutPosition I j A
      unfold readPosition cutPosition
      rw [ite_eq_right dense, dite_eq_right dense, flag]
  have color : T.colors (T.label (W.tag i a)).axis = (F.profile i a).color := by
    rw [W.axis, W.colors, F.color_eq]
  simp only [readSource, Source.ofProfile, color, ← W.above, ← W.below,
    readPrecedence_eq pc _ less equal lessCorrect equalCorrect,
    funext (fun j => reading j false), funext (fun j => reading j true), Bool.false_eq_true, ite_false, ite_true]

open QueryAllocation (Request States Registers baseStates baseValues original storage answer source)

/-- At most two queries per axis suffice to read the finite source cuts. -/
abbrev MembershipSlots (m : Nat) := m * 2

def membershipIndex (i : Fin m) (hi : Bool) : Fin (MembershipSlots m) :=
  pairIndex i (if hi then (1 : Fin 2) else 0)

private def membershipRequest (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (j : Fin m) (hi : Bool) : Request s r (MembershipSlots m) :=
  ⟨.whole, true, fun p _ => L.closed j hi p, some ((axes j).rank, L.boundary j hi),
    fun p _ => (axes j).labels.chain p⟩

def membershipRequests (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (p : Fin (MembershipSlots m)) : Request s r (MembershipSlots m) :=
  let (j, side) := pairIndices p
  membershipRequest L axes j (side == 1)

theorem membershipRequests_readEarlier (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (p : Fin (MembershipSlots m)) : QueryAllocation.ReadsEarlier (membershipRequests L axes p) p :=
  fun _ _ _ _ => ⟨rfl, rfl⟩

private theorem membershipRequests_index (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (j : Fin m) (hi : Bool) :
    membershipRequests L axes (membershipIndex j hi) = membershipRequest L axes j hi := by
  cases hi <;> simp [membershipRequests, membershipIndex, pairIndices_index]

def membershipQueries (L : Layout s r m c n) (axes : Fin m → Axis s r c) :=
  QueryAllocation.table (membershipRequests L axes)

structure VerifiedMembership (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (Q : Node → Fin (States s (MembershipSlots m)))
    (X : Node → Fin (Registers r (MembershipSlots m)) → Node) : Prop where
  exact : TreeExtrema.Exact (TreeQueryCompiler.layout (membershipQueries L axes)) X
  localRun : ∀ j, LocalRun (membershipQueries L axes j) Q X ∧ Breaks (membershipQueries L axes j) Q

theorem membership_answer_iff {L : Layout s r m c n} {T : MixedProtectedWitnesses.Table k m c n}
    {Q : Node → Fin (States s (MembershipSlots m))} {X : Node → Fin (Registers r (MembershipSlots m)) → Node}
    {F : Family k axes (baseStates Q)} (H : VerifiedMembership L axes Q X)
    (W : View L T axes (baseStates Q) (baseValues X) F)
    (i : Fin m) (a : Point axes (baseStates Q) i) (j : Fin m) (hi : Bool) :
    answer (Q a.val) (membershipIndex j hi) = true ↔
      ∃ u, (if hi then (F.profile i a).hi j else (F.profile i a).lo j).val u := by
  let idx := membershipIndex j hi
  have entry : membershipQueries L axes idx = { storage idx with
      scope := .whole
      lower := true
      weak := fun p => L.closed j hi (source p)
      value := original (MembershipSlots m) (axes j).rank
      threshold := original (MembershipSlots m) (L.boundary j hi)
      mask := fun p => (axes j).labels.chain (source p) } := by
    simp only [membershipQueries, QueryAllocation.table, idx, membershipRequests_index]
    rfl
  have h := query_answer_iff idx (H.localRun idx).1 (H.localRun idx).2 H.exact a.val
  rw [show (membershipQueries L axes idx).answer (Q a.val) = answer (Q a.val) idx
    from by simpa only [membershipQueries, QueryAllocation.table] using
      QueryAllocation.query_answer_eq (membershipRequests L axes idx) idx (Q a.val), entry] at h
  simp only [Scope.contains, true_and, orientedOrder, ite_true] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨u, hm, hu⟩
    let p : Point axes (baseStates Q) j := ⟨u, hm⟩
    refine ⟨p, (W.cut i a j hi p).mpr ?_⟩
    by_cases hc : L.closed j hi (source (Q a.val)) = true
    · simp only [hc, ite_true, AxisOrder.le] at hu
      exact hu.elim (fun e => Or.inr ⟨hc, e.symm⟩) Or.inl
    · simp only [ite_eq_right hc] at hu
      exact Or.inl hu
  · rintro ⟨u, hu⟩
    refine ⟨u.val, u.property, ?_⟩
    have result := (W.cut i a j hi u).mp hu
    by_cases hc : L.closed j hi (source (Q a.val)) = true
    · rw [ite_eq_left hc]
      exact result.elim Or.inr (fun e => Or.inl e.2.symm)
    · rw [ite_eq_right hc]
      exact result.elim id (fun e => (hc e.1).elim)

/-- Keep the precedence constants equal across each tree edge. -/
def namesGuard (L : Layout s r m c n) (o : Fin ((3 * r) ^ (3 * r))) : Bool :=
  let rank := rankOfCode (3 * r) o
  (List.finRange c).all fun j =>
    (rank (blockIdx r ⟨0, by decide⟩ (L.name j)) == rank (blockIdx r ⟨1, by decide⟩ (L.name j))) &&
      (rank (blockIdx r ⟨0, by decide⟩ (L.name j)) == rank (blockIdx r ⟨2, by decide⟩ (L.name j)))

theorem namesGuard_iff (L : Layout s r m c n) (V : Node → Fin r → Node) (u : Node) :
    namesGuard L (orderType (3 * r) (combine3 (V u) (V (u ++ [false])) (V (u ++ [true])))) = true ↔
      ∀ j, V u (L.name j) = V (u ++ [false]) (L.name j) ∧
        V u (L.name j) = V (u ++ [true]) (L.name j) := by
  simp only [namesGuard, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    beq_iff_eq, rankOfCode_orderType_eq_iff, combine3_block0, combine3_block1, combine3_block2]

theorem names_at_root (L : Layout s r m c n) (V : Node → Fin r → Node)
    (h : ∀ u, namesGuard L
      (orderType (3 * r) (combine3 (V u) (V (u ++ [false])) (V (u ++ [true])))) = true) :
    ∀ u j, V u (L.name j) = V [] (L.name j) := by
  intro u
  refine list_snoc_ind (P := fun x => ∀ j, V x (L.name j) = V [] (L.name j)) (fun _ => rfl) ?_ u
  intro x b ih j
  have edge := (namesGuard_iff L V x).mp (h x) j
  cases b
  · exact edge.1.symm.trans (ih j)
  · exact edge.2.symm.trans (ih j)

def readSourceAt (axes : Fin m → Axis s r c) (T : MixedProtectedWitnesses.Table k m c n)
    (L : Layout s r m c n) (t : Fin n) (comparisonBits : Fin (ProtectedComparisonPlan.Slots m c n) → Bool)
    (membershipBits : Fin m → Bool → Bool) (o : Fin (r ^ r)) : Source k m c :=
  let rank := rankOfCode r o
  readSource axes T t comparisonBits membershipBits
    (fun j => decide ((rank (L.name j)).val < (rank L.precedence).val))
    (fun j => rank (L.name j) == rank L.precedence)

theorem readSourceAt_eq {V : Node → Fin r → Node} {L : Layout s r m c n}
    {T : MixedProtectedWitnesses.Table k m c n} {F : Family k axes q} {I : Interpretation axes q}
    {bits : Node → Fin (ProtectedComparisonPlan.Slots m c n) → Bool}
    (P : ProtectedComparisonPlan.Projection L T axes q V bits) (W : View L T axes q V F)
    (i : Fin m) (a : Point axes q i) (membership : Fin m → Bool → Bool)
    (member : ∀ j hi, (axes j).shape ≠ .dense → (membership j hi = true ↔
      ∃ u, (if hi then (F.profile i a).hi j else (F.profile i a).lo j).val u))
    (names : ∀ j, V a.val (L.name j) = V [] (L.name j)) :
    readSourceAt axes T L (W.tag i a) (bits a.val) membership (orderType r (V a.val)) =
      Source.ofProfile I (fun j => V [] (L.name j)) (F.profile i a) := by
  apply readSource_eq P W i a _ _ _ member
  · intro j
    change decide ((rankOfCode r (orderType r (V a.val)) (L.name j)).val <
      (rankOfCode r (orderType r (V a.val)) L.precedence).val) = true ↔ _
    rw [decide_eq_true_eq, rankOfCode_orderType_lt_iff, names j, W.precedence]
  · intro j
    simp only [beq_iff_eq, rankOfCode_orderType_eq_iff, names j, W.precedence]

end FO2PO.ProtectedFreeComparisonPlan
