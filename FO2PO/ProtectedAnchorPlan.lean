import FO2PO.ProtectedComparisonPlan
import FO2PO.ProtectedFreeWitnesses

/-! Recover the two cuts adjacent to a protected source from its named-cut
comparison queries. This descriptor suffices for B8 free targets. -/
namespace FO2PO.ProtectedAnchorPlan

open ModelPrep TreeQueries MixedFreeOrbits ProtectedCutPlan MixedProtectedWitnesses
open ProtectedTargetPlan (Layout View)
open CutOrbits OrbitPairs CutSlots FreeOrbitProjections Reconstruction

variable {s r m c k n : Nat}

private def equalCut (excess deficit : Fin c → Bool) (j : Fin c) : Bool :=
  !excess j && !deficit j

/-- Equal named cuts use their full descriptors. Otherwise the number of
strictly smaller names determines the open slot. -/
def readCutSlot (kind : Fin c → CutKind) (unnamedKind : CutKind)
    (excess deficit : Fin c → Bool) : CutSlot c :=
  match (List.finRange c).find? (equalCut excess deficit) with
  | some j => (CutPairCheck.Table.fromKinds kind).namedSlot j
  | none =>
    let count := ((List.finRange c).filter excess).length
    ⟨⟨2 * count, by
      have h := List.length_filter_le excess (List.finRange c)
      simp only [List.length_finRange] at h
      dsimp [count]
      omega⟩, unnamedKind, false, false⟩

theorem readCutSlot_eq {kind : Fin c → CutKind} {cs : Fin c → TreeCut}
    (ht : (CutPairCheck.Table.fromKinds kind).Represents cs) (sorted : StrictSorted cs)
    (paired : Paired cs) (A : TreeCut) (unnamedKind : CutKind) (hk : unnamedKind.matches A)
    (excess deficit : Fin c → Bool)
    (he : ∀ j, excess j = false ↔ treeCutOrder.le A (cs j))
    (hd : ∀ j, deficit j = false ↔ treeCutOrder.le (cs j) A) :
    readCutSlot kind unnamedKind excess deficit = cutSlotOf cs A := by
  classical
  have eq (j : Fin c) : equalCut excess deficit j = true ↔ A = cs j := by
    simp only [equalCut, Bool.and_eq_true, Bool.not_eq_true', he, hd]
    exact ⟨fun h => treeCutOrder.le_antisymm h.1 h.2, fun h => ⟨Or.inl h, Or.inl h.symm⟩⟩
  unfold readCutSlot
  split
  next j hj =>
    have h := (eq j).mp (List.find?_some hj)
    rw [h]
    exact CutPairCheck.namedSlot_correct ht sorted j
  next absent =>
    have absent' (j : Fin c) : A ≠ cs j :=
      fun h => (List.find?_eq_none.mp absent j (List.mem_finRange j)) ((eq j).mpr h)
    have below (j : Fin c) : excess j = true ↔ treeCutOrder.lt (cs j) A := by
      rw [← Bool.not_eq_false, he]
      constructor
      · intro hn
        rcases treeCutOrder.total (cs j) A with h | h | h
        · exact (hn (Or.inl h.symm)).elim
        · exact h
        · exact (hn (Or.inr h)).elim
      · exact fun h hn => treeCutOrder.irrefl _ (treeCutOrder.lt_of_lt_le h hn)
    let count := ((List.finRange c).filter excess).length
    let slot : Fin (2 * c + 1) := ⟨2 * count, by
      have h := List.length_filter_le excess (List.finRange c)
      simp only [List.length_finRange] at h
      dsimp [count]
      omega⟩
    have even : slot.val % 2 = 0 := by simp [slot]
    have half : slot.val / 2 = count := by dsimp [slot]; omega
    have position (j : Fin c) : excess j = true ↔ j.val < count :=
      filter_finRange_downward c excess
        (fun a b h hab => (below a).mpr (treeCutOrder.trans (sorted a b h) ((below b).mp hab))) j
    have pos := (even_position_iff cs sorted A slot even).mpr
      ⟨fun j h => (below j).mp ((position j).mpr (half ▸ h)), fun j h => by
        have hge : count ≤ j.val := half ▸ h
        rcases treeCutOrder.total A (cs j) with hh | hh | hh
        · exact (absent' j hh).elim
        · exact hh
        · exact (Nat.not_lt_of_ge hge ((position j).mp ((below j).mpr hh))).elim⟩
    exact ((open_slot_iff cs sorted paired A ⟨slot, unnamedKind, false, false⟩ even).mpr
      ⟨(open_position_iff cs sorted paired A slot even).mp pos, hk, rfl, rfl⟩).symm

def pair (axes : Fin m → Axis s r c) (i : Fin m)
    (bits : Fin (ProtectedComparisonPlan.Slots m c n) → Bool) : PairOrbit c :=
  let A := axes i
  let read (hi : Bool) :=
    readCutSlot A.kind (if hi then .throughPoint else .beforePoint)
      (fun j => bits (ProtectedComparisonPlan.cutIndex n i j hi true))
      (fun j => bits (ProtectedComparisonPlan.cutIndex n i j hi false))
  match A.shape with
  | .dense => ⟨read false, read true, .adjacent⟩
  | _ => finitePair false true .adjacent

/-- The two cuts at a marked source have a checked, executable descriptor. -/
theorem pair_cell {axes : Fin m → Axis s r c} {q : Node → Fin s} {V : Node → Fin r → Node}
    {L : Layout s r m c n} {T : Table k m c n} {F : Family k axes q}
    {bits : Node → Fin (ProtectedComparisonPlan.Slots m c n) → Bool}
    (I : Interpretation axes q) (P : ProtectedComparisonPlan.Projection L T axes q V bits)
    (W : View L T axes q V F) (i : Fin m) (a : Point axes q i) :
    I.cell i (pair axes i (bits a.val)) ((F.profile i a).lo i) ((F.profile i a).hi i) := by
  cases hs : (axes i).shape with
  | empty =>
    have H := (Axis.finiteDiagram (I.checked i) (one := false) hs).shape
    exact (Bool.noConfusion (H.present.mpr ⟨a.val, a.property⟩))
  | singleton =>
    simp only [pair, hs]
    apply (I.finite_cell_iff i true hs _ _ _).mpr
    have H := (Axis.finiteDiagram (I.checked i) (one := true) hs).shape
    refine ⟨false, true, .adjacent, by decide, rfl, ?_, ?_⟩
    · rw [F.before]
      funext b
      have eq := H.unique b.val a.val b.property a.property
      simp [FiniteCutAxis.decode, eq, treeLt_irrefl]
    · rw [F.through]
      funext b
      have eq : b = a := Subtype.ext (H.unique b.val a.val b.property a.property)
      simp [FiniteCutAxis.decode, eq]
  | dense =>
    let E := I.presentation i hs
    obtain ⟨p, hp⟩ := E.onto a.val a.property
    have hLo : pull E ((F.profile i a).lo i) = TreeCut.before p := by
      apply TreeCut.ext
      intro u
      change ((F.profile i a).lo i).val ⟨E.point u, E.marked u⟩ ↔ treeLt u p
      rw [F.before]
      exact (by simpa only [hp] using E.order u p)
    have hHi : pull E ((F.profile i a).hi i) = TreeCut.through p := by
      apply TreeCut.ext
      intro u
      rw [TreeCut.through]
      change ((F.profile i a).hi i).val ⟨E.point u, E.marked u⟩ ↔ u = p ∨ treeLt u p
      rw [F.through]
      have eq : (⟨E.point u, E.marked u⟩ : Point axes q i) = a ↔ u = p :=
        ⟨fun h => E.injective (by simpa only [hp] using congrArg Subtype.val h),
          fun h => Subtype.ext (h.symm ▸ hp)⟩
      exact or_congr eq (by simpa only [hp] using E.order u p)
    rw [I.cell_dense i hs, CutPairCheck.pairCell_iff]
    simp only [pair, hs]
    obtain ⟨sort, paired, table⟩ := NamedCutProjection.pairedCuts E (I.named i hs)
    have slot (hi : Bool) : readCutSlot (axes i).kind (if hi then .throughPoint else .beforePoint)
        (fun j => bits a.val (ProtectedComparisonPlan.cutIndex n i j hi true))
        (fun j => bits a.val (ProtectedComparisonPlan.cutIndex n i j hi false)) =
      cutSlotOf (I.constants i hs) (pull E (if hi then (F.profile i a).hi i else (F.profile i a).lo i)) := by
      refine readCutSlot_eq table sort paired _ _ ?_ _ _ (fun j => ?_) (fun j => ?_)
      · cases hi
        · exact ⟨p, hLo⟩
        · exact ⟨p, hHi⟩
      · exact ((ProtectedComparisonPlan.cut_bits (I := I) P W i a i j hi).1).trans (pull_le_iff E _ _).symm
      · exact ((ProtectedComparisonPlan.cut_bits (I := I) P W i a i j hi).2).trans (pull_le_iff E _ _).symm
    exact ⟨(slot false).symm, (slot true).symm, treeCut_adjacent_iff.mpr ⟨p, hLo, hHi⟩⟩

/-- Look for a free orbit whose cuts can straddle the source point. -/
def hasTarget (axes : Fin m → Axis s r c) (i : Fin m) (anchor : PairOrbit c)
    (free : List (FreeOrbit k m c)) (targets : List (Fin k)) : Bool :=
  free.any fun d => targets.contains d.color &&
    MixedOrbitPruning.jointCheck axes i .covers anchor (d.axisOrbit i)

theorem hasTarget_iff {axes : Fin m → Axis s r c} {q : Node → Fin s}
    {I : Interpretation axes q} {pc : Fin c → Node} (sorted : PrecedenceSlots.Sorted pc)
    (F : Family k axes q) (i : Fin m) (a : Point axes q i) (anchor : PairOrbit c)
    (hc : I.cell i anchor ((F.profile i a).lo i) ((F.profile i a).hi i))
    (free : List (FreeOrbit k m c)) (targets : List (Fin k))
    (legal : ∀ d ∈ free, d ∈ enumerate axes) :
    hasTarget axes i anchor free targets = true ↔
      ∃ d ∈ free, ∃ y, Realizes I pc y d ∧ y.color ∈ targets ∧ ¬ (y.lo i).val a ∧ (y.hi i).val a := by
  simp only [hasTarget, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨d, hd, color, check⟩
    have occupied := (mem_enumerate_iff I pc sorted d).mp (legal d hd)
    obtain ⟨y, hy, h⟩ := (ProtectedFreeWitnesses.anchorGap_iff sorted F i a anchor hc d occupied).mp check
    exact ⟨d, hd, y, hy, hy.color ▸ color, h⟩
  · rintro ⟨d, hd, y, hy, color, h⟩
    exact ⟨d, hd, hy.color ▸ color,
      (ProtectedFreeWitnesses.anchorGap_iff sorted F i a anchor hc d ⟨y, hy⟩).mpr ⟨y, hy, h⟩⟩

end FO2PO.ProtectedAnchorPlan
