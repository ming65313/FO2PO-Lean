import FO2PO.MixedOrbitPruning
import FO2PO.ProtectedWitnessQueries

/-! Named extrema and the comparisons used by free-to-protected witnesses. -/
namespace FO2PO.MixedProtectedBounds

open ModelPrep TreeQueries TreeQueryCompiler OrbitPairs CutOrbits MixedFreeOrbits ProtectedCutPlan
open FreeOrbitBounds (ExactBound admits)
open Reconstruction (Included Below)

variable {s r m c : Nat} {axes : Fin m → Axis s r c} {q : Node → Fin s}

/-- Direction of search at the protected target. -/
def direction (upper : Bool) (O : AxisOrder X) : AxisOrder X := orientedOrder (!upper) O

theorem direction_true (O : AxisOrder X) : direction true O = O := rfl

theorem direction_le {O : AxisOrder X} (upper : Bool) (a b : X) :
    (direction upper O).le a b ↔ if upper then O.le a b else O.le b a := by
  cases upper
  · exact or_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl
  · rfl

theorem direction_trans_le {O : AxisOrder X} {a b d : X}
    (h : O.le a b) (g : O.le b d) : O.le a d := by
  rcases h with rfl | h
  · exact g
  · exact Or.inr (O.lt_of_lt_le h g)

private theorem not_reverse_le (O : AxisOrder X) {a b : X} :
    ¬ O.le b a ↔ O.lt a b := by
  constructor
  · intro hn
    rcases O.total a b with e | l | r
    · exact (hn (Or.inl e.symm)).elim
    · exact l
    · exact (hn (Or.inr r)).elim
  · intro h hn
    exact O.irrefl _ (O.lt_of_lt_le h hn)

/-- All cuts are actual initial segments of one chain. -/
def cutOrder (L : NamedCutPlan.Labels s c) (q : Node → Fin s) : AxisOrder (Cut L q) where
  lt A B := Below A.val B.val
  irrefl _ h := by obtain ⟨_, x, hp, hn⟩ := h; exact hn hp
  trans h g := Below.of_right h g.1
  total A B := by
    classical
    have existsDiff (C D : Cut L q) (h : ¬ Included C.val D.val) : ∃ x, C.val x ∧ ¬ D.val x := by
      apply Classical.byContradiction
      intro hn
      apply h
      intro x hx
      exact Classical.byContradiction (fun hnx => hn ⟨x, hx, hnx⟩)
    by_cases hab : Included A.val B.val
    · by_cases hba : Included B.val A.val
      · exact Or.inl (Subtype.ext (funext fun _ => propext ⟨fun hx => hab hx, fun hx => hba hx⟩))
      · exact Or.inr (Or.inl ⟨hab, existsDiff B A hba⟩)
    · exact Or.inr (Or.inr ⟨(MixedOrbitPruning.cut_total A B).resolve_left hab, existsDiff A B hab⟩)

theorem cutOrder_le_iff {L : NamedCutPlan.Labels s c} {A B : Cut L q} :
    (cutOrder L q).le A B ↔ Included A.val B.val := by
  constructor
  · rintro (rfl | h)
    · exact fun _ hx => hx
    · exact h.1
  · intro h
    rcases (cutOrder L q).total A B with he | hl | hr
    · exact Or.inl he
    · exact Or.inr hl
    · obtain ⟨_, x, hx, hn⟩ := hr
      exact (hn (h hx)).elim

private theorem pull_lt_iff {L : NamedCutPlan.Labels s c} (E : NamedCutProjection.Presentation L q)
    (A B : Cut L q) :
    treeCutOrder.lt (pull E A) (pull E B) ↔ (cutOrder L q).lt A B := by
  rw [← not_reverse_le, ← not_reverse_le, pull_le_iff E B A, cutOrder_le_iff]

/-- A comparison between one orbit coordinate and a named extremum. -/
structure Location {X : Type} (O : AxisOrder X) (x y : X) (a b : Nat) : Prop where
  lt : a < b ↔ O.lt x y
  eq : a = b ↔ x = y
  gt : b < a ↔ O.lt y x

private theorem named_location (cs : Fin c → TreeCut) (sorted : StrictSorted cs)
    (A : TreeCut) (j : Fin c) :
    Location treeCutOrder A (cs j) (cutSlotOf cs A).slot.val (2 * j.val + 1) := by
  have eq := FreeOrbitProjections.named_slot_iff cs sorted A j
  have jpos := (FreeOrbitProjections.named_slot_iff cs sorted (cs j) j).mpr rfl
  have lt : (cutSlotOf cs A).slot.val < 2 * j.val + 1 → treeCutOrder.lt A (cs j) :=
    fun h => CutSlots.lt_of_position_lt sorted (by rwa [jpos])
  have gt : 2 * j.val + 1 < (cutSlotOf cs A).slot.val → treeCutOrder.lt (cs j) A :=
    fun h => CutSlots.lt_of_position_lt sorted (by rwa [jpos])
  refine ⟨⟨lt, ?_⟩, eq, ⟨gt, ?_⟩⟩
  · intro ha
    rcases Nat.lt_trichotomy (cutSlotOf cs A).slot.val (2 * j.val + 1) with h | h | h
    · exact h
    · exact (treeCutOrder.irrefl _ ((eq.mp h) ▸ ha)).elim
    · exact (treeCutOrder.irrefl _ (treeCutOrder.trans ha (gt h))).elim
  · intro ha
    rcases Nat.lt_trichotomy (cutSlotOf cs A).slot.val (2 * j.val + 1) with h | h | h
    · exact (treeCutOrder.irrefl _ (treeCutOrder.trans (lt h) ha)).elim
    · exact (treeCutOrder.irrefl _ ((eq.mp h) ▸ ha)).elim
    · exact h

def cutLevel (A : Axis s r c) (S : CutSlot c) : Nat :=
  match A.shape with
  | .dense => S.slot.val
  | _ => (S.kind == .full).toNat

def namedLevel (A : Axis s r c) (j : Fin c) : Nat :=
  match A.shape with
  | .dense => 2 * j.val + 1
  | _ => (A.kind j == .full).toNat

private theorem bit_location {L : NamedCutPlan.Labels s c} {one : Bool}
    (H : FiniteCutAxis.Shape L q one) (a b : Bool)
    (ha : FiniteCutAxis.validCut one a = true) (hb : FiniteCutAxis.validCut one b = true) :
    Location (cutOrder L q) (MixedFreeOrbits.finiteCut H a) (MixedFreeOrbits.finiteCut H b) a.toNat b.toNat := by
  have le (x y : Bool) (hx : FiniteCutAxis.validCut one x = true) :
      x.toNat ≤ y.toNat ↔ (cutOrder L q).le (MixedFreeOrbits.finiteCut H x) (MixedFreeOrbits.finiteCut H y) := by
    rw [cutOrder_le_iff]
    change _ ↔ Included (FiniteCutAxis.decode L q x) (FiniteCutAxis.decode L q y)
    rw [← MixedOrbitPruning.decode_included H x y hx]
    cases x <;> cases y <;> decide
  refine ⟨?_, ?_, ?_⟩
  · rw [← not_reverse_le, ← le b a hb]
    exact Nat.not_le.symm
  · constructor
    · intro e
      cases a <;> cases b <;> simp_all
    · intro e
      have h := H.decode_inj ha hb (congrArg Subtype.val e)
      rw [h]
  · rw [← not_reverse_le, ← le a b ha]
    exact Nat.not_le.symm

private theorem finite_location (I : Interpretation axes q) (i : Fin m)
    (one : Bool) (hs : (axes i).shape = if one then .singleton else .empty)
    (d : PairOrbit c) (A B : Cut (axes i).labels q) (h : I.cell i d A B) (j : Fin c) :
    Location (cutOrder (axes i).labels q) A (I.namedCut i j)
        (d.loSlot.kind == .full).toNat ((axes i).kind j == .full).toNat ∧
      Location (cutOrder (axes i).labels q) B (I.namedCut i j)
        (d.hiSlot.kind == .full).toNat ((axes i).kind j == .full).toNat := by
  let D := Axis.finiteDiagram (I.checked i) hs
  obtain ⟨a, b, g, hp, rfl, ha, hb⟩ := (I.finite_cell_iff i one hs d A B).mp h
  obtain ⟨hva, hvb, _⟩ := (D.shape.mem_pairs_iff a b g).mp hp
  obtain ⟨hvn, hn⟩ := D.named_decode j
  have hA : A = MixedFreeOrbits.finiteCut D.shape a := Subtype.ext ha
  have hB : B = MixedFreeOrbits.finiteCut D.shape b := Subtype.ext hb
  have hN : I.namedCut i j = MixedFreeOrbits.finiteCut D.shape ((axes i).kind j == .full) := Subtype.ext hn
  rw [hA, hB, hN]
  have hf (t : Bool) : ((if t then CutKind.full else .empty) == .full) = t := by cases t <;> decide
  simpa only [finitePair, hf] using
    And.intro (bit_location D.shape a _ hva hvn) (bit_location D.shape b _ hvb hvn)

private theorem dense_location (I : Interpretation axes q) (i : Fin m) (hs : (axes i).shape = .dense)
    (j : Fin c) (A : Cut (axes i).labels q) (S : CutSlot c)
    (h : cutSlotOf (I.constants i hs) (pull (I.presentation i hs) A) = S) :
    Location (cutOrder (axes i).labels q) A (I.namedCut i j) S.slot.val (2 * j.val + 1) := by
  let E := I.presentation i hs
  have sorted : StrictSorted (I.constants i hs) :=
    (NamedCutProjection.pairedCuts E (I.named i hs)).1
  have hp : pull E (I.namedCut i j) = I.constants i hs j := rfl
  let H := named_location (I.constants i hs) sorted (pull E A) j
  have hE : cutSlotOf (I.constants i hs) (pull E A) = S := h
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hE, ← hp, pull_lt_iff] using H.lt
  · have eq : pull E A = pull E (I.namedCut i j) ↔ A = I.namedCut i j :=
      ⟨fun he => by simpa only [push_pull] using congrArg (push E) he, congrArg (pull E)⟩
    exact (by simpa only [hE, ← hp] using H.eq :
      S.slot.val = 2 * j.val + 1 ↔ pull E A = pull E (I.namedCut i j)).trans eq
  · simpa only [hE, ← hp, pull_lt_iff] using H.gt

theorem cell_location (I : Interpretation axes q) (i : Fin m)
    (j : Fin c) {d : PairOrbit c} {A B : Cut (axes i).labels q} (h : I.cell i d A B) :
    Location (cutOrder (axes i).labels q) A (I.namedCut i j)
        (cutLevel (axes i) d.loSlot) (namedLevel (axes i) j) ∧
      Location (cutOrder (axes i).labels q) B (I.namedCut i j)
        (cutLevel (axes i) d.hiSlot) (namedLevel (axes i) j) := by
  cases hs : (axes i).shape with
  | empty => simpa only [cutLevel, namedLevel, hs] using finite_location I i false hs d A B h j
  | singleton => simpa only [cutLevel, namedLevel, hs] using finite_location I i true hs d A B h j
  | dense =>
    have hd := (CutPairCheck.pairCell_iff ..).mp ((I.cell_dense i hs d A B).mp h)
    simp only [cutLevel, namedLevel, hs]
    exact ⟨dense_location I i hs j A _ hd.1, dense_location I i hs j B _ hd.2.1⟩


private theorem finite_named_location (I : Interpretation axes q) (i : Fin m)
    (one : Bool) (hs : (axes i).shape = if one then .singleton else .empty) (j t : Fin c) :
    Location (cutOrder (axes i).labels q) (I.namedCut i j) (I.namedCut i t)
      ((axes i).kind j == .full).toNat ((axes i).kind t == .full).toNat := by
  let D := Axis.finiteDiagram (I.checked i) hs
  obtain ⟨hj, ej⟩ := D.named_decode j
  obtain ⟨ht, et⟩ := D.named_decode t
  have hJ : I.namedCut i j = MixedFreeOrbits.finiteCut D.shape ((axes i).kind j == .full) := Subtype.ext ej
  have hT : I.namedCut i t = MixedFreeOrbits.finiteCut D.shape ((axes i).kind t == .full) := Subtype.ext et
  rw [hJ, hT]
  exact bit_location D.shape _ _ hj ht

theorem named_cut_location (I : Interpretation axes q) (i : Fin m) (j t : Fin c) :
    Location (cutOrder (axes i).labels q) (I.namedCut i j) (I.namedCut i t)
      (namedLevel (axes i) j) (namedLevel (axes i) t) := by
  cases hs : (axes i).shape with
  | empty => simpa only [namedLevel, hs] using finite_named_location I i false hs j t
  | singleton => simpa only [namedLevel, hs] using finite_named_location I i true hs j t
  | dense =>
    let E := I.presentation i hs
    let C := I.constants i hs
    have sorted : StrictSorted C := (NamedCutProjection.pairedCuts E (I.named i hs)).1
    have ej : pull E (I.namedCut i j) = C j := rfl
    have pos : (cutSlotOf (I.constants i hs) (C j)).slot.val = 2 * j.val + 1 :=
      (FreeOrbitProjections.named_slot_iff C sorted (C j) j).mpr rfl
    have H := dense_location I i hs t (I.namedCut i j) _ rfl
    simpa only [namedLevel, hs, ej, pos, E] using H

theorem Location.direction_le_iff {O : AxisOrder X} {x y : X} {a b : Nat}
    (H : Location O x y a b) (upper : Bool) :
    (if upper then a ≤ b else b ≤ a) ↔ (direction upper O).le x y := by
  rw [direction_le]
  cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true, AxisOrder.le]
  · rw [Nat.le_iff_lt_or_eq, H.gt, eq_comm, H.eq, eq_comm, or_comm]
  · rw [Nat.le_iff_lt_or_eq, H.lt, H.eq, or_comm]

theorem precedence_location (pc : Fin c → Node) (sorted : PrecedenceSlots.Sorted pc)
    (p : Node) (j : Fin c) :
    Location treeAxisOrder p (pc j) (precSlotOf pc p).val (2 * j.val + 1) := by
  let K (i : Fin c) := TreeCut.before (pc i)
  have hsort : StrictSorted K := fun i j h => treeCut_before_lt_before_iff.mpr (sorted i j h)
  let H := named_location K hsort (TreeCut.before p) j
  exact ⟨H.lt.trans treeCut_before_lt_before_iff,
    H.eq.trans ⟨treeCut_before_inj, congrArg TreeCut.before⟩,
    H.gt.trans treeCut_before_lt_before_iff⟩

/-- The strict test is used on the precedence coordinate. Cut comparisons
include equality precisely when the bound is attained. -/
def admit (upper weak : Bool) (a b : Nat) (attained : Bool) : Bool :=
  (if upper then decide (a < b) else decide (b < a)) || (weak && a == b && attained)

theorem Location.admit_iff {O : AxisOrder X} {x y : X} {a b : Nat}
    (H : Location O x y a b) (upper weak attained : Bool) :
    admit upper weak a b attained = true ↔
      admits (direction upper O) weak x ⟨y, attained⟩ := by
  cases upper <;> simp [admit, admits, direction, orientedOrder, H.lt, H.gt, H.eq, and_assoc]

private theorem finite_gap_iff (I : Interpretation axes q) (i : Fin m)
    (one : Bool) (hs : (axes i).shape = if one then .singleton else .empty)
    {d : PairOrbit c} {A B : Cut (axes i).labels q} (h : I.cell i d A B) :
    d.gap ≠ .equal ↔ Below A.val B.val := by
  let D := Axis.finiteDiagram (one := one) (I.checked i) hs
  obtain ⟨a, b, g, hm, rfl, ha, hb⟩ := (I.finite_cell_iff i one hs d A B).mp h
  have gap := ((D.shape.mem_pairs_iff a b g).mp hm).2.2
  rw [← ha, ← hb] at gap
  change g ≠ .equal ↔ Below A.val B.val
  cases g with
  | equal =>
    change A.val = B.val at gap
    exact ⟨fun h => (h rfl).elim, fun ⟨_, _, hx, hn⟩ => (hn (gap.symm ▸ hx)).elim⟩
  | adjacent => exact ⟨fun _ => gap.1, fun _ => by decide⟩
  | withInterior =>
    obtain ⟨C, hl, hr⟩ := gap
    exact ⟨fun _ => Below.of_right hl hr.1, fun _ => by decide⟩

/-- A cut cell has a strict gap exactly when a marked point separates its cuts. -/
theorem cell_gap_iff (I : Interpretation axes q) (i : Fin m)
    {d : PairOrbit c} {A B : Cut (axes i).labels q} (h : I.cell i d A B) :
    d.gap ≠ .equal ↔ Below A.val B.val := by
  cases hs : (axes i).shape with
  | empty => exact finite_gap_iff I i false hs h
  | singleton => exact finite_gap_iff I i true hs h
  | dense =>
    let E := I.presentation i hs
    have gap := ((CutPairCheck.pairCell_iff ..).mp ((I.cell_dense i hs d A B).mp h)).2.2
    change d.gap ≠ .equal ↔ (cutOrder (axes i).labels q).lt A B
    rw [← pull_lt_iff E A B]
    change treeCutOrder.Gap d.gap (pull E A) (pull E B) at gap
    generalize hgap : d.gap = g at gap ⊢
    cases g with
    | equal =>
      change pull E A = pull E B at gap
      exact ⟨fun h => (h rfl).elim, fun h => (treeCutOrder.irrefl _ (gap ▸ h)).elim⟩
    | adjacent => exact ⟨fun _ => gap.1, fun _ => by decide⟩
    | withInterior =>
      obtain ⟨C, hl, hr⟩ := gap
      exact ⟨fun _ => treeCutOrder.trans hl hr, fun _ => by decide⟩

end FO2PO.MixedProtectedBounds
