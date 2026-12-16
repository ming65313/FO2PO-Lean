import FO2PO.MixedFreeOrbits
import FO2PO.DenseCutJoint

/-! The B6–B8 witness relations and the pruning quotient for mixed axes. -/
namespace FO2PO.MixedOrbitPruning

open ModelPrep TreeQueries CutOrbits MixedFreeOrbits ProtectedCutPlan
open Reconstruction NormalForm

variable {s r m c k : Nat} {axes : Fin m → Axis s r c} {q : Node → Fin s}

def freeData (forced : Fin k → Fin k → Prop) :
    Data (Profile k axes q) (Fin k) (Fin m) (fun i => FiniteCutAxis.Point (axes i).labels q) where
  color x := x.color
  above x t := x.above t = true
  below x t := x.below t = true
  lo x i := (x.lo i).val
  hi x i := (x.hi i).val
  anchor _ := none
  anchorGap := fun {_ _} h => by cases h
  precedes x y := treeLt x.prec y.prec
  precedes_irrefl x := treeLt_irrefl x.prec
  precedes_trans := fun {_ _ _} => treeLt_trans
  forced := forced

def requires (t : Fin k) : Clause k → Bool
  | .b6 u _ | .b7 u _ | .b8 u _ => t == u
  | _ => false

/-- Sufficient free witnesses used to build the integer copies. The B8
condition permits the same profile to supply another copy. -/
def Witness (forced : Fin k → Fin k → Prop)
    (x : Profile k axes q) (cl : Clause k) (y : Profile k axes q) : Prop :=
  let B := freeData forced
  match cl with
  | .b6 t dest => x.color = t ∧ y.color ∈ dest ∧ B.Q x y
  | .b7 t dest => x.color = t ∧ y.color ∈ dest ∧ B.Q y x
  | .b8 t dest => x.color = t ∧ y.color ∈ dest ∧ ¬ B.F x y ∧ ¬ B.F y x ∧
      ¬ B.Separated x y ∧ ¬ B.Separated y x
  | _ => False

private theorem below_iff {X : Type} {A B : X → Prop} :
    Below A B ↔ Included A B ∧ ¬ Included B A := by
  classical
  constructor
  · rintro ⟨h, x, hb, ha⟩
    exact ⟨h, fun hr => ha (hr hb)⟩
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    apply Classical.byContradiction
    intro hm
    apply hn
    intro x hx
    exact Classical.byContradiction fun hnA => hm ⟨x, hx, hnA⟩

private theorem act_Q_iff {I : Interpretation axes q} {pc : Fin c → Node}
    (Φ : OrbitAuto I pc) (forced : Fin k → Fin k → Prop) (x y : Profile k axes q) :
    (freeData forced).Q (Φ.act x) (Φ.act y) ↔ (freeData forced).Q x y := by
  have w (a b : Profile k axes q) : (freeData forced).W a b :=
    ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  simp only [Data.Q, w, true_and]
  refine and_congr Iff.rfl (and_congr ?_ (Φ.prec.map_lt x.prec y.prec).symm)
  exact forall_congr' fun i =>
    and_congr ((Φ.cut i).included (x.lo i) (y.lo i)) ((Φ.cut i).included (x.hi i) (y.hi i))

private theorem act_separated_iff {I : Interpretation axes q} {pc : Fin c → Node}
    (Φ : OrbitAuto I pc) (forced : Fin k → Fin k → Prop) (x y : Profile k axes q) :
    (freeData forced).Separated (Φ.act x) (Φ.act y) ↔ (freeData forced).Separated x y := by
  simp only [Data.Separated, below_iff]
  exact exists_congr fun i =>
    and_congr ((Φ.cut i).included (x.hi i) (y.lo i)) (not_congr ((Φ.cut i).included (y.lo i) (x.hi i)))

theorem witness_act_iff {I : Interpretation axes q} {pc : Fin c → Node}
    (Φ : OrbitAuto I pc) (forced : Fin k → Fin k → Prop)
    (x y : Profile k axes q) (cl : Clause k) :
    Witness forced (Φ.act x) cl (Φ.act y) ↔ Witness forced x cl y := by
  have f (a b : Profile k axes q) :
      (freeData forced).F (Φ.act a) (Φ.act b) ↔ (freeData forced).F a b := Iff.rfl
  have color (a : Profile k axes q) : (Φ.act a).color = a.color := rfl
  cases cl <;> simp only [Witness, color, act_Q_iff, act_separated_iff, f]

/-- Any witness edge between two realized descriptions works for every
representative of the source, with a target of the original description. -/
theorem witness_transport (I : Interpretation axes q) (pc : Fin c → Node)
    (sorted : PrecedenceSlots.Sorted pc) (forced : Fin k → Fin k → Prop)
    {x x' y : Profile k axes q} {o d : FreeOrbit k m c} {cl : Clause k}
    (hx : Realizes I pc x o) (hx' : Realizes I pc x' o) (hy : Realizes I pc y d)
    (hw : Witness forced x cl y) :
    ∃ y', Realizes I pc y' d ∧ Witness forced x' cl y' := by
  obtain ⟨Φ, hact⟩ := exists_orbitAuto I pc sorted hx hx'
  refine ⟨Φ.act y, Φ.realizes hy, ?_⟩
  rw [← hact]
  exact (witness_act_iff Φ forced x y cl).mpr hw

abbrev CutPair (i : Fin m) := Cut (axes i).labels q × Cut (axes i).labels q

def CutPair.ordered {i : Fin m} (a b : CutPair (axes := axes) (q := q) i) : Prop :=
  Included a.1.val b.1.val ∧ Included a.2.val b.2.val

def CutPair.overlaps {i : Fin m} (a b : CutPair (axes := axes) (q := q) i) : Prop :=
  Included a.1.val b.2.val ∧ Included b.1.val a.2.val

/-- Realize both cut-pair descriptors on the same marked axis. -/
def Joint (I : Interpretation axes q) (i : Fin m)
    (R : CutPair (axes := axes) (q := q) i → CutPair (axes := axes) (q := q) i → Prop)
    (d e : PairOrbit c) : Prop :=
  ∃ a b, I.cell i d a.1 a.2 ∧ I.cell i e b.1 b.2 ∧ R a b

private theorem prec_pair_iff (pc : Fin c → Node) (sorted : PrecedenceSlots.Sorted pc)
    (a b : Fin (2 * c + 1)) (strict : Bool) :
    (if strict then PrecedenceSlots.mayPrecede a b = true else True) ↔
      ∃ p t, precSlotOf pc p = a ∧ precSlotOf pc t = b ∧
        (if strict then treeLt p t else True) := by
  cases strict
  · simp only [Bool.false_eq_true, ite_false, and_true]
    let p := PrecedenceSlots.cellPoint pc sorted a
    let t := PrecedenceSlots.cellPoint pc sorted b
    exact ⟨fun _ => ⟨p.val, t.val, (PrecedenceSlots.cell_iff pc sorted a _).mpr p.property,
      (PrecedenceSlots.cell_iff pc sorted b _).mpr t.property⟩, fun _ => trivial⟩
  · simpa only [ite_true, PrecedenceSlots.cell_iff pc sorted] using
      PrecedenceSlots.mayPrecede_iff pc sorted a b

theorem joint_profiles_iff (I : Interpretation axes q) (pc : Fin c → Node)
    (sorted : PrecedenceSlots.Sorted pc) (o d : FreeOrbit k m c) (strict : Bool)
    (R : (i : Fin m) → CutPair (axes := axes) (q := q) i → CutPair (axes := axes) (q := q) i → Prop) :
    ((∀ i, Joint I i (R i) (o.axisOrbit i) (d.axisOrbit i)) ∧
      (if strict then PrecedenceSlots.mayPrecede o.precSlot d.precSlot = true else True)) ↔
      ∃ x y, Realizes I pc x o ∧ Realizes I pc y d ∧
        (∀ i, R i (x.lo i, x.hi i) (y.lo i, y.hi i)) ∧
        (if strict then treeLt x.prec y.prec else True) := by
  classical
  constructor
  · rintro ⟨h, ht⟩
    obtain ⟨p, t, hp, ht, hpt⟩ := (prec_pair_iff pc sorted _ _ strict).mp ht
    let a (i : Fin m) := Classical.choose (h i)
    let b (i : Fin m) := Classical.choose (Classical.choose_spec (h i))
    have pair (i : Fin m) : I.cell i (o.axisOrbit i) (a i).1 (a i).2 ∧
        I.cell i (d.axisOrbit i) (b i).1 (b i).2 ∧ R i (a i) (b i) :=
      Classical.choose_spec (Classical.choose_spec (h i))
    let x : Profile k axes q := ⟨o.color, o.above, o.below, fun i => (a i).1, fun i => (a i).2,
      fun i => I.cell_included i (pair i).1, p⟩
    let y : Profile k axes q := ⟨d.color, d.above, d.below, fun i => (b i).1, fun i => (b i).2,
      fun i => I.cell_included i (pair i).2.1, t⟩
    exact ⟨x, y, ⟨rfl, rfl, rfl, fun i => (pair i).1, hp⟩,
      ⟨rfl, rfl, rfl, fun i => (pair i).2.1, ht⟩, fun i => (pair i).2.2, hpt⟩
  · rintro ⟨x, y, hx, hy, hr, ht⟩
    exact ⟨fun i => ⟨(x.lo i, x.hi i), (y.lo i, y.hi i), hx.cells i, hy.cells i, hr i⟩,
      (prec_pair_iff pc sorted _ _ strict).mpr ⟨x.prec, y.prec, hx.prec, hy.prec, ht⟩⟩

/-- The geometric tests required on a single axis. All cross-axis
composition and the precedence constraint are handled by the compiler. -/
structure JointTests (I : Interpretation axes q) where
  ordered : Fin m → PairOrbit c → PairOrbit c → Bool
  overlaps : Fin m → PairOrbit c → PairOrbit c → Bool
  ordered_iff : ∀ i d e, ordered i d e = true ↔ Joint I i CutPair.ordered d e
  overlaps_iff : ∀ i d e, overlaps i d e = true ↔ Joint I i CutPair.overlaps d e

/-- A finite axis has at most three cut pairs, so its joint check scans
at most nine pairs of descriptions. -/
def finiteJoint (one : Bool) (test : (Bool × Bool) → (Bool × Bool) → Bool)
    (d e : PairOrbit c) : Bool :=
  (FiniteCutAxis.pairs one).any fun (lo, hi, g) =>
    d == finitePair lo hi g && (FiniteCutAxis.pairs one).any fun (lo', hi', g') =>
      e == finitePair lo' hi' g' && test (lo, hi) (lo', hi')

theorem decode_included {L : NamedCutPlan.Labels s c} {one : Bool}
    (H : FiniteCutAxis.Shape L q one) (a b : Bool) (ha : FiniteCutAxis.validCut one a = true) :
    (!a || b) = true ↔ Included (FiniteCutAxis.decode L q a) (FiniteCutAxis.decode L q b) := by
  cases a <;> cases b
  · simp [Included, FiniteCutAxis.decode]
  · simp [Included, FiniteCutAxis.decode]
  · obtain ⟨u, hu⟩ := H.present.mp (by simpa [FiniteCutAxis.validCut] using ha)
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, false_iff]
    intro h
    have he : FiniteCutAxis.decode L q false ⟨u, hu⟩ := h (x := ⟨u, hu⟩) rfl
    exact Bool.noConfusion he
  · simp [Included, FiniteCutAxis.decode]


private theorem finiteJoint_iff (I : Interpretation axes q) (i : Fin m) (one : Bool)
    (hs : (axes i).shape = if one then .singleton else .empty)
    (test : (Bool × Bool) → (Bool × Bool) → Bool)
    (R : CutPair (axes := axes) (q := q) i → CutPair (axes := axes) (q := q) i → Prop)
    (hcheck : ∀ a b u v g j, (a, b, g) ∈ FiniteCutAxis.pairs one →
      (u, v, j) ∈ FiniteCutAxis.pairs one →
      ∀ A B C D : Cut (axes i).labels q,
        A.val = FiniteCutAxis.decode (axes i).labels q a →
        B.val = FiniteCutAxis.decode (axes i).labels q b →
        C.val = FiniteCutAxis.decode (axes i).labels q u →
        D.val = FiniteCutAxis.decode (axes i).labels q v →
        (test (a, b) (u, v) = true ↔ R (A, B) (C, D)))
    (d e : PairOrbit c) :
    finiteJoint one test d e = true ↔ Joint I i R d e := by
  let H := (Axis.finiteDiagram (I.checked i) hs).shape
  simp only [finiteJoint, List.any_eq_true, Bool.and_eq_true, Joint, I.finite_cell_iff i one hs]
  constructor
  · rintro ⟨⟨a, b, g⟩, hab, hd, ⟨u, v, j⟩, huv, he, ht⟩
    refine ⟨(MixedFreeOrbits.finiteCut H a, MixedFreeOrbits.finiteCut H b), (MixedFreeOrbits.finiteCut H u, MixedFreeOrbits.finiteCut H v),
      ⟨a, b, g, hab, beq_iff_eq.mp hd, rfl, rfl⟩, ⟨u, v, j, huv, beq_iff_eq.mp he, rfl, rfl⟩,
      (hcheck a b u v g j hab huv _ _ _ _ rfl rfl rfl rfl).mp ht⟩
  · rintro ⟨⟨A, B⟩, ⟨C, D⟩, ⟨a, b, g, hab, hd, ha, hb⟩, ⟨u, v, j, huv, he, hu, hv⟩, hr⟩
    exact ⟨(a, b, g), hab, beq_iff_eq.mpr hd, (u, v, j), huv, beq_iff_eq.mpr he,
      (hcheck a b u v g j hab huv A B C D ha hb hu hv).mpr hr⟩

def finiteOrdered (one : Bool) (d e : PairOrbit c) : Bool :=
  finiteJoint one (fun a b => (!a.1 || b.1) && (!a.2 || b.2)) d e

def finiteOverlaps (one : Bool) (d e : PairOrbit c) : Bool :=
  finiteJoint one (fun a b => (!a.1 || b.2) && (!b.1 || a.2)) d e

theorem finiteOrdered_iff (I : Interpretation axes q) (i : Fin m) (one : Bool)
    (hs : (axes i).shape = if one then .singleton else .empty) (d e : PairOrbit c) :
    finiteOrdered one d e = true ↔ Joint I i CutPair.ordered d e := by
  let H := (Axis.finiteDiagram (I.checked i) hs).shape
  apply finiteJoint_iff I i one hs
  intro a b u v g j hab _ A B C D ha hb hu hv
  have h := (H.mem_pairs_iff a b g).mp hab
  simpa only [Bool.and_eq_true, CutPair.ordered, ha, hb, hu, hv] using
    and_congr (decode_included H a u h.1) (decode_included H b v h.2.1)

theorem finiteOverlaps_iff (I : Interpretation axes q) (i : Fin m) (one : Bool)
    (hs : (axes i).shape = if one then .singleton else .empty) (d e : PairOrbit c) :
    finiteOverlaps one d e = true ↔ Joint I i CutPair.overlaps d e := by
  let H := (Axis.finiteDiagram (I.checked i) hs).shape
  apply finiteJoint_iff I i one hs
  intro a b u v g j hab huv A B C D ha hb hu hv
  have h := (H.mem_pairs_iff a b g).mp hab
  have h' := (H.mem_pairs_iff u v j).mp huv
  simpa only [Bool.and_eq_true, CutPair.overlaps, ha, hb, hu, hv] using
    and_congr (decode_included H a v h.1) (decode_included H u b h'.1)

/-- The finite-axis tests are generated here. The caller supplies the joint
tests for the dense branches. -/
private def shapeCheck (shape : ProtectedChainPlan.Shape) (finite : Bool → PairOrbit c → PairOrbit c → Bool)
    (dense : PairOrbit c → PairOrbit c → Bool) : PairOrbit c → PairOrbit c → Bool :=
  match shape with
  | .empty => finite false
  | .singleton => finite true
  | .dense => dense
def JointTests.ofDense (I : Interpretation axes q)
    (ordered overlaps : Fin m → PairOrbit c → PairOrbit c → Bool)
    (hOrd : ∀ i, (axes i).shape = .dense → ∀ d e, ordered i d e = true ↔ Joint I i CutPair.ordered d e)
    (hOv : ∀ i, (axes i).shape = .dense → ∀ d e, overlaps i d e = true ↔ Joint I i CutPair.overlaps d e) :
    JointTests I where
  ordered i := shapeCheck (axes i).shape finiteOrdered (ordered i)
  overlaps i := shapeCheck (axes i).shape finiteOverlaps (overlaps i)
  ordered_iff i d e := by
    cases h : (axes i).shape with
    | empty => simpa only [h, shapeCheck] using finiteOrdered_iff I i false h d e
    | singleton => simpa only [h, shapeCheck] using finiteOrdered_iff I i true h d e
    | dense => simpa only [h, shapeCheck] using hOrd i h d e
  overlaps_iff i d e := by
    cases h : (axes i).shape with
    | empty => simpa only [h, shapeCheck] using finiteOverlaps_iff I i false h d e
    | singleton => simpa only [h, shapeCheck] using finiteOverlaps_iff I i true h d e
    | dense => simpa only [h, shapeCheck] using hOv i h d e


def cutRelation (rel : DenseCutJoint.Relation) {i : Fin m} :
    CutPair (axes := axes) (q := q) i → CutPair (axes := axes) (q := q) i → Prop :=
  match rel with
  | .ordered => CutPair.ordered
  | .overlaps => CutPair.overlaps
  | .before => fun a b => Included a.2.val b.1.val
  | .covers => fun a b => Included b.1.val a.1.val ∧ Included a.2.val b.2.val

theorem dense_check_iff (I : Interpretation axes q) (i : Fin m) (hs : (axes i).shape = .dense)
    (rel : DenseCutJoint.Relation) (d e : PairOrbit c) :
    DenseCutJoint.check (CutPairCheck.Table.fromKinds (axes i).kind) rel d e = true ↔
      Joint I i (cutRelation rel) d e := by
  let E := I.presentation i hs
  obtain ⟨sorted, paired, hT⟩ := NamedCutProjection.pairedCuts E (I.named i hs)
  have checks := DenseCutJoint.check_iff hT sorted paired rel d e
  have hrel (a b x y : Cut (axes i).labels q) :
      rel.Holds (pull E a) (pull E b) (pull E x) (pull E y) ↔
        cutRelation (axes := axes) (q := q) (i := i) rel (a, b) (x, y) := by
    cases rel <;>
      simp only [DenseCutJoint.Relation.Holds, cutRelation, CutPair.ordered, CutPair.overlaps, pull_le_iff]
  rw [checks]
  constructor
  · rintro ⟨a, b, x, y, ha, hb, hr⟩
    refine ⟨(push E a, push E b), (push E x, push E y), ?_, ?_, ?_⟩
    · rw [I.cell_dense i hs]
      simpa only [Interpretation.constants, E, pull_push] using ha
    · rw [I.cell_dense i hs]
      simpa only [Interpretation.constants, E, pull_push] using hb
    · exact (hrel _ _ _ _).mp (by simpa only [pull_push] using hr)
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩, ha, hb, hr⟩
    rw [I.cell_dense i hs] at ha hb
    exact ⟨pull E a, pull E b, pull E x, pull E y, ha, hb, (hrel _ _ _ _).mpr hr⟩

private def finiteCheck (one : Bool) (rel : DenseCutJoint.Relation)
    (d e : PairOrbit c) : Bool :=
  match rel with
  | .ordered => finiteOrdered one d e
  | .overlaps => finiteOverlaps one d e
  | .before => finiteJoint one (fun a b => !a.2 || b.1) d e
  | .covers => finiteJoint one (fun a b => (!b.1 || a.1) && (!a.2 || b.2)) d e

private theorem finiteCheck_iff (I : Interpretation axes q) (i : Fin m) (one : Bool)
    (hs : (axes i).shape = if one then .singleton else .empty) (rel : DenseCutJoint.Relation)
    (d e : PairOrbit c) :
    finiteCheck one rel d e = true ↔ Joint I i (cutRelation rel) d e := by
  let H := (Axis.finiteDiagram (I.checked i) hs).shape
  cases rel with
  | ordered => exact finiteOrdered_iff I i one hs d e
  | overlaps => exact finiteOverlaps_iff I i one hs d e
  | before =>
    simp only [finiteCheck]
    apply finiteJoint_iff I i one hs
    intro a b u v g j hab _ A B C D ha hb hu hv
    have h := (H.mem_pairs_iff a b g).mp hab
    simpa only [cutRelation, hb, hu] using decode_included H b u h.2.1
  | covers =>
    simp only [finiteCheck]
    apply finiteJoint_iff I i one hs
    intro a b u v g j hab huv A B C D ha hb hu hv
    have h := (H.mem_pairs_iff a b g).mp hab
    have h' := (H.mem_pairs_iff u v j).mp huv
    simpa only [Bool.and_eq_true, cutRelation, ha, hb, hu, hv] using
      and_congr (decode_included H u a h'.1) (decode_included H b v h.2.1)

/-- Check one relation on the cut pairs for the selected chain shape. -/
def jointCheck (axes : Fin m → Axis s r c) (i : Fin m) (rel : DenseCutJoint.Relation)
    (d e : PairOrbit c) : Bool :=
  shapeCheck (axes i).shape (fun one => finiteCheck one rel)
    (DenseCutJoint.check (CutPairCheck.Table.fromKinds (axes i).kind) rel) d e

theorem jointCheck_iff (I : Interpretation axes q) (i : Fin m) (rel : DenseCutJoint.Relation)
    (d e : PairOrbit c) : jointCheck axes i rel d e = true ↔ Joint I i (cutRelation rel) d e := by
  cases hs : (axes i).shape with
  | dense => simpa only [jointCheck, shapeCheck, hs] using dense_check_iff I i hs rel d e
  | empty => simpa only [jointCheck, shapeCheck, hs] using finiteCheck_iff I i false hs rel d e
  | singleton => simpa only [jointCheck, shapeCheck, hs] using finiteCheck_iff I i true hs rel d e

private def denseOrdered (axes : Fin m → Axis s r c) (i : Fin m) :=
  DenseCutJoint.check (CutPairCheck.Table.fromKinds (axes i).kind) .ordered

private def denseOverlaps (axes : Fin m → Axis s r c) (i : Fin m) :=
  DenseCutJoint.check (CutPairCheck.Table.fromKinds (axes i).kind) .overlaps
/-- The joint geometric tests for every marked chain shape. -/
def JointTests.checked (I : Interpretation axes q) : JointTests I :=
  JointTests.ofDense I
    (denseOrdered axes) (denseOverlaps axes)
    (fun i h d e => dense_check_iff I i h .ordered d e)
    (fun i h d e => dense_check_iff I i h .overlaps d e)

private def forcedPair (forced : Fin k → Fin k → Bool) (o d : FreeOrbit k m c) : Bool :=
  (List.finRange k).any fun a => (List.finRange k).any fun b =>
    (o.color == a || o.above a) && (d.color == b || d.below b) && forced a b

private theorem bool_imp (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

/-- Type propagation, in the order of the arguments. -/
def TypeCompatible (a b : Fin k) (aAbove aBelow bAbove bBelow : Fin k → Bool) : Prop :=
  (∀ t, b = t ∨ bAbove t = true → aAbove t = true) ∧
    (∀ t, a = t ∨ aBelow t = true → bBelow t = true)

def typeCheck (a b : Fin k) (aAbove aBelow bAbove bBelow : Fin k → Bool) : Bool :=
  (List.finRange k).all fun t =>
    (!(b == t || bAbove t) || aAbove t) && (!(a == t || aBelow t) || bBelow t)

theorem typeCheck_iff (a b : Fin k) (aAbove aBelow bAbove bBelow : Fin k → Bool) :
    typeCheck a b aAbove aBelow bAbove bBelow = true ↔
      TypeCompatible a b aAbove aBelow bAbove bBelow := by
  simp only [typeCheck, TypeCompatible, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.and_eq_true]
  simp only [bool_imp]
  simp only [Bool.or_eq_true, beq_iff_eq]
  exact forall_and



private def typeCompatible (o d : FreeOrbit k m c) : Bool :=
  typeCheck o.color d.color o.above o.below d.above d.below

private theorem typeCompatible_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {x y : Profile k axes q} {o d : FreeOrbit k m c}
    (hx : Realizes I pc x o) (hy : Realizes I pc y d) (forced : Fin k → Fin k → Prop) :
    typeCompatible o d = true ↔ (freeData forced).P x y := by
  rw [typeCompatible, typeCheck_iff]
  simp only [TypeCompatible, Data.P, Data.afterTypes, Data.beforeTypes, Included, freeData,
    hx.color, hy.color, hx.above, hy.above, hx.below, hy.below]

private theorem forcedPair_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {x y : Profile k axes q} {o d : FreeOrbit k m c}
    (hx : Realizes I pc x o) (hy : Realizes I pc y d) (forced : Fin k → Fin k → Bool) :
    forcedPair forced o d = true ↔ (freeData (fun t u => forced t u = true)).F x y := by
  simp only [forcedPair, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, Data.F, Data.afterTypes, Data.beforeTypes, freeData,
    hx.color, hy.color, hx.above, hy.below, and_assoc]

theorem cut_total {L : NamedCutPlan.Labels s c} (a b : Cut L q) :
    Included a.val b.val ∨ Included b.val a.val := by
  classical
  by_cases h : Included a.val b.val
  · exact Or.inl h
  · have hex : ∃ u, a.val u ∧ ¬ b.val u := by
      apply Classical.byContradiction
      intro hn
      apply h
      intro u hu
      exact Classical.byContradiction fun hb => hn ⟨u, hu, hb⟩
    obtain ⟨u, hu, hb⟩ := hex
    apply Or.inr
    intro v hv
    rcases treeLt_total u.val v.val with eq | lt | gt
    · exact (hb ((Subtype.ext eq : u = v).symm ▸ hv)).elim
    · exact (hb (b.property lt hv)).elim
    · exact a.property gt hu

private theorem not_below_iff {L : NamedCutPlan.Labels s c} (a b : Cut L q) :
    ¬ Below a.val b.val ↔ Included b.val a.val := by
  classical
  rw [below_iff]
  rcases cut_total a b with h | h
  · simp [h]
  · simp [h]

private theorem overlaps_iff (forced : Fin k → Fin k → Prop) (x y : Profile k axes q) :
    (∀ i, CutPair.overlaps (x.lo i, x.hi i) (y.lo i, y.hi i)) ↔
      ¬ (freeData forced).Separated x y ∧ ¬ (freeData forced).Separated y x := by
  simp only [Data.Separated, not_exists, freeData, not_below_iff, CutPair.overlaps]
  exact ⟨fun h => ⟨fun i => (h i).2, fun i => (h i).1⟩,
    fun h i => ⟨h.2 i, h.1 i⟩⟩

private theorem Q_iff (forced : Fin k → Fin k → Prop) (x y : Profile k axes q) :
    (freeData forced).Q x y ↔ (freeData forced).P x y ∧
      (∀ i, CutPair.ordered (x.lo i, x.hi i) (y.lo i, y.hi i)) ∧ treeLt x.prec y.prec := by
  have hw : (freeData forced).W x y := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  simp only [Data.Q, hw, true_and, Data.M, CutPair.ordered]
  rfl

private def upward (ordered : Fin m → PairOrbit c → PairOrbit c → Bool)
    (o d : FreeOrbit k m c) : Bool :=
  typeCompatible o d && (List.finRange m).all (fun i => ordered i (o.axisOrbit i) (d.axisOrbit i)) &&
    PrecedenceSlots.mayPrecede o.precSlot d.precSlot

private def incomparable (overlaps : Fin m → PairOrbit c → PairOrbit c → Bool)
    (forced : Fin k → Fin k → Bool) (o d : FreeOrbit k m c) : Bool :=
  !forcedPair forced o d && !forcedPair forced d o &&
    (List.finRange m).all (fun i => overlaps i (o.axisOrbit i) (d.axisOrbit i))

private theorem upward_iff {I : Interpretation axes q} (A : JointTests I) (pc : Fin c → Node)
    (sorted : PrecedenceSlots.Sorted pc) (forced : Fin k → Fin k → Prop) (o d : FreeOrbit k m c) :
    upward A.ordered o d = true ↔ ∃ x y, Realizes I pc x o ∧ Realizes I pc y d ∧ (freeData forced).Q x y := by
  simp only [upward, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, A.ordered_iff]
  have joint := joint_profiles_iff I pc sorted o d true (fun _ => CutPair.ordered)
  simp only [ite_true] at joint
  constructor
  · rintro ⟨⟨hp, hc⟩, ht⟩
    obtain ⟨x, y, hx, hy, hm, ht⟩ := joint.mp ⟨hc, ht⟩
    exact ⟨x, y, hx, hy, (Q_iff forced x y).mpr ⟨(typeCompatible_iff hx hy forced).mp hp, hm, ht⟩⟩
  · rintro ⟨x, y, hx, hy, hxy⟩
    obtain ⟨hp, hm, ht⟩ := (Q_iff forced x y).mp hxy
    obtain ⟨hc, ht⟩ := joint.mpr ⟨x, y, hx, hy, hm, ht⟩
    exact ⟨⟨(typeCompatible_iff hx hy forced).mpr hp, hc⟩, ht⟩

private theorem incomparable_iff {I : Interpretation axes q} (A : JointTests I) (pc : Fin c → Node)
    (sorted : PrecedenceSlots.Sorted pc) (forced : Fin k → Fin k → Bool) (o d : FreeOrbit k m c) :
    let B := freeData (axes := axes) (q := q) (fun t u => forced t u = true)
    incomparable A.overlaps forced o d = true ↔ ∃ x y, Realizes I pc x o ∧ Realizes I pc y d ∧
      ¬ B.F x y ∧ ¬ B.F y x ∧ ¬ B.Separated x y ∧ ¬ B.Separated y x := by
  simp only [incomparable, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    List.all_eq_true, List.mem_finRange, true_implies, A.overlaps_iff]
  have joint := joint_profiles_iff I pc sorted o d false (fun _ => CutPair.overlaps)
  simp only [Bool.false_eq_true, ite_false, and_true] at joint
  constructor
  · rintro ⟨⟨hf, hg⟩, hc⟩
    obtain ⟨x, y, hx, hy, hc⟩ := joint.mp hc
    exact ⟨x, y, hx, hy, (not_congr (forcedPair_iff hx hy forced)).mp hf,
      (not_congr (forcedPair_iff hy hx forced)).mp hg, (overlaps_iff _ x y).mp hc⟩
  · rintro ⟨x, y, hx, hy, hf, hg, hc⟩
    exact ⟨⟨(not_congr (forcedPair_iff hx hy forced)).mpr hf,
      (not_congr (forcedPair_iff hy hx forced)).mpr hg⟩,
      joint.mpr ⟨x, y, hx, hy, (overlaps_iff _ x y).mpr hc⟩⟩

private def freeTestWith (ordered overlaps : Fin m → PairOrbit c → PairOrbit c → Bool)
    (forced : Fin k → Fin k → Bool)
    (o : FreeOrbit k m c) (cl : Clause k) (d : FreeOrbit k m c) : Bool :=
  let relation := match cl with
    | .b6 _ _ => upward ordered o d
    | .b7 _ _ => upward ordered d o
    | .b8 _ _ => incomparable overlaps forced o d
    | _ => false
  let targets := match cl with
    | .b6 _ targets | .b7 _ targets | .b8 _ targets => targets
    | _ => []
  requires o.color cl && (targets.contains d.color && relation)

def freeTest {I : Interpretation axes q} (A : JointTests I) (forced : Fin k → Fin k → Bool) :
    FreeOrbit k m c → Clause k → FreeOrbit k m c → Bool :=
  freeTestWith A.ordered A.overlaps forced
private theorem witness_with_labels {I : Interpretation axes q} {pc : Fin c → Node}
    {P : Profile k axes q → Profile k axes q → Prop} {o d : FreeOrbit k m c}
    {t : Fin k} {ts : List (Fin k)} :
    (o.color = t ∧ d.color ∈ ts ∧ ∃ x y, Realizes I pc x o ∧ Realizes I pc y d ∧ P x y) ↔
      ∃ x y, Realizes I pc x o ∧ Realizes I pc y d ∧ x.color = t ∧ y.color ∈ ts ∧ P x y := by
  constructor
  · rintro ⟨ht, hd, x, y, hx, hy, h⟩
    exact ⟨x, y, hx, hy, hx.color.trans ht, hy.color.symm ▸ hd, h⟩
  · rintro ⟨x, y, hx, hy, ht, hd, h⟩
    exact ⟨hx.color.symm.trans ht, hy.color ▸ hd, x, y, hx, hy, h⟩

theorem freeTest_iff {I : Interpretation axes q} (A : JointTests I) (pc : Fin c → Node)
    (sorted : PrecedenceSlots.Sorted pc) (forced : Fin k → Fin k → Bool)
    (o d : FreeOrbit k m c) (cl : Clause k) :
    freeTest A forced o cl d = true ↔
      ∃ x y, Realizes I pc x o ∧ Realizes I pc y d ∧ Witness (fun t u => forced t u = true) x cl y := by
  have down : upward A.ordered d o = true ↔
      ∃ x y, Realizes I pc x o ∧ Realizes I pc y d ∧ (freeData (fun t u => forced t u = true)).Q y x := by
    rw [upward_iff A pc sorted (fun t u => forced t u = true)]
    exact ⟨by rintro ⟨y, x, hy, hx, h⟩; exact ⟨x, y, hx, hy, h⟩,
      by rintro ⟨x, y, hx, hy, h⟩; exact ⟨y, x, hy, hx, h⟩⟩
  have up := upward_iff A pc sorted (fun t u => forced t u = true) o d
  cases cl <;> simp only [freeTest, freeTestWith, requires, Witness, Bool.and_eq_true, Bool.false_eq_true,
    and_false, exists_false, beq_iff_eq, List.contains_iff_mem,
    up, down, incomparable_iff A pc sorted,
    witness_with_labels]

/-- Restrict candidates using the admissibility checks of a finite branch. -/
def entries (axes : Fin m → Axis s r c) (allowed : FreeOrbit k m c → Bool) :
    List (FreeOrbit k m c) :=
  (enumerate axes).filter allowed

abbrev Index (axes : Fin m → Axis s r c) (allowed : FreeOrbit k m c → Bool) :=
  Fin (entries axes allowed).length

def descriptor (axes : Fin m → Axis s r c) (allowed : FreeOrbit k m c → Bool)
    (i : Index axes allowed) : FreeOrbit k m c :=
  (entries axes allowed)[i.val]

private theorem descriptor_injective (allowed : FreeOrbit k m c → Bool)
    {a b : Index axes allowed} (h : descriptor axes allowed a = descriptor axes allowed b) : a = b :=
  Fin.ext (List.Nodup.eq_of_getElem_eq ((enumerate_nodup axes).filter allowed) a.isLt b.isLt h)

def Domain (I : Interpretation axes q) (pc : Fin c → Node)
    (allowed : FreeOrbit k m c → Bool) :=
  {x : Profile k axes q // ∃ a : Index axes allowed, Realizes I pc x (descriptor axes allowed a)}

noncomputable def index {I : Interpretation axes q} {pc : Fin c → Node}
    {allowed : FreeOrbit k m c → Bool} (x : Domain I pc allowed) : Index axes allowed :=
  Classical.choose x.property

theorem index_realizes {I : Interpretation axes q} {pc : Fin c → Node}
    {allowed : FreeOrbit k m c → Bool} (x : Domain I pc allowed) :
    Realizes I pc x.val (descriptor axes allowed (index x)) :=
  Classical.choose_spec x.property

theorem index_eq_of_realizes {I : Interpretation axes q} {pc : Fin c → Node}
    {allowed : FreeOrbit k m c → Bool} (x : Domain I pc allowed) (a : Index axes allowed)
    (h : Realizes I pc x.val (descriptor axes allowed a)) : index x = a :=
  descriptor_injective allowed (profile_unique I pc (index_realizes x) h)

/-- Only the two witness tests depend on the remaining finite branch data. -/
structure Tests (k m c : Nat) where
  testProtected : FreeOrbit k m c → Clause k → Bool
  free : FreeOrbit k m c → Clause k → FreeOrbit k m c → Bool

def Tests.ofJoint {I : Interpretation axes q} (A : JointTests I) (forced : Fin k → Fin k → Bool)
    (testProtected : FreeOrbit k m c → Clause k → Bool) : Tests k m c :=
  ⟨testProtected, freeTest A forced⟩

/-- The finite pruning tests depend only on the proposed branch data. -/
def Tests.checked (axes : Fin m → Axis s r c) (forced : Fin k → Fin k → Bool)
    (testProtected : FreeOrbit k m c → Clause k → Bool) : Tests k m c :=
  ⟨testProtected,
    freeTestWith (fun i => shapeCheck (axes i).shape finiteOrdered (denseOrdered axes i))
      (fun i => shapeCheck (axes i).shape finiteOverlaps (denseOverlaps axes i)) forced⟩

theorem Tests.ofJoint_checked {I : Interpretation axes q} (forced : Fin k → Fin k → Bool)
    (testProtected : FreeOrbit k m c → Clause k → Bool) :
    Tests.ofJoint (JointTests.checked I) forced testProtected = Tests.checked axes forced testProtected := rfl
private def tableFrom (J : Input) (orbits : List (FreeOrbit J.colors m c))
    (T : Tests J.colors m c) : OrbitPruning.Table orbits.length J.clauses.length where
  obligation a e := requires orbits[a.val].color J.clauses[e.val]
  protectedWitness a e := T.testProtected orbits[a.val] J.clauses[e.val]
  edge a e b := T.free orbits[a.val] J.clauses[e.val] orbits[b.val]

def table (J : Input) (axes : Fin m → Axis s r c) (allowed : FreeOrbit J.colors m c → Bool)
    (T : Tests J.colors m c) : OrbitPruning.Table (entries axes allowed).length J.clauses.length :=
  tableFrom J (entries axes allowed) T

/-- Generate the orbit list once for both pruning and projecting the survivors. -/
def survivors (J : Input) (axes : Fin m → Axis s r c) (allowed : FreeOrbit J.colors m c → Bool)
    (T : Tests J.colors m c) : List (FreeOrbit J.colors m c) :=
  let orbits := entries axes allowed
  (tableFrom J orbits T).greatest.map fun a => orbits[a.val]

theorem survivors_eq (J : Input) (axes : Fin m → Axis s r c) (allowed : FreeOrbit J.colors m c → Bool)
    (T : Tests J.colors m c) :
    survivors J axes allowed T = (table J axes allowed T).greatest.map (descriptor axes allowed) := rfl

/-- What the finite tests must establish before pruning can be used in the
semantic solver. For free edges it suffices to test joint realizability. -/
structure Certified (J : Input) (I : Interpretation axes q) (pc : Fin c → Node)
    (allowed : FreeOrbit J.colors m c → Bool) (forced : Fin J.colors → Fin J.colors → Prop)
    (T : Tests J.colors m c) where
  hasProtected : Profile J.colors axes q → Clause J.colors → Prop
  protected_iff : ∀ (x : Domain I pc allowed) (e : Fin J.clauses.length),
    T.testProtected (descriptor axes allowed (index x)) J.clauses[e.val] = true ↔
      hasProtected x.val J.clauses[e.val]
  free_iff : ∀ (a b : Index axes allowed) (e : Fin J.clauses.length),
    T.free (descriptor axes allowed a) J.clauses[e.val] (descriptor axes allowed b) = true ↔
      ∃ x y, Realizes I pc x (descriptor axes allowed a) ∧
        Realizes I pc y (descriptor axes allowed b) ∧ Witness forced x J.clauses[e.val] y

def Certified.ofJoint (J : Input) {I : Interpretation axes q} (A : JointTests I)
    (pc : Fin c → Node) (sorted : PrecedenceSlots.Sorted pc) (allowed : FreeOrbit J.colors m c → Bool)
    (forced : Fin J.colors → Fin J.colors → Bool)
    (testProtected : FreeOrbit J.colors m c → Clause J.colors → Bool)
    (hasProtected : Profile J.colors axes q → Clause J.colors → Prop)
    (correct : ∀ (x : Domain I pc allowed) (e : Fin J.clauses.length),
      testProtected (descriptor axes allowed (index x)) J.clauses[e.val] = true ↔
        hasProtected x.val J.clauses[e.val]) :
    Certified J I pc allowed (fun t u => forced t u = true) (Tests.ofJoint A forced testProtected) where
  hasProtected := hasProtected
  protected_iff := correct
  free_iff a b e := freeTest_iff A pc sorted forced _ _ J.clauses[e.val]

variable {J : Input} {I : Interpretation axes q} {pc : Fin c → Node}
  {allowed : FreeOrbit J.colors m c → Bool} {forced : Fin J.colors → Fin J.colors → Prop}
  {T : Tests J.colors m c}

noncomputable def quotient (C : Certified J I pc allowed forced T) (sorted : PrecedenceSlots.Sorted pc) :
    OrbitPruning.Quotient (Domain I pc allowed) (table J axes allowed T) where
  orbit := index
  witnessProtected x e := C.hasProtected x.val J.clauses[e.val]
  witnessFree x e y := Witness forced x.val J.clauses[e.val] y.val
  inhabitedOrbit a := by
    have h := List.getElem_mem (l := entries axes allowed) a.isLt
    have hm : descriptor axes allowed a ∈ enumerate axes := (List.mem_filter.mp h).1
    obtain ⟨x, hx⟩ := (mem_enumerate_iff I pc sorted _).mp hm
    let w : Domain I pc allowed := ⟨x, a, hx⟩
    exact ⟨w, index_eq_of_realizes w a hx⟩
  protectedCorrect := C.protected_iff
  edgeCorrect a e b := by
    change T.free (descriptor axes allowed a) J.clauses[e.val] (descriptor axes allowed b) = true ↔ _
    rw [C.free_iff a b e]
    constructor
    · rintro ⟨x, y, hx, hy, hw⟩
      let u : Domain I pc allowed := ⟨x, a, hx⟩
      let v : Domain I pc allowed := ⟨y, b, hy⟩
      exact ⟨u, v, index_eq_of_realizes u a hx, index_eq_of_realizes v b hy, hw⟩
    · rintro ⟨x, y, hx, hy, hw⟩
      exact ⟨x.val, y.val, hx ▸ index_realizes x, hy ▸ index_realizes y, hw⟩
  transport := by
    intro x xp e y h hw
    have hxp : Realizes I pc xp.val (descriptor axes allowed (index x)) :=
      h.symm ▸ index_realizes xp
    obtain ⟨yp, hyp, hwp⟩ := witness_transport I pc sorted forced (index_realizes x)
      hxp (index_realizes y) hw
    let z : Domain I pc allowed := ⟨yp, index y, hyp⟩
    exact ⟨z, index_eq_of_realizes z (index y) hyp, hwp⟩

/-- The computed list expands to a witness-closed domain and includes every
witness-closed subset of the branch. -/
theorem greatest_expansion (C : Certified J I pc allowed forced T) (sorted : PrecedenceSlots.Sorted pc) :
    let Q := quotient C sorted
    let A := table J axes allowed T
    Q.Closed (Q.Expand (· ∈ A.greatest)) ∧
      ∀ S, Q.Closed S → ∀ x, S x → Q.orbit x ∈ A.greatest :=
  (quotient C sorted).greatest_expansion

end FO2PO.MixedOrbitPruning
