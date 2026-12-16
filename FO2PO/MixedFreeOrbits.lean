import FO2PO.ProtectedCutPlan

/-! Enumerate free-profile orbits over a mixture of finite and dense chains. -/
namespace FO2PO.MixedFreeOrbits

open ModelPrep TreeQueries CutOrbits OrbitPairs FreeOrbitProjections ProtectedCutPlan
open Reconstruction (Included Below)

variable {s r m c n k : Nat}

/-- An initial segment of the actual marked points on an axis. -/
def Cut (L : NamedCutPlan.Labels s c) (q : Node → Fin s) :=
  { C : FiniteCutAxis.Cut L q //
    ∀ ⦃u v : FiniteCutAxis.Point L q⦄, treeLt u.val v.val → C v → C u }

variable {L : NamedCutPlan.Labels s c} {q : Node → Fin s}

def pull (E : NamedCutProjection.Presentation L q) (A : Cut L q) : TreeCut :=
  ⟨fun x => A.val ⟨E.point x, E.marked x⟩,
    fun {_ _} lt h => A.property ((E.order _ _).mpr lt) h⟩

def push (E : NamedCutProjection.Presentation L q) (A : TreeCut) : Cut L q :=
  ⟨fun u => ∃ x, E.point x = u.val ∧ A.val x, by
    rintro u v lt ⟨y, hy, hAy⟩
    obtain ⟨x, hx⟩ := E.onto u.val u.property
    exact ⟨x, hx, A.property ((E.order _ _).mp (by rwa [hx, hy])) hAy⟩⟩

@[simp] theorem pull_push (E : NamedCutProjection.Presentation L q) (A : TreeCut) :
    pull E (push E A) = A := by
  apply TreeCut.ext
  intro u
  change (∃ x, E.point x = E.point u ∧ A.val x) ↔ A.val u
  exact ⟨by rintro ⟨x, hx, hA⟩; exact E.injective hx ▸ hA,
    fun h => ⟨u, rfl, h⟩⟩

@[simp] theorem push_pull (E : NamedCutProjection.Presentation L q) (A : Cut L q) :
    push E (pull E A) = A := by
  apply Subtype.ext
  funext u
  apply propext
  change (∃ x, E.point x = u.val ∧ A.val ⟨E.point x, E.marked x⟩) ↔ A.val u
  constructor
  · rintro ⟨x, hx, hA⟩
    exact (Subtype.ext hx : (⟨E.point x, E.marked x⟩ : FiniteCutAxis.Point L q) = u) ▸ hA
  · intro hA
    obtain ⟨x, hx⟩ := E.onto u.val u.property
    exact ⟨x, hx, (Subtype.ext hx : (⟨E.point x, E.marked x⟩ : FiniteCutAxis.Point L q) = u) ▸ hA⟩

theorem pull_le_iff (E : NamedCutProjection.Presentation L q) (A B : Cut L q) :
    treeCutOrder.le (pull E A) (pull E B) ↔ Included A.val B.val := by
  rw [treeCutOrder_le_iff]
  constructor
  · intro h u ha
    obtain ⟨x, hx⟩ := E.onto u.val u.property
    have he : (⟨E.point x, E.marked x⟩ : FiniteCutAxis.Point L q) = u := Subtype.ext hx
    rw [← he] at ha ⊢
    exact h (x := x) ha
  · intro h x hx
    exact h hx

def finiteCut (H : FiniteCutAxis.Shape L q one) (b : Bool) : Cut L q :=
  ⟨FiniteCutAxis.decode L q b, fun {_ _} => H.initial _⟩

/-- On finite axes the two Boolean endpoints share a numeric slot and are
distinguished by the cut kind. Interpretation always uses the axis shape. -/
def finitePair (lo hi : Bool) (g : AxisOrder.GapKind) : PairOrbit c :=
  let slot (bit : Bool) : CutSlot c :=
    ⟨⟨0, by omega⟩, if bit then .full else .empty, false, false⟩
  ⟨slot lo, slot hi, g⟩

private def finiteCell (one : Bool) (d : PairOrbit c) (A B : Cut L q) : Prop :=
  ∃ lo hi g, (lo, hi, g) ∈ FiniteCutAxis.pairs one ∧ d = finitePair lo hi g ∧
    A.val = FiniteCutAxis.decode L q lo ∧ B.val = FiniteCutAxis.decode L q hi

private def validFinitePair (one : Bool) (d : PairOrbit c) : Bool :=
  (FiniteCutAxis.pairs one).any fun (lo, hi, g) => d == finitePair lo hi g

private theorem finiteCell_occupied_iff (H : FiniteCutAxis.Shape L q one) (d : PairOrbit c) :
    validFinitePair one d = true ↔ ∃ A B : Cut L q, finiteCell one d A B := by
  simp only [validFinitePair, List.any_eq_true]
  constructor
  · rintro ⟨⟨lo, hi, g⟩, hp, hd⟩
    exact ⟨finiteCut H lo, finiteCut H hi, lo, hi, g, hp, beq_iff_eq.mp hd, rfl, rfl⟩
  · rintro ⟨A, B, lo, hi, g, hp, hd, _, _⟩
    exact ⟨(lo, hi, g), hp, beq_iff_eq.mpr hd⟩

private theorem finiteCell_included (H : FiniteCutAxis.Shape L q one)
    {d : PairOrbit c} {A B : Cut L q} (h : finiteCell one d A B) : Included A.val B.val := by
  obtain ⟨lo, hi, g, hp, _, ha, hb⟩ := h
  have gap := ((H.mem_pairs_iff lo hi g).mp hp).2.2
  rw [ha, hb]
  cases g with
  | equal => intro u h; exact congrFun gap u ▸ h
  | adjacent => exact gap.1.1
  | withInterior =>
    obtain ⟨_, h1, h2⟩ := gap
    exact h1.1.trans h2.1

private theorem finiteCell_exists (H : FiniteCutAxis.Shape L q one)
    (A B : Cut L q) (le : Included A.val B.val) : ∃ d : PairOrbit c, finiteCell one d A B := by
  obtain ⟨lo, hlo, ha⟩ := H.exists_code A.val
  obtain ⟨hi, hhi, hb⟩ := H.exists_code B.val
  have notReverse : ¬ (lo = true ∧ hi = false) := by
    rintro ⟨rfl, rfl⟩
    obtain ⟨u, hu⟩ := H.present.mp (by simpa [FiniteCutAxis.validCut] using hlo)
    have hn := le (x := ⟨u, hu⟩) (ha ▸ (show FiniteCutAxis.decode L q true ⟨u, hu⟩ from rfl))
    rw [← hb] at hn
    exact Bool.noConfusion hn
  let g := if lo = hi then AxisOrder.GapKind.equal else AxisOrder.GapKind.adjacent
  have hp : (lo, hi, g) ∈ FiniteCutAxis.pairs one := by
    rw [FiniteCutAxis.mem_pairs_iff]
    cases lo <;> cases hi <;> simp_all [g, FiniteCutAxis.validPair, FiniteCutAxis.validCut]
  exact ⟨finitePair lo hi g, lo, hi, g, hp, rfl, ha.symm, hb.symm⟩

private theorem finiteCell_unique (H : FiniteCutAxis.Shape L q one)
    {d e : PairOrbit c} {A B : Cut L q}
    (hd : finiteCell one d A B) (he : finiteCell one e A B) : d = e := by
  obtain ⟨a, b, g, hp, rfl, hA, hB⟩ := hd
  obtain ⟨x, y, j, hq, rfl, hX, hY⟩ := he
  have valid {l u : Bool} {gap : AxisOrder.GapKind} (hs : (l, u, gap) ∈ FiniteCutAxis.pairs one) :
      FiniteCutAxis.validCut one l = true ∧ FiniteCutAxis.validCut one u = true :=
    let result := (H.mem_pairs_iff l u gap).mp hs
    ⟨result.1, result.2.1⟩
  have hax := H.decode_inj (valid hp).1 (valid hq).1 (hA.symm.trans hX)
  have hby := H.decode_inj (valid hp).2 (valid hq).2 (hB.symm.trans hY)
  subst x
  subst y
  have gap_of {l u : Bool} {gap : AxisOrder.GapKind} (hs : (l, u, gap) ∈ FiniteCutAxis.pairs one) :
      gap = if l = u then .equal else .adjacent := by
    cases one <;> cases l <;> cases u <;> cases gap <;> simp_all [FiniteCutAxis.pairs]
  rw [gap_of hp, gap_of hq]

/-- The dense case uses the checked named diagram and an order presentation;
the finite cases use the checked zero- or one-point diagram. -/
structure Interpretation (axes : Fin m → Axis s r c) (q : Node → Fin s) : Prop where
  checked : ∀ i, (axes i).Holds q
  dense : ∀ i, (axes i).shape = .dense →
    DenseMarked (fun u => (axes i).labels.chain (q u) = true)

variable {axes : Fin m → Axis s r c}

theorem Interpretation.ofProjection {checks : Fin n → Constraint s r m c}
    {V : Node → Fin r → Node} (P : Projection axes checks q V)
    (dense : ∀ i, (axes i).shape = .dense →
      DenseMarked (fun u => (axes i).labels.chain (q u) = true)) : Interpretation axes q :=
  ⟨P.diagram, dense⟩

noncomputable def Interpretation.presentation (I : Interpretation axes q) (i : Fin m)
    (h : (axes i).shape = .dense) : NamedCutProjection.Presentation (axes i).labels q :=
  Classical.choice (NamedCutProjection.Presentation.of_dense (I.dense i h))

theorem Interpretation.named (I : Interpretation axes q) (i : Fin m) (h : (axes i).shape = .dense) :
    NamedCutPlan.Diagram (axes i).labels q (axes i).kind :=
  Axis.denseDiagram (I.checked i) (I.dense i h)

noncomputable def Interpretation.constants (I : Interpretation axes q) (i : Fin m)
    (h : (axes i).shape = .dense) : Fin c → TreeCut :=
  NamedCutProjection.cuts (I.presentation i h) (I.named i h).initial

def Interpretation.cell (I : Interpretation axes q) (i : Fin m)
    (d : PairOrbit c) (A B : Cut (axes i).labels q) : Prop :=
  if h : (axes i).shape = .dense then
    PairCell (I.constants i h) d (pull (I.presentation i h) A) (pull (I.presentation i h) B)
  else
    finiteCell (decide ((axes i).shape = .singleton)) d A B

private theorem Interpretation.cell_empty (I : Interpretation axes q) (i : Fin m)
    (h : (axes i).shape = .empty) (d : PairOrbit c) (A B : Cut (axes i).labels q) :
    I.cell i d A B = finiteCell false d A B := by
  simp [Interpretation.cell, h]

private theorem Interpretation.cell_singleton (I : Interpretation axes q) (i : Fin m)
    (h : (axes i).shape = .singleton) (d : PairOrbit c) (A B : Cut (axes i).labels q) :
    I.cell i d A B = finiteCell true d A B := by
  simp [Interpretation.cell, h]

theorem Interpretation.cell_dense (I : Interpretation axes q) (i : Fin m)
    (h : (axes i).shape = .dense) (d : PairOrbit c) (A B : Cut (axes i).labels q) :
    I.cell i d A B =
      PairCell (I.constants i h) d (pull (I.presentation i h) A) (pull (I.presentation i h) B) := by
  unfold Interpretation.cell
  rw [dite_eq_left h]

theorem Interpretation.finite_cell_iff (I : Interpretation axes q) (i : Fin m) (one : Bool)
    (h : (axes i).shape = if one then .singleton else .empty)
    (d : PairOrbit c) (A B : Cut (axes i).labels q) :
    I.cell i d A B ↔ ∃ lo hi g, (lo, hi, g) ∈ FiniteCutAxis.pairs one ∧
      d = finitePair lo hi g ∧ A.val = FiniteCutAxis.decode (axes i).labels q lo ∧
      B.val = FiniteCutAxis.decode (axes i).labels q hi := by
  cases one
  · rw [I.cell_empty i h]
    rfl
  · rw [I.cell_singleton i h]
    rfl

def validAxisPair (A : Axis s r c) (d : PairOrbit c) : Bool :=
  match A.shape with
  | .empty => validFinitePair false d
  | .singleton => validFinitePair true d
  | .dense => (CutPairCheck.Table.fromKinds A.kind).validPair d

private theorem Interpretation.finiteShape (I : Interpretation axes q) (i : Fin m) {one : Bool}
    (h : (axes i).shape = if one then .singleton else .empty) :
    FiniteCutAxis.Shape (axes i).labels q one :=
  (Axis.finiteDiagram (I.checked i) h).shape

theorem Interpretation.validAxisPair_iff (I : Interpretation axes q) (i : Fin m)
    (d : PairOrbit c) :
    validAxisPair (axes i) d = true ↔ ∃ A B, I.cell i d A B := by
  cases h : (axes i).shape with
  | empty =>
    simpa only [validAxisPair, h, I.cell_empty i h] using
      finiteCell_occupied_iff (I.finiteShape (one := false) i h) d
  | singleton =>
    simpa only [validAxisPair, h, I.cell_singleton i h] using
      finiteCell_occupied_iff (I.finiteShape (one := true) i h) d
  | dense =>
    let E := I.presentation i h
    obtain ⟨hs, hp, ht⟩ := NamedCutProjection.pairedCuts E (I.named i h)
    have check := CutPairCheck.Table.validPair_iff ht hs hp d
    rw [validAxisPair, h, check]
    simp only [I.cell_dense i h]
    constructor
    · rintro ⟨A, B, hAB⟩
      exact ⟨push E A, push E B, by simpa only [Interpretation.constants, E, pull_push] using hAB⟩
    · rintro ⟨A, B, hAB⟩
      exact ⟨pull E A, pull E B, hAB⟩

theorem Interpretation.cell_included (I : Interpretation axes q) (i : Fin m)
    {d : PairOrbit c} {A B : Cut (axes i).labels q} (hc : I.cell i d A B) : Included A.val B.val := by
  cases h : (axes i).shape with
  | empty =>
    rw [I.cell_empty i h] at hc
    exact finiteCell_included (I.finiteShape (one := false) i h) hc
  | singleton =>
    rw [I.cell_singleton i h] at hc
    exact finiteCell_included (I.finiteShape (one := true) i h) hc
  | dense =>
    rw [I.cell_dense i h] at hc
    exact (pull_le_iff _ _ _).mp hc.1

theorem Interpretation.cell_exists (I : Interpretation axes q) (i : Fin m)
    (A B : Cut (axes i).labels q) (hle : Included A.val B.val) : ∃ d, I.cell i d A B := by
  cases h : (axes i).shape with
  | empty => simpa only [I.cell_empty i h] using
      finiteCell_exists (c := c) (I.finiteShape (one := false) i h) A B hle
  | singleton => simpa only [I.cell_singleton i h] using
      finiteCell_exists (c := c) (I.finiteShape (one := true) i h) A B hle
  | dense =>
    let E := I.presentation i h
    exact ⟨pairOrbitOf (I.constants i h) (pull E A) (pull E B),
      by simpa only [I.cell_dense i h] using
        (show PairCell (I.constants i h) _ (pull E A) (pull E B) from ⟨(pull_le_iff E A B).mpr hle, rfl⟩)⟩

theorem Interpretation.cell_unique (I : Interpretation axes q) (i : Fin m)
    {d e : PairOrbit c} {A B : Cut (axes i).labels q} (hd : I.cell i d A B)
    (he : I.cell i e A B) : d = e := by
  cases h : (axes i).shape with
  | empty =>
    simp only [I.cell_empty i h] at hd he
    exact finiteCell_unique (I.finiteShape (one := false) i h) hd he
  | singleton =>
    simp only [I.cell_singleton i h] at hd he
    exact finiteCell_unique (I.finiteShape (one := true) i h) hd he
  | dense =>
    simp only [I.cell_dense i h] at hd he
    exact hd.2.symm.trans he.2

private theorem finitePair_same_slots {a b x y : Bool} {g j : AxisOrder.GapKind}
    (h : (finitePair a b g : PairOrbit c) = finitePair x y j) : a = x ∧ b = y := by
  have h1 := congrArg (fun p : PairOrbit c => p.loSlot.kind) h
  have h2 := congrArg (fun p : PairOrbit c => p.hiSlot.kind) h
  constructor
  · cases a <;> cases x <;> simp_all [finitePair]
  · cases b <;> cases y <;> simp_all [finitePair]

private theorem finiteCell_same_cuts {d : PairOrbit c} {A B A' B' : Cut L q}
    (h : finiteCell one d A B) (h' : finiteCell one d A' B') : A = A' ∧ B = B' := by
  obtain ⟨a, b, g, _, he, ha, hb⟩ := h
  obtain ⟨x, y, j, _, he', hx, hy⟩ := h'
  obtain ⟨rfl, rfl⟩ := finitePair_same_slots (he.symm.trans he')
  exact ⟨Subtype.ext (ha.trans hx.symm), Subtype.ext (hb.trans hy.symm)⟩

/-- An order automorphism of the cuts of a marked chain. -/
structure CutAuto (L : NamedCutPlan.Labels s c) (q : Node → Fin s) where
  toFun : Cut L q → Cut L q
  invFun : Cut L q → Cut L q
  left_inv : ∀ A, invFun (toFun A) = A
  right_inv : ∀ A, toFun (invFun A) = A
  included : ∀ A B, Included (toFun A).val (toFun B).val ↔ Included A.val B.val

private def CutAuto.id : CutAuto L q :=
  ⟨fun A => A, fun A => A, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

private theorem symm_actCut (φ : OrderAuto) (A : TreeCut) :
    φ.symm.actCut (φ.actCut A) = A := by
  apply TreeCut.ext
  intro p
  change A.val (φ.invFun (φ.toFun p)) ↔ A.val p
  rw [φ.left_inv]

private theorem actCut_symm (φ : OrderAuto) (A : TreeCut) :
    φ.actCut (φ.symm.actCut A) = A := by
  apply TreeCut.ext
  intro p
  change A.val (φ.toFun (φ.invFun p)) ↔ A.val p
  rw [φ.right_inv]

private def CutAuto.ofDense (E : NamedCutProjection.Presentation L q) (φ : OrderAuto) :
    CutAuto L q where
  toFun A := push E (φ.actCut (pull E A))
  invFun A := push E (φ.symm.actCut (pull E A))
  left_inv A := by simp only [pull_push, symm_actCut, push_pull]
  right_inv A := by simp only [pull_push, actCut_symm, push_pull]
  included A B := by
    rw [← pull_le_iff E (push E _) (push E _), pull_push, pull_push, treeCutOrder_le_iff,
      φ.actCut_included, ← treeCutOrder_le_iff, pull_le_iff]

/-- Interpret a name directly on the marked chain. -/
def Interpretation.namedCut (I : Interpretation axes q) (i : Fin m) (j : Fin c) : Cut (axes i).labels q := by
  refine ⟨fun u => NamedCutPlan.inside (axes i).labels q j u.val, ?_⟩
  intro u v lt hv
  cases h : (axes i).shape with
  | empty =>
    exact (I.finiteShape (one := false) i h).initial
      (fun u => NamedCutPlan.inside (axes i).labels q j u.val) lt hv
  | singleton =>
    exact (I.finiteShape (one := true) i h).initial
      (fun u => NamedCutPlan.inside (axes i).labels q j u.val) lt hv
  | dense => exact (I.named i h).initial j u.val v.val u.property hv lt

private theorem densePair_invariant (pc : Fin c → Node) (hp : PrecedenceSlots.Sorted pc)
    {cs : Fin c → TreeCut} (hs : StrictSorted cs) (φ : OrderAuto)
    (hfixed : ∀ j, φ.actCut (cs j) = cs j) {A B : TreeCut} (hle : treeCutOrder.le A B) :
    pairOrbitOf cs (φ.actCut A) (φ.actCut B) = pairOrbitOf cs A B := by
  let K : AxisConstants 1 c := ⟨fun _ => cs, fun _ => hs, pc, hp⟩
  let F : MultiAuto 1 := ⟨fun _ => φ, OrderAuto.id⟩
  let x : FreeProfile 1 1 := ⟨0, fun _ => false, fun _ => false, fun _ => A,
    fun _ => B, fun _ => hle, []⟩
  have h : F.Fixes K := ⟨fun _ => hfixed, fun _ => rfl⟩
  exact congrArg (fun o : FreeOrbit 1 1 c => o.axisOrbit 0) (freeOrbit_act_of_fixes h x)

/-- Two pairs with a common descriptor are related by an order automorphism
fixing all named cuts. Finite coordinates use the identity automorphism. -/
private theorem Interpretation.cell_transport_preserving (I : Interpretation axes q) (i : Fin m)
    (pc : Fin c → Node) (sortedPc : PrecedenceSlots.Sorted pc)
    {d : PairOrbit c} {A B A' B' : Cut (axes i).labels q}
    (h : I.cell i d A B) (h' : I.cell i d A' B') :
    ∃ φ : CutAuto (axes i).labels q,
      (∀ j, φ.toFun (I.namedCut i j) = I.namedCut i j) ∧
        φ.toFun A = A' ∧ φ.toFun B = B' ∧
        ∀ e C D, I.cell i e C D → I.cell i e (φ.toFun C) (φ.toFun D) := by
  cases hs : (axes i).shape with
  | empty =>
    simp only [I.cell_empty i hs] at h h'
    obtain ⟨rfl, rfl⟩ := finiteCell_same_cuts h h'
    exact ⟨CutAuto.id, fun _ => rfl, rfl, rfl, fun _ _ _ h => h⟩
  | singleton =>
    simp only [I.cell_singleton i hs] at h h'
    obtain ⟨rfl, rfl⟩ := finiteCell_same_cuts h h'
    exact ⟨CutAuto.id, fun _ => rfl, rfl, rfl, fun _ _ _ h => h⟩
  | dense =>
    simp only [I.cell_dense i hs] at h h'
    let E := I.presentation i hs
    obtain ⟨sorted, _, _⟩ := NamedCutProjection.pairedCuts E (I.named i hs)
    obtain ⟨φ, hfixed, hlo, hhi⟩ :=
      exists_aut_of_samePairOrbit sorted h.1 h'.1 (h.2.trans h'.2.symm)
    refine ⟨CutAuto.ofDense E φ, ?_, ?_, ?_, ?_⟩
    · intro j
      have he : pull E (I.namedCut i j) = I.constants i hs j := rfl
      change push E (φ.actCut (pull E (I.namedCut i j))) = _
      have hf : φ.actCut (I.constants i hs j) = I.constants i hs j := hfixed j
      rw [he, hf, ← he, push_pull]
    · change push E (φ.actCut (pull E A)) = _
      rw [hlo, push_pull]
    · change push E (φ.actCut (pull E B)) = _
      rw [hhi, push_pull]
    · intro e C D hc
      rw [I.cell_dense i hs] at hc ⊢
      change PairCell (I.constants i hs) e (pull E (push E (φ.actCut (pull E C))))
        (pull E (push E (φ.actCut (pull E D))))
      rw [pull_push, pull_push]
      refine ⟨treeCutOrder_le_iff.mpr ((φ.actCut_included _ _).mpr (treeCutOrder_le_iff.mp hc.1)), ?_⟩
      exact (densePair_invariant pc sortedPc sorted φ hfixed hc.1).trans hc.2

/-- The cut coordinates of a free profile are initial segments of the marked
chain at that coordinate, even when different axes have different shapes. -/
structure Profile (k : Nat) (axes : Fin m → Axis s r c) (q : Node → Fin s) where
  color : Fin k
  above : Fin k → Bool
  below : Fin k → Bool
  lo : (i : Fin m) → Cut (axes i).labels q
  hi : (i : Fin m) → Cut (axes i).labels q
  ordered : ∀ i, Included (lo i).val (hi i).val
  prec : Node

structure Realizes (I : Interpretation axes q) (pc : Fin c → Node)
    (x : Profile k axes q) (o : FreeOrbit k m c) : Prop where
  color : x.color = o.color
  above : x.above = o.above
  below : x.below = o.below
  cells : ∀ i, I.cell i (o.axisOrbit i) (x.lo i) (x.hi i)
  prec : precSlotOf pc x.prec = o.precSlot

private theorem precedence_transport (pc : Fin c → Node) (sorted : PrecedenceSlots.Sorted pc)
    {p p' : Node} (same : precSlotOf pc p = precSlotOf pc p') :
    ∃ φ : OrderAuto, (∀ j, φ.toFun (pc j) = pc j) ∧ φ.toFun p = p' := by
  let K : AxisConstants 0 c := ⟨Fin.elim0, (fun i => Fin.elim0 i), pc, sorted⟩
  let free (u : Node) : FreeProfile 1 0 :=
    ⟨0, fun _ => false, fun _ => false, Fin.elim0, Fin.elim0, (fun i => Fin.elim0 i), u⟩
  have he : freeOrbitOf K (free p) = freeOrbitOf K (free p') := by
    unfold freeOrbitOf
    change (⟨0, (fun _ => false), (fun _ => false), _, precSlotOf pc p⟩ : FreeOrbit 1 0 c) =
      ⟨0, (fun _ => false), (fun _ => false), _, precSlotOf pc p'⟩
    rw [same]
  obtain ⟨Φ, hf, hm⟩ := exists_multiAuto_of_sameOrbit K he
  exact ⟨Φ.precAuto, hf.2, congrArg FreeProfile.prec hm⟩

private theorem precedence_invariant (pc : Fin c → Node) (sorted : PrecedenceSlots.Sorted pc)
    (φ : OrderAuto) (hf : ∀ j, φ.toFun (pc j) = pc j) (p : Node) :
    precSlotOf pc (φ.toFun p) = precSlotOf pc p := by
  let K : AxisConstants 0 c := ⟨Fin.elim0, (fun i => Fin.elim0 i), pc, sorted⟩
  let Φ : MultiAuto 0 := ⟨Fin.elim0, φ⟩
  let x : FreeProfile 1 0 := ⟨0, fun _ => false, fun _ => false,
    Fin.elim0, Fin.elim0, (fun i => Fin.elim0 i), p⟩
  have h : Φ.Fixes K := ⟨fun i => Fin.elim0 i, hf⟩
  exact congrArg FreeOrbit.precSlot (freeOrbit_act_of_fixes h x)

/-- Simultaneous automorphisms of the cut and precedence coordinates that
fix all names and preserve the orbit of every free profile. -/
structure OrbitAuto (I : Interpretation axes q) (pc : Fin c → Node) where
  cut : (i : Fin m) → CutAuto (axes i).labels q
  prec : OrderAuto
  fixesCuts : ∀ i j, (cut i).toFun (I.namedCut i j) = I.namedCut i j
  fixesPrec : ∀ j, prec.toFun (pc j) = pc j
  cell : ∀ i d A B, I.cell i d A B → I.cell i d ((cut i).toFun A) ((cut i).toFun B)
  precSlot : ∀ p, precSlotOf pc (prec.toFun p) = precSlotOf pc p

def OrbitAuto.act {I : Interpretation axes q} {pc : Fin c → Node}
    (Φ : OrbitAuto I pc) (x : Profile k axes q) : Profile k axes q where
  color := x.color
  above := x.above
  below := x.below
  lo i := (Φ.cut i).toFun (x.lo i)
  hi i := (Φ.cut i).toFun (x.hi i)
  ordered i := ((Φ.cut i).included _ _).mpr (x.ordered i)
  prec := Φ.prec.toFun x.prec

theorem OrbitAuto.realizes {I : Interpretation axes q} {pc : Fin c → Node}
    (Φ : OrbitAuto I pc) {x : Profile k axes q} {o : FreeOrbit k m c}
    (h : Realizes I pc x o) : Realizes I pc (Φ.act x) o :=
  ⟨h.color, h.above, h.below, fun i => Φ.cell i _ _ _ (h.cells i),
    (Φ.precSlot x.prec).trans h.prec⟩

theorem exists_orbitAuto (I : Interpretation axes q) (pc : Fin c → Node)
    (sorted : PrecedenceSlots.Sorted pc) {x y : Profile k axes q} {o : FreeOrbit k m c}
    (hx : Realizes I pc x o) (hy : Realizes I pc y o) :
    ∃ Φ : OrbitAuto I pc, Φ.act x = y := by
  classical
  have axis (i : Fin m) := I.cell_transport_preserving i pc sorted (hx.cells i) (hy.cells i)
  obtain ⟨φ, hf, hp⟩ := precedence_transport pc sorted (hx.prec.trans hy.prec.symm)
  let Φ : OrbitAuto I pc :=
    ⟨fun i => Classical.choose (axis i), φ, fun i => (Classical.choose_spec (axis i)).1,
      hf, fun i => (Classical.choose_spec (axis i)).2.2.2, precedence_invariant pc sorted φ hf⟩
  refine ⟨Φ, ?_⟩
  have hcolor : (Φ.act x).color = y.color := hx.color.trans hy.color.symm
  have habove : (Φ.act x).above = y.above := hx.above.trans hy.above.symm
  have hbelow : (Φ.act x).below = y.below := hx.below.trans hy.below.symm
  have hlo : (Φ.act x).lo = y.lo := funext fun i => (Classical.choose_spec (axis i)).2.1
  have hhi : (Φ.act x).hi = y.hi := funext fun i => (Classical.choose_spec (axis i)).2.2.1
  have hprec : (Φ.act x).prec = y.prec := hp
  generalize he : Φ.act x = z at hcolor habove hbelow hlo hhi hprec ⊢
  cases z
  cases y
  cases hcolor
  cases habove
  cases hbelow
  cases hlo
  cases hhi
  cases hprec
  rfl

/-- Profiles realizing one descriptor can be transported coordinatewise
while fixing all the cut and precedence constants. -/
theorem orbit_transport (I : Interpretation axes q) (pc : Fin c → Node)
    (sorted : PrecedenceSlots.Sorted pc) {x y : Profile k axes q} {o : FreeOrbit k m c}
    (hx : Realizes I pc x o) (hy : Realizes I pc y o) :
    ∃ (F : (i : Fin m) → CutAuto (axes i).labels q) (φ : OrderAuto),
      (∀ i j, (F i).toFun (I.namedCut i j) = I.namedCut i j) ∧
      (∀ i, (F i).toFun (x.lo i) = y.lo i ∧ (F i).toFun (x.hi i) = y.hi i) ∧
      (∀ j, φ.toFun (pc j) = pc j) ∧ φ.toFun x.prec = y.prec := by
  obtain ⟨Φ, he⟩ := exists_orbitAuto I pc sorted hx hy
  exact ⟨Φ.cut, Φ.prec, Φ.fixesCuts,
    fun i => ⟨congrArg (fun z => z.lo i) he, congrArg (fun z => z.hi i) he⟩,
    Φ.fixesPrec, congrArg Profile.prec he⟩

def validOrbit (axes : Fin m → Axis s r c) (o : FreeOrbit k m c) : Bool :=
  (List.finRange m).all (fun i => validAxisPair (axes i) (o.axisOrbit i))

def enumerate (axes : Fin m → Axis s r c) : List (FreeOrbit k m c) :=
  FreeOrbitEnumeration.enumerate (validOrbit axes)

theorem enumerate_nodup (axes : Fin m → Axis s r c) :
    (enumerate (k := k) axes).Nodup :=
  FreeOrbitEnumeration.enumerate_nodup _

theorem enumerate_length_le (axes : Fin m → Axis s r c) :
    (enumerate (k := k) axes).length ≤ (FreeOrbitEnumeration.candidates k m c).length :=
  FreeOrbitEnumeration.enumerate_length_le _

/-- An enumerated descriptor has a representative over the same actual
marked chains, and every descriptor with a representative is listed. -/
theorem mem_enumerate_iff (I : Interpretation axes q) (pc : Fin c → Node)
    (sorted : PrecedenceSlots.Sorted pc) (o : FreeOrbit k m c) :
    o ∈ enumerate axes ↔ ∃ x, Realizes I pc x o := by
  classical
  simp only [enumerate, FreeOrbitEnumeration.mem_enumerate, validOrbit, List.all_eq_true,
    List.mem_finRange, true_implies, I.validAxisPair_iff]
  constructor
  · intro h
    let A (i : Fin m) := Classical.choose (h i)
    let B (i : Fin m) := Classical.choose (Classical.choose_spec (h i))
    have cells (i : Fin m) : I.cell i (o.axisOrbit i) (A i) (B i) :=
      Classical.choose_spec (Classical.choose_spec (h i))
    let p := PrecedenceSlots.cellPoint pc sorted o.precSlot
    exact ⟨⟨o.color, o.above, o.below, A, B, fun i => I.cell_included i (cells i), p.val⟩,
      rfl, rfl, rfl, cells, (PrecedenceSlots.cell_iff pc sorted o.precSlot p.val).mpr p.property⟩
  · rintro ⟨x, h⟩ i
    exact ⟨x.lo i, x.hi i, h.cells i⟩

theorem profile_covered (I : Interpretation axes q) (pc : Fin c → Node)
    (sorted : PrecedenceSlots.Sorted pc) (x : Profile k axes q) :
    ∃ o ∈ enumerate axes, Realizes I pc x o := by
  classical
  let axis (i : Fin m) := Classical.choose (I.cell_exists i (x.lo i) (x.hi i) (x.ordered i))
  let o : FreeOrbit k m c := ⟨x.color, x.above, x.below, axis, precSlotOf pc x.prec⟩
  have h : Realizes I pc x o :=
    ⟨rfl, rfl, rfl, fun i => Classical.choose_spec (I.cell_exists i (x.lo i) (x.hi i) (x.ordered i)), rfl⟩
  exact ⟨o, (mem_enumerate_iff I pc sorted o).mpr ⟨x, h⟩, h⟩

/-- Each actual free profile determines a unique enumerated descriptor. -/
theorem profile_unique (I : Interpretation axes q) (pc : Fin c → Node)
    {x : Profile k axes q} {o p : FreeOrbit k m c}
    (h : Realizes I pc x o) (h' : Realizes I pc x p) : o = p := by
  have hc := h.color.symm.trans h'.color
  have ha := h.above.symm.trans h'.above
  have hb := h.below.symm.trans h'.below
  have ht := h.prec.symm.trans h'.prec
  have hd : o.axisOrbit = p.axisOrbit := funext fun i => I.cell_unique i (h.cells i) (h'.cells i)
  cases o
  cases p
  cases hc
  cases ha
  cases hb
  cases hd
  cases ht
  rfl

theorem exists_unique_profile_orbit (I : Interpretation axes q) (pc : Fin c → Node)
    (sorted : PrecedenceSlots.Sorted pc) (x : Profile k axes q) :
    ∃ o, o ∈ enumerate axes ∧ Realizes I pc x o ∧ ∀ p, Realizes I pc x p → p = o := by
  obtain ⟨o, hm, h⟩ := profile_covered I pc sorted x
  exact ⟨o, hm, h, fun _ hp => profile_unique I pc hp h⟩

end FO2PO.MixedFreeOrbits
