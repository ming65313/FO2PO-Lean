import FO2PO.NamedCutPlan
import FO2PO.TreeEmbedding

/-! Interpret the validated names as cuts of a presented dense axis. -/
namespace FO2PO.NamedCutProjection

open ModelPrep TreeRegisters NamedCutPlan CutOrbits CutSlots OrbitPairs
open TreeQueries (Node)
open Reconstruction (Included)

variable {s c : Nat} {L : Labels s c} {q : Node → Fin s}

/-- An order isomorphism from the standard dense axis to the marked chain. -/
structure Presentation (L : Labels s c) (q : Node → Fin s) where
  point : Node → Node
  marked : ∀ x, L.chain (q (point x)) = true
  onto : ∀ u, L.chain (q u) = true → ∃ x, point x = u
  order : ∀ x y, treeLt (point x) (point y) ↔ treeLt x y

theorem Presentation.of_dense (H : DenseMarked (fun u => L.chain (q u) = true)) :
    Nonempty (Presentation L q) := by
  obtain ⟨f, hmark, honto, horder⟩ := exists_markedDenseIso H
  exact ⟨⟨f, hmark, honto, horder⟩⟩

theorem Presentation.injective (E : Presentation L q) {x y : Node} (h : E.point x = E.point y) :
    x = y := by
  rcases treeLt_total x y with he | hl | hr
  · exact he
  · have h' := (E.order x y).mpr hl
    rw [h] at h'
    exact (treeLt_irrefl _ h').elim
  · have h' := (E.order y x).mpr hr
    rw [h] at h'
    exact (treeLt_irrefl _ h').elim

private theorem inside_marked {i : Fin c} {u : Node} (h : inside L q i u) :
    L.chain (q u) = true := (Bool.and_eq_true_iff.mp h).1

private theorem outside_marked {i : Fin c} {u : Node} (h : outside L q i u) :
    L.chain (q u) = true := (Bool.and_eq_true_iff.mp h).1

theorem outside_iff {i : Fin c} {u : Node} (h : L.chain (q u) = true) :
    outside L q i u ↔ ¬ inside L q i u := by
  simp only [outside, outsideB, inside, insideB, h, Bool.true_and, Bool.not_eq_true']
  cases L.member i (q u) <;> decide

/-- Pull back the labelled initial segments to the standard dense axis. -/
def cuts (E : Presentation L q) (init : ∀ i, Initial L q i) (i : Fin c) : TreeCut :=
  ⟨fun x => inside L q i (E.point x), fun {_ _} h hy =>
    init i _ _ (E.marked _) hy ((E.order _ _).mpr h)⟩

private theorem exists_pullback (E : Presentation L q) {P : Node → Prop}
    (marked : ∀ u, P u → L.chain (q u) = true) :
    (∃ u, P u) ↔ ∃ x, P (E.point x) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨x, rfl⟩ := E.onto u (marked u hu)
    exact ⟨x, hu⟩
  · rintro ⟨x, hx⟩
    exact ⟨E.point x, hx⟩

private theorem least_pullback (E : Presentation L q) {P : Node → Prop}
    (marked : ∀ u, P u → L.chain (q u) = true) :
    hasLeast P ↔ hasLeast (fun x => P (E.point x)) := by
  constructor
  · rintro ⟨u, hu, hmin⟩
    obtain ⟨x, rfl⟩ := E.onto u (marked u hu)
    exact ⟨x, hu, fun y hy hlt => hmin _ hy ((E.order y x).mpr hlt)⟩
  · rintro ⟨x, hx, hmin⟩
    refine ⟨E.point x, hx, ?_⟩
    intro u hu hlt
    obtain ⟨y, rfl⟩ := E.onto u (marked u hu)
    exact hmin _ hu ((E.order y x).mp hlt)

private theorem greatest_pullback (E : Presentation L q) {P : Node → Prop}
    (marked : ∀ u, P u → L.chain (q u) = true) :
    hasGreatest P ↔ hasGreatest (fun x => P (E.point x)) := by
  constructor
  · rintro ⟨u, hu, hmax⟩
    obtain ⟨x, rfl⟩ := E.onto u (marked u hu)
    exact ⟨x, hu, fun y hy hlt => hmax _ hy ((E.order x y).mpr hlt)⟩
  · rintro ⟨x, hx, hmax⟩
    refine ⟨E.point x, hx, ?_⟩
    intro u hu hlt
    obtain ⟨y, rfl⟩ := E.onto u (marked u hu)
    exact hmax _ hu ((E.order x y).mp hlt)

private theorem least_complement_iff (A : TreeCut) :
    hasLeast (fun x => ¬ A.val x) ↔ CutKind.beforePoint.matches A := by
  classical
  constructor
  · rintro ⟨x, hx, least⟩
    refine ⟨x, TreeCut.ext (fun y => ⟨?_, ?_⟩)⟩
    · intro hy
      exact (treeCutOrder_le_iff.mp ((treeCut_not_mem_iff_le_before A x).mp hx)) hy
    · intro hy
      exact Classical.byContradiction (fun hny => least y hny hy)
  · rintro ⟨x, rfl⟩
    exact ⟨x, treeLt_irrefl _, fun _ h => h⟩

private theorem greatest_initial_iff (A : TreeCut) :
    hasGreatest A.val ↔ CutKind.throughPoint.matches A := by
  constructor
  · rintro ⟨x, hx, greatest⟩
    refine ⟨x, TreeCut.ext (fun y => ⟨?_, ?_⟩)⟩
    · intro hy
      rcases treeLt_total y x with rfl | hlt | hgt
      · exact Or.inl rfl
      · exact Or.inr hlt
      · exact (greatest y hy hgt).elim
    · intro hy
      exact (treeCutOrder_le_iff.mp ((treeCut_mem_iff_through_le A x).mp hx)) hy
  · rintro ⟨x, rfl⟩
    refine ⟨x, Or.inl rfl, ?_⟩
    rintro y (rfl | h) hy
    · exact treeLt_irrefl _ hy
    · exact treeLt_irrefl _ (treeLt_trans h hy)

private theorem empty_iff (A : TreeCut) : (¬ ∃ x, A.val x) ↔ A = TreeCut.empty :=
  ⟨fun h => TreeCut.ext (fun x => ⟨fun hx => h ⟨x, hx⟩, False.elim⟩),
    by rintro rfl ⟨x, hx⟩; exact hx⟩

private theorem full_iff (A : TreeCut) : (¬ ∃ x, ¬ A.val x) ↔ A = TreeCut.full := by
  classical
  exact ⟨fun h => TreeCut.ext (fun x =>
    ⟨fun _ => trivial, fun _ => Classical.byContradiction fun hx => h ⟨x, hx⟩⟩),
    by rintro rfl ⟨x, hx⟩; exact hx trivial⟩

theorem kind_iff (E : Presentation L q) (init : ∀ i, Initial L q i)
    (i : Fin c) (k : CutKind) : KindSpec L q i k ↔ k.matches (cuts E init i) := by
  let A := cuts E init i
  have out (x : Node) : outside L q i (E.point x) ↔ ¬ A.val x := outside_iff (E.marked x)
  have hI : (∃ u, inside L q i u) ↔ ∃ x, A.val x := exists_pullback E (fun _ => inside_marked)
  have hO : (∃ u, outside L q i u) ↔ ∃ x, ¬ A.val x :=
    (exists_pullback E (fun _ => outside_marked)).trans (exists_congr out)
  have hleast : hasLeast (outside L q i) ↔ CutKind.beforePoint.matches A := by
    rw [least_pullback E (fun _ => outside_marked)]
    have eq : (fun x => outside L q i (E.point x)) = (fun x => ¬ A.val x) :=
      funext fun x => propext (out x)
    rw [eq]
    exact least_complement_iff A
  have hgreatest : hasGreatest (inside L q i) ↔ CutKind.throughPoint.matches A :=
    (greatest_pullback E (fun _ => inside_marked)).trans (greatest_initial_iff A)
  cases k with
  | empty => exact (not_congr hI).trans (empty_iff A)
  | full => exact (not_congr hO).trans (full_iff A)
  | beforePoint => exact hleast
  | throughPoint => exact hgreatest
  | irrational =>
    change ((∃ u, inside L q i u) ∧ (∃ u, outside L q i u) ∧
      ¬ hasGreatest (inside L q i) ∧ ¬ hasLeast (outside L q i)) ↔ _
    rw [hI, hO, hgreatest, hleast]
    change ((∃ x, A.val x) ∧ (∃ x, ¬ A.val x) ∧
      ¬ CutKind.throughPoint.matches A ∧ ¬ CutKind.beforePoint.matches A) ↔
      CutKind.irrational.matches A
    simp only [CutKind.matches, not_exists]
    exact and_congr_right (fun _ => and_congr_right (fun _ => and_comm))

private theorem diff_at (E : Presentation L q) (init : ∀ i, Initial L q i)
    (i j : Fin c) (x : Node) :
    diff L q i j (E.point x) ↔ (cuts E init j).val x ∧ ¬ (cuts E init i).val x :=
  diff_iff L q i j _

private theorem step_iff (E : Presentation L q) (init : ∀ i, Initial L q i) (i j : Fin c) :
    (Included (inside L q i) (inside L q j) ∧ ∃ u, diff L q i j u) ↔
      treeCutOrder.lt (cuts E init i) (cuts E init j) := by
  constructor
  · rintro ⟨inc, u, hd⟩
    have hi := ((diff_iff L q i j u).mp hd).1
    obtain ⟨x, rfl⟩ := E.onto u (inside_marked hi)
    exact ⟨fun {_} ha => inc ha, x, (diff_at E init i j x).mp hd⟩
  · rintro ⟨inc, x, ha⟩
    refine ⟨fun {u} hu => ?_, E.point x, (diff_at E init i j x).mpr ha⟩
    obtain ⟨y, rfl⟩ := E.onto u (inside_marked hu)
    exact inc hu

private theorem adjacent_iff_unique (A B : TreeCut) (h : treeCutOrder.lt A B) :
    treeCutOrder.Gap .adjacent A B ↔
      ∀ x y, B.val x ∧ ¬ A.val x → B.val y ∧ ¬ A.val y → x = y := by
  classical
  constructor
  · intro ha x y hx hy
    obtain ⟨p, rfl, rfl⟩ := treeCut_adjacent_iff.mp ha
    have eq (t : Node) (ht : (TreeCut.through p).val t ∧ ¬ (TreeCut.before p).val t) :
        t = p := ht.1.elim id (fun hl => (ht.2 hl).elim)
    exact (eq x hx).trans (eq y hy).symm
  · intro unique
    obtain ⟨inc, p, hp, hnp⟩ := h
    apply treeCut_adjacent_iff.mpr
    refine ⟨p, TreeCut.ext (fun x => ⟨?_, ?_⟩), TreeCut.ext (fun x => ⟨?_, ?_⟩)⟩
    · intro hx
      exact (treeCutOrder_le_iff.mp ((treeCut_not_mem_iff_le_before A p).mp hnp)) hx
    · intro hx
      apply Classical.byContradiction
      intro hnx
      have heq := unique x p ⟨B.2 hx hp, hnx⟩ ⟨hp, hnp⟩
      exact treeLt_irrefl _ (heq ▸ hx)
    · intro hx
      rcases treeLt_total x p with he | hl | hg
      · exact Or.inl he
      · exact Or.inr hl
      · have hnx : ¬ A.val x := fun hAx => hnp (A.2 hg hAx)
        have he := unique x p ⟨hx, hnx⟩ ⟨hp, hnp⟩
        exact Or.inl he
    · intro hx
      exact (treeCutOrder_le_iff.mp ((treeCut_mem_iff_through_le B p).mp hp)) hx

private theorem mate_iff (E : Presentation L q) (init : ∀ i, Initial L q i) (i j : Fin c)
    (h : treeCutOrder.lt (cuts E init i) (cuts E init j)) :
    (∀ u v, diff L q i j u → diff L q i j v → u = v) ↔
      treeCutOrder.Gap .adjacent (cuts E init i) (cuts E init j) := by
  rw [adjacent_iff_unique _ _ h]
  constructor
  · intro single x y hx hy
    exact E.injective (single _ _ ((diff_at E init i j x).mpr hx) ((diff_at E init i j y).mpr hy))
  · intro single u v hu hv
    obtain ⟨x, rfl⟩ := E.onto u (inside_marked ((diff_iff L q i j u).mp hu).1)
    obtain ⟨y, rfl⟩ := E.onto v (inside_marked ((diff_iff L q i j v).mp hv).1)
    exact congrArg E.point (single x y ((diff_at E init i j x).mp hu) ((diff_at E init i j y).mp hv))

private theorem sorted_of_steps {cs : Fin c → TreeCut}
    (step : ∀ i j, next i = some j → treeCutOrder.lt (cs i) (cs j)) : StrictSorted cs := by
  have go (n : Nat) : ∀ (hn : n < c) (i : Fin c), i.val < n → treeCutOrder.lt (cs i) (cs ⟨n, hn⟩) := by
    induction n with
    | zero => intro hn i hi; omega
    | succ n ih =>
      intro hn i hi
      let j : Fin c := ⟨n, by omega⟩
      let j' : Fin c := ⟨n + 1, hn⟩
      have hstep := step j j' (next_eq_some.mpr rfl)
      by_cases he : i.val = n
      · have heq : i = j := Fin.ext he
        exact heq ▸ hstep
      · exact treeCutOrder.trans (ih j.isLt i (by omega)) hstep
  intro i j hij
  exact go j.val j.isLt i hij

theorem pairedCuts (E : Presentation L q) {kind : Fin c → CutKind} (D : Diagram L q kind) :
    StrictSorted (cuts E D.initial) ∧ Paired (cuts E D.initial) ∧
      (CutPairCheck.Table.fromKinds kind).Represents (cuts E D.initial) := by
  let cs := cuts E D.initial
  have k_eq (i : Fin c) : kind i = cutKindOf (cs i) :=
    (cutKindOf_eq_iff.mpr ((kind_iff E D.initial i _).mp (D.kinds i))).symm
  have step (i j : Fin c) (hn : next i = some j) : treeCutOrder.lt (cs i) (cs j) :=
    (step_iff E D.initial i j).mp (D.step i j hn)
  have gap (i j : Fin c) (hn : next i = some j) (hi : kind i = .beforePoint) :
      treeCutOrder.Gap .adjacent (cs i) (cs j) :=
    (mate_iff E D.initial i j (step i j hn)).mp (D.mate i j hn hi)
  have sorted := sorted_of_steps step
  have pair : Paired cs := by
    constructor
    · obtain ⟨i, hi⟩ := D.shape.empty_named
      exact ⟨i, cutKindOf_eq_iff.mp ((k_eq i).symm.trans hi)⟩
    · obtain ⟨i, hi⟩ := D.shape.full_named
      exact ⟨i, cutKindOf_eq_iff.mp ((k_eq i).symm.trans hi)⟩
    · rintro p ⟨j, hpt⟩
      have hj := (k_eq j).trans ((cutKindOf_eq_iff (k := .throughPoint)).mpr ⟨p, hpt⟩)
      obtain ⟨i, hn, hi⟩ := D.shape.through_mate j hj
      obtain ⟨a, ha, hb⟩ := treeCut_adjacent_iff.mp (gap i j hn hi)
      have hpoint := treeCut_through_inj (hb.symm.trans hpt)
      exact ⟨i, ha.trans (congrArg TreeCut.before hpoint)⟩
    · rintro p ⟨i, hpb⟩
      have hi := (k_eq i).trans ((cutKindOf_eq_iff (k := .beforePoint)).mpr ⟨p, hpb⟩)
      obtain ⟨j, hn, _⟩ := D.shape.before_mate i hi
      obtain ⟨a, ha, hb⟩ := treeCut_adjacent_iff.mp (gap i j hn hi)
      have hpoint := treeCut_before_inj (ha.symm.trans hpb)
      exact ⟨j, hb.trans (congrArg TreeCut.through hpoint)⟩
  exact ⟨sorted, pair, CutPairCheck.Table.fromKinds_represents sorted pair kind k_eq⟩

/-- On a presented axis the diagram is exactly the specification of a
sorted paired tuple with the selected kinds. -/
theorem diagram_iff (E : Presentation L q) (init : ∀ i, Initial L q i) (kind : Fin c → CutKind) :
    Diagram L q kind ↔
      StrictSorted (cuts E init) ∧ Paired (cuts E init) ∧
        ∀ i, kind i = cutKindOf (cuts E init i) := by
  let cs := cuts E init
  constructor
  · intro D
    obtain ⟨hs, hp, ht⟩ := pairedCuts E D
    exact ⟨hs, hp, ht.kind_eq⟩
  · rintro ⟨hs, hp, hk⟩
    have kinds (i : Fin c) : KindSpec L q i (kind i) :=
      (kind_iff E init i _).mpr (cutKindOf_eq_iff.mp (hk i).symm)
    have tab := CutPairCheck.Table.fromKinds_represents hs hp kind hk
    have isMate (i j : Fin c) :
        treeCutOrder.Gap .adjacent (cs i) (cs j) ↔
          next i = some j ∧ kind i = .beforePoint ∧ kind j = .throughPoint := by
      rw [← tab.adjacent_iff i j]
      simp only [CutPairCheck.Table.fromKinds, decide_eq_true_eq, next_eq_some]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, init, kinds, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hp.empty_named
      exact ⟨i, (hk i).trans (cutKindOf_eq_iff.mpr hi)⟩
    · obtain ⟨i, hi⟩ := hp.full_named
      exact ⟨i, (hk i).trans (cutKindOf_eq_iff.mpr hi)⟩
    · intro i hi
      obtain ⟨p, hp1⟩ := cutKindOf_eq_iff.mp ((hk i).symm.trans hi)
      obtain ⟨j, hp2⟩ := hp.through_named p ⟨i, hp1⟩
      have hh := (isMate i j).mp (treeCut_adjacent_iff.mpr ⟨p, hp1, hp2⟩)
      exact ⟨j, hh.1, hh.2.2⟩
    · intro j hj
      obtain ⟨p, hp2⟩ := cutKindOf_eq_iff.mp ((hk j).symm.trans hj)
      obtain ⟨i, hp1⟩ := hp.before_named p ⟨j, hp2⟩
      have hh := (isMate i j).mp (treeCut_adjacent_iff.mpr ⟨p, hp1, hp2⟩)
      exact ⟨i, hh.1, hh.2.1⟩
    · intro i j hj
      have hval := next_eq_some.mp hj
      exact (step_iff E init i j).mpr (hs i j (by omega))
    · intro i j hn hi
      obtain ⟨p, hp1⟩ := cutKindOf_eq_iff.mp ((hk i).symm.trans hi)
      obtain ⟨l, hp2⟩ := hp.through_named p ⟨i, hp1⟩
      have hadj : treeCutOrder.Gap .adjacent (cs i) (cs l) :=
        treeCut_adjacent_iff.mpr ⟨p, hp1, hp2⟩
      have hjl : j = l := Option.some.inj (hn.symm.trans ((isMate i l).mp hadj).1)
      subst l
      exact (mate_iff E init i j hadj.1).mpr hadj

/-- A checked diagram together with its presentation as a dense axis. -/
structure CheckedAxis (s c : Nat) where
  labels : Labels s c
  tags : Node → Fin s
  kind : Fin c → CutKind
  diagram : Diagram labels tags kind
  presentation : Presentation labels tags

/-- Extract the presented constants from a checked nonempty dense chain. -/
noncomputable def CheckedAxis.ofDense (L : Labels s c) (q : Node → Fin s) (kind : Fin c → CutKind)
    (D : Diagram L q kind) (H : DenseMarked (fun u => L.chain (q u) = true)) : CheckedAxis s c :=
  ⟨L, q, kind, D, Classical.choice (Presentation.of_dense H)⟩

def CheckedAxis.cuts (D : CheckedAxis s c) : Fin c → TreeCut :=
  NamedCutProjection.cuts D.presentation D.diagram.initial

def axisConstants {m : Nat} (D : Fin m → CheckedAxis s c) (prec : Fin c → Node)
    (hp : PrecedenceSlots.Sorted prec) : AxisConstants m c where
  axisConsts i := (D i).cuts
  axisSorted i := (pairedCuts (D i).presentation (D i).diagram).1
  precConsts := prec
  precSorted := hp

/-- Once the marked diagrams pass, a finite scan enumerates exactly the
occupied free-profile orbits over those cuts and precedence constants. -/
theorem mem_enumerate_iff {m k : Nat} (D : Fin m → CheckedAxis s c) (prec : Fin c → Node)
    (hp : PrecedenceSlots.Sorted prec) (o : FreeOrbit k m c) :
    o ∈ CutPairCheck.enumerate (fun i => CutPairCheck.Table.fromKinds (D i).kind) ↔
      ∃ x, freeOrbitOf (axisConstants D prec hp) x = o :=
  CutPairCheck.mem_enumerate_iff _
    (fun i => (pairedCuts (D i).presentation (D i).diagram).2.2)
    (fun i => (pairedCuts (D i).presentation (D i).diagram).2.1) o

/-- The dense case of the protected-chain guards supplies all hypotheses
of the marked-axis isomorphism. -/
theorem protectedDense {I : NormalForm.Input}
    {shape : Fin I.colors → ProtectedChainPlan.Shape} {w : Node → ProtectedChainPlan.State I}
    {V : ProtectedChainPlan.Valuation I} (P : ProtectedChainPlan.ChainProjection I shape w V)
    (t : Fin I.colors) (hd : shape t = .dense) : DenseMarked (fun u => ProtectedChainPlan.marked w t u) := by
  have h := P.shape t
  rw [hd] at h
  obtain ⟨hNonempty, hEnds, hDense⟩ := h
  exact ⟨hNonempty, fun u hu => (hEnds u hu).1, fun u hu => (hEnds u hu).2, hDense⟩

end FO2PO.NamedCutProjection
