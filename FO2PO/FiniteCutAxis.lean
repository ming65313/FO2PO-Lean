import FO2PO.NamedCutPlan

/-! Finite cut axes of the marked tree. A bit specifies whether the cut
contains the unique marked point, when that point exists. -/
namespace FO2PO.FiniteCutAxis

open ModelPrep TreeQueries TreeQueryCompiler OrbitPairs CutOrbits
open Reconstruction (Included Below)

variable {s c : Nat}

abbrev Marked (L : NamedCutPlan.Labels s c) (q : Node → Fin s) (u : Node) : Prop :=
  L.chain (q u) = true

structure Shape (L : NamedCutPlan.Labels s c) (q : Node → Fin s) (one : Bool) : Prop where
  present : one = true ↔ ∃ u, Marked L q u
  unique : ∀ u v, Marked L q u → Marked L q v → u = v

/-- On the empty chain the two endpoints coincide and use the empty code. -/
def validCut (one bit : Bool) : Bool := !bit || one

def validKind (one : Bool) (kind : CutKind) : Bool :=
  (kind == .empty) || (one && kind == .full)

structure Diagram (L : NamedCutPlan.Labels s c) (q : Node → Fin s) (one : Bool)
    (kind : Fin c → CutKind) : Prop where
  shape : Shape L q one
  kinds : ∀ j, validKind one (kind j) = true
  member : ∀ u, Marked L q u → ∀ j, L.member j (q u) = (kind j == .full)

def rootCheck (one : Bool) (kind : Fin c → CutKind) (present : Bool) : Bool :=
  (present == one) && (List.finRange c).all (fun j => validKind one (kind j))

def nodeCheck (L : NamedCutPlan.Labels s c) (kind : Fin c → CutKind) (p : Fin s)
    (pred : Bool) : Bool :=
  !L.chain p || (!pred && (List.finRange c).all (fun j => L.member j p == (kind j == .full)))

private theorem bool_eq_iff (a b : Bool) : a = b ↔ (b = true ↔ a = true) := by
  cases a <;> cases b <;> decide

private theorem bool_guard (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

theorem guards_iff {L : NamedCutPlan.Labels s c} {q : Node → Fin s}
    (one : Bool) (kind : Fin c → CutKind) {present : Bool} {pred : Node → Bool}
    (hasPoint : present = true ↔ ∃ u, Marked L q u)
    (hasPred : ∀ u, pred u = true ↔ ∃ v, Marked L q v ∧ treeLt v u) :
    (rootCheck one kind present = true ∧ ∀ u, nodeCheck L kind (q u) (pred u) = true) ↔
      Diagram L q one kind := by
  have absent (u : Node) : pred u = false ↔ ∀ v, Marked L q v → ¬ treeLt v u := by
    rw [← Bool.not_eq_true, hasPred, not_exists]
    exact forall_congr' fun _ => not_and
  simp only [rootCheck, nodeCheck, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq, bool_guard, Bool.not_eq_true', absent]
  rw [bool_eq_iff present one, hasPoint]
  constructor
  · rintro ⟨⟨hp, hk⟩, hn⟩
    refine ⟨⟨hp, ?_⟩, hk, fun u hu => (hn u hu).2⟩
    intro u v hu hv
    rcases treeLt_total u v with e | h | h
    · exact e
    · exact ((hn v hv).1 u hu h).elim
    · exact ((hn u hu).1 v hv h).elim
  · intro H
    refine ⟨⟨H.shape.present, H.kinds⟩, fun u hu => ⟨?_, H.member u hu⟩⟩
    intro v hv hl
    rw [H.shape.unique v u hv hu] at hl
    exact treeLt_irrefl u hl

abbrev Point (L : NamedCutPlan.Labels s c) (q : Node → Fin s) := {u : Node // Marked L q u}
abbrev Cut (L : NamedCutPlan.Labels s c) (q : Node → Fin s) := Point L q → Prop

def decode (L : NamedCutPlan.Labels s c) (q : Node → Fin s) (bit : Bool) : Cut L q :=
  fun _ => bit = true

variable {L : NamedCutPlan.Labels s c} {q : Node → Fin s} {one : Bool}

theorem Shape.initial (H : Shape L q one) (C : Cut L q) {u v : Point L q}
    (_lt : treeLt u.val v.val) (hv : C v) : C u :=
  Subtype.ext (H.unique u.val v.val u.property v.property) ▸ hv

/-- Every cut has one valid finite code. In particular, the all-points and
empty cuts have the same code when the axis has no points. -/
theorem Shape.exists_code (H : Shape L q one) (C : Cut L q) :
    ∃ b, validCut one b = true ∧ decode L q b = C := by
  classical
  by_cases h : ∃ x, C x
  · obtain ⟨x, hx⟩ := h
    have ho := H.present.mpr ⟨x.val, x.property⟩
    refine ⟨true, by simp [validCut, ho], funext fun y => propext ⟨?_, fun _ => rfl⟩⟩
    intro _
    exact Subtype.ext (H.unique x.val y.val x.property y.property) ▸ hx
  · exact ⟨false, rfl, funext fun y => propext ⟨by simp [decode], fun hy => (h ⟨y, hy⟩).elim⟩⟩

theorem Shape.decode_inj (H : Shape L q one) {a b : Bool}
    (ha : validCut one a = true) (hb : validCut one b = true)
    (e : decode L q a = decode L q b) : a = b := by
  have neq (h : one = true) : decode L q false ≠ decode L q true := by
    obtain ⟨u, hu⟩ := H.present.mp h
    intro he
    have h' := (congrFun he (⟨u, hu⟩ : Point L q)).symm
    simp [decode] at h'
  cases a <;> cases b
  · rfl
  · exact ((neq (by simpa [validCut] using hb)) e).elim
  · exact ((neq (by simpa [validCut] using ha)) e.symm).elim
  · rfl

theorem Diagram.named_decode {kind : Fin c → CutKind} (D : Diagram L q one kind) (j : Fin c) :
    validCut one (kind j == .full) = true ∧
      (fun u : Point L q => NamedCutPlan.inside L q j u.val) = decode L q (kind j == .full) := by
  constructor
  · have h := D.kinds j
    cases hj : kind j <;> simp_all [validCut, validKind]
  · funext u
    rw [show NamedCutPlan.inside L q j u.val ↔ L.member j (q u.val) = true by
      simp [NamedCutPlan.inside, NamedCutPlan.insideB, u.property]]
    rw [D.member _ u.property j]
    rfl

def PairGap (g : AxisOrder.GapKind) (A B : Cut L q) : Prop :=
  match g with
  | .equal => A = B
  | .adjacent => Below A B ∧ ¬ ∃ C, Below A C ∧ Below C B
  | .withInterior => ∃ C, Below A C ∧ Below C B

def validPair (one lo hi : Bool) (g : AxisOrder.GapKind) : Bool :=
  validCut one lo && validCut one hi &&
    match g with
    | .equal => lo == hi
    | .adjacent => !lo && hi
    | .withInterior => false

private theorem Shape.below_iff (H : Shape L q one) (a b : Bool)
    (hb : validCut one b = true) :
    Below (decode L q a) (decode L q b) ↔ a = false ∧ b = true := by
  cases a <;> cases b
  · simp [Below, decode]
  · constructor
    · intro _
      exact ⟨rfl, rfl⟩
    · intro _
      obtain ⟨u, hu⟩ := H.present.mp (by simpa [validCut] using hb)
      exact ⟨fun {_} h => Bool.noConfusion h, ⟨⟨u, hu⟩, rfl, fun h => Bool.noConfusion h⟩⟩
  · simp [Below, decode]
  · simp [Below, decode]

private theorem Shape.noInterior (H : Shape L q one) (A B : Cut L q) :
    ¬ ∃ C, Below A C ∧ Below C B := by
  rintro ⟨C, hAC, hCB⟩
  obtain ⟨a, _, rfl⟩ := H.exists_code A
  obtain ⟨b, hb, rfl⟩ := H.exists_code B
  obtain ⟨c, hc, rfl⟩ := H.exists_code C
  exact Bool.noConfusion (((H.below_iff a c hc).mp hAC).2.symm.trans ((H.below_iff c b hb).mp hCB).1)

theorem Shape.validPair_iff (H : Shape L q one) (a b : Bool) (g : AxisOrder.GapKind) :
    validPair one a b g = true ↔
      validCut one a = true ∧ validCut one b = true ∧ PairGap g (decode L q a) (decode L q b) := by
  simp only [validPair, Bool.and_eq_true, and_assoc]
  refine and_congr_right fun ha => and_congr_right fun hb => ?_
  cases g with
  | equal => exact beq_iff_eq.trans ⟨congrArg (decode L q), H.decode_inj ha hb⟩
  | adjacent => simp [PairGap, H.below_iff a b hb, H.noInterior]
  | withInterior => simp [PairGap, H.noInterior]

/-- The ordered pairs on the one-element or two-element cut chain. -/
def pairs (one : Bool) : List (Bool × Bool × AxisOrder.GapKind) :=
  if one then [(false, false, .equal), (false, true, .adjacent), (true, true, .equal)]
  else [(false, false, .equal)]

theorem mem_pairs_iff (one a b : Bool) (g : AxisOrder.GapKind) :
    (a, b, g) ∈ pairs one ↔ validPair one a b g = true := by
  cases one <;> cases a <;> cases b <;> cases g <;> decide

theorem Shape.mem_pairs_iff (H : Shape L q one) (a b : Bool) (g : AxisOrder.GapKind) :
    (a, b, g) ∈ pairs one ↔
      validCut one a = true ∧ validCut one b = true ∧ PairGap g (decode L q a) (decode L q b) :=
  (FiniteCutAxis.mem_pairs_iff one a b g).trans (H.validPair_iff a b g)

theorem Shape.exists_pair_code (H : Shape L q one) {A B : Cut L q} {g : AxisOrder.GapKind}
    (gap : PairGap g A B) :
    ∃ a b, (a, b, g) ∈ pairs one ∧ decode L q a = A ∧ decode L q b = B := by
  obtain ⟨a, ha, rfl⟩ := H.exists_code A
  obtain ⟨b, hb, rfl⟩ := H.exists_code B
  exact ⟨a, b, (H.mem_pairs_iff a b g).mpr ⟨ha, hb, gap⟩, rfl, rfl⟩

end FO2PO.FiniteCutAxis
