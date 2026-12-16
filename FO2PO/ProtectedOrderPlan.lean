import FO2PO.ProtectedTargetPlan

/-! Query plans for the order and density of marked protected chains. -/
namespace FO2PO.ProtectedOrderPlan

open ModelPrep TreeQueries TreeRegisters TreeQueryCompiler QueryAllocation
open ProtectedCutPlan ProtectedCutQueries OrbitPairs
open ProtectedTargetPlan (Layout ProfileOrderChecks code)
open MixedProtectedWitnesses (Point)

variable {s r m c n : Nat}

abbrev AxisSlots (m : Nat) := 6 + 4 * m
abbrev Slots (m : Nat) := m * AxisSlots m
abbrev State (s m : Nat) := Fin (States s (Slots m))
abbrev Values (r m : Nat) := Node → Fin (Registers r (Slots m)) → Node

private def axisIndex (i : Fin m) (j : Fin (AxisSlots m)) : Fin (Slots m) :=
  ⟨i.val * AxisSlots m + j.val, by
    change i.val * AxisSlots m + j.val < m * AxisSlots m
    have h := Nat.mul_le_mul_right (AxisSlots m) i.isLt
    rw [Nat.succ_mul] at h
    have := j.isLt
    omega⟩

def index (i : Fin m) (j : Fin 6) : Fin (Slots m) :=
  axisIndex i (j.castAdd (4 * m))

private def cutSlot (j : Fin m) (hi closed : Bool) : Fin (4 * m) :=
  ⟨4 * j.val + 2 * hi.toNat + closed.toNat, by
    have := j.isLt
    cases hi <;> cases closed <;> simp <;> omega⟩

def cutIndex (i j : Fin m) (hi closed : Bool) : Fin (Slots m) :=
  axisIndex i ((cutSlot j hi closed).natAdd 6)

private def presenceScope (j : Fin 6) : Scope :=
  if j = 0 then .whole else if j = 1 then .side .before else .side .after

/-- Read chain presence, predecessors, successors, rank order, attained
suffix minima and precedence order, in that order. -/
private def basicRequest (L : Layout s r m c n) (A : Axis s r c) (j : Fin 6) :
    Request s r (Slots m) :=
  if j.val < 3 then
    ⟨presenceScope j, false, fun _ _ => true, none, fun p _ => A.labels.chain p⟩
  else
    let rank := if j = 5 then L.precedence else A.rank
    ⟨(if j = 4 then .side .after else .side .before), j == 4, fun _ _ => true,
      some (rank, rank), fun p _ => A.labels.chain p⟩

/-- For each coordinate, both earlier endpoint kinds are checked. Equality
violates monotonicity exactly for an earlier closed and later open code. -/
private def cutRequest (L : Layout s r m c n) (A : Axis s r c)
    (j : Fin m) (hi closed : Bool) : Request s r (Slots m) :=
  ⟨.side .before, false, (fun p _ => closed && !L.closed j hi p),
    some (L.boundary j hi, L.boundary j hi), fun p _ => A.labels.chain p && (L.closed j hi p == closed)⟩

private def axisRequest (L : Layout s r m c n) (A : Axis s r c)
    (p : Fin (AxisSlots m)) : Request s r (Slots m) :=
  Fin.addCases (basicRequest L A) (fun j : Fin (4 * m) =>
    cutRequest L A ⟨j.val / 4, by have := j.isLt; omega⟩
      (decide (2 ≤ j.val % 4)) (decide (j.val % 2 = 1))) p

def requests (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (p : Fin (Slots m)) : Request s r (Slots m) :=
  have pos : 0 < AxisSlots m := by unfold AxisSlots; omega
  let i : Fin m := ⟨p.val / AxisSlots m, Nat.div_lt_of_lt_mul (Nat.mul_comm m _ ▸ p.isLt)⟩
  axisRequest L (axes i) ⟨p.val % AxisSlots m, Nat.mod_lt _ pos⟩

theorem requests_readEarlier (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (p : Fin (Slots m)) : ReadsEarlier (requests L axes p) p := by
  have independent (A : Axis s r c) (j : Fin (AxisSlots m)) : ReadsEarlier (axisRequest L A j) p := by
    induction j using Fin.addCases with
    | left j =>
      simp only [axisRequest, Fin.addCases_left, basicRequest]
      split <;> exact fun _ _ _ _ => ⟨rfl, rfl⟩
    | right j =>
      simp only [axisRequest, Fin.addCases_right, cutRequest]
      exact fun _ _ _ _ => ⟨rfl, rfl⟩
  unfold requests
  apply independent

private theorem requests_axisIndex (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (i : Fin m) (j : Fin (AxisSlots m)) :
    requests L axes (axisIndex i j) = axisRequest L (axes i) j := by
  unfold requests
  have pos : 0 < AxisSlots m := by unfold AxisSlots; omega
  have hd : (axisIndex i j).val / AxisSlots m = i.val := by
    change (i.val * AxisSlots m + j.val) / AxisSlots m = i.val
    rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hm : (axisIndex i j).val % AxisSlots m = j.val := by
    change (i.val * AxisSlots m + j.val) % AxisSlots m = j.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [hd, hm]

private theorem requests_index (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (i : Fin m) (j : Fin 6) :
    requests L axes (index i j) = basicRequest L (axes i) j := by
  simp [index, requests_axisIndex, axisRequest]

private theorem requests_cutIndex (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (i j : Fin m) (hi closed : Bool) :
    requests L axes (cutIndex i j hi closed) = cutRequest L (axes i) j hi closed := by
  simp only [cutIndex, requests_axisIndex, axisRequest, Fin.addCases_right]
  have hidx : (⟨(cutSlot j hi closed).val / 4, by
      have h := (cutSlot j hi closed).isLt; change (cutSlot j hi closed).val < 4 * m at h; omega⟩ : Fin m) = j := Fin.ext (by
        cases hi <;> cases closed <;> simp [cutSlot] <;> omega)
  have hhi : decide (2 ≤ (cutSlot j hi closed).val % 4) = hi := by
    cases hi <;> cases closed <;> simp [cutSlot] <;> omega
  have hcl : decide ((cutSlot j hi closed).val % 2 = 1) = closed := by
    have hval : (cutSlot j hi closed).val = 2 * (2 * j.val + hi.toNat) + closed.toNat := by
      change 4 * j.val + 2 * hi.toNat + closed.toNat = _
      omega
    rw [hval, Nat.mul_add_mod]
    cases closed <;> decide
  rw [hidx, hhi, hcl]

def queries (L : Layout s r m c n) (axes : Fin m → Axis s r c) :=
  QueryAllocation.table (requests L axes)

private def dense (A : Axis s r c) : Bool := A.shape == .dense

def guards (axes : Fin m → Axis s r c) : Guards s (Slots m) where
  root _ bits := (List.finRange m).all fun i =>
    !(dense (axes i)) || (bits (index i 0)).answer
  node p bits := (List.finRange m).all fun i =>
    !(axes i).labels.chain p ||
      (!(bits (index i 3)).answer && !(bits (index i 5)).answer &&
        (!(dense (axes i)) ||
          ((bits (index i 1)).answer && (bits (index i 2)).answer && !(bits (index i 4)).resultHit)) &&
        ((List.finRange m).all fun j => [false, true].all fun hi => [false, true].all fun closed =>
          !(bits (cutIndex i j hi closed)).answer))

structure Verified (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (q : Node → State s m) (V : Values r m) : Prop where
  exact : TreeExtrema.Exact (TreeQueryCompiler.layout (queries L axes)) V
  localRun : ∀ i, LocalRun (queries L axes i) q V ∧ Breaks (queries L axes i) q

structure Projection (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (q : Node → Fin s) (V : Node → Fin r → Node) : Prop where
  ordering : ProfileOrderChecks L axes q V
  density : ∀ i, (axes i).shape = .dense → DenseMarked (fun u => (axes i).labels.chain (q u) = true)


section Semantics

variable {L : Layout s r m c n} {axes : Fin m → Axis s r c}
  {q : Node → State s m} {V : Values r m}

private def marked (q : Node → State s m) (i : Fin m) (u : Node) : Prop :=
  (axes i).labels.chain (baseStates q u) = true

private def bit (q : Node → State s m) (j : Fin (Slots m)) (u : Node) : Bool :=
  answer (q u) j

private def hit (q : Node → State s m) (i : Fin m) (u : Node) : Bool :=
  (annotation (q u) (index i 4)).resultHit

private theorem presence (H : Verified L axes q V) (i : Fin m) (j : Fin 6)
    (small : j.val < 3) (u : Node) :
    bit q (index i j) u = true ↔
      ∃ w, marked (axes := axes) q i w ∧ (presenceScope j).contains u w := by
  let mark := fun p : State s m => (axes i).labels.chain (source p)
  have atQuery : queries L axes (index i j) =
      existence (presenceScope j) mark (storage (index i j)) := by
    simp only [queries, QueryAllocation.table, requests_index]
    unfold basicRequest
    simp only [small, ite_true]
    rfl
  have h := existence_answer_iff (presenceScope j) mark (storage (index i j))
    (index i j) atQuery (H.localRun _).1 (H.localRun _).2 H.exact u
  simpa only [queries, QueryAllocation.table, query_answer_eq, bit, marked, baseStates, mark] using h

private theorem order_flag (H : Verified L axes q V) (i : Fin m) (j : Fin 6)
    (slot : j = 3 ∨ j = 5) (u : Node) :
    let reg := if j = 5 then L.precedence else (axes i).rank
    bit q (index i j) u = false ↔ ∀ w, marked (axes := axes) q i w → treeLt w u →
      treeLt (baseValues V w reg) (baseValues V u reg) := by
  let mark := fun p : State s m => (axes i).labels.chain (source p)
  let rr := if j = 5 then L.precedence else (axes i).rank
  have atQuery : queries L axes (index i j) =
      rankViolation (original (Slots m) rr) mark (storage (index i j)) := by
    simp only [queries, QueryAllocation.table, requests_index]
    rcases slot with rfl | rfl <;> rfl
  have h := rankViolation_false_iff (original (Slots m) rr) mark (storage (index i j))
    (index i j) atQuery (H.localRun _).1 (H.localRun _).2 H.exact u
  simpa only [queries, QueryAllocation.table, query_answer_eq, bit, marked, baseStates, baseValues, mark, rr] using h

private theorem density_flag (H : Verified L axes q V) (i : Fin m)
    (strict : ∀ a b, marked (axes := axes) q i a → marked (axes := axes) q i b → treeLt a b →
      treeLt (baseValues V a (axes i).rank) (baseValues V b (axes i).rank)) :
    (∀ a b, marked (axes := axes) q i a → marked (axes := axes) q i b →
      treeLt a b → ∃ w, marked (axes := axes) q i w ∧ treeLt a w ∧ treeLt w b) ↔
    ∀ u, marked (axes := axes) q i u → hit q i u = false := by
  let mark := fun p : State s m => (axes i).labels.chain (source p)
  have atQuery : queries L axes (index i 4) =
      suffixMinimum (original (Slots m) (axes i).rank) mark (storage (index i 4)) := by
    simp only [queries, QueryAllocation.table, requests_index]
    rfl
  have h := dense_iff_suffixMinimum_unattained (original (Slots m) (axes i).rank) mark
    (storage (index i 4)) (index i 4) atQuery (H.localRun _).1 (H.localRun _).2 H.exact strict
  simpa only [queries, QueryAllocation.table, query_hit_eq, hit, marked, baseStates, mark] using h

theorem invalid_code_iff (a b : CutEncoding.Code) :
    (if a.closed && !b.closed then treeAxisOrder.le b.boundary a.boundary
      else treeLt b.boundary a.boundary) ↔ ¬ a.LE b := by
  rcases treeLt_total a.boundary b.boundary with eq | lt | gt
  · cases ha : a.closed <;> cases hb : b.closed <;>
      simp [CutEncoding.Code.LE, AxisOrder.le, treeAxisOrder, eq, treeLt_irrefl, ha, hb]
  · have nq : ¬ treeLt b.boundary a.boundary := fun h => treeLt_irrefl _ (treeLt_trans lt h)
    have ne : a.boundary ≠ b.boundary := fun h => treeLt_irrefl _ (h ▸ lt)
    cases ha : a.closed <;> cases hb : b.closed <;>
      simp [CutEncoding.Code.LE, AxisOrder.le, treeAxisOrder, lt, nq, ne, Ne.symm ne, ha, hb]
  · have nq : ¬ treeLt a.boundary b.boundary := fun h => treeLt_irrefl _ (treeLt_trans gt h)
    have ne : a.boundary ≠ b.boundary := fun h => treeLt_irrefl _ (h ▸ gt)
    cases ha : a.closed <;> cases hb : b.closed <;>
      simp [CutEncoding.Code.LE, AxisOrder.le, treeAxisOrder, gt, nq, ne, ha, hb]

private theorem cut_flag (H : Verified L axes q V) (i j : Fin m) (hi closed : Bool)
    (u : Node) :
    bit q (cutIndex i j hi closed) u = true ↔
      ∃ w, marked (axes := axes) q i w ∧ treeLt w u ∧ L.closed j hi (baseStates q w) = closed ∧
        ¬ (code L (baseStates q) (baseValues V) j hi w).LE (code L (baseStates q) (baseValues V) j hi u) := by
  let x := cutIndex i j hi closed
  have atQuery : queries L axes x =
      { storage x with
        scope := .side .before
        lower := false
        weak := fun p => closed && !L.closed j hi (source p)
        value := original (Slots m) (L.boundary j hi)
        threshold := original (Slots m) (L.boundary j hi)
        mask := fun p => (axes i).labels.chain (source p) && (L.closed j hi (source p) == closed) } := by
    simp only [queries, QueryAllocation.table, x, requests_cutIndex]
    rfl
  have sem := query_answer_iff x (H.localRun x).1 (H.localRun x).2 H.exact u
  have h : bit q x u = true ↔ _ := (by
    simpa only [queries, QueryAllocation.table, query_answer_eq, bit] using sem :
    bit q x u = true ↔ ∃ t,
      (queries L axes x).mask (q t) = true ∧ (queries L axes x).scope.contains u t ∧
      if (queries L axes x).weak (q u) then
        (orientedOrder (queries L axes x).lower treeAxisOrder).le
          (V u (queries L axes x).threshold) (V t (queries L axes x).value)
      else (orientedOrder (queries L axes x).lower treeAxisOrder).lt
          (V u (queries L axes x).threshold) (V t (queries L axes x).value))
  rw [h]
  apply exists_congr
  intro w
  simp only [atQuery, Bool.and_eq_true, beq_iff_eq, Scope.contains, Side.inside]
  have compare := invalid_code_iff
    (code L (baseStates q) (baseValues V) j hi w)
    (code L (baseStates q) (baseValues V) j hi u)
  change (if L.closed j hi (baseStates q w) && !L.closed j hi (baseStates q u) then
    treeAxisOrder.le (baseValues V u (L.boundary j hi)) (baseValues V w (L.boundary j hi))
    else treeLt (baseValues V u (L.boundary j hi)) (baseValues V w (L.boundary j hi))) ↔ _ at compare
  simp only [Bool.and_eq_true] at compare
  exact ⟨fun ⟨⟨hm, hc⟩, ht, bad⟩ => ⟨hm, ht, hc, compare.mp (hc.symm ▸ bad)⟩,
    fun ⟨hm, ht, hc, bad⟩ => ⟨⟨hm, hc⟩, ht, hc ▸ compare.mpr bad⟩⟩

private theorem bool_guard (p b : Bool) : (!p || b) = true ↔ (p = true → b = true) := by
  cases p <;> simp

private theorem not_true (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide

private theorem false_iff_not {b : Bool} {p : Prop} (h : b = true ↔ p) :
    b = false ↔ ¬ p := by cases b <;> simp_all

private theorem bool_mem (b : Bool) : b ∈ [false, true] := by cases b <;> simp

private theorem guards_root_iff (q : Node → State s m) :
    (guards axes).root (source (q [])) (annotation (q [])) = true ↔
      ∀ i, (axes i).shape = .dense → bit q (index i 0) [] = true := by
  simp only [guards, List.all_eq_true, List.mem_finRange, true_implies,
    bool_guard, dense, beq_iff_eq, bit, answer]

private theorem guards_node_iff (q : Node → State s m) (u : Node) :
    (guards axes).node (source (q u)) (annotation (q u)) = true ↔
      ∀ i, marked (axes := axes) q i u →
        bit q (index i 3) u = false ∧ bit q (index i 5) u = false ∧
        ((axes i).shape = .dense →
          bit q (index i 1) u = true ∧ bit q (index i 2) u = true ∧ hit q i u = false) ∧
        ∀ j hi closed, bit q (cutIndex i j hi closed) u = false := by
  simp only [guards, List.all_eq_true, List.mem_finRange, true_implies, bool_mem, bool_guard,
    Bool.and_eq_true, not_true, dense, beq_iff_eq, marked, baseStates, bit, hit, answer, and_assoc]

theorem guards_iff_projection (H : Verified L axes q V) :
    ((guards axes).root (source (q [])) (annotation (q [])) = true ∧
      ∀ u, (guards axes).node (source (q u)) (annotation (q u)) = true) ↔
    Projection L axes (baseStates q) (baseValues V) := by
  simp only [guards_root_iff, guards_node_iff]
  have occupied (i : Fin m) : bit q (index i 0) [] = true ↔ ∃ w, marked (axes := axes) q i w := by
    simpa only [presenceScope, ite_true, Scope.contains, and_true] using presence H i 0 (by decide) []
  have pred (i : Fin m) (u : Node) :
      bit q (index i 1) u = true ↔ ∃ w, marked (axes := axes) q i w ∧ treeLt w u :=
    presence H i 1 (by decide) u
  have succ (i : Fin m) (u : Node) :
      bit q (index i 2) u = true ↔ ∃ w, marked (axes := axes) q i w ∧ treeLt u w :=
    presence H i 2 (by decide) u
  have ranks (i : Fin m) (u : Node) := order_flag H i 3 (Or.inl rfl) u
  have prec (i : Fin m) (u : Node) := order_flag H i 5 (Or.inr rfl) u
  constructor
  · rintro ⟨root, all⟩
    have strict (i : Fin m) (a b : Node) (ha : marked (axes := axes) q i a)
        (hb : marked (axes := axes) q i b) (hab : treeLt a b) :
        treeLt (baseValues V a (axes i).rank) (baseValues V b (axes i).rank) :=
      (ranks i b).mp (all b i hb).1 a ha hab
    refine ⟨⟨fun i a b => strict i a.val b.val a.property b.property, ?_, ?_⟩, ?_⟩
    · intro i a b hab j hi
      classical
      let closed := L.closed j hi (baseStates q a.val)
      have no := (false_iff_not (cut_flag H i j hi closed b.val)).mp
        ((all b.val i b.property).2.2.2 j hi closed)
      exact Classical.byContradiction fun h => no ⟨a.val, a.property, hab, rfl, h⟩
    · intro i a b hab
      exact (prec i b.val).mp (all b.val i b.property).2.1 a.val a.property hab
    · intro i hs
      refine ⟨(occupied i).mp (root i hs), ?_, ?_, ?_⟩
      · intro u hu
        exact (pred i u).mp ((all u i hu).2.2.1 hs).1
      · intro u hu
        exact (succ i u).mp ((all u i hu).2.2.1 hs).2.1
      · exact (density_flag H i (strict i)).mpr fun u hu => ((all u i hu).2.2.1 hs).2.2
  · intro P
    have strict (i : Fin m) (a b : Node) (ha : marked (axes := axes) q i a)
        (hb : marked (axes := axes) q i b) (hab : treeLt a b) :
        treeLt (baseValues V a (axes i).rank) (baseValues V b (axes i).rank) :=
      P.ordering.ranks i ⟨a, ha⟩ ⟨b, hb⟩ hab
    refine ⟨fun i hs => (occupied i).mpr (P.density i hs).inhabited, ?_⟩
    intro u i hu
    refine ⟨(ranks i u).mpr (fun w hw hwlt => strict i w u hw hu hwlt),
      (prec i u).mpr (fun w hw hwlt => P.ordering.precedence i ⟨w, hw⟩ ⟨u, hu⟩ hwlt), ?_, ?_⟩
    · intro hs
      have h := P.density i hs
      exact ⟨(pred i u).mpr (h.below u hu), (succ i u).mpr (h.above u hu),
        (density_flag H i (strict i)).mp h.between u hu⟩
    · intro j hi closed
      apply (false_iff_not (cut_flag H i j hi closed u)).mpr
      rintro ⟨w, hw, hwlt, _, hbad⟩
      exact hbad (P.ordering.mono i ⟨w, hw⟩ ⟨u, hu⟩ hwlt j hi)

end Semantics

/-- Compile just the protected-order part of a branch, with reusable witnesses. -/
def isNonempty (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) : Bool :=
  QueryAllocation.isNonempty A (guards axes) (requests L axes)

theorem isNonempty_iff (L : Layout s r m c n) (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d) :
    isNonempty L axes A = true ↔
      ∃ (q : Node → State s m) (V : Values r m),
        A.ValidRun (baseStates q) (baseValues V) ∧
        A.GenBuchiAccepts (baseStates q) (baseValues V) ∧
        Verified L axes q V ∧ Projection L axes (baseStates q) (baseValues V) := by
  rw [isNonempty, QueryAllocation.isNonempty_iff]
  constructor
  · rintro ⟨q, V, hA, hb, hr, hn, he, hl⟩
    have H : Verified L axes q V := ⟨he, hl⟩
    exact ⟨q, V, hA, hb, H, (guards_iff_projection H).mp ⟨hr, hn⟩⟩
  · rintro ⟨q, V, hA, hb, H, P⟩
    obtain ⟨hr, hn⟩ := (guards_iff_projection H).mpr P
    exact ⟨q, V, hA, hb, hr, hn, H.exact, H.localRun⟩


end FO2PO.ProtectedOrderPlan
