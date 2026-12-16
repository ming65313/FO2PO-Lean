import FO2PO.CutOrbits
import FO2PO.TreeQueryCompiler

/-! Common targets for same-direction comparisons in a free orbit. -/

namespace FO2PO.FreeOrbitBounds

open CutOrbits OrbitPairs Reconstruction ModelPrep TreeRegisters TreeQueries TreeQueryCompiler

private theorem gap_le {g : AxisOrder.GapKind} {a b : TreeCut}
    (h : treeCutOrder.Gap g a b) : treeCutOrder.le a b := by
  cases g with
  | equal => exact Or.inl h
  | adjacent => exact Or.inr h.1
  | withInterior => obtain ⟨c, h₁, h₂⟩ := h; exact Or.inr (treeCutOrder.trans h₁ h₂)

private theorem gap_code_iff {c : Nat} (C : Fin c → TreeCut) {a b : TreeCut}
    (hle : treeCutOrder.le a b) (g : AxisOrder.GapKind) :
    (pairOrbitOf C a b).gap = g ↔ treeCutOrder.Gap g a b := by
  classical
  rcases hle with rfl | h
  · have noMid : ¬ treeCutOrder.Between a a := fun ⟨x, h₁, h₂⟩ =>
      treeCutOrder.irrefl _ (treeCutOrder.trans h₁ h₂)
    cases g <;> simp [pairOrbitOf, AxisOrder.Gap, treeCutOrder.irrefl, noMid]
  · have hne : a ≠ b := fun he => treeCutOrder.irrefl _ (he ▸ h)
    by_cases hm : treeCutOrder.Between a b
    · cases g <;> simp [pairOrbitOf, AxisOrder.Gap, hne, h, hm]
    · cases g <;> simp [pairOrbitOf, AxisOrder.Gap, hne, h, hm]

private theorem pair_ext {c : Nat} {o p : PairOrbit c}
    (hl : o.loSlot = p.loSlot) (hh : o.hiSlot = p.hiSlot) (hg : o.gap = p.gap) : o = p := by
  cases o
  cases p
  cases hl
  cases hh
  cases hg
  rfl

private noncomputable def mergeValue (O : AxisOrder X) (upper : Bool) (a b : X) : X :=
  if upper then O.high a b else O.low a b

private theorem merge_select (O : AxisOrder X) (upper : Bool) {P : X → Prop} {a b : X}
    (ha : P a) (hb : P b) : P (mergeValue O upper a b) := by
  cases upper
  · exact O.low_select ha hb
  · exact O.high_select ha hb

/-- The minimum or maximum of two ordered pairs, taken coordinatewise,
stays in the common orbit. The gap test includes adjacency. -/
theorem merge_pair {c : Nat} (C : Fin c → TreeCut) (upper : Bool) (o : PairOrbit c)
    {a b d e : TreeCut} (hab : treeCutOrder.le a b) (hde : treeCutOrder.le d e)
    (ha : pairOrbitOf C a b = o) (hd : pairOrbitOf C d e = o) :
    let lo := mergeValue treeCutOrder upper a d
    let hi := mergeValue treeCutOrder upper b e
    treeCutOrder.le lo hi ∧ pairOrbitOf C lo hi = o := by
  have h₁ : cutSlotOf C a = o.loSlot ∧ cutSlotOf C b = o.hiSlot ∧ treeCutOrder.Gap o.gap a b :=
    ⟨congrArg PairOrbit.loSlot ha, congrArg PairOrbit.hiSlot ha,
      (gap_code_iff C hab o.gap).mp (congrArg PairOrbit.gap ha)⟩
  have h₂ : cutSlotOf C d = o.loSlot ∧ cutSlotOf C e = o.hiSlot ∧ treeCutOrder.Gap o.gap d e :=
    ⟨congrArg PairOrbit.loSlot hd, congrArg PairOrbit.hiSlot hd,
      (gap_code_iff C hde o.gap).mp (congrArg PairOrbit.gap hd)⟩
  have close : cutSlotOf C (mergeValue treeCutOrder upper a d) = o.loSlot ∧
      cutSlotOf C (mergeValue treeCutOrder upper b e) = o.hiSlot ∧
      treeCutOrder.Gap o.gap (mergeValue treeCutOrder upper a d) (mergeValue treeCutOrder upper b e) := by
    cases upper
    · exact treeCutOrder.coordinate_min (L := fun x => cutSlotOf C x = o.loSlot) (U := fun x => cutSlotOf C x = o.hiSlot) h₁ h₂
    · exact treeCutOrder.coordinate_max (L := fun x => cutSlotOf C x = o.loSlot) (U := fun x => cutSlotOf C x = o.hiSlot) h₁ h₂
  exact ⟨gap_le close.2.2, pair_ext close.1 close.2.1 ((gap_code_iff C (gap_le close.2.2) _).mpr close.2.2)⟩

private theorem orbit_ext {k q c : Nat} {o p : FreeOrbit k q c}
    (hc : o.color = p.color) (ha : o.above = p.above) (hb : o.below = p.below)
    (hcuts : o.axisOrbit = p.axisOrbit) (hprec : o.precSlot = p.precSlot) : o = p := by
  cases o
  cases p
  cases hc
  cases ha
  cases hb
  cases hcuts
  cases hprec
  rfl

variable {k q c : Nat} (K : AxisConstants q c)

noncomputable def merge (upper : Bool) (o : FreeOrbit k q c)
    {x y : FreeProfile k q} (hx : freeOrbitOf K x = o) (hy : freeOrbitOf K y = o) :
    FreeProfile k q where
  color := x.color
  above := x.above
  below := x.below
  lo i := mergeValue treeCutOrder upper (x.lo i) (y.lo i)
  hi i := mergeValue treeCutOrder upper (x.hi i) (y.hi i)
  lo_le_hi i := (merge_pair (K.axisConsts i) upper (o.axisOrbit i)
    (x.lo_le_hi i) (y.lo_le_hi i) (congrArg (fun p => p.axisOrbit i) hx)
    (congrArg (fun p => p.axisOrbit i) hy)).1
  prec := mergeValue treeAxisOrder upper x.prec y.prec

theorem merge_mem (upper : Bool) (o : FreeOrbit k q c)
    {x y : FreeProfile k q} (hx : freeOrbitOf K x = o) (hy : freeOrbitOf K y = o) :
    freeOrbitOf K (merge K upper o hx hy) = o := by
  refine orbit_ext ?_ ?_ ?_ ?_ ?_
  · change x.color = o.color
    exact congrArg FreeOrbit.color hx
  · change x.above = o.above
    exact congrArg FreeOrbit.above hx
  · change x.below = o.below
    exact congrArg FreeOrbit.below hx
  · funext i
    exact (merge_pair (K.axisConsts i) upper (o.axisOrbit i)
      (x.lo_le_hi i) (y.lo_le_hi i) (congrArg (fun p => p.axisOrbit i) hx)
      (congrArg (fun p => p.axisOrbit i) hy)).2
  · change precSlotOf K.precConsts (mergeValue treeAxisOrder upper x.prec y.prec) = o.precSlot
    exact merge_select treeAxisOrder upper (P := fun z => precSlotOf K.precConsts z = o.precSlot)
      (congrArg FreeOrbit.precSlot hx) (congrArg FreeOrbit.precSlot hy)

/-- All bounds in a comparison witness point in a single direction.
Precedence is strict, while lower and upper cuts are compared weakly. -/
inductive Bound (q : Nat) where
  | prec (value : List Bool)
  | lo (axis : Fin q) (value : TreeCut)
  | hi (axis : Fin q) (value : TreeCut)

def Bound.Holds (test : Bound q) (upper : Bool) (x : FreeProfile k q) : Prop :=
  match test with
  | .prec p => if upper then treeLt p x.prec else treeLt x.prec p
  | .lo i p => if upper then treeCutOrder.le p (x.lo i) else treeCutOrder.le (x.lo i) p
  | .hi i p => if upper then treeCutOrder.le p (x.hi i) else treeCutOrder.le (x.hi i) p

private theorem weak_lower_mono (O : AxisOrder X) {p a b : X}
    (h : O.le p a) (h' : O.le a b) : O.le p b :=
  h.elim (fun he => he ▸ h') (fun hl => Or.inr (O.lt_of_lt_le hl h'))

private theorem preserves (upper : Bool) (o : FreeOrbit k q c)
    {x y : FreeProfile k q} (hx : freeOrbitOf K x = o) (hy : freeOrbitOf K y = o)
    (b : Bound q) (h : b.Holds upper x ∨ b.Holds upper y) :
    b.Holds upper (merge K upper o hx hy) := by
  cases b with
  | prec p =>
    rcases h with hx' | hy'
    · cases upper
      · exact treeAxisOrder.lt_of_le_lt (treeAxisOrder.low_le_left x.prec y.prec) hx'
      · exact treeAxisOrder.lt_of_lt_le hx' (treeAxisOrder.left_le_high x.prec y.prec)
    · cases upper
      · exact treeAxisOrder.lt_of_le_lt (treeAxisOrder.low_le_right x.prec y.prec) hy'
      · exact treeAxisOrder.lt_of_lt_le hy' (treeAxisOrder.right_le_high x.prec y.prec)
  | lo i p =>
    rcases h with hx' | hy'
    · cases upper
      · exact weak_lower_mono treeCutOrder (treeCutOrder.low_le_left (x.lo i) (y.lo i)) hx'
      · exact weak_lower_mono treeCutOrder hx' (treeCutOrder.left_le_high (x.lo i) (y.lo i))
    · cases upper
      · exact weak_lower_mono treeCutOrder (treeCutOrder.low_le_right (x.lo i) (y.lo i)) hy'
      · exact weak_lower_mono treeCutOrder hy' (treeCutOrder.right_le_high (x.lo i) (y.lo i))
  | hi i p =>
    rcases h with hx' | hy'
    · cases upper
      · exact weak_lower_mono treeCutOrder (treeCutOrder.low_le_left (x.hi i) (y.hi i)) hx'
      · exact weak_lower_mono treeCutOrder hx' (treeCutOrder.left_le_high (x.hi i) (y.hi i))
    · cases upper
      · exact weak_lower_mono treeCutOrder (treeCutOrder.low_le_right (x.hi i) (y.hi i)) hy'
      · exact weak_lower_mono treeCutOrder hy' (treeCutOrder.right_le_high (x.hi i) (y.hi i))

/-- Separate satisfiability of all same-direction bounds suffices for a
single profile in the orbit. Nonemptiness is needed for an empty list. -/
theorem common_target_iff (upper : Bool) (o : FreeOrbit k q c)
    (occupied : ∃ x, freeOrbitOf K x = o) (tests : List (Bound q)) :
    (∃ x, freeOrbitOf K x = o ∧ ∀ b ∈ tests, b.Holds upper x) ↔
      (∀ b ∈ tests, ∃ x, freeOrbitOf K x = o ∧ b.Holds upper x) := by
  constructor
  · rintro ⟨x, hx, h⟩ b hb
    exact ⟨x, hx, h b hb⟩
  · induction tests with
    | nil =>
      intro _
      obtain ⟨x, hx⟩ := occupied
      exact ⟨x, hx, by simp⟩
    | cons first rest ih =>
      intro h
      obtain ⟨x, hx, hfirst⟩ := h first (by simp)
      obtain ⟨y, hy, hrest⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      refine ⟨merge K upper o hx hy, merge_mem K upper o hx hy, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact preserves K upper o hx hy _ (Or.inl hfirst)
      · exact preserves K upper o hx hy _ (Or.inr (hrest b hb))

/-- All coordinate projections can be valued in the complete order of cuts.
An ordinary precedence point is embedded by its strict initial segment. -/
def Bound.coordinate (b : Bound q) (x : FreeProfile k q) : TreeCut :=
  match b with
  | .prec _ => TreeCut.before x.prec
  | .lo i _ => x.lo i
  | .hi i _ => x.hi i

def Bound.threshold (b : Bound q) : TreeCut :=
  match b with
  | .prec p => TreeCut.before p
  | .lo _ p | .hi _ p => p

def Bound.weak : Bound q → Bool
  | .prec _ => false
  | _ => true

def direction (upper : Bool) : AxisOrder TreeCut := orientedOrder (!upper) treeCutOrder

theorem Bound.holds_iff (b : Bound q) (upper : Bool) (x : FreeProfile k q) :
    b.Holds upper x ↔
      if b.weak then (direction upper).le b.threshold (b.coordinate x)
      else (direction upper).lt b.threshold (b.coordinate x) := by
  cases b <;> cases upper <;>
    simp [Bound.Holds, Bound.weak, Bound.coordinate, Bound.threshold,
      direction, orientedOrder, AxisOrder.le, treeCut_before_lt_before_iff, eq_comm]

/-- An exact extremal summary of projected values. There is no fallback
value here because the cut order includes both empty and full cuts. -/
structure ExactBound {X : Type} (O : AxisOrder X) (P : X → Prop) (s : Summary X) : Prop where
  bounds : ∀ x, P x → O.le x s.bound
  least : ∀ y, (∀ x, P x → O.le x y) → O.le s.bound y
  attained : s.attained = true ↔ P s.bound

def admits {X : Type} (O : AxisOrder X) (weak : Bool) (t : X) (s : Summary X) : Prop :=
  O.lt t s.bound ∨ (weak = true ∧ t = s.bound ∧ s.attained = true)

theorem ExactBound.admits_iff {X : Type} {O : AxisOrder X} {P : X → Prop} {s : Summary X}
    (h : ExactBound O P s) (weak : Bool) (t : X) :
    admits O weak t s ↔ ∃ x, P x ∧ (if weak then O.le t x else O.lt t x) := by
  classical
  have strict : O.lt t s.bound ↔ ∃ x, P x ∧ O.lt t x := by
    constructor
    · intro hlt
      apply Classical.byContradiction
      intro hnone
      have hub : ∀ x, P x → O.le x t := by
        intro x hx
        rcases O.total x t with he | hl | hg
        · exact Or.inl he
        · exact Or.inr hl
        · exact (hnone ⟨x, hx, hg⟩).elim
      exact O.irrefl _ (O.lt_of_lt_le hlt (h.least t hub))
    · rintro ⟨x, hx, ht⟩
      exact O.lt_of_lt_le ht (h.bounds x hx)
  cases weak
  · simpa [admits] using strict
  · constructor
    · rintro (hlt | ⟨_, he, hatt⟩)
      · obtain ⟨x, hx, htx⟩ := strict.mp hlt
        exact ⟨x, hx, Or.inr htx⟩
      · exact ⟨s.bound, h.attained.mp hatt, Or.inl he⟩
    · rintro ⟨x, hx, ht⟩
      rcases weak_lower_mono O ht (h.bounds x hx) with he | hlt
      · have hEq := O.le_antisymm (h.bounds x hx) (he ▸ ht)
        exact Or.inr ⟨rfl, he, h.attained.mpr (hEq ▸ hx)⟩
      · exact Or.inl hlt

theorem exists_exact_bound (upper : Bool) (P : TreeCut → Prop) :
    ∃ s : Summary TreeCut, ExactBound (direction upper) P s := by
  classical
  cases upper
  · let inf : TreeCut := ⟨fun p => ∀ x, P x → x.1 p, by
      intro a b hab hb x hx
      exact x.2 hab (hb x hx)⟩
    refine ⟨⟨inf, decide (P inf)⟩, ?_, ?_, decide_eq_true_iff⟩
    · intro x hx
      have h : treeCutOrder.le inf x := treeCutOrder_le_iff.mpr (fun {_} hm => hm x hx)
      exact h.elim (fun he => Or.inl he.symm) Or.inr
    · intro y hy
      have h : treeCutOrder.le y inf := treeCutOrder_le_iff.mpr (fun {_} hm x hx =>
        treeCutOrder_le_iff.mp ((hy x hx).elim (fun he => Or.inl he.symm) Or.inr) hm)
      exact h.elim (fun he => Or.inl he.symm) Or.inr
  · let sup : TreeCut := ⟨fun p => ∃ x, P x ∧ x.1 p, by
      rintro a b hab ⟨x, hx, hb⟩
      exact ⟨x, hx, x.2 hab hb⟩⟩
    refine ⟨⟨sup, decide (P sup)⟩, ?_, ?_, decide_eq_true_iff⟩
    · intro x hx
      exact treeCutOrder_le_iff.mpr fun {_} hm => ⟨x, hx, hm⟩
    · intro y hy
      exact treeCutOrder_le_iff.mpr (fun {_} ⟨x, hx, hm⟩ => treeCutOrder_le_iff.mp (hy x hx) hm)

def Projection (K : AxisConstants q c) (o : FreeOrbit k q c)
    (f : FreeProfile k q → TreeCut) (v : TreeCut) : Prop :=
  ∃ x, freeOrbitOf K x = o ∧ f x = v

/-- One upper or lower extremal summary per coordinate of a free orbit. -/
structure Extrema (K : AxisConstants q c) (o : FreeOrbit k q c) (upper : Bool) where
  prec : Summary TreeCut
  lo : Fin q → Summary TreeCut
  hi : Fin q → Summary TreeCut
  precExact : ExactBound (direction upper) (Projection K o (fun x => TreeCut.before x.prec)) prec
  loExact : ∀ i, ExactBound (direction upper) (Projection K o (fun x => x.lo i)) (lo i)
  hiExact : ∀ i, ExactBound (direction upper) (Projection K o (fun x => x.hi i)) (hi i)

theorem exists_extrema (o : FreeOrbit k q c) (upper : Bool) : Nonempty (Extrema K o upper) := by
  classical
  obtain ⟨p, hp⟩ := exists_exact_bound upper (Projection K o (fun x => TreeCut.before x.prec))
  let hlo (i : Fin q) := exists_exact_bound upper (Projection K o (fun x => x.lo i))
  let hhi (i : Fin q) := exists_exact_bound upper (Projection K o (fun x => x.hi i))
  exact ⟨⟨p, (fun i => Classical.choose (hlo i)), (fun i => Classical.choose (hhi i)), hp,
    (fun i => Classical.choose_spec (hlo i)), (fun i => Classical.choose_spec (hhi i))⟩⟩

variable {K}

def Extrema.summary {o : FreeOrbit k q c} {upper : Bool} (E : Extrema K o upper) :
    Bound q → Summary TreeCut
  | .prec _ => E.prec
  | .lo i _ => E.lo i
  | .hi i _ => E.hi i

private theorem Extrema.exact {o : FreeOrbit k q c} {upper : Bool}
    (E : Extrema K o upper) (b : Bound q) :
    ExactBound (direction upper) (Projection K o b.coordinate) (E.summary b) := by
  cases b
  · exact E.precExact
  · exact E.loExact _
  · exact E.hiExact _

theorem Extrema.admits_bound_iff {o : FreeOrbit k q c} {upper : Bool}
    (E : Extrema K o upper) (b : Bound q) :
    admits (direction upper) b.weak b.threshold (E.summary b) ↔
      ∃ x, freeOrbitOf K x = o ∧ b.Holds upper x := by
  rw [(E.exact b).admits_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hv⟩
    exact ⟨x, hx, (b.holds_iff upper x).mpr hv⟩
  · rintro ⟨x, hx, hb⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (b.holds_iff upper x).mp hb⟩

/-- Once the exact extremal summaries of an inhabited orbit are supplied,
a finite list of comparisons suffices to check a common witness. -/
theorem Extrema.common_target_iff {o : FreeOrbit k q c} {upper : Bool}
    (E : Extrema K o upper) (occupied : ∃ x, freeOrbitOf K x = o) (tests : List (Bound q)) :
    (∃ x, freeOrbitOf K x = o ∧ ∀ b ∈ tests, b.Holds upper x) ↔
      ∀ b ∈ tests, admits (direction upper) b.weak b.threshold (E.summary b) := by
  rw [FreeOrbitBounds.common_target_iff K upper o occupied tests]
  exact ⟨fun h b hb => (E.admits_bound_iff b).mpr (h b hb),
    fun h b hb => (E.admits_bound_iff b).mp (h b hb)⟩

/-- The comparison constraints on a free target. For an anchored source,
the extra bound is on the target's lower cut (above) or upper cut (below). -/
def comparisonBounds (x : FreeProfile k q) (upper : Bool) (anchor : Option (Fin q)) :
    List (Bound q) :=
  .prec x.prec :: ((List.finRange q).flatMap (fun i => [.lo i (x.lo i), .hi i (x.hi i)]) ++
    (anchor.toList.map fun i => if upper then .lo i (x.hi i) else .hi i (x.lo i)))

theorem comparisonBounds_length_le (x : FreeProfile k q) (upper : Bool) (anchor : Option (Fin q)) :
    (comparisonBounds x upper anchor).length ≤ 2 * q + 2 := by
  have h (xs : List (Fin q)) :
      (xs.flatMap (fun i => [Bound.lo i (x.lo i), Bound.hi i (x.hi i)])).length =
        2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  cases anchor <;> simp [comparisonBounds, h, Nat.add_comm] <;> omega

/-- The comparison condition with the label checks and the source's
possible anchor. Both arguments carry their original profile coordinates. -/
def directedQ (forced : Fin k → Fin k → Prop) (upper : Bool) (anchor : Option (Fin q))
    (x y : FreeProfile k q) : Prop :=
  (if upper then (freeData forced).Q x y else (freeData forced).Q y x) ∧
    ∀ i, anchor = some i →
      if upper then Included (x.hi i).1 (y.lo i).1 else Included (y.hi i).1 (x.lo i).1

def compatible (o : FreeOrbit k q c) (upper : Bool) (x : FreeProfile k q) : Prop :=
  if upper then
    (∀ i, (o.color = i ∨ o.above i = true) → x.above i = true) ∧
    (∀ i, (x.color = i ∨ x.below i = true) → o.below i = true)
  else
    (∀ i, (x.color = i ∨ x.above i = true) → o.above i = true) ∧
    (∀ i, (o.color = i ∨ o.below i = true) → x.below i = true)

private theorem compatible_iff {o : FreeOrbit k q c} {x y : FreeProfile k q}
    (hy : freeOrbitOf K y = o) (forced : Fin k → Fin k → Prop) (upper : Bool) :
    compatible o upper x ↔ if upper then (freeData forced).P x y else (freeData forced).P y x := by
  have hc : y.color = o.color := congrArg FreeOrbit.color hy
  have ha : y.above = o.above := congrArg FreeOrbit.above hy
  have hb : y.below = o.below := congrArg FreeOrbit.below hy
  cases upper <;> simp only [compatible, freeData, Data.P, Data.afterTypes, Data.beforeTypes,
    Included, ite_true, Bool.false_eq_true, ite_false, hc, ha, hb]

private theorem comparisonBounds_iff {x y : FreeProfile k q}
    (upper : Bool) (anchor : Option (Fin q)) :
    (∀ b ∈ comparisonBounds x upper anchor, b.Holds upper y) ↔
      (Bound.prec x.prec).Holds upper y ∧
      (∀ i, (Bound.lo i (x.lo i)).Holds upper y ∧ (Bound.hi i (x.hi i)).Holds upper y) ∧
      ∀ i, anchor = some i →
        (if upper then Bound.lo i (x.hi i) else Bound.hi i (x.lo i)).Holds upper y := by
  simp only [comparisonBounds, List.forall_mem_cons, List.forall_mem_append,
    List.forall_mem_flatMap, List.mem_finRange, true_implies, List.not_mem_nil,
    false_implies, List.forall_mem_map]
  cases anchor <;> simp

theorem directedQ_iff {o : FreeOrbit k q c} {x y : FreeProfile k q}
    (hy : freeOrbitOf K y = o) (forced : Fin k → Fin k → Prop) (upper : Bool)
    (anchor : Option (Fin q)) :
    directedQ forced upper anchor x y ↔
      compatible o upper x ∧ ∀ b ∈ comparisonBounds x upper anchor, b.Holds upper y := by
  have vacuous : (∀ _ : Fin q, True) ↔ True := ⟨fun _ => trivial, fun _ _ => trivial⟩
  rw [compatible_iff hy forced upper, comparisonBounds_iff]
  cases upper <;> simp only [directedQ, Bound.Holds, Data.Q, Data.M, Data.W, freeData,
    Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, false_implies, vacuous, true_and,
    treeCutOrder_le_iff]
  all_goals
    constructor
    · rintro ⟨⟨hP, hM, hPrec⟩, hA⟩
      exact ⟨hP, hPrec, hM, hA⟩
    · rintro ⟨hP, hPrec, hM, hA⟩
      exact ⟨⟨hP, hM, hPrec⟩, hA⟩

/-- Complete single-orbit comparison test once the extremal summaries of
the orbit are specified. It applies to sources with or without an anchor. -/
theorem Extrema.witness_iff {o : FreeOrbit k q c} {upper : Bool}
    (E : Extrema K o upper)
    (forced : Fin k → Fin k → Prop) (anchor : Option (Fin q)) (x : FreeProfile k q) :
    (∃ y, freeOrbitOf K y = o ∧ directedQ forced upper anchor x y) ↔
      compatible o upper x ∧
        (∀ b ∈ comparisonBounds x upper anchor,
          admits (direction upper) b.weak b.threshold (E.summary b)) := by
  constructor
  · rintro ⟨y, hy, hQ⟩
    obtain ⟨hp, hTests⟩ := (directedQ_iff hy forced upper anchor).mp hQ
    exact ⟨hp, fun b hb => (E.admits_bound_iff b).mpr ⟨y, hy, hTests b hb⟩⟩
  · rintro ⟨hp, h⟩
    have hAll (b : Bound q) (hb : b ∈ comparisonBounds x upper anchor) :
        ∃ y, freeOrbitOf K y = o ∧ b.Holds upper y :=
      (E.admits_bound_iff b).mp (h b hb)
    obtain ⟨z, hz, _⟩ := hAll (.prec x.prec) (by simp [comparisonBounds])
    obtain ⟨y, hy, hTests⟩ := (FreeOrbitBounds.common_target_iff K upper o ⟨z, hz⟩ _).mpr hAll
    exact ⟨y, hy, (directedQ_iff hy forced upper anchor).mpr ⟨hp, hTests⟩⟩

/-- A free target lies across both cuts at the protected source point.
This is the B8 cut condition on the source's own axis. -/
def IncomparableAt (i : Fin q) (s : List Bool) (y : FreeProfile k q) : Prop :=
  Included (y.lo i).1 (TreeCut.before s).1 ∧ Included (TreeCut.through s).1 (y.hi i).1

/-- Free witnesses for B8 depend on a protected source point only through
the pair orbit of its two adjacent cuts on its own axis. -/
theorem incomparableAt_orbit_iff (K : AxisConstants q c) (o : FreeOrbit k q c)
    (i : Fin q) (s t : List Bool)
    (eqOrbit : pairOrbitOf (K.axisConsts i) (TreeCut.before s) (TreeCut.through s) =
      pairOrbitOf (K.axisConsts i) (TreeCut.before t) (TreeCut.through t)) :
    (∃ y, freeOrbitOf K y = o ∧ IncomparableAt i s y) ↔
      (∃ y, freeOrbitOf K y = o ∧ IncomparableAt i t y) := by
  have move (a b : List Bool)
      (heq : pairOrbitOf (K.axisConsts i) (TreeCut.before a) (TreeCut.through a) =
        pairOrbitOf (K.axisConsts i) (TreeCut.before b) (TreeCut.through b)) :
      (∃ y, freeOrbitOf K y = o ∧ IncomparableAt i a y) →
        ∃ y, freeOrbitOf K y = o ∧ IncomparableAt i b y := by
    rintro ⟨y, hy, hlo, hhi⟩
    obtain ⟨φ, hfix, hbefore, hthrough⟩ := exists_aut_of_samePairOrbit (K.axisSorted i)
      (Or.inr (treeCut_before_lt_through a)) (Or.inr (treeCut_before_lt_through b)) heq
    let Φ : MultiAuto q :=
      ⟨fun j => if j = i then φ else OrderAuto.id, OrderAuto.id⟩
    have hΦ : Φ.Fixes K := by
      constructor
      · intro j c
        by_cases hji : j = i
        · subst j
          simpa [Φ] using hfix c
        · simp [Φ, hji, OrderAuto.actCut, OrderAuto.id]
      · intro j
        rfl
    refine ⟨Φ.act y, ?_, ?_, ?_⟩
    · exact (freeOrbit_act_of_fixes hΦ y).trans hy
    · have hl := (φ.actCut_included (y.lo i) (TreeCut.before a)).mpr hlo
      rw [hbefore] at hl
      simpa [Φ, MultiAuto.act] using hl
    · have hh := (φ.actCut_included (TreeCut.through a) (y.hi i)).mpr hhi
      rw [hthrough] at hh
      simpa [Φ, MultiAuto.act] using hh
  exact ⟨move s t eqOrbit, move t s eqOrbit.symm⟩

/-- The finite label part of the comparison, evaluated without inspecting
any cut or precedence value. -/
def compatibleB (o : FreeOrbit k q c) (upper : Bool) (x : FreeProfile k q) : Bool :=
  (List.finRange k).all fun i =>
    if upper then
      (!(o.color == i || o.above i) || x.above i) &&
      (!(x.color == i || x.below i) || o.below i)
    else
      (!(x.color == i || x.above i) || o.above i) &&
      (!(o.color == i || o.below i) || x.below i)

private theorem bool_imp (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

theorem compatibleB_iff (o : FreeOrbit k q c) (upper : Bool) (x : FreeProfile k q) :
    compatibleB o upper x = true ↔ compatible o upper x := by
  cases upper <;>
    simp only [compatibleB, compatible, Bool.false_eq_true, ite_false, ite_true,
      List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
      bool_imp] <;> simp only [Bool.or_eq_true, beq_iff_eq] <;>
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

/-- The numerical part of an orbit-branch test, after representing the
bound and threshold in an oriented finite order type. -/
def checkComparison (o : FreeOrbit k q c) (upper : Bool) (x : FreeProfile k q)
    (anchor : Option (Fin q)) (threshold : Bound q → Nat) (summary : Bound q → Summary Nat) : Bool :=
  compatibleB o upper x &&
    (comparisonBounds x upper anchor).all (fun b => thresholdRank b.weak (threshold b) (summary b))

/-- This finite Boolean test is exact for any rank interpretation that
reflects the bound comparisons and carries the exact attainment bits. -/
theorem Extrema.checkComparison_iff {o : FreeOrbit k q c} {upper : Bool}
    (E : Extrema K o upper)
    (forced : Fin k → Fin k → Prop) (anchor : Option (Fin q)) (x : FreeProfile k q)
    (threshold : Bound q → Nat) (summary : Bound q → Summary Nat)
    (less : ∀ b ∈ comparisonBounds x upper anchor,
      threshold b < (summary b).bound ↔ (direction upper).lt b.threshold (E.summary b).bound)
    (equal : ∀ b ∈ comparisonBounds x upper anchor,
      threshold b = (summary b).bound ↔ b.threshold = (E.summary b).bound)
    (hit : ∀ b ∈ comparisonBounds x upper anchor, (summary b).attained = (E.summary b).attained) :
    checkComparison o upper x anchor threshold summary = true ↔
      ∃ y, freeOrbitOf K y = o ∧ directedQ forced upper anchor x y := by
  rw [E.witness_iff forced anchor x]
  simp only [checkComparison, Bool.and_eq_true, compatibleB_iff, List.all_eq_true]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro b
  apply imp_congr_right
  intro hb
  simp only [thresholdRank, admits, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, less b hb, equal b hb, hit b hb, and_assoc]

/-- The two cut inclusions for an anchored source prevent comparison in
either direction in a reconstruction. A free target is also distinct. -/
theorem incomparableAt_excludes_Q
    {B : Data U (Fin k) (Fin q) (fun _ => List Bool)} {a z : U}
    {y : FreeProfile k q} {i : Fin q} {s : List Bool} (hw : IncomparableAt i s y)
    (hanchor : B.anchor a = some i) (hfree : B.anchor z = none)
    (alo : B.lo a i = (TreeCut.before s).1) (ahi : B.hi a i = (TreeCut.through s).1)
    (zlo : B.lo z i = (y.lo i).1) (zhi : B.hi z i = (y.hi i).1) :
    a ≠ z ∧ ¬ B.Q a z ∧ ¬ B.Q z a := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    rw [he, hfree] at hanchor
    cases hanchor
  · intro h
    have incl := h.2.2.1.1 i hanchor
    rw [ahi, zlo] at incl
    exact treeLt_irrefl s (hw.1 (incl (x := s) (Or.inl rfl)))
  · intro h
    have incl := h.2.2.1.2 i hanchor
    rw [zhi, alo] at incl
    exact treeLt_irrefl s (incl (x := s) (hw.2 (x := s) (Or.inl rfl)))

end FO2PO.FreeOrbitBounds
