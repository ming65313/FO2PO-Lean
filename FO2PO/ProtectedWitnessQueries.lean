import FO2PO.CutEncoding

/-! Comparison-witness queries for a fixed protected target label. -/

namespace FO2PO.ProtectedWitnessQueries

open CutEncoding ModelPrep TreeRegisters TreeQueryCompiler TreeQueries OrbitPairs

/-- A profile has a strict precedence coordinate and two cuts on each axis. -/
inductive Coordinate (k : Nat) where
  | precedence
  | lo (axis : Fin k)
  | hi (axis : Fin k)
  deriving DecidableEq

structure Layout (labels regs k : Nat) where
  register : Coordinate k → Fin regs
  closed : Fin labels → Coordinate k → Bool
  anchor : Fin labels → Option (Fin k)
  color : Fin labels → Option (Fin k)
  above : Fin labels → Fin k → Bool
  below : Fin labels → Fin k → Bool

variable {l r k : Nat}

def Layout.compatible (L : Layout l r k) (a b : Fin l) : Bool :=
  (List.finRange k).all fun i =>
    (!(L.color b == some i || L.above b i) || L.above a i) &&
    (!(L.color a == some i || L.below a i) || L.below b i)

def Layout.cut (L : Layout l r k) (tag : Fin l) (v : Coordinate k → List Bool)
    (c : Coordinate k) : Code := ⟨v c, L.closed tag c⟩

def Layout.numericQ (L : Layout l r k) (a b : Fin l)
    (x y : Coordinate k → List Bool) : Prop :=
  treeLt (x .precedence) (y .precedence) ∧
    (∀ i, (L.cut a x (.lo i)).LE (L.cut b y (.lo i)) ∧
      (L.cut a x (.hi i)).LE (L.cut b y (.hi i))) ∧
    (∀ i, L.anchor a = some i ∨ L.anchor b = some i →
      (L.cut a x (.hi i)).LE (L.cut b y (.lo i)))

def Layout.q (L : Layout l r k) (a b : Fin l) (x y : Coordinate k → List Bool) : Prop :=
  L.compatible a b = true ∧ L.numericQ a b x y

structure Test (k : Nat) where
  source : Coordinate k
  target : Coordinate k
  weak : Bool

def Test.holds (c : Test k) (lower : Bool) (x y : Coordinate k → List Bool) : Prop :=
  let O := orientedOrder lower treeAxisOrder
  if c.weak then O.le (x c.source) (y c.target) else O.lt (x c.source) (y c.target)

private def cutTest (L : Layout l r k) (lower : Bool) (a b : Fin l)
    (src dst : Coordinate k) : Test k :=
  ⟨src, dst, if lower then !L.closed b dst || L.closed a src else !L.closed a src || L.closed b dst⟩

private theorem cutTest_iff (L : Layout l r k) (lower : Bool) (a b : Fin l)
    (x y : Coordinate k → List Bool) (src dst : Coordinate k) :
    (cutTest L lower a b src dst).holds lower x y ↔
      if lower then (L.cut b y dst).LE (L.cut a x src)
      else (L.cut a x src).LE (L.cut b y dst) := by
  cases lower <;> cases hx : L.closed a src <;> cases hy : L.closed b dst <;>
    simp [cutTest, Test.holds, Layout.cut, Code.LE, orientedOrder, AxisOrder.le, treeAxisOrder,
      hx, hy, or_comm, eq_comm]

/-- One strict precedence comparison, two cut comparisons per axis and one
extra comparison per axis that anchors an endpoint. A lower witness reverses
the order and swaps the endpoints of each anchor comparison. -/
def tests (L : Layout l r k) (lower : Bool) (a b : Fin l) : List (Test k) :=
  ⟨.precedence, .precedence, false⟩ :: (
    ((List.finRange k).flatMap (fun i =>
      [cutTest L lower a b (.lo i) (.lo i), cutTest L lower a b (.hi i) (.hi i)])) ++
    ((List.finRange k).filter (fun i => L.anchor a == some i || L.anchor b == some i)).map
      (fun i => if lower then cutTest L lower a b (.lo i) (.hi i)
        else cutTest L lower a b (.hi i) (.lo i)))

/-- Including presence, the branch uses at most three queries per axis and
two further queries for precedence and nonemptiness. -/
theorem tests_bound (L : Layout l r k) (lower : Bool) (a b : Fin l) :
    (tests L lower a b).length + 1 ≤ 3 * k + 2 := by
  have hcoords (xs : List (Fin k)) :
      (xs.flatMap (fun i =>
        [cutTest L lower a b (.lo i) (.lo i), cutTest L lower a b (.hi i) (.hi i)])).length =
        2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  have hanchors := List.length_filter_le
    (fun i => L.anchor a == some i || L.anchor b == some i) (List.finRange k)
  simp only [tests, List.length_cons, List.length_append, List.length_map, hcoords, List.length_finRange]
  rw [List.length_finRange] at hanchors
  omega
theorem tests_iff (L : Layout l r k) (lower : Bool) (a b : Fin l)
    (x y : Coordinate k → List Bool) :
    (∀ t ∈ tests L lower a b, t.holds lower x y) ↔
      if lower then L.numericQ b a y x else L.numericQ a b x y := by
  have predAll {X : Type} (P : X → Prop) (first : X) (xs ys : List X) :
      (∀ t ∈ first :: (xs ++ ys), P t) ↔ P first ∧ (∀ t ∈ xs, P t) ∧ (∀ t ∈ ys, P t) := by
    simp only [List.mem_cons, List.mem_append]
    constructor
    · intro h
      exact ⟨h _ (Or.inl rfl),
        fun _ ht => h _ (Or.inr (Or.inl ht)),
        fun _ ht => h _ (Or.inr (Or.inr ht))⟩
    · rintro ⟨hh, hx, hy⟩ t (rfl | ht | ht)
      · exact hh
      · exact hx _ ht
      · exact hy _ ht
  unfold tests
  rw [predAll]
  have axes : (∀ t ∈ (List.finRange k).flatMap (fun i =>
      [cutTest L lower a b (.lo i) (.lo i), cutTest L lower a b (.hi i) (.hi i)]),
        t.holds lower x y) ↔
      (∀ i, (cutTest L lower a b (.lo i) (.lo i)).holds lower x y ∧
        (cutTest L lower a b (.hi i) (.hi i)).holds lower x y) := by
    constructor
    · intro h i
      exact ⟨h _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩),
        h _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)⟩
    · intro h t ht
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hLo | hHi
      · rw [hLo]; exact (h i).1
      · rw [hHi]; exact (h i).2
  rw [axes]
  have anchors :
      (∀ t ∈ ((List.finRange k).filter (fun i => L.anchor a == some i || L.anchor b == some i)).map
        (fun i => if lower then cutTest L lower a b (.lo i) (.hi i)
          else cutTest L lower a b (.hi i) (.lo i)), t.holds lower x y) ↔
      (∀ i, L.anchor a = some i ∨ L.anchor b = some i →
        (if lower then cutTest L lower a b (.lo i) (.hi i)
          else cutTest L lower a b (.hi i) (.lo i)).holds lower x y) := by
    constructor
    · intro h i hi
      exact h _ (List.mem_map.mpr ⟨i,
        List.mem_filter.mpr ⟨List.mem_finRange i, by simpa only [Bool.or_eq_true, beq_iff_eq] using hi⟩,
        rfl⟩)
    · intro h t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      exact h i (by simpa only [Bool.or_eq_true, beq_iff_eq] using (List.mem_filter.mp hi).2)
  rw [anchors]
  cases lower
  · simp only [Test.holds, Bool.false_eq_true, ite_false, orientedOrder, treeAxisOrder] at ⊢
    -- Restore the test abstraction on the two groups to apply the cut comparison lemma.
    change (treeLt (x .precedence) (y .precedence) ∧
      (∀ i, (cutTest L false a b (.lo i) (.lo i)).holds false x y ∧
        (cutTest L false a b (.hi i) (.hi i)).holds false x y) ∧
      (∀ i, L.anchor a = some i ∨ L.anchor b = some i →
        (cutTest L false a b (.hi i) (.lo i)).holds false x y)) ↔ _
    simp only [cutTest_iff, Bool.false_eq_true, ite_false, Layout.numericQ]
  · change (treeLt (y .precedence) (x .precedence) ∧
      (∀ i, (cutTest L true a b (.lo i) (.lo i)).holds true x y ∧
        (cutTest L true a b (.hi i) (.hi i)).holds true x y) ∧
      (∀ i, L.anchor a = some i ∨ L.anchor b = some i →
        (cutTest L true a b (.lo i) (.hi i)).holds true x y)) ↔ L.numericQ b a y x
    simp only [cutTest_iff, ite_true, Layout.numericQ]
    exact and_congr_right fun _ => and_congr_right fun _ => by
      simp only [or_comm]

def targetMask (tagOf : Fin s → Fin l) (b : Fin l) (p : Fin s) : Bool :=
  tagOf p == b

def comparisonQuery (L : Layout l r k) (tagOf : Fin s → Fin l) (lower : Bool)
    (b : Fin l) (t : Test k) (storage : Query s r) : Query s r :=
  { storage with
    scope := .whole
    lower := lower
    weak := fun _ => t.weak
    value := L.register t.target
    threshold := L.register t.source
    mask := targetMask tagOf b }

def readCoordinates (L : Layout l r k) (V : List Bool → Fin r → List Bool)
    (u : List Bool) (c : Coordinate k) : List Bool :=
  V u (L.register c)

private theorem oriented_le_iff (lower : Bool) (a b : List Bool) :
    (orientedOrder lower treeAxisOrder).le a b ↔
      if lower then treeAxisOrder.le b a else treeAxisOrder.le a b := by
  cases lower <;> simp [orientedOrder, AxisOrder.le, eq_comm]

private theorem comparison_mono (L : Layout l r k) (tagOf : Fin s → Fin l)
    (lower : Bool) (b : Fin l) (t : Test k) (storage : Query s r)
    (q : List Bool → Fin s) (V : List Bool → Fin r → List Bool)
    (u x y : List Bool)
    (h : (orientedOrder lower treeAxisOrder).le (V x (L.register t.target)) (V y (L.register t.target))) :
    comparison (comparisonQuery L tagOf lower b t storage) q V u x →
      comparison (comparisonQuery L tagOf lower b t storage) q V u y := by
  change (t.holds lower (readCoordinates L V u) (readCoordinates L V x)) →
    t.holds lower (readCoordinates L V u) (readCoordinates L V y)
  unfold Test.holds
  cases t.weak
  · simp only [Bool.false_eq_true, ite_false]
    exact fun hx => (orientedOrder lower treeAxisOrder).lt_of_lt_le hx h
  · simp only [ite_true]
    rintro (he | hl)
    · exact he.symm ▸ h
    · exact Or.inr ((orientedOrder lower treeAxisOrder).lt_of_lt_le hl h)

/-- Finite local acceptance test for one directed target-label branch. -/
def witnessAnswer (L : Layout l r k) (lower : Bool) (a b : Fin l)
    (qs : Fin m → Query s r) (e : Fin m) (slot : Test k → Fin m) (p : Fin s) : Bool :=
  (if lower then L.compatible b a else L.compatible a b) &&
    ((qs e).answer p && (tests L lower a b).all (fun t => (qs (slot t)).answer p))

/-- The Boolean witness test for a fixed target label is exact when the
label's protected chain is monotone in the compared coordinates. The
monotone chain argument gives one common target for all comparisons. -/
theorem witnessAnswer_iff (L : Layout l r k) (tagOf : Fin s → Fin l)
    (lower : Bool) (a b : Fin l)
    {qs : Fin m → Query s r} {q : List Bool → Fin s} {V : List Bool → Fin r → List Bool}
    (e : Fin m) (slot : Test k → Fin m) (storage : Fin m → Query s r)
    (he : qs e = existence .whole (targetMask tagOf b) (storage e))
    (hs : ∀ t ∈ tests L lower a b,
      qs (slot t) = comparisonQuery L tagOf lower b t (storage (slot t)))
    (h : ∀ i, LocalRun (qs i) q V ∧ Breaks (qs i) q)
    (hexact : TreeExtrema.Exact (layout qs) V)
    (hmono : ∀ x y, tagOf (q x) = b → tagOf (q y) = b → treeLt x y →
      ∀ c, treeAxisOrder.le (readCoordinates L V x c) (readCoordinates L V y c))
    (u : List Bool) :
    witnessAnswer L lower a b qs e slot (q u) = true ↔
      ∃ v, tagOf (q v) = b ∧
        (if lower then L.q b a (readCoordinates L V v) (readCoordinates L V u)
          else L.q a b (readCoordinates L V u) (readCoordinates L V v)) := by
  let ts := tests L lower a b
  let O := orientedOrder lower treeAxisOrder
  have eligible (j : Fin m) (hj : j ∈ ts.map slot) (v : List Bool) :
      ((qs j).mask (q v) = true ∧ (qs j).scope.contains u v) ↔
        (targetMask tagOf b (q v) = true ∧ Scope.contains .whole u v) := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hj
    rw [hs t ht]
    rfl
  have propagate (j : Fin m) (hj : j ∈ ts.map slot) (x y : List Bool)
      (hx : targetMask tagOf b (q x) = true ∧ Scope.contains .whole u x)
      (hy : targetMask tagOf b (q y) = true ∧ Scope.contains .whole u y)
      (hxy : O.le x y) :
      comparison (qs j) q V u x → comparison (qs j) q V u y := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hj
    rw [hs t ht]
    apply comparison_mono
    have hx' : tagOf (q x) = b := by simpa only [targetMask, beq_iff_eq] using hx.1
    have hy' : tagOf (q y) = b := by simpa only [targetMask, beq_iff_eq] using hy.1
    apply (oriented_le_iff lower _ _).mpr
    have hp := (oriented_le_iff lower x y).mp hxy
    cases lower
    · rcases hp with heq | hlt
      · exact Or.inl (heq ▸ rfl)
      · exact hmono x y hx' hy' hlt t.target
    · rcases hp with heq | hlt
      · exact Or.inl (heq ▸ rfl)
      · exact hmono y x hy' hx' hlt t.target
  have hJoint := joint_target_iff .whole (targetMask tagOf b) (storage e) e he
    (ts.map slot) u O.le h hexact eligible
      (fun {x y} _ _ => O.le_total x y)
      (fun j hj {x y} hx hy hxy => propagate j hj x y hx hy hxy)
  have hCompare (v : List Bool) :
      (∀ j ∈ ts.map slot, comparison (qs j) q V u v) ↔
      (∀ t ∈ ts, t.holds lower (readCoordinates L V u) (readCoordinates L V v)) := by
    constructor
    · intro hAll t ht
      have ht' := hAll (slot t) (List.mem_map.mpr ⟨t, ht, rfl⟩)
      rwa [hs t ht] at ht'
    · intro hAll j hj
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hj
      rw [hs t ht]
      exact hAll t ht
  have hit :
      ((qs e).answer (q u) && ts.all (fun t => (qs (slot t)).answer (q u))) = true ↔
        ∃ v, tagOf (q v) = b ∧
          (if lower then L.numericQ b a (readCoordinates L V v) (readCoordinates L V u)
            else L.numericQ a b (readCoordinates L V u) (readCoordinates L V v)) := by
    rw [List.all_map] at hJoint
    refine hJoint.trans ?_
    apply exists_congr
    intro v
    refine and_congr ?_ ((hCompare v).trans (tests_iff L lower a b _ _))
    simp [targetMask, Scope.contains]
  change ((if lower then L.compatible b a else L.compatible a b) &&
    ((qs e).answer (q u) && ts.all (fun t => (qs (slot t)).answer (q u)))) = true ↔ _
  rw [Bool.and_eq_true, hit]
  cases lower <;> simp only [Bool.false_eq_true, ite_false, ite_true, Layout.q]
  all_goals
    constructor
    · rintro ⟨hp, v, hv, hn⟩
      exact ⟨v, hv, hp, hn⟩
    · rintro ⟨v, hv, hp, hn⟩
      exact ⟨hp, v, hv, hn⟩

open NormalForm Reconstruction in
/-- The interpretation of a register layout in an actual coded model. -/
structure Realizes {I : NormalForm.Input} {K : NormalForm.ColoredOrder.{u} I.colors}
    {hK : NormalForm.Models I K} (L : Layout l r I.colors) (E : LinearExtension K)
    (D : ProfileCodes hK) (tag : K.Domain → Fin l)
    (read : K.Domain → Coordinate I.colors → List Bool) : Prop where
  color : ∀ a, L.color (tag a) = some (K.color a)
  anchor : ∀ a, L.anchor (tag a) = (E.data hK).anchor a
  above : ∀ a i, L.above (tag a) i = true ↔ (E.data hK).above a i
  below : ∀ a i, L.below (tag a) i = true ↔ (E.data hK).below a i
  lo : ∀ a i, L.cut (tag a) (read a) (.lo i) = D.lo a i
  hi : ∀ a i, L.cut (tag a) (read a) (.hi i) = D.hi a i
  precedes : ∀ a b, E.lt a b ↔ treeLt (read a .precedence) (read b .precedence)

namespace Realizes

open NormalForm Reconstruction

variable {I : NormalForm.Input} {K : ColoredOrder.{u} I.colors}
  {hK : Models I K} {L : Layout l r I.colors} {E : LinearExtension K}
  {D : ProfileCodes hK} {tag : K.Domain → Fin l}
  {read : K.Domain → Coordinate I.colors → List Bool}
  (R : Realizes L E D tag read)

private theorem implication (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
  cases x <;> cases y <;> decide

include R in
theorem compatible_iff (a b : K.Domain) :
    L.compatible (tag a) (tag b) = true ↔ (E.data hK).P a b := by
  have after (x : K.Domain) (i : Fin I.colors) :
      ((L.color (tag x) == some i) || L.above (tag x) i) = true ↔
        (E.data hK).afterTypes x i := by
    simp only [Bool.or_eq_true, R.color, beq_iff_eq, Option.some.injEq, R.above, Data.afterTypes]
    rfl
  have before (x : K.Domain) (i : Fin I.colors) :
      ((L.color (tag x) == some i) || L.below (tag x) i) = true ↔
        (E.data hK).beforeTypes x i := by
    simp only [Bool.or_eq_true, R.color, beq_iff_eq, Option.some.injEq, R.below, Data.beforeTypes]
    rfl
  simp only [Layout.compatible, List.all_eq_true, Bool.and_eq_true, implication, after, before,
    R.above, R.below, Data.P, Included]
  constructor
  · intro h
    exact ⟨fun {i} => (h i (List.mem_finRange i)).1, fun {i} => (h i (List.mem_finRange i)).2⟩
  · rintro ⟨ha, hb⟩ i _
    exact ⟨ha (x := i), hb (x := i)⟩

include R in
theorem q_iff (a b : K.Domain) :
    L.q (tag a) (tag b) (read a) (read b) ↔ (E.data hK).Q a b := by
  rw [D.q_iff E (fun x => read x .precedence) R.precedes]
  simp only [Layout.q, Layout.numericQ, R.compatible_iff, R.lo, R.hi, R.anchor]
  constructor
  · rintro ⟨hP, hp, hm, hw⟩
    exact ⟨hP, hm, hw, hp⟩
  · rintro ⟨hP, hm, hw, hp⟩
    exact ⟨hP, hp, hm, hw⟩

include R in
theorem q_actual_iff {a b : K.Domain}
    (hp : (E.data hK).Protected a ∨ (E.data hK).Protected b) :
    L.q (tag a) (tag b) (read a) (read b) ↔ K.lt a b :=
  (R.q_iff a b).trans ⟨E.Q_actual_of_protected hK hp, E.actual_Q hK⟩

private theorem boundary_le_of_code_le {a b : Code} (h : a.LE b) :
    treeAxisOrder.le a.boundary b.boundary := by
  rcases h with hl | ⟨he, _⟩
  · exact Or.inr hl
  · exact Or.inl he

include R in
theorem monotone_coordinates {a b : K.Domain} (h : K.lt a b) (c : Coordinate I.colors) :
    treeAxisOrder.le (read a c) (read b c) := by
  have q := (R.q_iff a b).mpr (E.actual_Q hK h)
  cases c
  · exact Or.inr q.2.1
  · exact boundary_le_of_code_le (q.2.2.1 _).1
  · exact boundary_le_of_code_le (q.2.2.1 _).2

end Realizes

section ModelClasses

open NormalForm

variable {I : NormalForm.Input} {K : ColoredOrder.{u} I.colors}
  {hK : Models I K} {L : Layout l r I.colors} {E : LinearExtension K}
  {D : ProfileCodes hK} {tag : K.Domain → Fin l}
  {read : K.Domain → Coordinate I.colors → List Bool}
  {tagOf : Fin s → Fin l} {q : List Bool → Fin s} {V : List Bool → Fin r → List Bool}
  {b : Fin l} {axis : Fin I.colors}

/-- Exact placement of a protected target class. Every such point has its
own coordinates at its precedence node, and the target filter selects
exactly these nodes. -/
structure TargetClass (hK : Models I K) (L : Layout l r I.colors)
    (tag : K.Domain → Fin l) (read : K.Domain → Coordinate I.colors → List Bool)
    (tagOf : Fin s → Fin l) (q : List Bool → Fin s)
    (V : List Bool → Fin r → List Bool) (b : Fin l) (axis : Fin I.colors) : Prop where
  marked : ∀ v, tagOf (q v) = b ↔
    ∃ x : (LinearExtension.protectedChain hK axis).Point,
      tag x.val = b ∧ read x.val .precedence = v
  coordinates : ∀ x : (LinearExtension.protectedChain hK axis).Point, tag x.val = b →
    readCoordinates L V (read x.val .precedence) = read x.val

theorem TargetClass.exists_iff (view : TargetClass hK L tag read tagOf q V b axis)
    (P : (Coordinate I.colors → List Bool) → Prop) :
    (∃ v, tagOf (q v) = b ∧ P (readCoordinates L V v)) ↔
      ∃ x : (LinearExtension.protectedChain hK axis).Point, tag x.val = b ∧ P (read x.val) := by
  constructor
  · rintro ⟨v, hv, hP⟩
    obtain ⟨x, hx, rfl⟩ := (view.marked v).mp hv
    exact ⟨x, hx, view.coordinates x hx ▸ hP⟩
  · rintro ⟨x, hx, hP⟩
    exact ⟨_, (view.marked _).mpr ⟨x, hx, rfl⟩, (view.coordinates x hx).symm ▸ hP⟩

theorem TargetClass.monotone (view : TargetClass hK L tag read tagOf q V b axis)
    (R : Realizes L E D tag read)
    (u v : List Bool) (hu : tagOf (q u) = b) (hv : tagOf (q v) = b) (huv : treeLt u v)
    (c : Coordinate I.colors) : treeAxisOrder.le (readCoordinates L V u c) (readCoordinates L V v c) := by
  obtain ⟨x, hx, rfl⟩ := (view.marked u).mp hu
  obtain ⟨y, hy, rfl⟩ := (view.marked v).mp hv
  rw [view.coordinates x hx, view.coordinates y hy]
  have hxy := ProtectedChainPlan.reflects_protected_order hK E x.property.1
    x.property.2 y.property.2 ((R.precedes _ _).mpr huv)
  exact R.monotone_coordinates hxy c

/-- A successful comparison check corresponds to an actual B6 or B7 witness
when the selected target label and source registers represent model points. -/
theorem witnessAnswer_model_iff (R : Realizes L E D tag read)
    (view : TargetClass hK L tag read tagOf q V b axis)
    (lower : Bool) (a : K.Domain) (u : List Bool)
    (hread : readCoordinates L V u = read a)
    {qs : Fin m → Query s r} (e : Fin m) (slot : Test I.colors → Fin m)
    (storage : Fin m → Query s r)
    (he : qs e = existence .whole (targetMask tagOf b) (storage e))
    (hs : ∀ t ∈ tests L lower (tag a) b,
      qs (slot t) = comparisonQuery L tagOf lower b t (storage (slot t)))
    (h : ∀ i, LocalRun (qs i) q V ∧ Breaks (qs i) q)
    (hexact : TreeExtrema.Exact (layout qs) V) :
    witnessAnswer L lower (tag a) b qs e slot (q u) = true ↔
      ∃ x : (LinearExtension.protectedChain hK axis).Point,
        tag x.val = b ∧ (if lower then K.lt x.val a else K.lt a x.val) := by
  rw [witnessAnswer_iff L tagOf lower (tag a) b e slot storage he hs h hexact (view.monotone R) u,
    hread, view.exists_iff (fun v => if lower then L.q b (tag a) v (read a) else L.q (tag a) b (read a) v)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have hp := (E.is_protected hK x.val).mpr (x.property.2.symm ▸ x.property.1)
  rw [← hx]
  cases lower
  · exact R.q_actual_iff (Or.inr hp)
  · exact R.q_actual_iff (Or.inl hp)

end ModelClasses

end FO2PO.ProtectedWitnessQueries
