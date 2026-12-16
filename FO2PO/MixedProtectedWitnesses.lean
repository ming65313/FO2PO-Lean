import FO2PO.MixedProtectedBounds

/-! Free-to-protected witness tests for a branch with certified extrema. -/
namespace FO2PO.MixedProtectedWitnesses

open ModelPrep TreeQueries OrbitPairs CutOrbits MixedFreeOrbits ProtectedCutPlan
open MixedProtectedBounds Reconstruction NormalForm
open FreeOrbitBounds (ExactBound admits)

variable {s r m c k n : Nat} {axes : Fin m → Axis s r c} {q : Node → Fin s}

abbrev Point (axes : Fin m → Axis s r c) (q : Node → Fin s) (i : Fin m) :=
  FiniteCutAxis.Point (axes i).labels q

/-- The data carried by every actual point of each protected chain. -/
structure Family (k : Nat) (axes : Fin m → Axis s r c) (q : Node → Fin s) where
  color : Fin m → Fin k
  profile : (i : Fin m) → Point axes q i → Profile k axes q
  color_eq : ∀ i p, (profile i p).color = color i
  before : ∀ i p, ((profile i p).lo i).val = fun t => treeLt t.val p.val
  through : ∀ i p, ((profile i p).hi i).val = fun t => t = p ∨ treeLt t.val p.val
  monoLo : ∀ i {u v : Point axes q i}, treeLt u.val v.val →
    ∀ j, Included ((profile i u).lo j).val ((profile i v).lo j).val
  monoHi : ∀ i {u v : Point axes q i}, treeLt u.val v.val →
    ∀ j, Included ((profile i u).hi j).val ((profile i v).hi j).val
  monoPrec : ∀ i {u v : Point axes q i}, treeLt u.val v.val →
    treeLt (profile i u).prec (profile i v).prec

structure Label (k m : Nat) where
  axis : Fin m
  above : Fin k → Bool
  below : Fin k → Bool

structure Bounds (m c : Nat) where
  precedence : Summary (Fin c)
  lo : Fin m → Summary (Fin c)
  hi : Fin m → Summary (Fin c)

structure Table (k m c n : Nat) where
  colors : Fin m → Fin k
  label : Fin n → Label k m
  bounds : Bool → Fin n → Option (Bounds m c)

def image (P : X → Prop) (f : X → Y) (y : Y) : Prop := ∃ x, P x ∧ f x = y

private def namedSummary (I : Interpretation axes q) (i : Fin m) (b : Summary (Fin c)) :
    Summary (Cut (axes i).labels q) := ⟨I.namedCut i b.bound, b.attained⟩

/-- A nonempty target class has a named extremum in every tested coordinate. -/
structure Exact (I : Interpretation axes q) (pc : Fin c → Node) {i : Fin m}
    (P : Point axes q i → Prop) (f : Point axes q i → Profile k axes q)
    (upper : Bool) (b : Bounds m c) : Prop where
  present : ∃ p, P p
  precedence : ExactBound (direction upper treeAxisOrder) (image P (fun p => (f p).prec))
    ⟨pc b.precedence.bound, b.precedence.attained⟩
  lo : ∀ j, ExactBound (direction upper (cutOrder (axes j).labels q))
    (image P (fun p => (f p).lo j)) (namedSummary I j (b.lo j))
  hi : ∀ j, ExactBound (direction upper (cutOrder (axes j).labels q))
    (image P (fun p => (f p).hi j)) (namedSummary I j (b.hi j))

structure Certified (I : Interpretation axes q) (pc : Fin c → Node)
    (T : Table k m c n) (F : Family k axes q) where
  tag : (i : Fin m) → Point axes q i → Fin n
  colors : T.colors = F.color
  axis : ∀ i p, (T.label (tag i p)).axis = i
  above : ∀ i p, (F.profile i p).above = (T.label (tag i p)).above
  below : ∀ i p, (F.profile i p).below = (T.label (tag i p)).below
  empty : ∀ u t, T.bounds u t = none → ¬ ∃ p, tag (T.label t).axis p = t
  exact : ∀ u t b, T.bounds u t = some b →
    Exact I pc (fun p => tag (T.label t).axis p = t) (F.profile (T.label t).axis) u b

private def cut (x : Profile k axes q) (i : Fin m) (hi : Bool) : Cut (axes i).labels q :=
  if hi then x.hi i else x.lo i

private def slot (o : FreeOrbit k m c) (i : Fin m) (hi : Bool) : CutSlot c :=
  if hi then (o.axisOrbit i).hiSlot else (o.axisOrbit i).loSlot

private def bound (b : Bounds m c) (i : Fin m) (hi : Bool) : Summary (Fin c) :=
  if hi then b.hi i else b.lo i

/-- One comparison on precedence or a pair of cut coordinates on one axis. -/
inductive Demand (m : Nat) where
  | precedence
  | cuts (axis : Fin m) (sourceHi targetHi : Bool)

def demands (upper : Bool) (anchor : Fin m) : List (Demand m) :=
  .precedence :: .cuts anchor upper (!upper) ::
    (List.finRange m).flatMap fun j => [.cuts j false false, .cuts j true true]


theorem demands_length (upper : Bool) (anchor : Fin m) :
    (demands upper anchor).length = 2 * m + 2 := by
  have count (xs : List (Fin m)) :
      (xs.flatMap fun j => [Demand.cuts j false false, .cuts j true true]).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  simp only [demands, List.length_cons, count, List.length_finRange]

def Demand.holds (upper : Bool) (x y : Profile k axes q) : Demand m → Prop
  | .precedence => (direction upper treeAxisOrder).lt x.prec y.prec
  | .cuts i a b => (direction upper (cutOrder (axes i).labels q)).le (cut x i a) (cut y i b)

def Demand.test (axes : Fin m → Axis s r c) (upper : Bool) (o : FreeOrbit k m c)
    (b : Bounds m c) : Demand m → Bool
  | .precedence =>
    admit upper false o.precSlot.val (2 * b.precedence.bound.val + 1) b.precedence.attained
  | .cuts i a t =>
    let e := bound b i t
    admit upper true (cutLevel (axes i) (slot o i a)) (namedLevel (axes i) e.bound) e.attained

private theorem admits_image {X Y : Type} {O : AxisOrder Y} {f : X → Y} {P : X → Prop}
    {s : Summary Y} (H : ExactBound O (image P f) s) (weak : Bool) (a : Y) :
    FreeOrbitBounds.admits O weak a s ↔
      ∃ p, P p ∧ (if weak then O.le a (f p) else O.lt a (f p)) := by
  rw [H.admits_iff]
  exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, h⟩; exact ⟨p, hp, h⟩,
    by rintro ⟨p, hp, h⟩; exact ⟨f p, ⟨p, hp, rfl⟩, h⟩⟩

private theorem demand_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {x : Profile k axes q} {o : FreeOrbit k m c} (hx : Realizes I pc x o)
    (sorted : PrecedenceSlots.Sorted pc)
    {i : Fin m} {P : Point axes q i → Prop} {f : Point axes q i → Profile k axes q}
    {upper : Bool} {b : Bounds m c} (H : Exact I pc P f upper b) (d : Demand m) :
    d.test axes upper o b = true ↔ ∃ p, P p ∧ d.holds upper x (f p) := by
  cases d with
  | precedence =>
    have loc := (precedence_location pc sorted x.prec b.precedence.bound).admit_iff
      upper false b.precedence.attained
    rw [hx.prec] at loc
    exact loc.trans (admits_image H.precedence false _)
  | cuts j a t =>
    let e := bound b j t
    have loc := cell_location I j e.bound (hx.cells j)
    have loc' : Location (cutOrder (axes j).labels q) (cut x j a) (I.namedCut j e.bound)
        (cutLevel (axes j) (slot o j a)) (namedLevel (axes j) e.bound) := by
      cases a
      · exact loc.1
      · exact loc.2
    have ext : ExactBound (direction upper (cutOrder (axes j).labels q))
        (image P (fun p => cut (f p) j t)) (namedSummary I j e) := by
      cases t
      · exact H.lo j
      · exact H.hi j
    exact (loc'.admit_iff upper true e.attained).trans (admits_image ext true _)

private def pointLe (upper : Bool) {i : Fin m} (a b : Point axes q i) : Prop :=
  (direction upper treeAxisOrder).le a.val b.val

private theorem profile_mono (F : Family k axes q) (i : Fin m) (upper : Bool)
    {p t : Point axes q i} (h : pointLe upper p t) :
    (direction upper treeAxisOrder).le (F.profile i p).prec (F.profile i t).prec ∧
      ∀ j a, (direction upper (cutOrder (axes j).labels q)).le
        (cut (F.profile i p) j a) (cut (F.profile i t) j a) := by
  have forward (u v : Point axes q i) (h : treeAxisOrder.le u.val v.val) :
      treeAxisOrder.le (F.profile i u).prec (F.profile i v).prec ∧
        ∀ j a, (cutOrder (axes j).labels q).le (cut (F.profile i u) j a) (cut (F.profile i v) j a) := by
    rcases h with he | hl
    · have e : u = v := Subtype.ext he
      subst v
      exact ⟨Or.inl rfl, fun _ _ => Or.inl rfl⟩
    · refine ⟨Or.inr (F.monoPrec i hl), fun j a => cutOrder_le_iff.mpr ?_⟩
      cases a
      · exact F.monoLo i hl j
      · exact F.monoHi i hl j
  cases upper
  · have h := forward t p ((direction_le false _ _).mp h)
    exact ⟨(direction_le false _ _).mpr h.1, fun j a => (direction_le false _ _).mpr (h.2 j a)⟩
  · exact forward p t h


/-- A comparison from a fixed profile to one class can be read directly
from the class extrema, with the attainment flag used for weak comparisons. -/
def Demand.attainable (I : Interpretation axes q) (pc : Fin c → Node)
    (upper : Bool) (x : Profile k axes q) (b : Bounds m c) : Demand m → Prop
  | .precedence => admits (direction upper treeAxisOrder) false x.prec
      ⟨pc b.precedence.bound, b.precedence.attained⟩
  | .cuts j a t => admits (direction upper (cutOrder (axes j).labels q)) true
      (cut x j a) (namedSummary I j (bound b j t))

private theorem attainable_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {x : Profile k axes q} {i : Fin m} {P : Point axes q i → Prop}
    {f : Point axes q i → Profile k axes q} {upper : Bool} {b : Bounds m c}
    (H : Exact I pc P f upper b) (d : Demand m) :
    d.attainable I pc upper x b ↔ ∃ p, P p ∧ d.holds upper x (f p) := by
  cases d with
  | precedence =>
    exact admits_image H.precedence false _
  | cuts j a t =>
    have ex : ExactBound (direction upper (cutOrder (axes j).labels q))
        (image P (fun p => cut (f p) j t)) (namedSummary I j (bound b j t)) := by
      cases t
      · exact H.lo j
      · exact H.hi j
    exact admits_image ex true _

private theorem common_demands {I : Interpretation axes q} {pc : Fin c → Node}
    {x : Profile k axes q} (F : Family k axes q)
    {i : Fin m} {P : Point axes q i → Prop} {upper : Bool} {b : Bounds m c}
    (H : Exact I pc P (F.profile i) upper b) (ds : List (Demand m)) :
    (∀ d ∈ ds, ∃ p, P p ∧ d.holds upper x (F.profile i p)) ↔
      ∃ p, P p ∧ ∀ d ∈ ds, d.holds upper x (F.profile i p) := by
  constructor
  · intro each
    let cs := ds.map fun d p => d.holds upper x (F.profile i p)
    obtain ⟨p, hp, hall⟩ := Targets.common_target P (pointLe upper)
      (fun {_ _} _ _ => (direction upper treeAxisOrder).le_total _ _) H.present cs
      (by
        intro C hc a b _ _ h hab
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
        have mono := profile_mono F i upper h
        cases d with
        | precedence => exact (direction upper treeAxisOrder).lt_of_lt_le hab mono.1
        | cuts j a t => exact direction_trans_le hab (mono.2 j t))
      (by
        intro C hc
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        exact each d hd)
    exact ⟨p, hp, fun d hd => hall _ (List.mem_map.mpr ⟨d, hd, rfl⟩)⟩
  · rintro ⟨p, hp, hall⟩ d hd
    exact ⟨p, hp, hall d hd⟩

/-- A finite group of individually attainable bounds has a single common target. -/
theorem numeric_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {x : Profile k axes q} {o : FreeOrbit k m c} (hx : Realizes I pc x o)
    (sorted : PrecedenceSlots.Sorted pc) (F : Family k axes q)
    {i : Fin m} {P : Point axes q i → Prop} {upper : Bool} {b : Bounds m c}
    (H : Exact I pc P (F.profile i) upper b) :
    ((demands upper i).all fun d => d.test axes upper o b) = true ↔
      ∃ p, P p ∧ ∀ d ∈ demands upper i, d.holds upper x (F.profile i p) := by
  rw [List.all_eq_true, ← common_demands F H]
  simp only [demand_iff hx sorted H]


open MixedOrbitPruning (TypeCompatible typeCheck typeCheck_iff)

private def typeTest (T : Table k m c n) (upper : Bool) (o : FreeOrbit k m c) (t : Fin n) : Bool :=
  let L := T.label t
  let color := T.colors L.axis
  if upper then typeCheck o.color color o.above o.below L.above L.below
  else typeCheck color o.color L.above L.below o.above o.below

private def TypeOrder (upper : Bool) (x y : Profile k axes q) : Prop :=
  if upper then TypeCompatible x.color y.color x.above x.below y.above y.below
  else TypeCompatible y.color x.color y.above y.below x.above x.below

private theorem typeTest_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {T : Table k m c n} {F : Family k axes q} (C : Certified I pc T F)
    {x : Profile k axes q} {o : FreeOrbit k m c} (hx : Realizes I pc x o)
    (upper : Bool) (t : Fin n) (p : Point axes q (T.label t).axis)
    (hp : C.tag (T.label t).axis p = t) :
    typeTest T upper o t = true ↔ TypeOrder upper x (F.profile (T.label t).axis p) := by
  have ha := C.above (T.label t).axis p
  have hb := C.below (T.label t).axis p
  rw [hp] at ha hb
  cases upper <;> simp only [typeTest, TypeOrder, Bool.false_eq_true, ite_false, ite_true,
    typeCheck_iff, hx.color, hx.above, hx.below, C.colors, F.color_eq, ha, hb]

def Comparison (upper : Bool) (i : Fin m) (x y : Profile k axes q) : Prop :=
  TypeOrder upper x y ∧ ∀ d ∈ demands upper i, d.holds upper x y

def HasComparison (F : Family k axes q) (upper : Bool) (targets : List (Fin k))
    (x : Profile k axes q) : Prop :=
  ∃ (i : Fin m) (p : Point axes q i), F.color i ∈ targets ∧ Comparison upper i x (F.profile i p)

private def checkBounds (T : Table k m c n) (axes : Fin m → Axis s r c)
    (upper : Bool) (o : FreeOrbit k m c) (t : Fin n) : Bool :=
  match T.bounds upper t with
  | none => false
  | some b => (demands upper (T.label t).axis).all fun d => d.test axes upper o b

private theorem checkBounds_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {T : Table k m c n} {F : Family k axes q} (C : Certified I pc T F)
    {x : Profile k axes q} {o : FreeOrbit k m c} (hx : Realizes I pc x o)
    (sorted : PrecedenceSlots.Sorted pc) (upper : Bool) (t : Fin n) :
    checkBounds T axes upper o t = true ↔
      ∃ p, C.tag (T.label t).axis p = t ∧
        ∀ d ∈ demands upper (T.label t).axis, d.holds upper x (F.profile (T.label t).axis p) := by
  unfold checkBounds
  cases h : T.bounds upper t with
  | none =>
    exact ⟨fun hf => Bool.noConfusion hf, fun ⟨p, hp, _⟩ => (C.empty upper t h ⟨p, hp⟩).elim⟩
  | some b => exact numeric_iff hx sorted F (C.exact upper t b h)

def compareTest (T : Table k m c n) (axes : Fin m → Axis s r c)
    (upper : Bool) (o : FreeOrbit k m c) (targets : List (Fin k)) : Bool :=
  (List.finRange n).any fun t =>
    targets.contains (T.colors (T.label t).axis) &&
      (typeTest T upper o t && checkBounds T axes upper o t)

theorem compareTest_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {T : Table k m c n} {F : Family k axes q} (C : Certified I pc T F)
    {x : Profile k axes q} {o : FreeOrbit k m c} (hx : Realizes I pc x o)
    (sorted : PrecedenceSlots.Sorted pc) (upper : Bool) (targets : List (Fin k)) :
    compareTest T axes upper o targets = true ↔ HasComparison F upper targets x := by
  simp only [compareTest, HasComparison, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, List.contains_iff_mem, C.colors, checkBounds_iff C hx sorted]
  constructor
  · rintro ⟨t, ht, htype, p, hp, h⟩
    exact ⟨_, p, ht, (typeTest_iff C hx upper t p hp).mp htype, h⟩
  · have check (i : Fin m) (p : Point axes q i) (t : Fin n) (hTag : C.tag i p = t)
        (hc : F.color i ∈ targets) (h : Comparison upper i x (F.profile i p)) :
        ∃ t, F.color (T.label t).axis ∈ targets ∧ typeTest T upper o t = true ∧
          ∃ p, C.tag (T.label t).axis p = t ∧
            ∀ d ∈ demands upper (T.label t).axis,
              d.holds upper x (F.profile (T.label t).axis p) := by
      have hi := C.axis i p
      rw [hTag] at hi
      subst i
      exact ⟨t, hc, (typeTest_iff C hx upper t p hTag).mpr h.1, p, hTag, h.2⟩
    rintro ⟨i, p, hc, h⟩
    exact check i p (C.tag i p) rfl hc h

def HasGap (F : Family k axes q) (targets : List (Fin k)) (x : Profile k axes q) : Prop :=
  ∃ (i : Fin m) (p : Point axes q i), F.color i ∈ targets ∧ ¬ (x.lo i).val p ∧ (x.hi i).val p

def gapTest (colors : Fin m → Fin k) (o : FreeOrbit k m c) (targets : List (Fin k)) : Bool :=
  (List.finRange m).any fun i => targets.contains (colors i) && decide ((o.axisOrbit i).gap ≠ .equal)

theorem gapTest_iff {I : Interpretation axes q} {pc : Fin c → Node}
    (F : Family k axes q) {x : Profile k axes q} {o : FreeOrbit k m c}
    (hx : Realizes I pc x o) (targets : List (Fin k)) :
    gapTest F.color o targets = true ↔ HasGap F targets x := by
  simp only [gapTest, HasGap, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    List.contains_iff_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hc, hg⟩
    obtain ⟨_, p, hp, hl⟩ := (cell_gap_iff I i (hx.cells i)).mp hg
    exact ⟨i, p, hc, hl, hp⟩
  · rintro ⟨i, p, hc, hl, hp⟩
    exact ⟨i, hc, (cell_gap_iff I i (hx.cells i)).mpr ⟨x.ordered i, p, hp, hl⟩⟩

def test (T : Table k m c n) (axes : Fin m → Axis s r c)
    (o : FreeOrbit k m c) : Clause k → Bool
  | .b6 src targets => (o.color == src) && compareTest T axes true o targets
  | .b7 src targets => (o.color == src) && compareTest T axes false o targets
  | .b8 src targets => (o.color == src) && gapTest T.colors o targets
  | _ => false

def HasWitness (F : Family k axes q) (x : Profile k axes q) : Clause k → Prop
  | .b6 src targets => x.color = src ∧ HasComparison F true targets x
  | .b7 src targets => x.color = src ∧ HasComparison F false targets x
  | .b8 src targets => x.color = src ∧ HasGap F targets x
  | _ => False

theorem test_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {T : Table k m c n} {F : Family k axes q} (C : Certified I pc T F)
    (sorted : PrecedenceSlots.Sorted pc) {x : Profile k axes q} {o : FreeOrbit k m c}
    (hx : Realizes I pc x o) (cl : Clause k) :
    test T axes o cl = true ↔ HasWitness F x cl := by
  cases cl <;> simp only [test, HasWitness, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq,
    hx.color, compareTest_iff C hx sorted, C.colors, gapTest_iff F hx]

/-- Combine checked protected witnesses with the existing free-orbit pruning. -/
def pruningCertificate (J : Input) {I : Interpretation axes q} {pc : Fin c → Node}
    {T : Table J.colors m c n} {F : Family J.colors axes q} (C : Certified I pc T F)
    (sorted : PrecedenceSlots.Sorted pc) (allowed : FreeOrbit J.colors m c → Bool)
    (forced : Fin J.colors → Fin J.colors → Bool) :
    MixedOrbitPruning.Certified J I pc allowed (fun t u => forced t u = true)
      (MixedOrbitPruning.Tests.ofJoint (MixedOrbitPruning.JointTests.checked I) forced (test T axes)) :=
  MixedOrbitPruning.Certified.ofJoint J (MixedOrbitPruning.JointTests.checked I)
    pc sorted allowed forced (test T axes) (HasWitness F)
    (fun x e => test_iff C sorted (MixedOrbitPruning.index_realizes x) J.clauses[e.val])


/-- Free profiles and actual protected points, before taking integer copies. -/
abbrev Vertex (k : Nat) (axes : Fin m → Axis s r c) (q : Node → Fin s) :=
  Sum (Profile k axes q) ((i : Fin m) × Point axes q i)

def Family.view (F : Family k axes q) : Vertex k axes q → Profile k axes q
  | .inl x => x
  | .inr ⟨i, p⟩ => F.profile i p

private def anchor : Vertex k axes q → Option (Fin m)
  | .inl _ => none
  | .inr p => some p.1

def Family.data (F : Family k axes q) (forced : Fin k → Fin k → Prop) :
    Data (Vertex k axes q) (Fin k) (Fin m) (Point axes q) where
  color x := (F.view x).color
  above x t := (F.view x).above t = true
  below x t := (F.view x).below t = true
  lo x j := ((F.view x).lo j).val
  hi x j := ((F.view x).hi j).val
  anchor := anchor
  anchorGap := by
    intro x j ha
    cases x with
    | inl x => cases ha
    | inr a =>
      obtain ⟨i, p⟩ := a
      have e : i = j := Option.some.inj ha
      subst j
      change Below ((F.profile i p).lo i).val ((F.profile i p).hi i).val
      rw [F.before, F.through]
      exact ⟨fun {_} h => Or.inr h, p, Or.inl rfl, treeLt_irrefl _⟩
  precedes x y := treeLt (F.view x).prec (F.view y).prec
  precedes_irrefl _ := treeLt_irrefl _
  precedes_trans := fun {_ _ _} h g => treeLt_trans h g
  forced := forced

private theorem demands_iff (upper : Bool) (i : Fin m) (x y : Profile k axes q) :
    (∀ d ∈ demands upper i, d.holds upper x y) ↔
      (direction upper treeAxisOrder).lt x.prec y.prec ∧
      (∀ j, (direction upper (cutOrder (axes j).labels q)).le (x.lo j) (y.lo j) ∧
        (direction upper (cutOrder (axes j).labels q)).le (x.hi j) (y.hi j)) ∧
      (direction upper (cutOrder (axes i).labels q)).le (cut x i upper) (cut y i (!upper)) := by
  have same (j : Fin m) (a : Bool) : Demand.cuts j a a ∈ demands upper i := by
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    exact ⟨j, List.mem_finRange _, by cases a <;> simp⟩
  constructor
  · intro H
    exact ⟨H .precedence (by simp [demands]),
      fun j => ⟨H (.cuts j false false) (same j false), H (.cuts j true true) (same j true)⟩,
      H (.cuts i upper (!upper)) (by simp [demands])⟩
  · rintro ⟨hp, hm, ha⟩ d hd
    change d ∈ .precedence :: .cuts i upper (!upper) :: _ at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hp
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ha
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hd
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (hm j).1
    have he : d = .cuts j true true := List.mem_singleton.mp hj
    subst d
    exact (hm j).2

private theorem anchor_right_iff (F : Family k axes q) (forced : Fin k → Fin k → Prop)
    (x : Profile k axes q) (i : Fin m) (p : Point axes q i) :
    (F.data forced).W (.inl x) (.inr ⟨i, p⟩) ↔
      Included (x.hi i).val ((F.profile i p).lo i).val := by
  constructor
  · intro h
    exact h.2 i rfl
  · intro h
    refine ⟨(fun _ h => by cases h), fun j h' => ?_⟩
    have e : i = j := Option.some.inj h'
    subst j
    exact h

private theorem anchor_left_iff (F : Family k axes q) (forced : Fin k → Fin k → Prop)
    (x : Profile k axes q) (i : Fin m) (p : Point axes q i) :
    (F.data forced).W (.inr ⟨i, p⟩) (.inl x) ↔
      Included ((F.profile i p).hi i).val (x.lo i).val := by
  constructor
  · intro h
    exact h.1 i rfl
  · intro h
    refine ⟨fun j h' => ?_, fun _ h => by cases h⟩
    have e : i = j := Option.some.inj h'
    subst j
    exact h

/-- The comparison test uses exactly the reconstruction relation meeting a
protected target, including the anchor constraint on that target's own axis. -/
theorem comparison_iff_Q (F : Family k axes q) (forced : Fin k → Fin k → Prop)
    (x : Profile k axes q) (i : Fin m) (p : Point axes q i) (upper : Bool) :
    Comparison upper i x (F.profile i p) ↔
      if upper then (F.data forced).Q (.inl x) (.inr ⟨i, p⟩)
      else (F.data forced).Q (.inr ⟨i, p⟩) (.inl x) := by
  cases upper <;>
    simp only [Comparison, TypeOrder, demands_iff, Bool.false_eq_true, ite_false, ite_true,
      direction_le, cutOrder_le_iff, cut, Bool.not_false, Bool.not_true, Data.Q,
      anchor_left_iff, anchor_right_iff] <;>
    exact ⟨fun ⟨hp, ht, hm, ha⟩ => ⟨hp, hm, ha, ht⟩, fun ⟨hp, hm, ha, ht⟩ => ⟨hp, ht, hm, ha⟩⟩

/-- A gap at the protected point blocks both anchor conditions. -/
theorem gap_iff_no_W (F : Family k axes q) (forced : Fin k → Fin k → Prop)
    (x : Profile k axes q) (i : Fin m) (p : Point axes q i) :
    (¬ (x.lo i).val p ∧ (x.hi i).val p) ↔
      ¬ (F.data forced).W (.inl x) (.inr ⟨i, p⟩) ∧
      ¬ (F.data forced).W (.inr ⟨i, p⟩) (.inl x) := by
  rw [anchor_right_iff, anchor_left_iff, F.before, F.through]
  have right : Included (x.hi i).val (fun t => treeLt t.val p.val) ↔ ¬ (x.hi i).val p := by
    constructor
    · intro h hp
      exact treeLt_irrefl _ (h hp)
    · intro hp t ht
      rcases treeLt_total t.val p.val with eq | lt | gt
      · exact (hp ((Subtype.ext eq : t = p) ▸ ht)).elim
      · exact lt
      · exact (hp ((x.hi i).property gt ht)).elim
  have left : Included (fun t => t = p ∨ treeLt t.val p.val) (x.lo i).val ↔ (x.lo i).val p := by
    constructor
    · intro h
      exact h (Or.inl rfl)
    · intro h t ht
      rcases ht with rfl | ht
      · exact h
      · exact (x.lo i).property ht h
  classical
  rw [right, left]
  exact ⟨fun ⟨hl, hh⟩ => ⟨fun hn => hn hh, hl⟩, fun ⟨hh, hl⟩ => ⟨hl, Classical.byContradiction hh⟩⟩

/-- Every gap witness satisfies the protected-target B8 requirement of
the reconstruction certificate. -/
theorem gap_excludes_Q (F : Family k axes q) (forced : Fin k → Fin k → Prop)
    (x : Profile k axes q) (i : Fin m) (p : Point axes q i)
    (h : ¬ (x.lo i).val p ∧ (x.hi i).val p) :
    (Sum.inl x : Vertex k axes q) ≠ .inr ⟨i, p⟩ ∧
      ¬ (F.data forced).Q (.inl x) (.inr ⟨i, p⟩) ∧
      ¬ (F.data forced).Q (.inr ⟨i, p⟩) (.inl x) := by
  have gap := (gap_iff_no_W F forced x i p).mp h
  exact ⟨(by intro h; cases h), fun h => gap.1 h.2.2.1, fun h => gap.2 h.2.2.1⟩



/-- A protected source contributes one additional anchored comparison. -/
def protectedDemands (upper : Bool) (source target : Fin m) : List (Demand m) :=
  .cuts source upper (!upper) :: demands upper target

private theorem both_anchors (F : Family k axes q) (forced : Fin k → Fin k → Prop)
    (i j : Fin m) (a : Point axes q i) (b : Point axes q j) :
    (F.data forced).W (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) ↔
      Included ((F.profile i a).hi i).val ((F.profile j b).lo i).val ∧
      Included ((F.profile i a).hi j).val ((F.profile j b).lo j).val := by
  constructor
  · intro h
    exact ⟨h.1 i rfl, h.2 j rfl⟩
  · rintro ⟨l, r⟩
    constructor
    · intro u hu
      have e : i = u := Option.some.inj hu
      subst u
      exact l
    · intro u hu
      have e : j = u := Option.some.inj hu
      subst u
      exact r

private theorem protected_compare_iff_Q (F : Family k axes q) (forced : Fin k → Fin k → Prop)
    (upper : Bool) (i j : Fin m) (a : Point axes q i) (b : Point axes q j) :
    (TypeOrder upper (F.profile i a) (F.profile j b) ∧
        ∀ d ∈ protectedDemands upper i j, d.holds upper (F.profile i a) (F.profile j b)) ↔
      if upper then (F.data forced).Q (.inr ⟨i, a⟩) (.inr ⟨j, b⟩)
      else (F.data forced).Q (.inr ⟨j, b⟩) (.inr ⟨i, a⟩) := by
  have decomp (P : Demand m → Prop) (d : Demand m) (ds : List (Demand m)) :
      (∀ t ∈ d :: ds, P t) ↔ P d ∧ ∀ t ∈ ds, P t := by
    simp only [List.mem_cons]
    exact ⟨fun h => ⟨h _ (Or.inl rfl), fun _ ht => h _ (Or.inr ht)⟩,
      by rintro ⟨h, hd⟩ t (rfl | ht); exact h; exact hd t ht⟩
  simp only [protectedDemands, decomp, demands_iff]
  cases upper <;>
    simp only [TypeOrder, Bool.false_eq_true, ite_false, ite_true, direction_le, cutOrder_le_iff,
      cut, Bool.not_false, Bool.not_true, Demand.holds, Data.Q, both_anchors]
  · exact ⟨fun ⟨hp, hi, ht, hm, hj⟩ => ⟨hp, hm, ⟨hj, hi⟩, ht⟩,
      fun ⟨hp, hm, ⟨hj, hi⟩, ht⟩ => ⟨hp, hi, ht, hm, hj⟩⟩
  · exact ⟨fun ⟨hp, hi, ht, hm, hj⟩ => ⟨hp, hm, ⟨hi, hj⟩, ht⟩,
      fun ⟨hp, hm, ⟨hi, hj⟩, ht⟩ => ⟨hp, hi, ht, hm, hj⟩⟩

def classTypeTest (T : Table k m c n) (upper : Bool)
    (x : Profile k axes q) (t : Fin n) : Bool :=
  let L := T.label t
  let color := T.colors L.axis
  if upper then typeCheck x.color color x.above x.below L.above L.below
  else typeCheck color x.color L.above L.below x.above x.below

private theorem classTypeTest_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {T : Table k m c n} {F : Family k axes q} (H : Certified I pc T F)
    (upper : Bool) (x : Profile k axes q) (t : Fin n) (p : Point axes q (T.label t).axis)
    (hp : H.tag (T.label t).axis p = t) :
    classTypeTest T upper x t = true ↔ TypeOrder upper x (F.profile (T.label t).axis p) := by
  have ha := H.above (T.label t).axis p
  have hb := H.below (T.label t).axis p
  rw [hp] at ha hb
  cases upper <;> simp only [classTypeTest, TypeOrder, Bool.false_eq_true, ite_false, ite_true,
    typeCheck_iff, H.colors, F.color_eq, ha, hb]


def protectedClassAdmits {I : Interpretation axes q} (pc : Fin c → Node)
    (T : Table k m c n) (upper : Bool) (i : Fin m) (x : Profile k axes q) (t : Fin n) : Prop :=
  classTypeTest T upper x t = true ∧
    match T.bounds upper t with
    | none => False
    | some b => ∀ d ∈ protectedDemands upper i (T.label t).axis,
        d.attainable I pc upper x b

/-- Exact B6/B7 reduction for a protected source and one protected target
class. All bounds must be met by the same target point. -/
theorem protectedClassComparison_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {T : Table k m c n} {F : Family k axes q} (H : Certified I pc T F)
    (forced : Fin k → Fin k → Prop) (upper : Bool) (i : Fin m) (a : Point axes q i) (t : Fin n) :
    protectedClassAdmits (I := I) pc T upper i (F.profile i a) t ↔
      ∃ p : Point axes q (T.label t).axis, H.tag (T.label t).axis p = t ∧
        if upper then (F.data forced).Q (.inr ⟨i, a⟩) (.inr ⟨(T.label t).axis, p⟩)
        else (F.data forced).Q (.inr ⟨(T.label t).axis, p⟩) (.inr ⟨i, a⟩) := by
  unfold protectedClassAdmits
  cases hb : T.bounds upper t with
  | none =>
    exact ⟨fun h => h.2.elim, fun ⟨p, hp, _⟩ => (H.empty upper t hb ⟨p, hp⟩).elim⟩
  | some b =>
    have E := H.exact upper t b hb
    have attain : (∀ d ∈ protectedDemands upper i (T.label t).axis,
        d.attainable I pc upper (F.profile i a) b) ↔
        ∃ p : Point axes q (T.label t).axis, H.tag (T.label t).axis p = t ∧
          ∀ d ∈ protectedDemands upper i (T.label t).axis,
            d.holds upper (F.profile i a) (F.profile (T.label t).axis p) := by
      rw [← common_demands F E]
      simp only [attainable_iff E]
    change (_ ∧ (∀ d ∈ protectedDemands upper i (T.label t).axis,
      d.attainable I pc upper (F.profile i a) b)) ↔ _
    rw [attain]
    constructor
    · rintro ⟨hType, p, hp, h⟩
      exact ⟨p, hp, (protected_compare_iff_Q F forced upper i (T.label t).axis a p).mp
        ⟨(classTypeTest_iff H upper _ t p hp).mp hType, h⟩⟩
    · rintro ⟨p, hp, h⟩
      obtain ⟨hType, hd⟩ := (protected_compare_iff_Q F forced upper i (T.label t).axis a p).mpr h
      exact ⟨(classTypeTest_iff H upper _ t p hp).mpr hType, p, hp, hd⟩

end FO2PO.MixedProtectedWitnesses
