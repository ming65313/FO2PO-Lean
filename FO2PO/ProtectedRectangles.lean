import FO2PO.ProtectedPrecedence

/-! Finite separator checks for all components of a forced B3 rectangle. -/
namespace FO2PO.ProtectedRectangles

open ModelPrep OrbitPairs TreeQueries CutOrbits
open MixedFreeOrbits MixedProtectedWitnesses MixedProtectedBounds ProtectedCutPlan
open Reconstruction (Included)
open ProtectedPrecedence (sideType classGuard classGuard_iff guard_iff)

variable {s r m c k n : Nat}

structure Limits (k m c : Nat) where
  above : Fin k → Bool
  below : Fin k → Bool
  lo : Fin m → Fin c
  hi : Fin m → Fin c
  atLeft : Fin m → Fin c
  atRight : Fin m → Fin c

inductive Rectangle (k m c : Nat) where
  | empty (left : Bool)
  | separated (name : Fin c) (strictLeft : Bool) (limits : Limits k m c)

structure Plan (k m c : Nat) where
  forced : Fin k → Fin k → Bool
  rectangle : Fin k → Fin k → Rectangle k m c


/-- The active rectangles are determined by the input's B3 clauses. -/
def Plan.ofInput (J : NormalForm.Input)
    (rectangles : Fin J.colors → Fin J.colors → Rectangle J.colors m c) : Plan J.colors m c :=
  ⟨fun p t => decide (NormalForm.Clause.b3 p t ∈ J.clauses), rectangles⟩

theorem Plan.ofInput_forced_iff (J : NormalForm.Input)
    (rectangles : Fin J.colors → Fin J.colors → Rectangle J.colors m c) (p t : Fin J.colors) :
    (Plan.ofInput J rectangles).forced p t = true ↔ NormalForm.Clause.b3 p t ∈ J.clauses :=
  decide_eq_true_iff

def Rectangle.precedence : Rectangle k m c → ProtectedPrecedence.Separator c
  | .empty left => .empty left
  | .separated j strict _ => .threshold j strict

def Plan.precedence (P : Plan k m c) : ProtectedPrecedence.Plan k c :=
  ⟨P.forced, fun p t => (P.rectangle p t).precedence⟩

private def typeCheck (R : Limits k m c) (left : Bool) (color : Fin k) (ab bl : Fin k → Bool) : Bool :=
  (List.finRange k).all fun t =>
    if left then (!R.above t || ab t) && (!sideType false color ab bl t || R.below t)
    else (!sideType true color ab bl t || R.above t) && (!R.below t || bl t)

private def TypeHolds (R : Limits k m c) (left : Bool) (color : Fin k) (ab bl : Fin k → Bool) : Prop :=
  if left then
    Included (fun t => R.above t = true) (fun t => ab t = true) ∧
    Included (fun t => sideType false color ab bl t = true) (fun t => R.below t = true)
  else
    Included (fun t => sideType true color ab bl t = true) (fun t => R.above t = true) ∧
    Included (fun t => R.below t = true) (fun t => bl t = true)

private theorem typeCheck_iff (R : Limits k m c) (left : Bool) (color : Fin k) (ab bl : Fin k → Bool) :
    typeCheck R left color ab bl = true ↔ TypeHolds R left color ab bl := by
  cases left <;>
    simp only [typeCheck, TypeHolds, Bool.false_eq_true, ite_false, ite_true, List.all_eq_true,
      List.mem_finRange, true_implies, Bool.and_eq_true, guard_iff, Included, forall_and]

structure CutLimit (m c : Nat) where
  axis : Fin m
  hi : Bool
  name : Fin c

/-- Both cut coordinates must be monotone. For each anchored condition,
one side checks every point and the other checks only points on that axis. -/
def cutLimits (R : Limits k m c) (left : Bool) (anchor : Option (Fin m)) : List (CutLimit m c) :=
  (List.finRange m).flatMap fun i =>
    [⟨i, false, R.lo i⟩, ⟨i, true, R.hi i⟩, ⟨i, left, if left then R.atRight i else R.atLeft i⟩] ++
    (if anchor = some i then [⟨i, left, if left then R.atLeft i else R.atRight i⟩] else [])

variable {axes : Fin m → Axis s r c} {q : Node → Fin s}

private def CutLimit.cut (L : CutLimit m c) (x : Profile k axes q) : Cut (axes L.axis).labels q :=
  if L.hi then x.hi L.axis else x.lo L.axis

private def CutLimit.Holds (L : CutLimit m c) (I : Interpretation axes q) (left : Bool)
    (x : Profile k axes q) : Prop :=
  (direction left (cutOrder (axes L.axis).labels q)).le (L.cut x) (I.namedCut L.axis L.name)

private def CutLimit.code (L : CutLimit m c) (o : FreeOrbit k m c) : CutSlot c :=
  if L.hi then (o.axisOrbit L.axis).hiSlot else (o.axisOrbit L.axis).loSlot

private def CutLimit.bound (L : CutLimit m c) (b : Bounds m c) : Fin c :=
  (if L.hi then b.hi L.axis else b.lo L.axis).bound

private def CutLimit.compare (L : CutLimit m c) (axes : Fin m → Axis s r c) (left : Bool)
    (v : Nat) : Bool :=
  if left then decide (v ≤ namedLevel (axes L.axis) L.name)
  else decide (namedLevel (axes L.axis) L.name ≤ v)

private theorem CutLimit.compare_iff (L : CutLimit m c) (I : Interpretation axes q) (left : Bool)
    {v : Nat} {A : Cut (axes L.axis).labels q}
    (H : Location (cutOrder (axes L.axis).labels q) A (I.namedCut L.axis L.name)
      v (namedLevel (axes L.axis) L.name)) :
    L.compare axes left v = true ↔ (direction left (cutOrder (axes L.axis).labels q)).le
      A (I.namedCut L.axis L.name) := by
  refine Iff.trans ?_ (H.direction_le_iff left)
  cases left <;> simp [CutLimit.compare]

private def freeCutCheck (axes : Fin m → Axis s r c) (left : Bool) (o : FreeOrbit k m c)
    (L : CutLimit m c) : Bool :=
  L.compare axes left (cutLevel (axes L.axis) (L.code o))

private theorem freeCutCheck_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {x : Profile k axes q} {o : FreeOrbit k m c} (h : Realizes I pc x o) (left : Bool) (L : CutLimit m c) :
    freeCutCheck axes left o L = true ↔ L.Holds I left x := by
  have loc := cell_location I L.axis L.name (h.cells L.axis)
  unfold freeCutCheck CutLimit.Holds CutLimit.cut CutLimit.code
  cases hh : L.hi
  · exact L.compare_iff I left (by simpa only [hh, Bool.false_eq_true, ite_false] using loc.1)
  · exact L.compare_iff I left (by simpa only [hh, ite_true] using loc.2)

private def protectedCutCheck (axes : Fin m → Axis s r c) (left : Bool) (b : Bounds m c)
    (L : CutLimit m c) : Bool :=
  L.compare axes left (namedLevel (axes L.axis) (L.bound b))

private theorem protectedCutCheck_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {i : Fin m} {P : Point axes q i → Prop} {f : Point axes q i → Profile k axes q}
    {left : Bool} {b : Bounds m c} (E : Exact I pc P f left b) (L : CutLimit m c) :
    protectedCutCheck axes left b L = true ↔ ∀ a, P a → L.Holds I left (f a) := by
  have ex : FreeOrbitBounds.ExactBound (direction left (cutOrder (axes L.axis).labels q))
      (image P (fun a => L.cut (f a)))
      ⟨I.namedCut L.axis (L.bound b), (if L.hi then b.hi L.axis else b.lo L.axis).attained⟩ := by
    cases hh : L.hi
    · simpa only [CutLimit.cut, CutLimit.bound, hh, Bool.false_eq_true, ite_false] using! E.lo L.axis
    · simpa only [CutLimit.cut, CutLimit.bound, hh, ite_true] using! E.hi L.axis
  rw [protectedCutCheck, L.compare_iff I left (named_cut_location I L.axis (L.bound b) L.name)]
  exact ⟨fun h a ha => direction_trans_le (ex.bounds _ ⟨a, ha, rfl⟩) h,
    fun h => ex.least _ (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)⟩

private def Limits.Holds (R : Limits k m c) (I : Interpretation axes q) (left : Bool)
    (x : Profile k axes q) (anchor : Option (Fin m)) : Prop :=
  TypeHolds R left x.color x.above x.below ∧
  ∀ L ∈ cutLimits R left anchor, L.Holds I left x

def Rectangle.Holds (R : Rectangle k m c) (I : Interpretation axes q) (left : Bool)
    (x : Profile k axes q) (anchor : Option (Fin m)) : Prop :=
  match R with
  | .empty _ => True
  | .separated _ _ limits => limits.Holds I left x anchor

private def classCheck (axes : Fin m → Axis s r c) (T : Table k m c n) (R : Rectangle k m c)
    (left : Bool) (t : Fin n) : Bool :=
  match R, T.bounds left t with
  | .separated _ _ limits, some b =>
    let l := T.label t
    typeCheck limits left (T.colors l.axis) l.above l.below &&
    (cutLimits limits left (some l.axis)).all (protectedCutCheck axes left b)
  | _, _ => true

private theorem classCheck_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {T : Table k m c n} {F : Family k axes q} (H : Certified I pc T F)
    (R : Rectangle k m c) (left : Bool) (t : Fin n) :
    classCheck axes T R left t = true ↔
      ∀ a : Point axes q (T.label t).axis, H.tag (T.label t).axis a = t →
        R.Holds I left (F.profile (T.label t).axis a) (some (T.label t).axis) := by
  cases hb : T.bounds left t with
  | none =>
    refine ⟨fun _ a ha => (H.empty left t hb ⟨a, ha⟩).elim, fun _ => ?_⟩
    cases R <;> simp [classCheck, hb]
  | some b =>
    cases R with
    | empty _ => simp [classCheck, Rectangle.Holds]
    | separated _ _ L =>
      have E := H.exact left t b hb
      have types (a : Point axes q (T.label t).axis) (ha : H.tag (T.label t).axis a = t) :
          TypeHolds L left (F.profile (T.label t).axis a).color (F.profile (T.label t).axis a).above
            (F.profile (T.label t).axis a).below ↔
          TypeHolds L left (T.colors (T.label t).axis) (T.label t).above (T.label t).below := by
        rw [H.above, H.below, ha, F.color_eq, H.colors]
      simp only [classCheck, hb, Rectangle.Holds, Limits.Holds, Bool.and_eq_true, List.all_eq_true,
        typeCheck_iff, protectedCutCheck_iff E]
      constructor
      · rintro ⟨ht, hc⟩ a ha
        exact ⟨(types a ha).mpr ht, fun d hd => hc d hd a ha⟩
      · intro h
        obtain ⟨a, ha⟩ := E.present
        exact ⟨(types a ha).mp (h a ha).1, fun d hd u hu => (h u hu).2 d hd⟩

private def Extras (P : Plan k m c) (I : Interpretation axes q) (x : Profile k axes q)
    (anchor : Option (Fin m)) : Prop :=
  ∀ p t, P.forced p t = true →
    (sideType true x.color x.above x.below p = true → (P.rectangle p t).Holds I true x anchor) ∧
    (sideType false x.color x.above x.below t = true → (P.rectangle p t).Holds I false x anchor)

/-- Profiles contribute their actual anchor on protected axes. A free
profile has no anchor and checks the universal sides of the endpoint limits. -/
def Admissible (P : Plan k m c) (I : Interpretation axes q) (pc : Fin c → Node) (x : Profile k axes q)
    (anchor : Option (Fin m)) : Prop :=
  ProtectedPrecedence.Admissible P.precedence pc x ∧ Extras P I x anchor

def protectedCheck (axes : Fin m → Axis s r c) (P : Plan k m c) (T : Table k m c n) : Bool :=
  (List.finRange k).all fun p => (List.finRange k).all fun t => !P.forced p t ||
    (classGuard T true p (classCheck axes T (P.rectangle p t) true) &&
      classGuard T false t (classCheck axes T (P.rectangle p t) false))

private theorem protectedCheck_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {T : Table k m c n} {F : Family k axes q} (H : Certified I pc T F) (P : Plan k m c) :
    protectedCheck axes P T = true ↔ ∀ i a, Extras P I (F.profile i a) (some i) := by
  have side (R : Rectangle k m c) (left : Bool) (p : Fin k) :=
    classGuard_iff H left p (classCheck axes T R left)
      (fun i x => R.Holds I left x (some i)) (classCheck_iff H R left)
  simp only [protectedCheck, List.all_eq_true, List.mem_finRange, true_implies, guard_iff,
    Bool.and_eq_true, side, Extras]
  exact ⟨fun h i a p t hp => ⟨(h p t hp).1 i a, (h p t hp).2 i a⟩,
    fun h p t hp => ⟨fun i a => (h i a p t hp).1, fun i a => (h i a p t hp).2⟩⟩

theorem protected_admissible {I : Interpretation axes q} {pc : Fin c → Node}
    {T : Table k m c n} {F : Family k axes q} (H : Certified I pc T F) (P : Plan k m c)
    (checks : protectedCheck axes P T = true)
    (precedence : ∀ i a, ProtectedPrecedence.Admissible P.precedence pc (F.profile i a)) :
    ∀ i a, Admissible P I pc (F.profile i a) (some i) :=
  fun i a => ⟨precedence i a, (protectedCheck_iff H P).mp checks i a⟩

theorem protectedCheck_of_admissible {I : Interpretation axes q} {pc : Fin c → Node}
    {T : Table k m c n} {F : Family k axes q} (H : Certified I pc T F) (P : Plan k m c)
    (accepted : ∀ i a, Admissible P I pc (F.profile i a) (some i)) :
    protectedCheck axes P T = true :=
  (protectedCheck_iff H P).mpr (fun i a => (accepted i a).2)

theorem separated_holds_left (I : Interpretation axes q) (x : Profile k axes q)
    (anchor : Option (Fin m)) (j : Fin c) (strict : Bool) (L : Limits k m c)
    (ab : ∀ t, L.above t = true → x.above t = true)
    (bl : ∀ t, sideType false x.color x.above x.below t = true → L.below t = true)
    (lo : ∀ i, Included (x.lo i).val (I.namedCut i (L.lo i)).val)
    (hi : ∀ i, Included (x.hi i).val (I.namedCut i (L.hi i)).val)
    (left : ∀ i, anchor = some i → Included (x.hi i).val (I.namedCut i (L.atLeft i)).val)
    (right : ∀ i, Included (x.hi i).val (I.namedCut i (L.atRight i)).val) :
    (Rectangle.separated j strict L).Holds I true x anchor := by
  refine ⟨⟨fun {_} h => ab _ h, fun {_} h => bl _ h⟩, ?_⟩
  intro e he
  obtain ⟨i, _, he⟩ := List.mem_flatMap.mp he
  rcases List.mem_append.mp he with base | extra
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at base
    rcases base with rfl | rfl | rfl
    · exact cutOrder_le_iff.mpr (lo i)
    · exact cutOrder_le_iff.mpr (hi i)
    · exact cutOrder_le_iff.mpr (right i)
  · split at extra
    · rename_i h
      have eq := List.mem_singleton.mp extra
      subst e
      exact cutOrder_le_iff.mpr (left i h)
    · simp at extra

theorem separated_holds_right (I : Interpretation axes q) (x : Profile k axes q)
    (anchor : Option (Fin m)) (j : Fin c) (strict : Bool) (L : Limits k m c)
    (ab : ∀ t, sideType true x.color x.above x.below t = true → L.above t = true)
    (bl : ∀ t, L.below t = true → x.below t = true)
    (lo : ∀ i, Included (I.namedCut i (L.lo i)).val (x.lo i).val)
    (hi : ∀ i, Included (I.namedCut i (L.hi i)).val (x.hi i).val)
    (left : ∀ i, Included (I.namedCut i (L.atLeft i)).val (x.lo i).val)
    (right : ∀ i, anchor = some i → Included (I.namedCut i (L.atRight i)).val (x.lo i).val) :
    (Rectangle.separated j strict L).Holds I false x anchor := by
  refine ⟨⟨fun {_} h => ab _ h, fun {_} h => bl _ h⟩, ?_⟩
  intro e he
  obtain ⟨i, _, he⟩ := List.mem_flatMap.mp he
  rcases List.mem_append.mp he with base | extra
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at base
    rcases base with rfl | rfl | rfl
    · exact (direction_le false ..).mpr (cutOrder_le_iff.mpr (lo i))
    · exact (direction_le false ..).mpr (cutOrder_le_iff.mpr (hi i))
    · exact (direction_le false ..).mpr (cutOrder_le_iff.mpr (left i))
  · split at extra
    · rename_i h
      have eq := List.mem_singleton.mp extra
      subst e
      exact (direction_le false ..).mpr (cutOrder_le_iff.mpr (right i h))
    · simp at extra

private def freeSide (axes : Fin m → Axis s r c) (R : Rectangle k m c) (left : Bool)
    (o : FreeOrbit k m c) : Bool :=
  match R with
  | .empty _ => true
  | .separated _ _ limits =>
    typeCheck limits left o.color o.above o.below &&
    (cutLimits limits left none).all (freeCutCheck axes left o)

private theorem freeSide_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {x : Profile k axes q} {o : FreeOrbit k m c} (h : Realizes I pc x o) (R : Rectangle k m c) (left : Bool) :
    freeSide axes R left o = true ↔ R.Holds I left x none := by
  cases R <;> simp [freeSide, Rectangle.Holds, Limits.Holds, typeCheck_iff, freeCutCheck_iff h,
    h.color, h.above, h.below, List.all_eq_true]

def freeCheck (axes : Fin m → Axis s r c) (P : Plan k m c) (o : FreeOrbit k m c) : Bool :=
  ProtectedPrecedence.freeCheck P.precedence o &&
  (List.finRange k).all fun p => (List.finRange k).all fun t => !P.forced p t ||
    ((!sideType true o.color o.above o.below p || freeSide axes (P.rectangle p t) true o) &&
      (!sideType false o.color o.above o.below t || freeSide axes (P.rectangle p t) false o))

theorem freeCheck_iff {I : Interpretation axes q} {pc : Fin c → Node}
    {x : Profile k axes q} {o : FreeOrbit k m c}
    (sorted : PrecedenceSlots.Sorted pc) (h : Realizes I pc x o) (P : Plan k m c) :
    freeCheck axes P o = true ↔ Admissible P I pc x none := by
  simp only [freeCheck, Admissible, Extras, ProtectedPrecedence.freeCheck_iff sorted h, List.all_eq_true,
    List.mem_finRange, true_implies, guard_iff, Bool.and_eq_true, freeSide_iff h, h.color, h.above, h.below]

def filter (axes : Fin m → Axis s r c) (P : Plan k m c) (allowed : FreeOrbit k m c → Bool)
    (o : FreeOrbit k m c) : Bool := allowed o && freeCheck axes P o

theorem domain_admissible {I : Interpretation axes q} {pc : Fin c → Node}
    {allowed : FreeOrbit k m c → Bool} (P : Plan k m c) (sorted : PrecedenceSlots.Sorted pc)
    (x : MixedOrbitPruning.Domain I pc (filter axes P allowed)) : Admissible P I pc x.val none := by
  let i := MixedOrbitPruning.index x
  have h := List.getElem_mem (l := MixedOrbitPruning.entries axes (filter axes P allowed)) i.isLt
  have hfilter := (List.mem_filter.mp h).2
  apply (freeCheck_iff sorted (MixedOrbitPruning.index_realizes x) P).mp
  change (_ && _) = true at hfilter
  simp only [Bool.and_eq_true] at hfilter
  exact hfilter.2

private theorem in_limits {R : Limits k m c} {left : Bool} {anchor : Option (Fin m)}
    (i : Fin m) :
    (⟨i, false, R.lo i⟩ : CutLimit m c) ∈ cutLimits R left anchor ∧
    (⟨i, true, R.hi i⟩ : CutLimit m c) ∈ cutLimits R left anchor ∧
    (⟨i, left, if left then R.atRight i else R.atLeft i⟩ : CutLimit m c) ∈ cutLimits R left anchor ∧
    (anchor = some i → (⟨i, left, if left then R.atLeft i else R.atRight i⟩ : CutLimit m c) ∈
      cutLimits R left anchor) := by
  simp only [cutLimits]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _ (by simp)⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _ (by simp)⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _ (by simp)⟩
  · intro h
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_right _ (by simp [h])⟩

private theorem CutLimit.left_iff {I : Interpretation axes q} {x : Profile k axes q} {L : CutLimit m c} :
    L.Holds I true x ↔ Included (L.cut x).val (I.namedCut L.axis L.name).val := cutOrder_le_iff

private theorem CutLimit.right_iff {I : Interpretation axes q} {x : Profile k axes q} {L : CutLimit m c} :
    L.Holds I false x ↔ Included (I.namedCut L.axis L.name).val (L.cut x).val := by
  unfold CutLimit.Holds
  rw [direction_le]
  exact cutOrder_le_iff

private theorem joinCuts {I : Interpretation axes q} {x y : Profile k axes q} {i : Fin m} {j : Fin c}
    (a b : Bool) (hx : (⟨i, a, j⟩ : CutLimit m c).Holds I true x)
    (hy : (⟨i, b, j⟩ : CutLimit m c).Holds I false y) :
    Included (if a then x.hi i else x.lo i).val (if b then y.hi i else y.lo i).val :=
  (CutLimit.left_iff.mp hx).trans (CutLimit.right_iff.mp hy)

private theorem limits_Q {I : Interpretation axes q} {P : Plan k m c}
    {F : Family k axes q} {x y : Vertex k axes q} (R : Limits k m c)
    (hx : R.Holds I true (F.view x) ((F.data (fun p t => P.forced p t = true)).anchor x))
    (hy : R.Holds I false (F.view y) ((F.data (fun p t => P.forced p t = true)).anchor y))
    (prec : (F.data (fun p t => P.forced p t = true)).precedes x y) :
    (F.data (fun p t => P.forced p t = true)).Q x y := by
  let B := F.data (fun p t => P.forced p t = true)
  have tx := hx.1
  have ty := hy.1
  simp only [TypeHolds, Bool.false_eq_true, ite_false, ite_true, sideType, Bool.or_eq_true, beq_iff_eq] at tx ty
  refine ⟨⟨ty.1.trans tx.1, tx.2.trans ty.2⟩, ?_, ?_, prec⟩
  · intro i
    have L := in_limits (R := R) (left := true) (anchor := B.anchor x) i
    have U := in_limits (R := R) (left := false) (anchor := B.anchor y) i
    exact ⟨joinCuts false false (hx.2 _ L.1) (hy.2 _ U.1),
      joinCuts true true (hx.2 _ L.2.1) (hy.2 _ U.2.1)⟩
  · constructor
    · intro i hi
      have L := in_limits (R := R) (left := true) (anchor := B.anchor x) i
      have U := in_limits (R := R) (left := false) (anchor := B.anchor y) i
      exact joinCuts true false (hx.2 _ (L.2.2.2 hi)) (hy.2 _ U.2.2.1)
    · intro i hi
      have L := in_limits (R := R) (left := true) (anchor := B.anchor x) i
      have U := in_limits (R := R) (left := false) (anchor := B.anchor y) i
      exact joinCuts true false (hx.2 _ L.2.2.1) (hy.2 _ (U.2.2.2 hi))

/-- The named separators jointly imply all four components of Q. -/
theorem Q_of_F {I : Interpretation axes q} {pc : Fin c → Node} {P : Plan k m c}
    {F : Family k axes q} {x y : Vertex k axes q}
    (hx : Admissible P I pc (F.view x) ((F.data (fun p t => P.forced p t = true)).anchor x))
    (hy : Admissible P I pc (F.view y) ((F.data (fun p t => P.forced p t = true)).anchor y))
    (forced : (F.data (fun p t => P.forced p t = true)).F x y) :
    (F.data (fun p t => P.forced p t = true)).Q x y := by
  obtain ⟨p, t, hl, hr, hp⟩ := forced
  have left : sideType true (F.view x).color (F.view x).above (F.view x).below p = true := by
    simpa only [sideType, beq_iff_eq, Bool.or_eq_true, ite_true, Reconstruction.Data.afterTypes,
      Family.data] using hl
  have right : sideType false (F.view y).color (F.view y).above (F.view y).below t = true := by
    simpa only [sideType, beq_iff_eq, Bool.or_eq_true, Bool.false_eq_true, ite_false,
      Reconstruction.Data.beforeTypes, Family.data] using hr
  have px := (hx.1 p t hp).1 left
  have py := (hy.1 p t hp).2 right
  change (P.rectangle p t).precedence.Holds pc true (F.view x).prec at px
  change (P.rectangle p t).precedence.Holds pc false (F.view y).prec at py
  cases e : P.rectangle p t with
  | empty side =>
    rw [e] at px py
    cases side
    · exact (py rfl).elim
    · exact (px rfl).elim
  | separated j strict R =>
    have cx := (hx.2 p t hp).1 left
    have cy := (hy.2 p t hp).2 right
    rw [e] at px py cx cy
    exact limits_Q R cx cy ((Rectangle.separated j strict R).precedence.precedes pc px py)

end FO2PO.ProtectedRectangles
