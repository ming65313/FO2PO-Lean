import FO2PO.MixedProtectedWitnesses

/-! Check the strict precedence component of each forced B3 rectangle using
the existing protected-class extrema and the free precedence slots. -/
namespace FO2PO.ProtectedPrecedence

open ModelPrep OrbitPairs TreeQueries TreeQueryCompiler
open MixedFreeOrbits MixedProtectedWitnesses ProtectedCutPlan CutOrbits
open MixedProtectedBounds (direction)
open FreeOrbitBounds (ExactBound)

variable {s r m c k n : Nat}

inductive Separator (c : Nat) where
  | empty (left : Bool)
  | threshold (name : Fin c) (strictLeft : Bool)

structure Plan (k c : Nat) where
  forced : Fin k → Fin k → Bool
  separator : Fin k → Fin k → Separator c

/-- On the left use the color or an above type. On the right use the color
or a below type. -/
def sideType (left : Bool) (color : Fin k) (above below : Fin k → Bool) (p : Fin k) : Bool :=
  (color == p) || (if left then above else below) p

private def strictOn (left strictLeft : Bool) : Bool := left == strictLeft

private def compareCode (left strict : Bool) (x a : Nat) : Bool :=
  (if left then decide (x < a) else decide (a < x)) || (!strict && (x == a))

private def comparison {X : Type} (O : AxisOrder X) (strict : Bool) (x a : X) : Prop :=
  if strict then O.lt x a else O.le x a

private theorem compareCode_iff (left strict : Bool) (x a : Nat) (v b : Node)
    (lt : x < a ↔ treeLt v b) (gt : a < x ↔ treeLt b v) (eq : x = a ↔ v = b) :
    compareCode left strict x a = true ↔ comparison (direction left treeAxisOrder) strict v b := by
  cases left <;> cases strict <;>
    simp [compareCode, comparison, direction, orientedOrder, AxisOrder.le, treeAxisOrder,
      lt, gt, eq, or_comm]

def Separator.Holds (S : Separator c) (pc : Fin c → Node) (left : Bool) (v : Node) : Prop :=
  match S with
  | .empty other => left ≠ other
  | .threshold j strictLeft => comparison (direction left treeAxisOrder) (strictOn left strictLeft) v (pc j)

private theorem comparison_of_bound {X : Type} {O : AxisOrder X} {P : X → Prop}
    {b : Summary X} (H : ExactBound O P b) (strict : Bool) (a : X) :
    comparison O (strict && b.attained) b.bound a ↔ ∀ v, P v → comparison O strict v a := by
  cases strict
  · refine ⟨?_, H.least a⟩
    intro h v hv
    rcases h with e | lt
    · exact e ▸ H.bounds v hv
    · exact Or.inr (O.lt_of_le_lt (H.bounds v hv) lt)
  · cases hb : b.attained
    · simp only [Bool.true_and, comparison, Bool.false_eq_true]
      constructor
      · intro h v hv
        rcases h with e | hlt
        · have hle := H.bounds v hv
          rcases hle with he | hlt
          · have hm := H.attained.mpr (he ▸ hv)
            rw [hb] at hm
            contradiction
          · exact e ▸ hlt
        · exact O.lt_of_le_lt (H.bounds v hv) hlt
      · intro h
        exact H.least a (fun v hv => Or.inr (h v hv))
    · simp only [Bool.true_and, comparison, ite_true]
      exact ⟨fun h v hv => O.lt_of_le_lt (H.bounds v hv) h, fun h => h _ (H.attained.mp hb)⟩

private theorem index_lt_iff (pc : Fin c → Node) (sorted : PrecedenceSlots.Sorted pc)
    (i j : Fin c) : i.val < j.val ↔ treeLt (pc i) (pc j) := by
  refine ⟨sorted i j, fun h => ?_⟩
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact lt
  · exact (treeLt_irrefl _ (Fin.ext eq ▸ h)).elim
  · exact (treeLt_irrefl _ (treeLt_trans h (sorted j i gt))).elim

private theorem index_eq_iff (pc : Fin c → Node) (sorted : PrecedenceSlots.Sorted pc)
    (i j : Fin c) : i.val = j.val ↔ pc i = pc j := by
  refine ⟨fun h => congrArg pc (Fin.ext h), fun h => ?_⟩
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact (treeLt_irrefl _ (h ▸ sorted i j lt)).elim
  · exact eq
  · exact (treeLt_irrefl _ (h ▸ sorted j i gt)).elim

/-- An empty class imposes no bound. For an occupied class the attained
flag decides equality at a strict threshold. -/
def protectedBound (S : Separator c) (left : Bool) (b : Option (Bounds m c)) : Bool :=
  match b with
  | none => true
  | some b =>
    match S with
    | .empty other => left != other
    | .threshold j strictLeft =>
      compareCode left (strictOn left strictLeft && b.precedence.attained) b.precedence.bound.val j.val

private theorem bound_iff {axes : Fin m → Axis s r c} {q : Node → Fin s}
    {I : Interpretation axes q} {pc : Fin c → Node} {T : Table k m c n} {F : Family k axes q}
    (H : Certified I pc T F) (sorted : PrecedenceSlots.Sorted pc)
    (S : Separator c) (left : Bool) (t : Fin n) :
    protectedBound S left (T.bounds left t) = true ↔
      ∀ a : Point axes q (T.label t).axis, H.tag (T.label t).axis a = t →
        S.Holds pc left (F.profile (T.label t).axis a).prec := by
  cases hb : T.bounds left t with
  | none =>
    exact ⟨fun _ a ha => (H.empty left t hb ⟨a, ha⟩).elim, fun _ => rfl⟩
  | some b =>
    have E := H.exact left t b hb
    cases S with
    | empty other =>
      simp only [protectedBound, bne_iff_ne, Separator.Holds]
      exact ⟨fun h _ _ => h, fun h => let ⟨a, ha⟩ := E.present; h a ha⟩
    | threshold j strictLeft =>
      simp only [protectedBound, Separator.Holds]
      rw [compareCode_iff left _ _ _ _ _
        (index_lt_iff pc sorted ..) (index_lt_iff pc sorted ..) (index_eq_iff pc sorted ..),
        comparison_of_bound E.precedence]
      refine ⟨fun h a ha => h _ ⟨a, ha, rfl⟩, ?_⟩
      rintro h v ⟨a, ha, hv⟩
      rw [← hv]
      exact h a ha


/-- Route a class-level test to all actual marked points of the indicated
side. A certified tag supplies both the axis and the profile's type bits. -/
def classGuard (T : Table k m c n) (left : Bool) (p : Fin k) (test : Fin n → Bool) : Bool :=
  (List.finRange n).all fun t =>
    !sideType left (T.colors (T.label t).axis) (T.label t).above (T.label t).below p || test t

theorem guard_iff (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> simp

theorem classGuard_iff {axes : Fin m → Axis s r c} {q : Node → Fin s}
    {I : Interpretation axes q} {pc : Fin c → Node} {T : Table k m c n} {F : Family k axes q}
    (H : Certified I pc T F) (left : Bool) (p : Fin k) (test : Fin n → Bool)
    (holds : Fin m → Profile k axes q → Prop)
    (check : ∀ t, test t = true ↔
      ∀ a : Point axes q (T.label t).axis, H.tag (T.label t).axis a = t →
        holds (T.label t).axis (F.profile (T.label t).axis a)) :
    classGuard T left p test = true ↔
      ∀ i a, sideType left (F.profile i a).color (F.profile i a).above (F.profile i a).below p = true →
        holds i (F.profile i a) := by
  simp only [classGuard, List.all_eq_true, List.mem_finRange, true_implies, guard_iff, check]
  have profile_matches (i : Fin m) (a : Point axes q i) :
      sideType left (F.profile i a).color (F.profile i a).above (F.profile i a).below p =
        sideType left (T.colors (T.label (H.tag i a)).axis) (T.label (H.tag i a)).above
          (T.label (H.tag i a)).below p := by
    rw [H.axis i a, H.colors, F.color_eq i a, H.above i a, H.below i a]
  constructor
  · intro all i a ha
    have hm := ha
    rw [profile_matches] at hm
    generalize ht : H.tag i a = t at hm
    have haxis : (T.label t).axis = i := ht ▸ H.axis i a
    subst i
    exact all t hm a ht
  · intro spec t ht a ha
    apply spec (T.label t).axis a
    rw [profile_matches, ha]
    exact ht

private def classCheck (T : Table k m c n) (S : Separator c) (left : Bool) (p : Fin k) : Bool :=
  classGuard T left p (fun t => protectedBound S left (T.bounds left t))

private def classSpec {axes : Fin m → Axis s r c} {q : Node → Fin s} {pc : Fin c → Node}
    (F : Family k axes q) (S : Separator c) (left : Bool) (p : Fin k) : Prop :=
  ∀ i a, sideType left (F.profile i a).color (F.profile i a).above (F.profile i a).below p = true →
    S.Holds pc left (F.profile i a).prec

private theorem classCheck_iff {axes : Fin m → Axis s r c} {q : Node → Fin s}
    {I : Interpretation axes q} {pc : Fin c → Node} {T : Table k m c n} {F : Family k axes q}
    (H : Certified I pc T F) (sorted : PrecedenceSlots.Sorted pc)
    (S : Separator c) (left : Bool) (p : Fin k) :
    classCheck T S left p = true ↔ classSpec (pc := pc) F S left p :=
  classGuard_iff H left p _ (fun _ x => S.Holds pc left x.prec) (bound_iff H sorted S left)

def protectedCheck (P : Plan k c) (T : Table k m c n) : Bool :=
  (List.finRange k).all fun p => (List.finRange k).all fun t => !P.forced p t ||
    (classCheck T (P.separator p t) true p && classCheck T (P.separator p t) false t)

/-- The precedence constraints imposed on any profile by the chosen
separators. The same predicate applies to protected and free profiles. -/
def Admissible {axes : Fin m → Axis s r c} {q : Node → Fin s}
    (P : Plan k c) (pc : Fin c → Node) (x : Profile k axes q) : Prop :=
  ∀ p t, P.forced p t = true →
    (sideType true x.color x.above x.below p = true → (P.separator p t).Holds pc true x.prec) ∧
    (sideType false x.color x.above x.below t = true → (P.separator p t).Holds pc false x.prec)

theorem protectedCheck_iff {axes : Fin m → Axis s r c} {q : Node → Fin s}
    {I : Interpretation axes q} {pc : Fin c → Node} {T : Table k m c n} {F : Family k axes q}
    (H : Certified I pc T F) (sorted : PrecedenceSlots.Sorted pc) (P : Plan k c) :
    protectedCheck P T = true ↔ ∀ i a, Admissible P pc (F.profile i a) := by
  simp only [protectedCheck, List.all_eq_true, List.mem_finRange, true_implies, guard_iff,
    Bool.and_eq_true, classCheck_iff H sorted, classSpec, Admissible]
  exact ⟨fun h i a p t hp => ⟨(h p t hp).1 i a, (h p t hp).2 i a⟩,
    fun h p t hp => ⟨fun i a => (h i a p t hp).1, fun i a => (h i a p t hp).2⟩⟩

private def namedSlot (j : Fin c) : Fin (2 * c + 1) :=
  ⟨2 * j.val + 1, by have := j.isLt; omega⟩

private theorem named_cell (pc : Fin c → Node) (j : Fin c) :
    PrecedenceSlots.Cell pc (namedSlot j) (pc j) := by
  have h : (2 * j.val + 1) % 2 ≠ 0 := by omega
  simpa only [PrecedenceSlots.Cell, namedSlot, h, ite_false] using
    (show ∃ i, i.val = (2 * j.val + 1) / 2 ∧ pc j = pc i from ⟨j, by omega, rfl⟩)

private theorem slot_compares (pc : Fin c → Node) (sorted : PrecedenceSlots.Sorted pc)
    {s : Fin (2 * c + 1)} {v : Node} (hv : PrecedenceSlots.Cell pc s v) (j : Fin c) :
    (s.val < (namedSlot j).val ↔ treeLt v (pc j)) ∧
    ((namedSlot j).val < s.val ↔ treeLt (pc j) v) ∧
    (s.val = (namedSlot j).val ↔ v = pc j) := by
  have cell := named_cell pc j
  have below := fun h => PrecedenceSlots.cells_lt pc sorted h hv cell
  have above := fun h => PrecedenceSlots.cells_lt pc sorted h cell hv
  have equal (h : s.val = (namedSlot j).val) : v = pc j := by
    have e : s = namedSlot j := Fin.ext h
    subst s
    have odd : (2 * j.val + 1) % 2 ≠ 0 := by omega
    simp only [PrecedenceSlots.Cell, namedSlot, odd, ite_false] at hv
    obtain ⟨i, hi, e⟩ := hv
    exact e.trans (congrArg pc (Fin.ext (by omega)))
  refine ⟨⟨below, ?_⟩, ⟨above, ?_⟩, ⟨equal, ?_⟩⟩
  · intro h
    rcases Nat.lt_trichotomy s.val (namedSlot j).val with lt | eq | gt
    · exact lt
    · exact (treeLt_irrefl _ (equal eq ▸ h)).elim
    · exact (treeLt_irrefl _ (treeLt_trans h (above gt))).elim
  · intro h
    rcases Nat.lt_trichotomy s.val (namedSlot j).val with lt | eq | gt
    · exact (treeLt_irrefl _ (treeLt_trans h (below lt))).elim
    · exact (treeLt_irrefl _ (equal eq ▸ h)).elim
    · exact gt
  · intro h
    rcases Nat.lt_trichotomy s.val (namedSlot j).val with lt | eq | gt
    · exact (treeLt_irrefl _ (h ▸ below lt)).elim
    · exact eq
    · exact (treeLt_irrefl _ (h ▸ above gt)).elim

def freeBound (S : Separator c) (left : Bool) (s : Fin (2 * c + 1)) : Bool :=
  match S with
  | .empty other => left != other
  | .threshold j strictLeft => compareCode left (strictOn left strictLeft) s.val (namedSlot j).val

theorem freeBound_iff (S : Separator c) (left : Bool) {pc : Fin c → Node}
    (sorted : PrecedenceSlots.Sorted pc) {s : Fin (2 * c + 1)} {v : Node}
    (hv : PrecedenceSlots.Cell pc s v) :
    freeBound S left s = true ↔ S.Holds pc left v := by
  cases S with
  | empty other => simp [freeBound, Separator.Holds]
  | threshold j strictLeft =>
    obtain ⟨lt, gt, eq⟩ := slot_compares pc sorted hv j
    exact compareCode_iff left (strictOn left strictLeft) _ _ _ _ lt gt eq

def freeCheck (P : Plan k c) (o : FreeOrbit k m c) : Bool :=
  (List.finRange k).all fun p => (List.finRange k).all fun t => !P.forced p t ||
    ((!sideType true o.color o.above o.below p || freeBound (P.separator p t) true o.precSlot) &&
      (!sideType false o.color o.above o.below t || freeBound (P.separator p t) false o.precSlot))

theorem freeCheck_iff {axes : Fin m → Axis s r c} {q : Node → Fin s}
    {I : Interpretation axes q} {pc : Fin c → Node} {x : Profile k axes q} {o : FreeOrbit k m c}
    (sorted : PrecedenceSlots.Sorted pc) (H : Realizes I pc x o) (P : Plan k c) :
    freeCheck P o = true ↔ Admissible P pc x := by
  have cell := (PrecedenceSlots.cell_iff pc sorted o.precSlot x.prec).mp H.prec
  simp only [freeCheck, List.all_eq_true, List.mem_finRange, true_implies, guard_iff,
    Bool.and_eq_true, freeBound_iff _ _ sorted cell, Admissible, H.color, H.above, H.below]

theorem Separator.precedes (S : Separator c) (pc : Fin c → Node) {x y : Node}
    (hx : S.Holds pc true x) (hy : S.Holds pc false y) : treeLt x y := by
  cases S with
  | empty left =>
    cases left
    · exact (hy rfl).elim
    · exact (hx rfl).elim
  | threshold j strictLeft =>
    cases strictLeft
    · change x = pc j ∨ treeLt x (pc j) at hx
      change treeLt (pc j) y at hy
      exact treeAxisOrder.lt_of_le_lt hx hy
    · change treeLt x (pc j) at hx
      change y = pc j ∨ treeLt (pc j) y at hy
      exact treeAxisOrder.lt_of_lt_le hx (hy.elim (Or.inl ∘ Eq.symm) Or.inr)

theorem precedes_of_forced {axes : Fin m → Axis s r c} {q : Node → Fin s}
    {P : Plan k c} {pc : Fin c → Node} {x y : Profile k axes q}
    (hx : Admissible P pc x) (hy : Admissible P pc y)
    (forced : ∃ p t, P.forced p t = true ∧ sideType true x.color x.above x.below p = true ∧
      sideType false y.color y.above y.below t = true) : treeLt x.prec y.prec := by
  obtain ⟨p, t, hp, hl, hr⟩ := forced
  exact (P.separator p t).precedes pc ((hx p t hp).1 hl) ((hy p t hp).2 hr)


/-- Preserve the branch's other tests while enforcing its precedence separators. -/
def filter (P : Plan k c) (allowed : FreeOrbit k m c → Bool) (o : FreeOrbit k m c) : Bool :=
  allowed o && freeCheck P o

theorem domain_admissible {axes : Fin m → Axis s r c} {q : Node → Fin s}
    {I : Interpretation axes q} {pc : Fin c → Node} {allowed : FreeOrbit k m c → Bool}
    (P : Plan k c) (sorted : PrecedenceSlots.Sorted pc)
    (x : MixedOrbitPruning.Domain I pc (filter P allowed)) :
    Admissible P pc x.val := by
  let i := MixedOrbitPruning.index x
  have h := List.getElem_mem (l := MixedOrbitPruning.entries axes (filter P allowed)) i.isLt
  have hfilter := (List.mem_filter.mp h).2
  apply (freeCheck_iff sorted (MixedOrbitPruning.index_realizes x) P).mp
  change (_ && _) = true at hfilter
  simp only [Bool.and_eq_true] at hfilter
  exact hfilter.2

theorem precedes_of_F {axes : Fin m → Axis s r c} {q : Node → Fin s}
    {F : Family k axes q} {P : Plan k c} {pc : Fin c → Node} {x y : Vertex k axes q}
    (hx : Admissible P pc (F.view x)) (hy : Admissible P pc (F.view y))
    (forced : (F.data (fun p t => P.forced p t = true)).F x y) :
    (F.data (fun p t => P.forced p t = true)).precedes x y := by
  obtain ⟨p, t, hl, hr, hp⟩ := forced
  apply precedes_of_forced hx hy
  exact ⟨p, t, hp,
    by simpa only [sideType, beq_iff_eq, Bool.or_eq_true, ite_true,
      Reconstruction.Data.afterTypes, Family.data] using hl,
    by simpa only [sideType, beq_iff_eq, Bool.or_eq_true, Bool.false_eq_true, ite_false,
      Reconstruction.Data.beforeTypes, Family.data] using hr⟩

end FO2PO.ProtectedPrecedence
