import FO2PO.ProtectedTargetRun
import FO2PO.ProtectedFreeWitnesses
import FO2PO.ProtectedFreeComparisonPlan

/-! Interpret the retained free orbits and the actual protected points as
a single domain for the reconstruction certificate. -/
namespace FO2PO.ProtectedPrunedDomain

open ModelPrep TreeQueries MixedOrbitPruning MixedFreeOrbits ProtectedCutPlan
open MixedProtectedWitnesses CutOrbits Reconstruction NormalForm

variable {s r m c n : Nat} {axes : Fin m → Axis s r c} {q : Node → Fin s}

abbrev Free (J : Input) (I : Interpretation axes q) (pc : Fin c → Node)
    (allowed : FreeOrbit J.colors m c → Bool) (T : Tests J.colors m c) :=
  {x : MixedOrbitPruning.Domain I pc allowed // index x ∈ (table J axes allowed T).greatest}

abbrev Domain (J : Input) (I : Interpretation axes q) (pc : Fin c → Node)
    (allowed : FreeOrbit J.colors m c → Bool) (T : Tests J.colors m c) :=
  Sum (Free J I pc allowed T) ((i : Fin m) × Point axes q i)

variable {J : Input} {I : Interpretation axes q} {pc : Fin c → Node}
  {allowed : FreeOrbit J.colors m c → Bool} {T : Tests J.colors m c}

def vertex : Domain J I pc allowed T → Vertex J.colors axes q :=
  Sum.map (fun u => u.val.val) id

theorem vertex_injective {a b : Domain J I pc allowed T} (h : vertex a = vertex b) : a = b := by
  cases a <;> cases b
  · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (Sum.inl.inj h)))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)

/-- The original cut axes, with vertices ranging over the retained domain. -/
def data (F : Family J.colors axes q) (forced : Fin J.colors → Fin J.colors → Prop) :
    Data (Domain J I pc allowed T) (Fin J.colors) (Fin m) (Point axes q) :=
  let B := F.data forced
  { color := B.color ∘ vertex
    above := B.above ∘ vertex
    below := B.below ∘ vertex
    lo := B.lo ∘ vertex
    hi := B.hi ∘ vertex
    anchor := B.anchor ∘ vertex
    anchorGap := fun {_ _} h => B.anchorGap h
    precedes := fun x y => B.precedes (vertex x) (vertex y)
    precedes_irrefl := fun x => B.precedes_irrefl (vertex x)
    precedes_trans := fun {_ _ _} h e => B.precedes_trans h e
    forced := forced }

variable {F : Family J.colors axes q} {forced : Fin J.colors → Fin J.colors → Prop}

/-- The B3 soundness proof restricts to the greatest surviving domain. -/
theorem forcedSound
    (h : ∀ a b : Vertex J.colors axes q,
      (∀ z, a = .inl z → ∃ u : MixedOrbitPruning.Domain I pc allowed, u.val = z) →
      (∀ z, b = .inl z → ∃ u : MixedOrbitPruning.Domain I pc allowed, u.val = z) →
      (F.data forced).F a b → (F.data forced).Q a b)
    {x y : Domain J I pc allowed T} (edge : (data F forced).F x y) :
    (data F forced).Q x y := by
  have mem (a : Domain J I pc allowed T) (z : Profile J.colors axes q) (hz : vertex a = .inl z) :
      ∃ u : MixedOrbitPruning.Domain I pc allowed, u.val = z := by
    cases a with
    | inl u => exact ⟨u.val, Sum.inl.inj hz⟩
    | inr p => cases hz
  exact h (vertex x) (vertex y) (mem x) (mem y) edge

/-- The target part of a B6, B7 or B8 check in a profile certificate. -/
def Witness {D : Type} {k : Nat} {K : Type} {A : K → Type}
    (B : Data D (Fin k) K A) (cl : Clause k) (x y : D) : Prop :=
  match cl with
  | .b6 _ targets => B.color y ∈ targets ∧ B.Q x y
  | .b7 _ targets => B.color y ∈ targets ∧ B.Q y x
  | .b8 _ targets => B.color y ∈ targets ∧
    ((¬ B.Protected x ∧ ¬ B.Protected y ∧ ¬ B.F x y ∧ ¬ B.F y x ∧
      ¬ B.Separated x y ∧ ¬ B.Separated y x) ∨
      (x ≠ y ∧ ¬ B.Q x y ∧ ¬ B.Q y x))
  | _ => False

private theorem witness_of_protected (x : Free J I pc allowed T) (cl : Clause J.colors)
    (h : HasWitness F x.val.val cl) : ∃ y, Witness (data F forced) cl (.inl x) y := by
  cases cl <;> try contradiction
  · obtain ⟨_, i, p, hc, hw⟩ := h
    exact ⟨.inr ⟨i, p⟩, (by change (F.profile i p).color ∈ _; rwa [F.color_eq]),
      (comparison_iff_Q F forced x.val.val i p true).mp hw⟩
  · obtain ⟨_, i, p, hc, hw⟩ := h
    exact ⟨.inr ⟨i, p⟩, (by change (F.profile i p).color ∈ _; rwa [F.color_eq]),
      (comparison_iff_Q F forced x.val.val i p false).mp hw⟩
  · obtain ⟨_, i, p, hc, hw⟩ := h
    obtain ⟨ne, l, r⟩ := gap_excludes_Q F forced x.val.val i p hw
    exact ⟨.inr ⟨i, p⟩, (by change (F.profile i p).color ∈ _; rwa [F.color_eq]),
      Or.inr ⟨fun e => ne (congrArg vertex e), l, r⟩⟩

private theorem witness_of_free (x y : Free J I pc allowed T) (cl : Clause J.colors)
    (h : MixedOrbitPruning.Witness forced x.val.val cl y.val.val) :
    Witness (data F forced) cl (.inl x) (.inl y) := by
  cases cl <;> try contradiction
  · exact ⟨h.2.1, h.2.2⟩
  · exact ⟨h.2.1, h.2.2⟩
  · refine ⟨h.2.1, Or.inl ⟨?_, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
    all_goals rintro ⟨i, hi⟩; cases hi

/-- Every retained free point has witnesses for all its B6–B8 obligations
in the reconstructed domain. A witness drawn from a free orbit is itself retained. -/
theorem freeWitness
    (C : MixedOrbitPruning.Certified J I pc allowed forced T)
    (protectedCorrect : ∀ x cl, C.hasProtected x cl → HasWitness F x cl)
    (sorted : PrecedenceSlots.Sorted pc) (x : Free J I pc allowed T) (e : Fin J.clauses.length)
    (needed : requires x.val.val.color J.clauses[e.val] = true) :
    ∃ y, Witness (data F forced) J.clauses[e.val] (.inl x) y := by
  have hc := (greatest_expansion C sorted).1
  have need : (table J axes allowed T).obligation (index x.val) e = true := by
    change requires (descriptor axes allowed (index x.val)).color J.clauses[e.val] = true
    rwa [← (index_realizes x.val).color]
  rcases hc x.val x.property e need with hp | ⟨y, hy, h⟩
  · exact witness_of_protected x _ (protectedCorrect _ _ hp)
  · exact ⟨.inl ⟨y, hy⟩, witness_of_free x ⟨y, hy⟩ _ h⟩

/-- A protected source can use a genuinely retained free target satisfying
the gap test. Its anchored endpoint excludes Q in both directions. -/
theorem protectedGapWitness (i : Fin m) (p : Point axes q i) (y : Free J I pc allowed T)
    (src : Fin J.colors) (targets : List (Fin J.colors))
    (target : y.val.val.color ∈ targets)
    (gap : ¬ (y.val.val.lo i).val p ∧ (y.val.val.hi i).val p) :
    Witness (data F forced) (.b8 src targets) (.inr ⟨i, p⟩) (.inl y) := by
  obtain ⟨ne, l, r⟩ := gap_excludes_Q F forced y.val.val i p gap
  exact ⟨target, Or.inr ⟨fun e => ne (congrArg vertex e.symm), r, l⟩⟩


/-- A class passing the directed extrema checks supplies a retained
protected target for B6 or B7. -/
theorem protectedClassWitness {P : MixedProtectedWitnesses.Table J.colors m c n}
    (H : MixedProtectedWitnesses.Certified I pc P F) (upper : Bool)
    (i : Fin m) (a : Point axes q i) (t : Fin n) (src : Fin J.colors)
    (targets : List (Fin J.colors)) (hc : P.colors (P.label t).axis ∈ targets)
    (check : protectedClassAdmits (I := I) pc P upper i (F.profile i a) t) :
    ∃ y, Witness (data (T := T) (I := I) (pc := pc) (allowed := allowed) F forced)
      (if upper then .b6 src targets else .b7 src targets) (.inr ⟨i, a⟩) y := by
  obtain ⟨p, hp, h⟩ := (protectedClassComparison_iff H forced upper i a t).mp check
  have color : (F.profile (P.label t).axis p).color ∈ targets := by
    rwa [F.color_eq, ← H.colors]
  cases upper
  · exact ⟨.inr ⟨(P.label t).axis, p⟩, color, h⟩
  · exact ⟨.inr ⟨(P.label t).axis, p⟩, color, h⟩

/-- The earlier and later protected-target B8 conditions exclude both
directions of Q and ensure distinctness in the retained domain. -/
theorem protectedOrderWitness (i j : Fin m) (a : Point axes q i) (b : Point axes q j)
    (src : Fin J.colors) (targets : List (Fin J.colors))
    (hc : (F.profile j b).color ∈ targets)
    (h : (treeLt (F.profile j b).prec (F.profile i a).prec ∧ ¬ ((F.profile i a).lo j).val b) ∨
      (treeLt (F.profile i a).prec (F.profile j b).prec ∧ ((F.profile i a).hi j).val b)) :
    Witness (data (T := T) (I := I) (pc := pc) (allowed := allowed) F forced)
      (.b8 src targets) (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) := by
  let B := data (T := T) (I := I) (pc := pc) (allowed := allowed) F forced
  let x : Domain J I pc allowed T := .inr ⟨i, a⟩
  let y : Domain J I pc allowed T := .inr ⟨j, b⟩
  change (B.precedes y x ∧ ¬ B.lo x j b) ∨ (B.precedes x y ∧ B.hi x j b) at h
  refine ⟨hc, Or.inr ⟨?_, ?_, ?_⟩⟩
  · intro eq
    change x = y at eq
    rw [← eq] at h
    exact h.elim (fun e => B.precedes_irrefl x e.1) (fun e => B.precedes_irrefl x e.1)
  · intro hq
    change B.Q x y at hq
    rcases h with ⟨hprec, _⟩ | ⟨_, hmem⟩
    · exact B.precedes_irrefl x (B.precedes_trans hq.2.2.2 hprec)
    · have hb := hq.2.2.1.2 j rfl hmem
      change ((F.profile j b).lo j).val b at hb
      rw [F.before] at hb
      exact treeLt_irrefl _ hb
  · intro hq
    change B.Q y x at hq
    rcases h with ⟨_, hmem⟩ | ⟨hprec, _⟩
    · apply hmem
      apply hq.2.2.1.1 j rfl
      change ((F.profile j b).hi j).val b
      rw [F.through]
      exact Or.inl rfl
    · exact B.precedes_irrefl x (B.precedes_trans hprec hq.2.2.2)

/-- Existence in the retained domain only uses occupied protected classes and
surviving orbit descriptors. The predicate can test nonemptiness or a B10 list. -/
def existsColor (J : Input) (axes : Fin m → Axis s r c) (P : MixedProtectedWitnesses.Table J.colors m c n)
    (allowed : FreeOrbit J.colors m c → Bool) (T : Tests J.colors m c) (test : Fin J.colors → Bool) : Bool :=
  ((List.finRange n).any fun t => (P.bounds false t).isSome && test (P.colors (P.label t).axis)) ||
    ((survivors J axes allowed T).any fun o => test o.color)

theorem existsColor_iff {P : MixedProtectedWitnesses.Table J.colors m c n}
    (H : MixedProtectedWitnesses.Certified I pc P F)
    (C : MixedOrbitPruning.Certified J I pc allowed forced T)
    (sorted : PrecedenceSlots.Sorted pc) (test : Fin J.colors → Bool) :
    existsColor J axes P allowed T test = true ↔ ∃ x : Domain J I pc allowed T,
      test ((data F forced).color x) = true := by
  simp only [existsColor, survivors_eq, List.any_map, Function.comp_apply, Bool.or_eq_true,
    List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
  constructor
  · rintro (⟨t, ht, hc⟩ | ⟨a, ha, hc⟩)
    · cases he : P.bounds false t with
      | none => simp [he] at ht
      | some b =>
        obtain ⟨p, _⟩ := (H.exact false t b he).present
        refine ⟨.inr ⟨(P.label t).axis, p⟩, ?_⟩
        change test (F.profile (P.label t).axis p).color = true
        rwa [F.color_eq, ← H.colors]
    · obtain ⟨x, hx⟩ := (quotient C sorted).inhabitedOrbit a
      have hidx : index x = a := hx
      let u : Free J I pc allowed T := ⟨x, hidx.symm ▸ ha⟩
      refine ⟨.inl u, ?_⟩
      change test x.val.color = true
      rwa [(index_realizes x).color, hidx]
  · rintro ⟨x, hx⟩
    cases x with
    | inl u =>
      change test u.val.val.color = true at hx
      exact Or.inr ⟨index u.val, u.property, (index_realizes u.val).color ▸ hx⟩
    | inr p =>
      let t := H.tag p.1 p.2
      have axis : (P.label t).axis = p.1 := H.axis p.1 p.2
      change test (F.profile p.1 p.2).color = true at hx
      have hcolor : test (P.colors (P.label t).axis) = true := by
        rwa [axis, H.colors, ← F.color_eq p.1 p.2]
      refine Or.inl ⟨t, ?_, hcolor⟩
      have present (i : Fin m) (a : Point axes q i) (t : Fin n)
          (ht : H.tag i a = t) : (P.bounds false t).isSome = true := by
        have hi := H.axis i a
        rw [ht] at hi
        subst i
        cases he : P.bounds false t with
        | none => exact (H.empty false t he ⟨a, ht⟩).elim
        | some _ => rfl
      exact present p.1 p.2 t rfl


/-- The remaining global color checks use only the retained domain. -/
def GlobalHolds {D K : Type} {A : K → Type} {k : Nat}
    (B : Data D (Fin k) K A) : Clause k → Prop
  | .b9 colors => ∀ x, B.color x ∈ colors
  | .b10 colors => ∃ x, B.color x ∈ colors
  | _ => True

private def globalClause (J : Input) (axes : Fin m → Axis s r c)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (allowed : FreeOrbit J.colors m c → Bool)
    (T : Tests J.colors m c) : Clause J.colors → Bool
  | .b9 colors => !existsColor J axes P allowed T (fun t => !colors.contains t)
  | .b10 colors => existsColor J axes P allowed T colors.contains
  | _ => true

def globalCheck (J : Input) (axes : Fin m → Axis s r c)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (allowed : FreeOrbit J.colors m c → Bool)
    (T : Tests J.colors m c) : Bool :=
  existsColor J axes P allowed T (fun _ => true) && J.clauses.all (globalClause J axes P allowed T)

private theorem globalClause_iff {P : MixedProtectedWitnesses.Table J.colors m c n}
    (H : MixedProtectedWitnesses.Certified I pc P F)
    (C : MixedOrbitPruning.Certified J I pc allowed forced T)
    (sorted : PrecedenceSlots.Sorted pc) (cl : Clause J.colors) :
    globalClause J axes P allowed T cl = true ↔
      GlobalHolds (data (T := T) (I := I) (pc := pc) (allowed := allowed) F forced) cl := by
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  cases cl <;> simp only [globalClause, GlobalHolds, neg, existsColor_iff H C sorted, List.contains_iff_mem]
  all_goals try rfl
  constructor
  · intro h x
    classical
    exact Classical.byContradiction fun hn => h ⟨x, hn⟩
  · rintro h ⟨x, hx⟩
    exact hx (h x)

theorem globalCheck_iff {P : MixedProtectedWitnesses.Table J.colors m c n}
    (H : MixedProtectedWitnesses.Certified I pc P F)
    (C : MixedOrbitPruning.Certified J I pc allowed forced T)
    (sorted : PrecedenceSlots.Sorted pc) :
    globalCheck J axes P allowed T = true ↔ Nonempty (Domain J I pc allowed T) ∧
      ∀ cl ∈ J.clauses, GlobalHolds (data (T := T) (I := I) (pc := pc) (allowed := allowed) F forced) cl := by
  simp only [globalCheck, Bool.and_eq_true, existsColor_iff H C sorted, List.all_eq_true,
    globalClause_iff H C sorted]
  exact and_congr ⟨fun ⟨x, _⟩ => ⟨x⟩, fun ⟨x⟩ => ⟨x, True.intro⟩⟩ Iff.rfl

def branchTests (axes : Fin m → Axis s r c) (P : MixedProtectedWitnesses.Table k m c n)
    (S : ProtectedRectangles.Plan k m c) : Tests k m c :=
  Tests.checked axes S.forced (MixedProtectedWitnesses.test P axes)


/-- Facts about the greatest surviving domain that are shared by the
different protected-tree checks. -/
structure DomainFacts (J : Input) (I : Interpretation axes q) (pc : Fin c → Node)
    (allowed : FreeOrbit J.colors m c → Bool) (T : Tests J.colors m c)
    (F : Family J.colors axes q) (forced : Fin J.colors → Fin J.colors → Prop) : Prop where
  inhabited : Nonempty (Domain J I pc allowed T)
  forcedSound : ∀ a b : Domain J I pc allowed T, (data F forced).F a b → (data F forced).Q a b
  global : ∀ cl ∈ J.clauses,
    GlobalHolds (data (T := T) (I := I) (pc := pc) (allowed := allowed) F forced) cl
  freeWitness : ∀ (x : Free J I pc allowed T) (e : Fin J.clauses.length),
    MixedOrbitPruning.requires x.val.val.color J.clauses[e.val] = true →
      ∃ y, Witness (data F forced) J.clauses[e.val] (.inl x) y

private theorem domainFacts {P : MixedProtectedWitnesses.Table J.colors m c n}
    (H : MixedProtectedWitnesses.Certified I pc P F)
    (S : ProtectedRectangles.Plan J.colors m c) (allowed : FreeOrbit J.colors m c → Bool)
    (sorted : PrecedenceSlots.Sorted pc)
    (hg : globalCheck J axes P (ProtectedRectangles.filter axes S allowed) (branchTests axes P S) = true)
    (protectedPoints : ∀ i a, ProtectedRectangles.Admissible S I pc (F.profile i a) (some i)) :
    DomainFacts J I pc (ProtectedRectangles.filter axes S allowed) (branchTests axes P S)
      F (fun p t => S.forced p t = true) := by
  let allowed' := ProtectedRectangles.filter axes S allowed
  let tests := branchTests axes P S
  let forced := fun p t => S.forced p t = true
  let C : MixedOrbitPruning.Certified J I pc allowed' forced tests :=
    pruningCertificate J H sorted allowed' S.forced
  obtain ⟨inhabited, gl⟩ := (globalCheck_iff H C sorted).mp hg
  refine ⟨inhabited, ?_, gl, ?_⟩
  · have admitted (x : Domain J I pc allowed' tests) :
        ProtectedRectangles.Admissible S I pc (F.view (vertex x)) ((F.data forced).anchor (vertex x)) := by
      cases x with
      | inl u => exact ProtectedRectangles.domain_admissible S sorted u.val
      | inr p => exact protectedPoints p.1 p.2
    exact fun x y h => ProtectedRectangles.Q_of_F (admitted x) (admitted y) h
  · exact fun x e h => freeWitness C (fun _ _ w => w) sorted x e h

/-- Test nonemptiness and B9/B10 after pruning, using only the finite branch
data, then check the protected tree of that branch. -/
def isNonemptyWithGlobal (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (A : TreeRegisters.GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : FreeOrbit J.colors m c → Bool) : Bool :=
  let S := ProtectedRectangles.Plan.ofInput J rectangles
  globalCheck J axes P (ProtectedRectangles.filter axes S allowed) (branchTests axes P S) &&
    ProtectedTargetRun.isNonemptyWithRectangles L P axes A S

theorem existsCheckedDomain (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (A : TreeRegisters.GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : FreeOrbit J.colors m c → Bool)
    (accepted : isNonemptyWithGlobal J L P axes A rectangles allowed = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family J.colors axes q),
        let S := ProtectedRectangles.Plan.ofInput J rectangles
        let pc := fun j => V [] (L.name j)
        let allowed' := ProtectedRectangles.filter axes S allowed
        let tests := branchTests axes P S
        let B := data (T := tests) (I := I) (pc := pc) (allowed := allowed') F (fun p t => S.forced p t = true)
        Nonempty (MixedProtectedWitnesses.Certified I pc P F) ∧
        Nonempty (Domain J I pc allowed' tests) ∧
        (∀ a b, B.F a b → B.Q a b) ∧
        (∀ cl ∈ J.clauses, GlobalHolds B cl) ∧
        ∀ (x : Free J I pc allowed' tests) (e : Fin J.clauses.length),
          MixedOrbitPruning.requires x.val.val.color J.clauses[e.val] = true →
          ∃ y, Witness B J.clauses[e.val] (.inl x) y := by
  let S := ProtectedRectangles.Plan.ofInput J rectangles
  let allowed' := ProtectedRectangles.filter axes S allowed
  let tests := branchTests axes P S
  change (globalCheck J axes P allowed' tests && ProtectedTargetRun.isNonemptyWithRectangles L P axes A S) =
    true at accepted
  simp only [Bool.and_eq_true] at accepted
  obtain ⟨q, V, hv, hb, I, F, ⟨H⟩, sorted, protectedPoints⟩ :=
    ProtectedTargetRun.existsCertifiedWithRectangles L P axes A S accepted.2
  have checks := domainFacts H S allowed sorted accepted.1 protectedPoints
  exact ⟨q, V, hv, hb, I, F, ⟨H⟩, checks.inhabited, checks.forcedSound, checks.global, checks.freeWitness⟩


def ComparisonWitness {D K : Type} {A : K → Type} {k : Nat}
    (B : Data D (Fin k) K A) (x : D) (cl : Clause k) : Prop :=
  match cl with
  | .b6 _ _ | .b7 _ _ => ∃ y, Witness B cl x y
  | _ => True
/-- When the selected comparison obligations require a witness, the
protected target lives in the retained domain. -/
theorem comparisonWitness (i : Fin m) (a : Point axes q i) (cl : Clause J.colors)
    (h : ProtectedComparisonPlan.ClauseHolds F forced i a cl)
    (needed : requires (F.profile i a).color cl = true) :
    ComparisonWitness (data (T := T) (I := I) (pc := pc) (allowed := allowed) F forced)
      (.inr ⟨i, a⟩) cl := by
  cases cl <;> try exact True.intro
  · obtain ⟨j, p, hc, hq⟩ := h (beq_iff_eq.mp needed)
    exact ⟨.inr ⟨j, p⟩, hc, hq⟩
  · obtain ⟨j, p, hc, hq⟩ := h (beq_iff_eq.mp needed)
    exact ⟨.inr ⟨j, p⟩, hc, hq⟩

/-- Include the selected protected-target comparisons in the existing
branch test, with the same run certifying all protected coordinates. -/
def isNonemptyWithComparisons (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (A : TreeRegisters.GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : FreeOrbit J.colors m c → Bool) (selected : Fin n → Fin J.clauses.length → Bool) : Bool :=
  let S := ProtectedRectangles.Plan.ofInput J rectangles
  globalCheck J axes P (ProtectedRectangles.filter axes S allowed) (branchTests axes P S) &&
    ProtectedRectangles.protectedCheck axes S P &&
    ProtectedPrecedence.protectedCheck S.precedence P &&
    ProtectedTargetRun.isNonemptyWithComparisons L P axes A J.clauses selected

theorem existsDomainWithComparisons (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (A : TreeRegisters.GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : FreeOrbit J.colors m c → Bool) (selected : Fin n → Fin J.clauses.length → Bool)
    (accepted : isNonemptyWithComparisons J L P axes A rectangles allowed selected = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family J.colors axes q)
        (C : MixedProtectedWitnesses.Certified I (fun j => V [] (L.name j)) P F),
        let S := ProtectedRectangles.Plan.ofInput J rectangles
        let pc := fun j => V [] (L.name j)
        let allowed' := ProtectedRectangles.filter axes S allowed
        let tests := branchTests axes P S
        let forced := fun p t => S.forced p t = true
        let B := data (T := tests) (I := I) (pc := pc) (allowed := allowed') F forced
        DomainFacts J I pc allowed' tests F forced ∧
        ∀ i (a : Point axes q i) (e : Fin J.clauses.length), selected (C.tag i a) e = true →
          requires (F.profile i a).color J.clauses[e.val] = true →
          ComparisonWitness B (.inr ⟨i, a⟩) J.clauses[e.val] := by
  let S := ProtectedRectangles.Plan.ofInput J rectangles
  simp only [isNonemptyWithComparisons, Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨hg, hc⟩, hp⟩, run⟩ := accepted
  obtain ⟨q, V, hv, hb, I, F, C, sorted, comparison⟩ :=
    ProtectedTargetRun.existsCertifiedWithComparisons L P axes A J.clauses selected
      (fun p t => S.forced p t = true) run
  have precedence := (ProtectedPrecedence.protectedCheck_iff C sorted S.precedence).mp hp
  have protectedPoints := ProtectedRectangles.protected_admissible C S hc precedence
  exact ⟨q, V, hv, hb, I, F, C, domainFacts C S allowed sorted hg protectedPoints,
    fun i a e hs hd => comparisonWitness i a _ (comparison i a e hs) hd⟩

/-- The selected B6–B8 obligations have witnesses in the retained domain
when their protected target checks pass. -/
theorem protectedWitness (i : Fin m) (a : Point axes q i) (cl : Clause J.colors)
    (comparison : ProtectedComparisonPlan.ClauseHolds F forced i a cl)
    (incomparable : ProtectedIncomparablePlan.ClauseHolds F i a cl)
    (needed : requires (F.profile i a).color cl = true) :
    ∃ y, Witness (data (T := T) (I := I) (pc := pc) (allowed := allowed) F forced)
      cl (.inr ⟨i, a⟩) y := by
  cases cl <;> try (change false = true at needed; cases needed)
  case b6 src targets => exact comparisonWitness i a (.b6 src targets) comparison needed
  case b7 src targets => exact comparisonWitness i a (.b7 src targets) comparison needed
  case b8 src targets =>
    obtain ⟨j, b, hc, h⟩ := incomparable (beq_iff_eq.mp needed)
    exact ⟨.inr ⟨j, b⟩, protectedOrderWitness i j a b src targets hc h⟩

/-- Check the retained domain and selected protected targets in a single branch. -/
def isNonemptyWithProtectedWitnesses (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (A : TreeRegisters.GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : FreeOrbit J.colors m c → Bool) (selected : Fin n → Fin J.clauses.length → Bool) : Bool :=
  let S := ProtectedRectangles.Plan.ofInput J rectangles
  globalCheck J axes P (ProtectedRectangles.filter axes S allowed) (branchTests axes P S) &&
    ProtectedRectangles.protectedCheck axes S P &&
    ProtectedPrecedence.protectedCheck S.precedence P &&
    ProtectedTargetRun.isNonemptyWithProtectedWitnesses L P axes A J.clauses selected

theorem existsDomainWithProtectedWitnesses (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (A : TreeRegisters.GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : FreeOrbit J.colors m c → Bool) (selected : Fin n → Fin J.clauses.length → Bool)
    (accepted : isNonemptyWithProtectedWitnesses J L P axes A rectangles allowed selected = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family J.colors axes q)
        (C : MixedProtectedWitnesses.Certified I (fun j => V [] (L.name j)) P F),
        let S := ProtectedRectangles.Plan.ofInput J rectangles
        let pc := fun j => V [] (L.name j)
        let allowed' := ProtectedRectangles.filter axes S allowed
        let tests := branchTests axes P S
        let forced := fun p t => S.forced p t = true
        let B := data (T := tests) (I := I) (pc := pc) (allowed := allowed') F forced
        ProtectedIncomparablePlan.Ordered F ∧
        DomainFacts J I pc allowed' tests F forced ∧
        ∀ i (a : Point axes q i) (e : Fin J.clauses.length), selected (C.tag i a) e = true →
          requires (F.profile i a).color J.clauses[e.val] = true →
          ∃ y, Witness B J.clauses[e.val] (.inr ⟨i, a⟩) y := by
  let S := ProtectedRectangles.Plan.ofInput J rectangles
  simp only [isNonemptyWithProtectedWitnesses, Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨hg, hc⟩, hp⟩, run⟩ := accepted
  obtain ⟨q, V, hv, hb, I, F, C, sorted, order, witnesses⟩ :=
    ProtectedTargetRun.existsCertifiedWithProtectedWitnesses L P axes A J.clauses selected
      (fun p t => S.forced p t = true) run
  have precedence := (ProtectedPrecedence.protectedCheck_iff C sorted S.precedence).mp hp
  have protectedPoints := ProtectedRectangles.protected_admissible C S hc precedence
  refine ⟨q, V, hv, hb, I, F, C, order, domainFacts C S allowed sorted hg protectedPoints, ?_⟩
  intro i a e hs hd
  obtain ⟨comparison, incomparable⟩ := witnesses i a e hs
  exact protectedWitness i a _ comparison incomparable hd


/-- Scan the greatest surviving orbit set for a free target of this clause. -/
def hasFreeTarget (J : Input) (axes : Fin m → Axis s r c)
    (allowed : FreeOrbit J.colors m c → Bool) (T : Tests J.colors m c)
    (i : Fin m) (o : FreeOrbit J.colors m c) (cl : Clause J.colors) : Bool :=
  (table J axes allowed T).greatest.any fun j =>
    ProtectedFreeWitnesses.test axes i o cl (descriptor axes allowed j)

/-- The scanned descriptors have representatives in the retained domain.
The protected source contributes its actual profile through `source`. -/
theorem hasFreeTarget_iff (sorted : PrecedenceSlots.Sorted pc) (forced : Fin J.colors → Fin J.colors → Prop)
    (i : Fin m) (a : Point axes q i) (o : FreeOrbit J.colors m c)
    (source : Realizes I pc (F.profile i a) o) (cl : Clause J.colors) :
    hasFreeTarget J axes allowed T i o cl = true ↔
      ∃ y : Free J I pc allowed T, ProtectedFreeWitnesses.Target F forced i a cl y.val.val := by
  simp only [hasFreeTarget, List.any_eq_true]
  constructor
  · rintro ⟨j, retained, check⟩
    have entry := List.getElem_mem (l := entries axes allowed) j.isLt
    have present := (List.mem_filter.mp entry).1
    have occupied := (mem_enumerate_iff I pc sorted (descriptor axes allowed j)).mp present
    obtain ⟨y, hy, witness⟩ :=
      (ProtectedFreeWitnesses.test_iff sorted F forced i a source occupied cl).mp check
    let u : MixedOrbitPruning.Domain I pc allowed := ⟨y, j, hy⟩
    have indexEq := index_eq_of_realizes u j hy
    exact ⟨⟨u, indexEq.symm ▸ retained⟩, witness⟩
  · rintro ⟨y, witness⟩
    have correct := index_realizes y.val
    exact ⟨index y.val, y.property,
      (ProtectedFreeWitnesses.test_iff sorted F forced i a source ⟨_, correct⟩ cl).mpr
        ⟨_, correct, witness⟩⟩

theorem protectedFreeWitness (sorted : PrecedenceSlots.Sorted pc)
    (i : Fin m) (a : Point axes q i) (o : FreeOrbit J.colors m c)
    (source : Realizes I pc (F.profile i a) o) (cl : Clause J.colors)
    (check : hasFreeTarget J axes allowed T i o cl = true) :
    ∃ y, Witness (data (T := T) (I := I) (pc := pc) (allowed := allowed) F forced)
      cl (.inr ⟨i, a⟩) (.inl y) := by
  obtain ⟨y, target⟩ := (hasFreeTarget_iff sorted forced i a o source cl).mp check
  refine ⟨y, ?_⟩
  cases cl <;> try contradiction
  case b6 src targets => exact target
  case b7 src targets => exact target
  case b8 src targets => exact protectedGapWitness i a y src targets target.1 target.2

/-- Each required obligation can use either a protected target or a retained
free target, with both kinds of witness in the same reconstruction domain. -/
theorem protectedWitnessOfChecks (sorted : PrecedenceSlots.Sorted pc)
    (i : Fin m) (a : Point axes q i) (o : FreeOrbit J.colors m c)
    (source : Realizes I pc (F.profile i a) o) (cl : Clause J.colors)
    (checked : (ProtectedComparisonPlan.ClauseHolds F forced i a cl ∧
      ProtectedIncomparablePlan.ClauseHolds F i a cl) ∨ hasFreeTarget J axes allowed T i o cl = true)
    (needed : requires (F.profile i a).color cl = true) :
    ∃ y, Witness (data (T := T) (I := I) (pc := pc) (allowed := allowed) F forced)
      cl (.inr ⟨i, a⟩) y := by
  rcases checked with ⟨comparison, incomparable⟩ | free
  · exact protectedWitness i a cl comparison incomparable needed
  · obtain ⟨y, hy⟩ := protectedFreeWitness sorted i a o source cl free
    exact ⟨.inl y, hy⟩


/-- The finite descriptors of the free profiles in the greatest surviving domain. -/
def retainedOrbits (J : Input) (axes : Fin m → Axis s r c)
    (allowed : FreeOrbit J.colors m c → Bool) (T : Tests J.colors m c) : List (FreeOrbit J.colors m c) :=
  survivors J axes allowed T

theorem retainedOrbits_length_le (J : Input) (axes : Fin m → Axis s r c)
    (allowed : FreeOrbit J.colors m c → Bool) (T : Tests J.colors m c) :
    (retainedOrbits J axes allowed T).length ≤ (entries axes allowed).length := by
  rw [retainedOrbits, survivors_eq, List.length_map]
  exact (table J axes allowed T).greatest_length_le

theorem retainedOrbits_legal (o : FreeOrbit J.colors m c)
    (h : o ∈ retainedOrbits J axes allowed T) : o ∈ enumerate axes := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact (List.mem_filter.mp (List.getElem_mem (l := entries axes allowed) i.isLt)).1

private theorem free_of_retained {o : FreeOrbit J.colors m c} {y : Profile J.colors axes q}
    (h : o ∈ retainedOrbits J axes allowed T) (hy : Realizes I pc y o) :
    ∃ u : Free J I pc allowed T, u.val.val = y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  let u : MixedOrbitPruning.Domain I pc allowed := ⟨y, i, hy⟩
  exact ⟨⟨u, (index_eq_of_realizes u i hy).symm ▸ hi⟩, rfl⟩

/-- A selected B8 obligation may be met through a protected point or a
free orbit in the greatest surviving domain. -/
def isNonemptyWithFreeB8Targets (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (A : TreeRegisters.GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : FreeOrbit J.colors m c → Bool) (selected : Fin n → Fin J.clauses.length → Bool) : Bool :=
  let S := ProtectedRectangles.Plan.ofInput J rectangles
  let allowed' := ProtectedRectangles.filter axes S allowed
  let tests := branchTests axes P S
  globalCheck J axes P allowed' tests &&
    ProtectedRectangles.protectedCheck axes S P &&
    ProtectedPrecedence.protectedCheck S.precedence P &&
    ProtectedTargetRun.isNonemptyWithFreeB8Targets L P axes A
      (retainedOrbits J axes allowed' tests) J.clauses selected

theorem existsDomainWithFreeB8Targets (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (A : TreeRegisters.GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : FreeOrbit J.colors m c → Bool) (selected : Fin n → Fin J.clauses.length → Bool)
    (accepted : isNonemptyWithFreeB8Targets J L P axes A rectangles allowed selected = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family J.colors axes q)
        (C : MixedProtectedWitnesses.Certified I (fun j => V [] (L.name j)) P F),
        let S := ProtectedRectangles.Plan.ofInput J rectangles
        let pc := fun j => V [] (L.name j)
        let allowed' := ProtectedRectangles.filter axes S allowed
        let tests := branchTests axes P S
        let forced := fun p t => S.forced p t = true
        let B := data (T := tests) (I := I) (pc := pc) (allowed := allowed') F forced
        ProtectedIncomparablePlan.Ordered F ∧
        DomainFacts J I pc allowed' tests F forced ∧
        ∀ i (a : Point axes q i) (e : Fin J.clauses.length), selected (C.tag i a) e = true →
          requires (F.profile i a).color J.clauses[e.val] = true →
          ∃ y, Witness B J.clauses[e.val] (.inr ⟨i, a⟩) y := by
  let S := ProtectedRectangles.Plan.ofInput J rectangles
  let allowed' := ProtectedRectangles.filter axes S allowed
  let tests := branchTests axes P S
  simp only [isNonemptyWithFreeB8Targets, Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨hg, hc⟩, hp⟩, run⟩ := accepted
  obtain ⟨q, V, hv, hb, I, F, C, sorted, order, witnesses⟩ :=
    ProtectedTargetRun.existsCertifiedWithFreeB8Targets L P axes A
      (retainedOrbits J axes allowed' tests) retainedOrbits_legal J.clauses selected
      (fun p t => S.forced p t = true) run
  have precedence := (ProtectedPrecedence.protectedCheck_iff C sorted S.precedence).mp hp
  have protectedPoints := ProtectedRectangles.protected_admissible C S hc precedence
  refine ⟨q, V, hv, hb, I, F, C, order, domainFacts C S allowed sorted hg protectedPoints, ?_⟩
  intro i a e hs hd
  obtain ⟨comparison, incomparable | free⟩ := witnesses i a e hs
  · exact protectedWitness i a _ comparison incomparable hd
  cases hcl : J.clauses[e.val] <;> simp only [hcl, ProtectedTargetRun.FreeB8Target] at free
  case b8 src targets =>
    obtain ⟨o, ho, y, hy, color, gap⟩ := free
    obtain ⟨z, rfl⟩ := free_of_retained ho hy
    exact ⟨.inl z, protectedGapWitness i a z src targets color gap⟩

/-- For B6 and B7, inspect the greatest surviving free orbit set using
the source's cut positions and precedence slot. -/
def hasFreeComparisonTarget (J : Input) (axes : Fin m → Axis s r c)
    (allowed : FreeOrbit J.colors m c → Bool) (T : Tests J.colors m c)
    (i : Fin m) (source : ProtectedFreeComparisonPlan.Source J.colors m c) (cl : Clause J.colors) : Bool :=
  (retainedOrbits J axes allowed T).any (ProtectedFreeComparisonPlan.test axes i source cl)

theorem hasFreeComparisonTarget_iff (sorted : PrecedenceSlots.Sorted pc)
    (forced : Fin J.colors → Fin J.colors → Prop) (i : Fin m) (a : Point axes q i)
    (upper : Bool) (src : Fin J.colors) (targets : List (Fin J.colors)) :
    let cl := if upper then Clause.b6 src targets else Clause.b7 src targets
    hasFreeComparisonTarget J axes allowed T i
      (ProtectedFreeComparisonPlan.Source.ofProfile I pc (F.profile i a)) cl = true ↔
      ∃ y : Free J I pc allowed T, ProtectedFreeWitnesses.Target F forced i a cl y.val.val := by
  dsimp only
  rw [hasFreeComparisonTarget, List.any_eq_true]
  constructor
  · rintro ⟨d, hd, h⟩
    have occupied := (mem_enumerate_iff I pc sorted d).mp (retainedOrbits_legal d hd)
    obtain ⟨y, hy, witness⟩ :=
      (ProtectedFreeComparisonPlan.test_iff sorted F forced i a upper src targets d occupied).mp h
    obtain ⟨z, rfl⟩ := free_of_retained hd hy
    exact ⟨z, witness⟩
  · rintro ⟨y, h⟩
    have correct := index_realizes y.val
    exact ⟨_, List.mem_map.mpr ⟨index y.val, y.property, rfl⟩,
      (ProtectedFreeComparisonPlan.test_iff sorted F forced i a upper src targets _ ⟨_, correct⟩).mpr
        ⟨_, correct, h⟩⟩

theorem protectedFreeComparisonWitness (sorted : PrecedenceSlots.Sorted pc)
    (i : Fin m) (a : Point axes q i) (upper : Bool) (src : Fin J.colors) (targets : List (Fin J.colors))
    (source : ProtectedFreeComparisonPlan.Source J.colors m c)
    (realizes : source = ProtectedFreeComparisonPlan.Source.ofProfile I pc (F.profile i a))
    (checked : hasFreeComparisonTarget J axes allowed T i source
      (if upper then .b6 src targets else .b7 src targets) = true) :
    ∃ y, Witness (data (T := T) (I := I) (pc := pc) (allowed := allowed) F forced)
      (if upper then .b6 src targets else .b7 src targets) (.inr ⟨i, a⟩) (.inl y) := by
  rw [realizes] at checked
  obtain ⟨y, h⟩ := (hasFreeComparisonTarget_iff sorted forced i a upper src targets).mp checked
  cases upper <;> exact ⟨y, h⟩

/-- The local B6/B7 decision permits a protected target or a surviving free target. -/
def comparisonChoice (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (allowed : FreeOrbit J.colors m c → Bool) (T : Tests J.colors m c)
    (t : Fin n) (bits : Fin (ProtectedComparisonPlan.Slots m c n) → Bool)
    (membership : Fin m → Bool → Bool) (o : Fin (r ^ r))
    (upper : Bool) (src : Fin J.colors) (targets : List (Fin J.colors)) : Bool :=
  let cl := if upper then Clause.b6 src targets else Clause.b7 src targets
  ProtectedComparisonPlan.clauseAnswer P t bits cl ||
    hasFreeComparisonTarget J axes allowed T (P.label t).axis
      (ProtectedFreeComparisonPlan.readSourceAt axes P L t bits membership o) cl

theorem comparisonChoice_sound {L : ProtectedTargetPlan.Layout s r m c n}
    {P : MixedProtectedWitnesses.Table J.colors m c n} {V : Node → Fin r → Node}
    {bits : Node → Fin (ProtectedComparisonPlan.Slots m c n) → Bool}
    (C : MixedProtectedWitnesses.Certified I (fun j => V [] (L.name j)) P F)
    (sorted : PrecedenceSlots.Sorted (fun j => V [] (L.name j)))
    (checks : ProtectedComparisonPlan.Projection L P axes q V bits)
    (W : ProtectedTargetPlan.View L P axes q V F) (tag : C.tag = W.tag)
    (i : Fin m) (a : Point axes q i) (membership : Fin m → Bool → Bool)
    (member : ∀ j hi, (axes j).shape ≠ .dense → (membership j hi = true ↔
      ∃ u, (if hi then (F.profile i a).hi j else (F.profile i a).lo j).val u))
    (names : ∀ j, V a.val (L.name j) = V [] (L.name j))
    (upper : Bool) (src : Fin J.colors) (targets : List (Fin J.colors))
    (needed : (F.profile i a).color = src)
    (accepted : comparisonChoice J L P axes allowed T (C.tag i a) (bits a.val) membership
      (TreeRegisters.orderType r (V a.val)) upper src targets = true) :
    ∃ y, Witness (data (T := T) (I := I) (pc := fun j => V [] (L.name j)) (allowed := allowed) F forced)
      (if upper then .b6 src targets else .b7 src targets) (.inr ⟨i, a⟩) y := by
  simp only [comparisonChoice, Bool.or_eq_true] at accepted
  rcases accepted with protectedAnswer | freeAnswer
  · rw [tag] at protectedAnswer
    have h := (ProtectedComparisonPlan.clauseAnswer_iff checks W C tag forced i a _).mp protectedAnswer
    cases upper
    · exact comparisonWitness i a (.b7 src targets) h (beq_iff_eq.mpr needed)
    · exact comparisonWitness i a (.b6 src targets) h (beq_iff_eq.mpr needed)
  · rw [tag, W.axis] at freeAnswer
    have source := ProtectedFreeComparisonPlan.readSourceAt_eq (I := I) checks W i a membership member names
    obtain ⟨y, hy⟩ := protectedFreeComparisonWitness sorted i a upper src targets _ source freeAnswer
    exact ⟨.inl y, hy⟩

/-- Check every protected source against both kinds of targets on the same
branch that checks the free sources, B3, B9, and B10. -/
def isNonemptyWithAllWitnesses (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (A : TreeRegisters.GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : FreeOrbit J.colors m c → Bool) : Bool :=
  let S := ProtectedRectangles.Plan.ofInput J rectangles
  let allowed' := ProtectedRectangles.filter axes S allowed
  let tests := branchTests axes P S
  globalCheck J axes P allowed' tests &&
    ProtectedRectangles.protectedCheck axes S P &&
    ProtectedPrecedence.protectedCheck S.precedence P &&
    ProtectedTargetRun.isNonemptyWithEntanglement L P axes A
      (retainedOrbits J axes allowed' tests) J.clauses (fun _ _ => true)

theorem existsDomainWithAllWitnesses (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (A : TreeRegisters.GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : FreeOrbit J.colors m c → Bool)
    (accepted : isNonemptyWithAllWitnesses J L P axes A rectangles allowed = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family J.colors axes q)
        (_C : MixedProtectedWitnesses.Certified I (fun j => V [] (L.name j)) P F),
        let S := ProtectedRectangles.Plan.ofInput J rectangles
        let pc := fun j => V [] (L.name j)
        let allowed' := ProtectedRectangles.filter axes S allowed
        let tests := branchTests axes P S
        let forced := fun p t => S.forced p t = true
        let B := data (T := tests) (I := I) (pc := pc) (allowed := allowed') F forced
        ProtectedTargetRun.EntanglementHolds F forced J.clauses ∧
        DomainFacts J I pc allowed' tests F forced ∧
        ∀ (x : Domain J I pc allowed' tests) (e : Fin J.clauses.length),
          requires (B.color x) J.clauses[e.val] = true → ∃ y, Witness B J.clauses[e.val] x y := by
  let S := ProtectedRectangles.Plan.ofInput J rectangles
  let allowed' := ProtectedRectangles.filter axes S allowed
  let tests := branchTests axes P S
  simp only [isNonemptyWithAllWitnesses, Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨hg, hc⟩, hp⟩, run⟩ := accepted
  obtain ⟨q, V, hv, hb, I, F, C, sorted, _, entangled, witnesses⟩ :=
    ProtectedTargetRun.existsCertifiedWithEntanglement L P axes A
      (retainedOrbits J axes allowed' tests) retainedOrbits_legal J.clauses (fun _ _ => true)
      (fun p t => S.forced p t = true) run
  have precedence := (ProtectedPrecedence.protectedCheck_iff C sorted S.precedence).mp hp
  have facts := domainFacts C S allowed sorted hg (ProtectedRectangles.protected_admissible C S hc precedence)
  refine ⟨q, V, hv, hb, I, F, C, entangled, facts, ?_⟩
  intro x e need
  cases x with
  | inl z => exact facts.freeWitness z e need
  | inr point =>
    obtain ⟨i, a⟩ := point
    obtain ⟨comparison, gap⟩ := witnesses i a e rfl
    cases cl : J.clauses[e.val] <;> simp only [cl, requires, Bool.false_eq_true] at need
    case b6 src targets =>
      rw [cl] at comparison
      rcases comparison with h | ⟨o, ho, y, hy, h⟩
      · exact comparisonWitness i a _ h need
      · obtain ⟨z, rfl⟩ := free_of_retained ho hy
        exact ⟨.inl z, h⟩
    case b7 src targets =>
      rw [cl] at comparison
      rcases comparison with h | ⟨o, ho, y, hy, h⟩
      · exact comparisonWitness i a _ h need
      · obtain ⟨z, rfl⟩ := free_of_retained ho hy
        exact ⟨.inl z, h⟩
    case b8 src targets =>
      rw [cl] at gap
      rcases gap with h | ⟨o, ho, y, hy, color, miss⟩
      · exact protectedWitness i a _ trivial h need
      · obtain ⟨z, rfl⟩ := free_of_retained ho hy
        exact ⟨.inl z, protectedGapWitness i a z src targets color miss⟩

private def needsAnchor (J : Input) (t : Fin J.colors) : Bool :=
  J.clauses.contains (.b1 t) || J.clauses.contains (.b5a t)

private def typeGuard (J : Input) (t : Fin J.colors) (above : Fin J.colors → Bool) : Bool :=
  J.clauses.all fun
    | .b2a a => !(t == a) || !above a
    | .b2b a b =>
      (!(t == a) || (!(t == b) && !above b)) && (!(t == b) || !above a)
    | .b4 a b => !(t == a) || !above b
    | .b9 allowed => allowed.contains t
    | _ => true

def admissibleFree (J : Input) (allowed : FreeOrbit J.colors m c → Bool)
    (o : FreeOrbit J.colors m c) : Bool :=
  allowed o && !needsAnchor J o.color && typeGuard J o.color o.above

def protectedTypeGuard (J : Input) (axes : Fin m → Axis s r c)
    (P : MixedProtectedWitnesses.Table J.colors m c n) : Bool :=
  ((List.finRange m).all fun i =>
    (!J.clauses.contains (.b1 (P.colors i)) || !((axes i).shape == .dense)) &&
    ((List.finRange m).all fun j => !(P.colors i == P.colors j) || i == j)) &&
  ((List.finRange n).all fun t =>
    !(P.bounds false t).isSome || typeGuard J (P.colors (P.label t).axis) (P.label t).above)

private theorem typeGuard_of_model {J : Input} {M : ColoredOrder J.colors} (hM : Models J M)
    (a : M.Domain) (above : Fin J.colors → Bool)
    (real : ∀ t, above t = true → Separators.aboveSet M a t) :
    typeGuard J (M.color a) above = true := by
  apply List.all_eq_true.mpr
  intro cl member
  have noAbove {t : Fin J.colors} (h : ¬ Separators.aboveSet M a t) : (!above t) = true := by
    simp only [Bool.not_eq_true']
    cases e : above t with
    | false => rfl
    | true => exact (h (real t e)).elim
  cases cl with
  | b2a t =>
    by_cases col : M.color a = t
    · have h : ¬ Separators.aboveSet M a t := by
        rintro ⟨b, hb, lt⟩
        have ne : a ≠ b := fun e => M.irrefl _ (e ▸ lt)
        exact (hM _ member a b col hb ne).2.1 lt
      simpa [typeGuard, col] using noAbove h
    · simp [col]
  | b2b t u =>
    have h (col : M.color a = t) : M.color a ≠ u ∧ (!above u) = true := by
      refine ⟨fun e => (hM _ member a a col e).1 rfl, noAbove ?_⟩
      rintro ⟨b, hb, lt⟩
      exact (hM _ member a b col hb).2.1 lt
    have rev (col : M.color a = u) : (!above t) = true := noAbove (by
      rintro ⟨b, hb, lt⟩
      exact (hM _ member b a hb col).2.2 lt)
    by_cases left : M.color a = t <;> by_cases right : M.color a = u
    · exact ((h left).1 right).elim
    · have ne : t ≠ u := fun eq => right (left.trans eq)
      simpa [left, ne] using (h left).2
    · have ne : u ≠ t := fun eq => left (right.trans eq)
      simpa [right, ne] using rev right
    · simp [left, right]
  | b4 t u =>
    by_cases col : M.color a = t
    · have h : ¬ Separators.aboveSet M a u := by
        rintro ⟨b, hb, lt⟩
        exact hM _ member a b col hb lt
      simpa [typeGuard, col] using noAbove h
    · simp [col]
  | b9 allowed => simpa using List.contains_iff_mem.mpr (hM _ member a)
  | _ => rfl

theorem protectedTypeGuard_of_model {J : Input} {M : ColoredOrder J.colors} (hM : Models J M)
    (axes : Fin m → Axis s r c) (P : MixedProtectedWitnesses.Table J.colors m c n)
    (injectiveColors : ∀ i j, P.colors i = P.colors j → i = j)
    (singleton : ∀ i, Clause.b1 (P.colors i) ∈ J.clauses → (axes i).shape ≠ .dense)
    (occupied : ∀ t, (P.bounds false t).isSome = true → ∃ a : M.Domain,
      M.color a = P.colors (P.label t).axis ∧ ∀ u, (P.label t).above u = true → Separators.aboveSet M a u) :
    protectedTypeGuard J axes P = true := by
  simp only [protectedTypeGuard, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro i
    constructor
    · by_cases h : Clause.b1 (P.colors i) ∈ J.clauses
      · exact Or.inr (by rw [← Bool.not_eq_true, beq_iff_eq]; exact singleton i h)
      · exact Or.inl (by simpa only [← Bool.not_eq_true, List.contains_iff_mem] using h)
    · intro j
      by_cases h : P.colors i = P.colors j
      · exact Or.inr (injectiveColors i j h)
      · exact Or.inl (by rw [← Bool.not_eq_true, beq_iff_eq]; exact h)
  · intro t
    cases h : (P.bounds false t).isSome
    · exact Or.inl rfl
    · obtain ⟨a, col, real⟩ := occupied t h
      exact Or.inr (col ▸ typeGuard_of_model hM a (P.label t).above real)

theorem admissibleFree_of_model {J : Input} {M : ColoredOrder J.colors} (hM : Models J M)
    (allowed : FreeOrbit J.colors m c → Bool) (o : FreeOrbit J.colors m c) (a : M.Domain)
    (col : M.color a = o.color) (free : ¬ chainSpecified J (M.color a)) (permitted : allowed o = true)
    (real : ∀ u, o.above u = true → Separators.aboveSet M a u) : admissibleFree J allowed o = true := by
  have absent : needsAnchor J o.color = false := by
    rw [← col, ← Bool.not_eq_true]
    simpa only [needsAnchor, Bool.or_eq_true, List.contains_iff_mem, chainSpecified, or_comm] using free
  simp only [admissibleFree, permitted, absent, Bool.not_false, Bool.true_and]
  exact col ▸ typeGuard_of_model hM a o.above real

theorem admissibleFree_color {J : Input} {allowed : FreeOrbit J.colors m c → Bool}
    {o : FreeOrbit J.colors m c} (ok : admissibleFree J allowed o = true)
    {colors : List (Fin J.colors)} (cl : Clause.b9 colors ∈ J.clauses) : o.color ∈ colors := by
  have check := (Bool.and_eq_true_iff.mp ok).2
  exact List.contains_iff_mem.mp (List.all_eq_true.mp check _ cl)

/-- Add singleton and forbidden-type checks to the common witness branch. -/
def isNonemptyWithTypeChecks (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (A : TreeRegisters.GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : FreeOrbit J.colors m c → Bool) : Bool :=
  protectedTypeGuard J axes P && isNonemptyWithAllWitnesses J L P axes A rectangles (admissibleFree J allowed)

private theorem typeGuard_holds {D : Type} {K : Type} {A : K → Type}
    (J : Input) (B : Data D (Fin J.colors) K A)
    (guard : ∀ x : D, ∃ above : Fin J.colors → Bool, typeGuard J (B.color x) above = true ∧
      ∀ t, B.above x t → above t = true)
    (cl : Clause J.colors) (hcl : cl ∈ J.clauses) :
    match cl with
    | .b2a t => ∀ a b, B.color a = t → B.color b = t → ¬ B.Q a b
    | .b2b t s => (∀ a, B.color a = t → B.color a ≠ s) ∧
        ∀ a b, B.color a = t → B.color b = s → ¬ B.Q a b ∧ ¬ B.Q b a
    | .b4 t s => ∀ a b, B.color a = t → B.color b = s → ¬ B.Q a b
    | _ => True := by
  have rule (x : D) (above : Fin J.colors → Bool)
      (h : typeGuard J (B.color x) above = true) :=
    List.all_eq_true.mp h cl hcl
  cases cl with
  | b2a t =>
    intro x y hx hy edge
    obtain ⟨ab, checked, ha⟩ := guard x
    have e := ha t (edge.1.1 (Or.inl hy))
    simpa [hx, e] using rule x ab checked
  | b2b t s =>
    refine ⟨?_, ?_⟩
    · intro x hx hy
      obtain ⟨ab, checked, _⟩ := guard x
      have e := rule x ab checked
      have eq : t = s := hx.symm.trans hy
      subst s
      simp [hx] at e
    · intro x y hx hy
      constructor
      · intro edge
        obtain ⟨ab, checked, ha⟩ := guard x
        have e := ha s (edge.1.1 (Or.inl hy))
        have e' := rule x ab checked
        simp [hx, e] at e'
      · intro edge
        obtain ⟨ab, checked, ha⟩ := guard y
        have e := ha t (edge.1.1 (Or.inl hx))
        have e' := rule y ab checked
        simp [hy, e] at e'
  | b4 t s =>
    intro x y hx hy edge
    obtain ⟨ab, checked, ha⟩ := guard x
    have e := ha s (edge.1.1 (Or.inl hy))
    simpa [hx, e] using rule x ab checked
  | _ => trivial

/-- The certificate clauses on the domain computed by a finite branch. -/
def CheckedClause {D K : Type} {A : K → Type} {k : Nat}
    (B : Data D (Fin k) K A) (cl : Clause k) : Prop :=
  match cl with
  | .b1 t => (∀ a, B.color a = t → B.Protected a) ∧
      ∀ a b, B.color a = t → B.color b = t → a = b
  | .b2a t => ∀ a b, B.color a = t → B.color b = t → ¬ B.Q a b
  | .b2b t s => (∀ a, B.color a = t → B.color a ≠ s) ∧
      ∀ a b, B.color a = t → B.color b = s → ¬ B.Q a b ∧ ¬ B.Q b a
  | .b3 t s => B.forced t s
  | .b4 t s => ∀ a b, B.color a = t → B.color b = s → ¬ B.Q a b
  | .b5a t => (∀ a, B.color a = t → B.Protected a) ∧
      ∀ a b, B.color a = t → B.color b = t → a ≠ b → B.Q a b ∨ B.Q b a
  | .b5b t s => ∀ a b, B.color a = t → B.color b = s →
      (B.Protected a ∨ B.Protected b) ∧ (B.Q a b ∨ B.Q b a)
  | .b6 t _ | .b7 t _ | .b8 t _ => ∀ a, B.color a = t → ∃ b, Witness B cl a b
  | .b9 .. | .b10 .. => GlobalHolds B cl

private theorem point_unique (I : Interpretation axes q) (i : Fin m)
    (shape : (axes i).shape ≠ .dense) (a b : Point axes q i) : a = b := by
  have h := I.checked i
  cases he : (axes i).shape with
  | dense => exact (shape he).elim
  | empty =>
    rw [Axis.Holds, he] at h
    exact Subtype.ext (h.shape.unique _ _ a.property b.property)
  | singleton =>
    rw [Axis.Holds, he] at h
    exact Subtype.ext (h.shape.unique _ _ a.property b.property)

set_option maxHeartbeats 500000 in
theorem existsDomainWithTypeChecks (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (A : TreeRegisters.GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : FreeOrbit J.colors m c → Bool)
    (entanglement : ProtectedEntanglement J)
    (accepted : isNonemptyWithTypeChecks J L P axes A rectangles allowed = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family J.colors axes q),
        let S := ProtectedRectangles.Plan.ofInput J rectangles
        let pc := fun j => V [] (L.name j)
        let allowed' := ProtectedRectangles.filter axes S (admissibleFree J allowed)
        let tests := branchTests axes P S
        let forced := fun p t => S.forced p t = true
        let B := data (T := tests) (I := I) (pc := pc) (allowed := allowed') F forced
        DomainFacts J I pc allowed' tests F forced ∧
        ∀ cl ∈ J.clauses, CheckedClause B cl := by
  let S := ProtectedRectangles.Plan.ofInput J rectangles
  let allowed' := ProtectedRectangles.filter axes S (admissibleFree J allowed)
  let tests := branchTests axes P S
  let forced := fun p t => S.forced p t = true
  obtain ⟨protectedTypes, run⟩ := (Bool.and_eq_true _ _).mp accepted
  obtain ⟨q, V, hv, hb, I, F, C, entangled, facts, witnesses⟩ := existsDomainWithAllWitnesses
    J L P axes A rectangles (admissibleFree J allowed) run
  let pc := fun j => V [] (L.name j)
  let B := data (T := tests) (I := I) (pc := pc) (allowed := allowed') F forced
  have freeGuard (x : Free J I pc allowed' tests) :
      admissibleFree J allowed (descriptor axes allowed' (index x.val)) = true := by
    have h := List.getElem_mem (l := entries axes allowed') (index x.val).isLt
    have admitted := (List.mem_filter.mp h).2
    exact ((Bool.and_eq_true _ _).mp admitted).1
  have anchor (t : Fin J.colors) (a : Domain J I pc allowed' tests)
      (specified : chainSpecified J t) (color : B.color a = t) : B.Protected a := by
    cases a with
    | inr p => exact ⟨p.1, rfl⟩
    | inl x =>
      have h := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (freeGuard x)).1).2
      have col := (index_realizes x.val).color
      change x.val.val.color = t at color
      rw [← col, color] at h
      have forbidden : ¬ Clause.b1 t ∈ J.clauses ∧ ¬ Clause.b5a t ∈ J.clauses := by
        simpa [needsAnchor] using h
      rcases specified with hb | hb
      · exact (forbidden.2 hb).elim
      · exact (forbidden.1 hb).elim
  have occupied (i : Fin m) (a : Point axes q i) (t : Fin n) (ht : C.tag i a = t) :
      (P.bounds false t).isSome = true := by
    have e := C.axis i a
    rw [ht] at e
    subst i
    cases bounds : P.bounds false t with
    | none => exact (C.empty false t bounds ⟨a, ht⟩).elim
    | some _ => rfl
  have guarded (a : Domain J I pc allowed' tests) :
      ∃ above : Fin J.colors → Bool, typeGuard J (B.color a) above = true ∧
        ∀ t, B.above a t → above t = true := by
    cases a with
    | inl x =>
      have desc := index_realizes x.val
      refine ⟨x.val.val.above, ?_, fun _ h => h⟩
      change typeGuard J x.val.val.color x.val.val.above = true
      rw [desc.color, desc.above]
      exact ((Bool.and_eq_true _ _).mp (freeGuard x)).2
    | inr p =>
      obtain ⟨i, a⟩ := p
      let t := C.tag i a
      have axis : (P.label t).axis = i := C.axis i a
      have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp protectedTypes).2 t (List.mem_finRange t)
      rw [occupied i a t rfl, Bool.not_true, Bool.false_or, axis] at h
      refine ⟨(F.profile i a).above, ?_, fun _ h => h⟩
      change typeGuard J (F.profile i a).color (F.profile i a).above = true
      rw [C.above, F.color_eq, ← C.colors]
      exact h
  have singleton (t : Fin J.colors) (cl : Clause.b1 t ∈ J.clauses)
      (a b : Domain J I pc allowed' tests) (ha : B.color a = t) (hb : B.color b = t) : a = b := by
    have pa := anchor t a (Or.inr cl) ha
    have pb := anchor t b (Or.inr cl) hb
    cases a with
    | inl x => obtain ⟨i, hi⟩ := pa; cases hi
    | inr a =>
      cases b with
      | inl x => obtain ⟨i, hi⟩ := pb; cases hi
      | inr b =>
        obtain ⟨i, a⟩ := a
        obtain ⟨j, b⟩ := b
        change (F.profile i a).color = t at ha
        change (F.profile j b).color = t at hb
        rw [F.color_eq, ← C.colors] at ha hb
        have guard := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp protectedTypes).1 i (List.mem_finRange i)
        have eq := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp guard).2 j (List.mem_finRange j)
        have ij : i = j := by simpa [ha, hb] using eq
        subst j
        have nd : (axes i).shape ≠ .dense := by
          simpa [ha, cl] using ((Bool.and_eq_true _ _).mp guard).1
        rw [point_unique I i nd a b]
  have comparable (a b : Domain J I pc allowed' tests) (ha : B.Protected a) (hb : B.Protected b)
      (need : ProtectedEntanglementPlan.required J.clauses (B.color a) (B.color b) = true)
      (ne : a ≠ b) : B.Q a b ∨ B.Q b a := by
    cases a with
    | inl x => obtain ⟨i, hi⟩ := ha; cases hi
    | inr a =>
      cases b with
      | inl x => obtain ⟨i, hi⟩ := hb; cases hi
      | inr b => exact entangled a.1 b.1 a.2 b.2 need (fun e => ne (congrArg Sum.inr e))
  refine ⟨q, V, hv, hb, I, F, facts, ?_⟩
  intro cl hcl
  have guard := typeGuard_holds J B guarded cl hcl
  have witness (a : Domain J I pc allowed' tests) (h : requires (B.color a) cl = true) :
      ∃ b, Witness B cl a b := by
    obtain ⟨e, he, eq⟩ := List.getElem_of_mem hcl
    have hw := witnesses a ⟨e, he⟩ (show requires (B.color a) J.clauses[e] = true by rw [eq]; exact h)
    rwa [eq] at hw
  cases cl with
  | b1 t => exact ⟨fun a => anchor t a (Or.inr hcl), singleton t hcl⟩
  | b2a _ | b2b _ _ | b4 _ _ => exact guard
  | b3 t u => exact (ProtectedRectangles.Plan.ofInput_forced_iff J rectangles t u).mpr hcl
  | b5a t =>
    have protect (a : Domain J I pc allowed' tests) := anchor t a (Or.inl hcl)
    refine ⟨protect, fun a b ha hb ne => comparable a b (protect a ha) (protect b hb) ?_ ne⟩
    change B.color a = t at ha
    change B.color b = t at hb
    simp [ProtectedEntanglementPlan.required, ha, hb, hcl]
  | b5b t u =>
    obtain ⟨ne, ht, hu⟩ := entanglement t u hcl
    intro a b ha hb
    have pa := anchor t a ht ha
    have pb := anchor u b hu hb
    refine ⟨Or.inl pa, comparable a b pa pb ?_ (fun eq => ne (ha.symm.trans (eq ▸ hb)))⟩
    change B.color a = t at ha
    change B.color b = u at hb
    simp [ProtectedEntanglementPlan.required, ha, hb, hcl]
  | b6 _ _ | b7 _ _ | b8 _ _ => exact fun a ha => witness a (beq_iff_eq.mpr ha)
  | b9 _ | b10 _ => exact facts.global _ hcl

/-- Acceptance of a supplied finite branch is sound for the original
protected normal form. -/
theorem satisfiable_of_branch (J : Input) (L : ProtectedTargetPlan.Layout s r m c n)
    (P : MixedProtectedWitnesses.Table J.colors m c n) (axes : Fin m → Axis s r c)
    (A : TreeRegisters.GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : FreeOrbit J.colors m c → Bool)
    (entanglement : ProtectedEntanglement J)
    (accepted : isNonemptyWithTypeChecks J L P axes A rectangles allowed = true) :
    NormalForm.Satisfiable.{0} J := by
  obtain ⟨q, V, _, _, I, F, facts, clauses⟩ :=
    existsDomainWithTypeChecks J L P axes A rectangles allowed entanglement accepted
  apply ProfileCertificate.satisfiable
  refine ⟨data F _, facts.inhabited, facts.forcedSound _ _, ?_⟩
  intro cl hc
  have checked := clauses cl hc
  cases cl <;> exact checked

end FO2PO.ProtectedPrunedDomain
