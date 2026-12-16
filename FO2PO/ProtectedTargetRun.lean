import FO2PO.ProtectedOrderPlan
import FO2PO.ProtectedRectangles
import FO2PO.ProtectedIncomparablePlan
import FO2PO.ProtectedAnchorPlan
import FO2PO.ProtectedFreeComparisonPlan
import FO2PO.ProtectedEntanglementPlan
import FO2PO.TreeQueryRealization

/-! Verify the precedence and cut plans on a single labelled register tree. -/
namespace FO2PO.ProtectedTargetRun

open ModelPrep TreeRegisters TreeQueries QueryAllocation ProtectedCutPlan
open MixedFreeOrbits MixedProtectedWitnesses
open ProtectedTargetPlan (Layout)

variable {s r m c k n : Nat}

private abbrev PrecSlots (n : Nat) := ProtectedTargetPlan.Slots n

private def liftAxis (extra : Nat) (A : Axis s r c) :
    Axis (States s extra) (Registers r extra) c where
  rank := original extra A.rank
  labels := ⟨fun p => A.labels.chain (source p), fun j p => A.labels.member j (source p)⟩
  kind := A.kind
  shape := A.shape

private def liftLayout (extra : Nat) (L : Layout s r m c n) :
    Layout (States s extra) (Registers r extra) m c n where
  tag p := L.tag (source p)
  precedence := original extra L.precedence
  name j := original extra (L.name j)
  boundary j hi := original extra (L.boundary j hi)
  closed j hi p := L.closed j hi (source p)

private def liftConstraint (extra : Nat) (C : Constraint s r m c) :
    Constraint (States s extra) (Registers r extra) m c where
  axis := C.axis
  name := C.name
  boundary := original extra C.boundary
  closed p := C.closed (source p)
  sources p := C.sources (source p)
  check := C.check

private theorem liftAxis_holds_iff (A : Axis s r c) {extra : Nat} (q : Node → Fin (States s extra)) :
    (liftAxis extra A).Holds q ↔ A.Holds (baseStates q) := by
  cases h : A.shape <;> simp only [Axis.Holds, liftAxis, h]
  · exact ⟨fun D => ⟨⟨D.shape.present, D.shape.unique⟩, D.kinds, D.member⟩,
      fun D => ⟨⟨D.shape.present, D.shape.unique⟩, D.kinds, D.member⟩⟩
  · exact ⟨fun D => ⟨⟨D.shape.present, D.shape.unique⟩, D.kinds, D.member⟩,
      fun D => ⟨⟨D.shape.present, D.shape.unique⟩, D.kinds, D.member⟩⟩
  · exact ⟨fun D => ⟨D.shape, D.initial, D.kinds, D.step, D.mate⟩,
      fun D => ⟨D.shape, D.initial, D.kinds, D.step, D.mate⟩⟩

private theorem liftConstraint_holds_iff (axes : Fin m → Axis s r c)
    (C : Constraint s r m c) {extra : Nat} (q : Node → Fin (States s extra))
    (V : Node → Fin (Registers r extra) → Node) :
    (liftConstraint extra C).Holds (fun i => liftAxis extra (axes i)) q V ↔
      C.Holds axes (baseStates q) (baseValues V) := by
  cases h : C.check <;> simp only [Constraint.Holds, liftConstraint, h] <;> rfl

private abbrev CheckCount (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) := (ProtectedTargetPlan.cutChecks L T axes).length

abbrev CutSlots (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  ProtectedCutPlan.Slots m c (CheckCount L T axes)

abbrev State (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  Fin (States (States s (PrecSlots n)) (CutSlots L T axes))

abbrev Values (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  Node → Fin (Registers (Registers r (PrecSlots n)) (CutSlots L T axes)) → Node

def liftedAxes (n : Nat) (axes : Fin m → Axis s r c) :=
  fun i => liftAxis (PrecSlots n) (axes i)

def liftedChecks (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) :=
  fun i => liftConstraint (PrecSlots n) (ProtectedTargetPlan.cutTable L T axes i)

private def cutQueries (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  table (ProtectedCutPlan.requests (liftedAxes n axes) (liftedChecks L T axes))

private def cutGuards (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  ProtectedCutPlan.guards (liftedAxes n axes) (liftedChecks L T axes)


private def appendLayout {a b r : Nat} (P : TreeExtrema.Layout a r)
    (C : TreeExtrema.Layout b (Registers r b)) : TreeExtrema.Layout (a + b) (Registers r b) :=
  ⟨Fin.addCases (original b ∘ P.value) C.value,
    Fin.addCases (original b ∘ P.lower) C.lower,
    Fin.addCases (original b ∘ P.upper) C.upper⟩

private theorem appendLayout_exact_iff {a b r : Nat} (P : TreeExtrema.Layout a r)
    (C : TreeExtrema.Layout b (Registers r b)) (V : Node → Fin (Registers r b) → Node) :
    TreeExtrema.Exact (appendLayout P C) V ↔
      TreeExtrema.Exact P (baseValues V) ∧ TreeExtrema.Exact C V := by
  constructor
  · intro H
    refine ⟨fun i u => ?_, fun i u => ?_⟩
    · simpa [appendLayout, baseValues] using H (i.castAdd b) u
    · simpa [appendLayout] using H (i.natAdd a) u
  · rintro ⟨HP, HC⟩ i
    refine Fin.addCases (m := a) (n := b) ?_ ?_ i
    · intro j u
      simpa [appendLayout, baseValues] using HP j u
    · intro j u
      simpa [appendLayout] using HC j u

private theorem appendLayout_exactData {a b r : Nat} (P : TreeExtrema.Layout a r)
    (C : TreeExtrema.Layout b (Registers r b))
    (V : Node → Fin (Registers r b) → CountableOrderCompletion.DataValue)
    (W : Node → Fin r → CountableOrderCompletion.DataValue)
    (originalValues : ∀ u j, V u (original b j) = W u j)
    (hp : CountableOrderCompletion.Exact P W) (hc : CountableOrderCompletion.Exact C V) :
    CountableOrderCompletion.Exact (appendLayout P C) V := by
  intro i
  refine Fin.addCases (m := a) (n := b) ?_ ?_ i
  · intro j u
    simpa [appendLayout, originalValues] using hp j u
  · intro j u
    simpa [appendLayout] using hc j u

/-- Exactness is tested once, on both families of registers of the outer tree. -/
private def layout (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  appendLayout (TreeQueryCompiler.layout (ProtectedTargetPlan.queries L T axes))
    (TreeQueryCompiler.layout (cutQueries L T axes))

private abbrev DataValues (r : Nat) := Node → Fin r → CountableOrderCompletion.DataValue

private theorem target_cut_data (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (p : Node → Fin s) (values : DataValues r)
    (lo hi : CountableOrderCompletion.DataValue)
    (bounds : let O := CountableOrderCompletion.order
      O.le lo hi ∧ ∀ u i, O.le lo (values u i) ∧ O.le (values u i) hi) :
    ∃ (Q : Node → State L T axes)
      (W : DataValues (Registers (Registers r (PrecSlots n)) (CutSlots L T axes))),
      baseStates (baseStates Q) = p ∧
      (∀ u j, baseValues (baseValues W) u j = values u j) ∧
      CountableOrderCompletion.Exact (layout L T axes) W ∧
      (∀ i, TreeQueryCompiler.LocalRunOver CountableOrderCompletion.order
        (ProtectedTargetPlan.queries L T axes i) (baseStates Q) (baseValues W) ∧
        TreeQueryCompiler.Breaks (ProtectedTargetPlan.queries L T axes i) (baseStates Q)) ∧
      (∀ i, TreeQueryCompiler.LocalRunOver CountableOrderCompletion.order (cutQueries L T axes i) Q W ∧
        TreeQueryCompiler.Breaks (cutQueries L T axes i) Q) ∧
      ∀ u j, CountableOrderCompletion.order.le lo (W u j) ∧ CountableOrderCompletion.order.le (W u j) hi := by
  let requests := ProtectedTargetPlan.requests L T axes
  obtain ⟨bits, answerOk⟩ := TreeQueryRealization.exists_answers_of_readsEarlier requests
    (fun i => ProtectedTargetPlan.requests_readEarlier L T axes i) p values
  obtain ⟨Q₁, V₁, source₁, registers₁, _, extrema₁, checks₁, bounded₁⟩ :=
    TreeQueryRealization.realize_requests requests p bits values lo hi bounds answerOk
  let cuts := ProtectedCutPlan.requests (liftedAxes n axes) (liftedChecks L T axes)
  obtain ⟨cutBits, cutAnswers⟩ := TreeQueryRealization.exists_answers_of_readsEarlier cuts
    (fun i => ProtectedCutPlan.requests_readEarlier (liftedAxes n axes) (liftedChecks L T axes) i) Q₁ V₁
  obtain ⟨Q, W, source₂, registers₂, _, extrema₂, checks₂, bounded₂⟩ :=
    TreeQueryRealization.realize_requests cuts Q₁ cutBits V₁ lo hi ⟨bounds.1, bounded₁⟩ cutAnswers
  refine ⟨Q, W, source₂ ▸ source₁, fun u j => (registers₂ u _).trans (registers₁ u j),
    appendLayout_exactData _ _ W V₁ registers₂ extrema₁ extrema₂, ?_, checks₂, bounded₂⟩
  have dataEq : baseValues W = V₁ := funext fun u => funext (registers₂ u)
  rw [source₂, dataEq]
  exact checks₁

private theorem recode_local_checks {s r k : Nat} (qs : Fin k → TreeQueryCompiler.Query s r)
    (Q : Node → Fin s) (W : DataValues r) (V : Node → Fin r → Node)
    (atValue : Node → CountableOrderCompletion.DataValue)
    (atOrder : ∀ x y, treeLt x y ↔ CountableOrderCompletion.order.lt (atValue x) (atValue y))
    (restore : ∀ u j, atValue (V u j) = W u j)
    (checks : ∀ i, TreeQueryCompiler.LocalRunOver CountableOrderCompletion.order (qs i) Q W ∧
      TreeQueryCompiler.Breaks (qs i) Q) :
    ∀ i, TreeQueryCompiler.LocalRun (qs i) Q V ∧ TreeQueryCompiler.Breaks (qs i) Q := by
  have inj {x y} (eq : atValue x = atValue y) : x = y := by
    rcases treeLt_total x y with e | lt | lt
    · exact e
    · exact (CountableOrderCompletion.order.irrefl _ (eq ▸ (atOrder x y).mp lt)).elim
    · exact (CountableOrderCompletion.order.irrefl _ (eq ▸ (atOrder y x).mp lt)).elim
  intro i
  refine ⟨(TreeQueryCompiler.localRun_transport CountableOrderCompletion.order treeAxisOrder
    (qs i) Q W V ?_ ?_).mp (checks i).1, (checks i).2⟩
  · intro u j v l
    rw [← restore u j, ← restore v l]
    exact ⟨inj, congrArg atValue⟩
  · intro u j v l
    change CountableOrderCompletion.order.lt (W u j) (W v l) ↔ treeLt (V u j) (V v l)
    rw [atOrder, restore, restore]

/-- Annotate the same base tree with both the class-precedence and cut
queries. All registers are recoded together so both tables retain exact
extrema. -/
theorem exists_target_cut_annotations (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (p : Node → Fin s)
    (values : Node → Fin r → CountableOrderCompletion.DataValue)
    (lo hi : CountableOrderCompletion.DataValue)
    (bounds : let O := CountableOrderCompletion.order
      O.le lo hi ∧ ∀ u i, O.le lo (values u i) ∧ O.le (values u i) hi) :
    ∃ (q : Node → State L T axes) (V : Values L T axes),
      baseStates (baseStates q) = p ∧
      TreeExtrema.Exact (TreeQueryCompiler.layout (ProtectedTargetPlan.queries L T axes)) (baseValues V) ∧
      (∀ i, TreeQueryCompiler.LocalRun (ProtectedTargetPlan.queries L T axes i) (baseStates q) (baseValues V) ∧
        TreeQueryCompiler.Breaks (ProtectedTargetPlan.queries L T axes i) (baseStates q)) ∧
      ProtectedCutPlan.Verified (liftedAxes n axes) (liftedChecks L T axes) q V ∧
      ∃ atValue : Node → CountableOrderCompletion.DataValue,
        (∀ x y, treeLt x y ↔ CountableOrderCompletion.order.lt (atValue x) (atValue y)) ∧
        ∀ u i, atValue (baseValues (baseValues V) u i) = values u i := by
  obtain ⟨Q, W, source, registers, exactW, targetChecks, cutChecks, _⟩ := target_cut_data L T axes p values lo hi bounds
  obtain ⟨V, _, _, ex, atValue, atOrder, restored⟩ := CountableOrderCompletion.recode_registers W
  obtain ⟨exactTarget, exactCuts⟩ := (appendLayout_exact_iff _ _ _).mp (ex _ exactW)
  refine ⟨Q, V, source, exactTarget,
    recode_local_checks _ _ _ _ atValue atOrder (fun u j => restored u (original _ j)) targetChecks,
    ⟨exactCuts, recode_local_checks _ _ _ _ atValue atOrder restored cutChecks⟩, atValue, atOrder, ?_⟩
  · intro u i
    exact (restored u _).trans (registers u i)

private theorem liftProjection_iff (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (q : Node → ProtectedTargetPlan.State s n) (V : ProtectedTargetPlan.Values r n) :
    ProtectedCutPlan.Projection (liftedAxes n axes) (liftedChecks L T axes) q V ↔
      ProtectedCutPlan.Projection axes (ProtectedTargetPlan.cutTable L T axes)
        (baseStates q) (baseValues V) := by
  constructor
  · intro H
    exact ⟨fun i => (liftAxis_holds_iff (axes i) q).mp (H.diagram i),
      fun i => (liftConstraint_holds_iff axes (ProtectedTargetPlan.cutTable L T axes i) q V).mp
        (H.constraints i)⟩
  · intro H
    exact ⟨fun i => (liftAxis_holds_iff (axes i) q).mpr (H.diagram i),
      fun i => (liftConstraint_holds_iff axes (ProtectedTargetPlan.cutTable L T axes i) q V).mpr
        (H.constraints i)⟩

private def compile (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) :=
  TreeQueryCompiler.compile
    (QueryAllocation.lift (ProtectedTargetPlan.compile L T axes A) (cutGuards L T axes))
    (cutQueries L T axes)

private def Satisfies (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) (q : Node → State L T axes) (V : Values L T axes) : Prop :=
  A.ValidRun (baseStates (baseStates q)) (baseValues (baseValues V)) ∧
  A.GenBuchiAccepts (baseStates (baseStates q)) (baseValues (baseValues V)) ∧
  ProtectedTargetPlan.Verified L T axes (baseStates q) (baseValues V) ∧
  ProtectedCutPlan.Verified (liftedAxes n axes) (liftedChecks L T axes) q V ∧
  ProtectedCutPlan.Projection axes (ProtectedTargetPlan.cutTable L T axes)
    (baseStates (baseStates q)) (baseValues (baseValues V))

private theorem verified_iff (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) (q : Node → State L T axes) (V : Values L T axes) :
    ((compile L T axes A).ValidRun q V ∧ (compile L T axes A).GenBuchiAccepts q V ∧
      TreeExtrema.Exact (layout L T axes) V) ↔ Satisfies L T axes A q V := by
  simp only [Satisfies, compile, TreeQueryCompiler.compile_validRun_iff,
    TreeQueryCompiler.compile_buchi_iff, QueryAllocation.lift_validRun_iff,
    QueryAllocation.lift_buchi_iff, ProtectedTargetPlan.compile_validRun_iff,
    ProtectedTargetPlan.compile_buchi_iff, layout, appendLayout_exact_iff]
  constructor
  · rintro ⟨⟨⟨⟨hA, hrP, htP, hpProf, hlocP⟩, hrC, hnC⟩, hlocC⟩, ⟨⟨ha, hpP⟩, hpC⟩, hExactP, hExactC⟩
    have vC : ProtectedCutPlan.Verified (liftedAxes n axes) (liftedChecks L T axes) q V :=
      ⟨hExactC, fun i => ⟨hlocC i, hpC i⟩⟩
    have cuts := (ProtectedCutPlan.guards_iff_projection vC).mp ⟨hrC, hnC⟩
    exact ⟨hA, ha, ⟨hrP, htP, hpProf, hExactP, fun i => ⟨hlocP i, hpP i⟩⟩, vC,
      (liftProjection_iff L T axes _ _).mp cuts⟩
  · rintro ⟨hA, ha, P, C, cuts⟩
    obtain ⟨hr, hn⟩ := (ProtectedCutPlan.guards_iff_projection C).mpr
      ((liftProjection_iff L T axes _ _).mpr cuts)
    exact ⟨⟨⟨⟨hA, P.root, P.tagged, P.profiles, fun i => (P.localRun i).1⟩, hr, hn⟩,
      fun i => (C.localRun i).1⟩, ⟨⟨ha, fun i => (P.localRun i).2⟩, fun i => (C.localRun i).2⟩,
      P.extrema, C.exact⟩

/-- Decide if the base automaton has a run certifying this proposed target table. -/
def isNonempty (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) : Bool :=
  TreeExtrema.isExactNonempty (layout L T axes) (compile L T axes A)

theorem isNonempty_iff (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) :
    isNonempty L T axes A = true ↔
      ∃ (q : Node → State L T axes) (V : Values L T axes),
        A.ValidRun (baseStates (baseStates q)) (baseValues (baseValues V)) ∧
        A.GenBuchiAccepts (baseStates (baseStates q)) (baseValues (baseValues V)) ∧
        ProtectedTargetPlan.Verified L T axes (baseStates q) (baseValues V) ∧
        ProtectedCutPlan.Verified (liftedAxes n axes) (liftedChecks L T axes) q V ∧
        ProtectedCutPlan.Projection axes (ProtectedTargetPlan.cutTable L T axes)
          (baseStates (baseStates q)) (baseValues (baseValues V)) := by
  rw [isNonempty, TreeExtrema.isExactNonempty_iff]
  exact exists_congr fun q => exists_congr fun V => verified_iff L T axes A q V

/-- An accepted branch yields the certificate consumed by free-orbit pruning
when its base automaton enforces the protected-profile conditions. -/
theorem existsCertified (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (checks : ∀ (q : Node → Fin s) (V : Node → Fin r → Node), A.ValidRun q V →
      (∀ i, (axes i).shape = .dense →
        ModelPrep.DenseMarked (fun u => (axes i).labels.chain (q u) = true)) ∧
      ProtectedTargetPlan.ProfileOrderChecks L axes q V)
    (accepted : isNonempty L T axes A = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family k axes q),
        Nonempty (Certified I (fun j => V [] (L.name j)) T F) ∧
        PrecedenceSlots.Sorted (fun j => V [] (L.name j)) := by
  obtain ⟨q, V, hv, hb, P, _, C⟩ := (isNonempty_iff L T axes A).mp accepted
  obtain ⟨dense, ordering⟩ := checks _ _ hv
  have profiles : ProtectedTargetPlan.ProfileChecks L axes (baseStates (baseStates q))
      (baseValues (baseValues V)) := ⟨ordering, P.profiles⟩
  let I := Interpretation.ofProjection C dense
  let W := ProtectedTargetPlan.viewOfRegisters P profiles
  exact ⟨_, _, hv, hb, I, _, ⟨ProtectedTargetPlan.certify P C I W⟩, P.sorted⟩



private def orderAxes (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  fun i => liftAxis (CutSlots L T axes) (liftedAxes n axes i)

private def orderLayout (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  liftLayout (CutSlots L T axes) (liftLayout (PrecSlots n) L)

private def orderQueries (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  ProtectedOrderPlan.queries (orderLayout L T axes) (orderAxes L T axes)

private def compileWithOrder (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) :=
  TreeQueryCompiler.compile
    (QueryAllocation.lift (compile L T axes A) (ProtectedOrderPlan.guards (orderAxes L T axes)))
    (orderQueries L T axes)


private abbrev OrderStates (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  States (States (States s (PrecSlots n)) (CutSlots L T axes)) (ProtectedOrderPlan.Slots m)

private abbrev OrderRegisters (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  Registers (Registers (Registers r (PrecSlots n)) (CutSlots L T axes)) (ProtectedOrderPlan.Slots m)

private def orderExactLayout (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  appendLayout (layout L T axes) (TreeQueryCompiler.layout (orderQueries L T axes))

/-- Allocate all target, cut, and order registers in one data order before
assigning their concrete binary-tree values. -/
theorem exists_order_annotations (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (p : Node → Fin s)
    (values : DataValues r) (lo hi : CountableOrderCompletion.DataValue)
    (bounds : let O := CountableOrderCompletion.order
      O.le lo hi ∧ ∀ u i, O.le lo (values u i) ∧ O.le (values u i) hi) :
    ∃ (q : Node → Fin (OrderStates L T axes)) (V : Node → Fin (OrderRegisters L T axes) → Node),
      baseStates (baseStates (baseStates q)) = p ∧
      TreeExtrema.Exact (TreeQueryCompiler.layout (ProtectedTargetPlan.queries L T axes)) (baseValues (baseValues V)) ∧
      (∀ i, TreeQueryCompiler.LocalRun (ProtectedTargetPlan.queries L T axes i)
          (baseStates (baseStates q)) (baseValues (baseValues V)) ∧
        TreeQueryCompiler.Breaks (ProtectedTargetPlan.queries L T axes i) (baseStates (baseStates q))) ∧
      ProtectedCutPlan.Verified (liftedAxes n axes) (liftedChecks L T axes) (baseStates q) (baseValues V) ∧
      ProtectedOrderPlan.Verified (orderLayout L T axes) (orderAxes L T axes) q V ∧
      ∃ atValue : Node → CountableOrderCompletion.DataValue,
        (∀ x y, treeLt x y ↔ CountableOrderCompletion.order.lt (atValue x) (atValue y)) ∧
        ∀ u i, atValue (baseValues (baseValues (baseValues V)) u i) = values u i := by
  obtain ⟨Q, W, source, stored, exactW, targetChecks, cutChecks, bounded⟩ :=
    target_cut_data L T axes p values lo hi bounds
  let req := ProtectedOrderPlan.requests (orderLayout L T axes) (orderAxes L T axes)
  obtain ⟨bits, answers⟩ := TreeQueryRealization.exists_answers_of_readsEarlier req
    (ProtectedOrderPlan.requests_readEarlier (orderLayout L T axes) (orderAxes L T axes)) Q W
  obtain ⟨P, X, sourceP, storedP, _, exactX, orderChecks, _⟩ :=
    TreeQueryRealization.realize_requests req Q bits W lo hi ⟨bounds.1, bounded⟩ answers
  obtain ⟨V, _, _, exactV, atValue, atOrder, restored⟩ := CountableOrderCompletion.recode_registers X
  have exactAll : TreeExtrema.Exact (orderExactLayout L T axes) V :=
    exactV _ (appendLayout_exactData _ _ X W storedP exactW exactX)
  obtain ⟨exactBase, exactO⟩ := (appendLayout_exact_iff _ _ _).mp exactAll
  obtain ⟨exactT, exactC⟩ := (appendLayout_exact_iff _ _ _).mp exactBase
  have restoredCut (u j) : atValue (baseValues V u j) = W u j :=
    (restored u _).trans (storedP u j)
  refine ⟨P, V, sourceP ▸ source, exactT, ?_, ?_,
    ⟨exactO, recode_local_checks _ _ _ _ atValue atOrder restored orderChecks⟩, atValue, atOrder,
    fun u i => (restoredCut u _).trans (stored u i)⟩
  · rw [sourceP]
    exact recode_local_checks _ _ _ _ atValue atOrder (fun u j => restoredCut u (original _ j)) targetChecks
  · rw [sourceP]
    exact ⟨exactC, recode_local_checks _ _ _ _ atValue atOrder restoredCut cutChecks⟩

/-- Test target names, profile cuts and the marked chain order on the same tree. -/
def isNonemptyWithOrder (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) : Bool :=
  TreeExtrema.isExactNonempty (orderExactLayout L T axes) (compileWithOrder L T axes A)

private theorem orderProjection_iff (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (q : Node → State L T axes) (V : Values L T axes) :
    ProtectedOrderPlan.Projection (orderLayout L T axes) (orderAxes L T axes) q V ↔
      ProtectedOrderPlan.Projection L axes (baseStates (baseStates q)) (baseValues (baseValues V)) := by
  exact ⟨fun P => ⟨⟨P.ordering.ranks, P.ordering.mono, P.ordering.precedence⟩, P.density⟩,
    fun P => ⟨⟨P.ordering.ranks, P.ordering.mono, P.ordering.precedence⟩, P.density⟩⟩


private theorem orderRun_iff (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (q : Node → Fin (OrderStates L T axes)) (V : Node → Fin (OrderRegisters L T axes) → Node) :
    ((compileWithOrder L T axes A).ValidRun q V ∧ (compileWithOrder L T axes A).GenBuchiAccepts q V ∧
      TreeExtrema.Exact (orderExactLayout L T axes) V) ↔
    Satisfies L T axes A (baseStates q) (baseValues V) ∧
      ProtectedOrderPlan.Verified (orderLayout L T axes) (orderAxes L T axes) q V ∧
      ProtectedOrderPlan.Projection L axes
        (baseStates (baseStates (baseStates q))) (baseValues (baseValues (baseValues V))) := by
  simp only [orderExactLayout, appendLayout_exact_iff, compileWithOrder,
    TreeQueryCompiler.compile_validRun_iff, TreeQueryCompiler.compile_buchi_iff,
    QueryAllocation.lift_validRun_iff, QueryAllocation.lift_buchi_iff]
  constructor
  · rintro ⟨⟨⟨hv, hr, hn⟩, hl⟩, ⟨hb, hbl⟩, he, hoe⟩
    have O : ProtectedOrderPlan.Verified (orderLayout L T axes) (orderAxes L T axes) q V :=
      ⟨hoe, fun i => ⟨hl i, hbl i⟩⟩
    exact ⟨(verified_iff L T axes A _ _).mp ⟨hv, hb, he⟩, O,
      (orderProjection_iff L T axes _ _).mp ((ProtectedOrderPlan.guards_iff_projection O).mp ⟨hr, hn⟩)⟩
  · rintro ⟨cert, O, ordering⟩
    obtain ⟨hv, hb, he⟩ := (verified_iff L T axes A _ _).mpr cert
    obtain ⟨hr, hn⟩ := (ProtectedOrderPlan.guards_iff_projection O).mpr
      ((orderProjection_iff L T axes _ _).mpr ordering)
    exact ⟨⟨⟨hv, hr, hn⟩, fun i => (O.localRun i).1⟩,
      ⟨hb, fun i => (O.localRun i).2⟩, he, O.exact⟩

theorem isNonemptyWithOrder_iff (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) :
    isNonemptyWithOrder L T axes A = true ↔
      ∃ (q : Node → ProtectedOrderPlan.State (States (States s (PrecSlots n)) (CutSlots L T axes)) m)
        (V : ProtectedOrderPlan.Values (Registers (Registers r (PrecSlots n)) (CutSlots L T axes)) m),
        A.ValidRun (baseStates (baseStates (baseStates q))) (baseValues (baseValues (baseValues V))) ∧
        A.GenBuchiAccepts (baseStates (baseStates (baseStates q))) (baseValues (baseValues (baseValues V))) ∧
        ProtectedTargetPlan.Verified L T axes (baseStates (baseStates q)) (baseValues (baseValues V)) ∧
        ProtectedCutPlan.Verified (liftedAxes n axes) (liftedChecks L T axes) (baseStates q) (baseValues V) ∧
        ProtectedCutPlan.Projection axes (ProtectedTargetPlan.cutTable L T axes)
          (baseStates (baseStates (baseStates q))) (baseValues (baseValues (baseValues V))) ∧
        ProtectedOrderPlan.Verified (orderLayout L T axes) (orderAxes L T axes) q V ∧
        ProtectedOrderPlan.Projection L axes
          (baseStates (baseStates (baseStates q))) (baseValues (baseValues (baseValues V))) := by
  rw [isNonemptyWithOrder, TreeExtrema.isExactNonempty_iff]
  constructor
  · rintro ⟨q, V, run⟩
    obtain ⟨⟨hv, hb, P, C, cuts⟩, O, order⟩ := (orderRun_iff L T axes A q V).mp run
    exact ⟨q, V, hv, hb, P, C, cuts, O, order⟩
  · rintro ⟨q, V, hv, hb, P, C, cuts, O, order⟩
    exact ⟨q, V, (orderRun_iff L T axes A q V).mpr ⟨⟨hv, hb, P, C, cuts⟩, O, order⟩⟩

/-- Every accepted combined run yields a certificate consumed by free-orbit pruning. -/
theorem existsCertifiedWithOrder (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (accepted : isNonemptyWithOrder L T axes A = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family k axes q),
        Nonempty (Certified I (fun j => V [] (L.name j)) T F) ∧
        PrecedenceSlots.Sorted (fun j => V [] (L.name j)) := by
  obtain ⟨q, V, hv, hb, P, _, C, _, O⟩ := (isNonemptyWithOrder_iff L T axes A).mp accepted
  have profiles : ProtectedTargetPlan.ProfileChecks L axes (baseStates (baseStates (baseStates q)))
      (baseValues (baseValues (baseValues V))) := ⟨O.ordering, P.profiles⟩
  let I := Interpretation.ofProjection C O.density
  let W := ProtectedTargetPlan.viewOfRegisters P profiles
  exact ⟨_, _, hv, hb, I, _, ⟨ProtectedTargetPlan.certify P C I W⟩, P.sorted⟩


/-- Check the named B3 precedence separators with the existing certified
class bounds, before asking for an accepting tree. -/
def isNonemptyWithPrecedence (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) (S : ProtectedPrecedence.Plan k c) : Bool :=
  ProtectedPrecedence.protectedCheck S T && isNonemptyWithOrder L T axes A

theorem existsCertifiedWithPrecedence (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d) (S : ProtectedPrecedence.Plan k c)
    (accepted : isNonemptyWithPrecedence L T axes A S = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family k axes q),
        Nonempty (Certified I (fun j => V [] (L.name j)) T F) ∧
        PrecedenceSlots.Sorted (fun j => V [] (L.name j)) ∧
        ∀ i a, ProtectedPrecedence.Admissible S (fun j => V [] (L.name j)) (F.profile i a) := by
  simp only [isNonemptyWithPrecedence, Bool.and_eq_true] at accepted
  obtain ⟨sep, run⟩ := accepted
  obtain ⟨q, V, hv, hb, I, F, ⟨H⟩, sorted⟩ := existsCertifiedWithOrder L T axes A run
  exact ⟨q, V, hv, hb, I, F, ⟨H⟩, sorted, (ProtectedPrecedence.protectedCheck_iff H sorted S).mp sep⟩

/-- Pruning uses only free orbits satisfying the shared precedence
separators. Forced comparisons on the resulting domain satisfy strict precedence. -/
theorem existsPruningWithPrecedence (J : NormalForm.Input) (L : Layout s r m c n)
    (T : Table J.colors m c n) (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (S : ProtectedPrecedence.Plan J.colors c) (allowed : CutOrbits.FreeOrbit J.colors m c → Bool)
    (accepted : isNonemptyWithPrecedence L T axes A S = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family J.colors axes q),
        let pc := fun j => V [] (L.name j)
        let allowed' := ProtectedPrecedence.filter S allowed
        let forced := fun p t => S.forced p t = true
        let B := F.data forced
        Nonempty (MixedOrbitPruning.Certified J I pc allowed' forced
          (MixedOrbitPruning.Tests.ofJoint (MixedOrbitPruning.JointTests.checked I)
            S.forced (MixedProtectedWitnesses.test T axes))) ∧
        PrecedenceSlots.Sorted pc ∧
        ∀ x y, (∀ z, x = .inl z → ∃ u : MixedOrbitPruning.Domain I pc allowed', u.val = z) →
          (∀ z, y = .inl z → ∃ u : MixedOrbitPruning.Domain I pc allowed', u.val = z) →
          B.F x y → B.precedes x y := by
  obtain ⟨q, V, hv, hb, I, F, ⟨H⟩, sorted, hprotected⟩ :=
    existsCertifiedWithPrecedence L T axes A S accepted
  refine ⟨q, V, hv, hb, I, F, ⟨pruningCertificate J H sorted _ S.forced⟩, sorted, ?_⟩
  have admissible (x : Vertex J.colors axes q)
      (hx : ∀ z, x = .inl z →
        ∃ u : MixedOrbitPruning.Domain I (fun j => V [] (L.name j))
          (ProtectedPrecedence.filter S allowed), u.val = z) :
      ProtectedPrecedence.Admissible S (fun j => V [] (L.name j)) (F.view x) := by
    cases x with
    | inl z =>
      obtain ⟨u, rfl⟩ := hx z rfl
      exact ProtectedPrecedence.domain_admissible S sorted u
    | inr p => exact hprotected p.1 p.2
  exact fun x y hx hy => ProtectedPrecedence.precedes_of_F (admissible x hx) (admissible y hy)


/-- Check all separators of a proposed B3 branch and the combined
protected target and chain conditions. -/
def isNonemptyWithRectangles (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (S : ProtectedRectangles.Plan k m c) : Bool :=
  ProtectedRectangles.protectedCheck axes S T && isNonemptyWithPrecedence L T axes A S.precedence


theorem existsCertifiedWithRectangles (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (S : ProtectedRectangles.Plan k m c)
    (accepted : isNonemptyWithRectangles L T axes A S = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family k axes q),
        let pc := fun j => V [] (L.name j)
        Nonempty (Certified I pc T F) ∧ PrecedenceSlots.Sorted pc ∧
        ∀ i a, ProtectedRectangles.Admissible S I pc (F.profile i a) (some i) := by
  simp only [isNonemptyWithRectangles, Bool.and_eq_true] at accepted
  obtain ⟨rect, run⟩ := accepted
  obtain ⟨q, V, hv, hb, I, F, ⟨H⟩, sorted, precedence⟩ :=
    existsCertifiedWithPrecedence L T axes A S.precedence run
  exact ⟨q, V, hv, hb, I, F, ⟨H⟩, sorted, ProtectedRectangles.protected_admissible H S rect precedence⟩

/-- An accepted branch has a certified pruning table. Every forced pair
of protected points or admitted free profiles satisfies Q. -/
theorem existsPruningWithRectangles (J : NormalForm.Input) (L : Layout s r m c n)
    (T : Table J.colors m c n) (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (rectangles : Fin J.colors → Fin J.colors → ProtectedRectangles.Rectangle J.colors m c)
    (allowed : CutOrbits.FreeOrbit J.colors m c → Bool)
    (accepted : isNonemptyWithRectangles L T axes A (ProtectedRectangles.Plan.ofInput J rectangles) = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family J.colors axes q),
        let S := ProtectedRectangles.Plan.ofInput J rectangles
        let pc := fun j => V [] (L.name j)
        let allowed' := ProtectedRectangles.filter axes S allowed
        let forced := fun p t => S.forced p t = true
        let B := F.data forced
        Nonempty (MixedOrbitPruning.Certified J I pc allowed' forced
          (MixedOrbitPruning.Tests.ofJoint (MixedOrbitPruning.JointTests.checked I)
            S.forced (MixedProtectedWitnesses.test T axes))) ∧
        PrecedenceSlots.Sorted pc ∧
        ∀ x y, (∀ z, x = .inl z → ∃ u : MixedOrbitPruning.Domain I pc allowed', u.val = z) →
          (∀ z, y = .inl z → ∃ u : MixedOrbitPruning.Domain I pc allowed', u.val = z) →
          B.F x y → B.Q x y := by
  let S := ProtectedRectangles.Plan.ofInput J rectangles
  change isNonemptyWithRectangles L T axes A S = true at accepted
  obtain ⟨q, V, hv, hb, I, F, ⟨H⟩, sorted, protectedPoints⟩ :=
    existsCertifiedWithRectangles L T axes A S accepted
  refine ⟨q, V, hv, hb, I, F, ⟨pruningCertificate J H sorted _ S.forced⟩, sorted, ?_⟩
  let B := F.data (fun p t => S.forced p t = true)
  have admissible (x : Vertex J.colors axes q)
      (hx : ∀ z, x = .inl z →
        ∃ u : MixedOrbitPruning.Domain I (fun j => V [] (L.name j))
          (ProtectedRectangles.filter axes S allowed), u.val = z) :
      ProtectedRectangles.Admissible S I (fun j => V [] (L.name j)) (F.view x) (B.anchor x) := by
    cases x with
    | inl z =>
      obtain ⟨u, rfl⟩ := hx z rfl
      exact ProtectedRectangles.domain_admissible S sorted u
    | inr p => exact protectedPoints p.1 p.2
  exact fun x y hx hy => ProtectedRectangles.Q_of_F (admissible x hx) (admissible y hy)


private def comparisonAxes (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  fun i => liftAxis (ProtectedOrderPlan.Slots m) (orderAxes L T axes i)

private def comparisonLayout (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  liftLayout (ProtectedOrderPlan.Slots m) (orderLayout L T axes)

private def comparisonQueries (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  ProtectedComparisonPlan.queries (comparisonLayout L T axes) T (comparisonAxes L T axes)

private def compileWithComparisons (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) (clauses : List (NormalForm.Clause k))
    (selected : Fin n → Fin clauses.length → Bool) :=
  TreeQueryCompiler.compile
    (QueryAllocation.lift (compileWithOrder L T axes A)
      (ProtectedComparisonPlan.guards clauses (comparisonLayout L T axes) T (comparisonAxes L T axes) selected))
    (comparisonQueries L T axes)


private abbrev ComparisonStates (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) := States (OrderStates L T axes) (ProtectedComparisonPlan.Slots m c n)

private abbrev ComparisonRegisters (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) := Registers (OrderRegisters L T axes) (ProtectedComparisonPlan.Slots m c n)

private def comparisonExactLayout (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) :=
  appendLayout (orderExactLayout L T axes) (TreeQueryCompiler.layout (comparisonQueries L T axes))

private def comparisonBaseStates (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (q : Node → Fin (ComparisonStates L T axes)) : Node → Fin s :=
  baseStates (baseStates (baseStates (baseStates q)))

private def comparisonBaseValues (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (V : Node → Fin (ComparisonRegisters L T axes) → Node) : Node → Fin r → Node :=
  baseValues (baseValues (baseValues (baseValues V)))

/-- On one register tree, certify the target classes and require the
selected B6/B7 obligations to have protected targets. -/
def isNonemptyWithComparisons (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) (clauses : List (NormalForm.Clause k))
    (selected : Fin n → Fin clauses.length → Bool) : Bool :=
  TreeExtrema.isExactNonempty
    (comparisonExactLayout L T axes)
    (compileWithComparisons L T axes A clauses selected)


private theorem certifyComparisonRun (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (forced : Fin k → Fin k → Prop)
    (Q : Node → Fin (ComparisonStates L T axes)) (X : Node → Fin (ComparisonRegisters L T axes) → Node)
    (run : (compileWithComparisons L T axes A clauses selected).ValidRun Q X ∧
      (compileWithComparisons L T axes A clauses selected).GenBuchiAccepts Q X ∧
      TreeExtrema.Exact (comparisonExactLayout L T axes) X) :
    let q := comparisonBaseStates L T axes Q
    let V := comparisonBaseValues L T axes X
    A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
    ∃ (I : Interpretation axes q) (F : Family k axes q)
      (C : Certified I (fun j => V [] (L.name j)) T F)
      (W : ProtectedTargetPlan.View L T axes q V F),
      C.tag = W.tag ∧ PrecedenceSlots.Sorted (fun j => V [] (L.name j)) ∧
      ProtectedComparisonPlan.Projection L T axes q V (fun u => answer (Q u)) ∧
      ∀ i (a : Point axes q i) (e : Fin clauses.length), selected (C.tag i a) e = true →
        ProtectedComparisonPlan.ClauseHolds F forced i a clauses[e.val] := by
  simp only [comparisonExactLayout, appendLayout_exact_iff, compileWithComparisons,
    TreeQueryCompiler.compile_validRun_iff, TreeQueryCompiler.compile_buchi_iff,
    QueryAllocation.lift_validRun_iff, QueryAllocation.lift_buchi_iff] at run
  obtain ⟨⟨⟨hv, _, hguards⟩, localV⟩, ⟨hb, localB⟩, exactO, exactC⟩ := run
  obtain ⟨⟨hA, ha, P, _, cuts⟩, _, O⟩ := (orderRun_iff L T axes A _ _).mp ⟨hv, hb, exactO⟩
  let q := comparisonBaseStates L T axes Q
  let V := comparisonBaseValues L T axes X
  have profiles : ProtectedTargetPlan.ProfileChecks L axes q V := ⟨O.ordering, P.profiles⟩
  let I := Interpretation.ofProjection cuts O.density
  let W := ProtectedTargetPlan.viewOfRegisters P profiles
  let C := ProtectedTargetPlan.certify P cuts I W
  have checks : ProtectedComparisonPlan.Verified (comparisonLayout L T axes) T (comparisonAxes L T axes) Q X :=
    ⟨exactC, fun j => ⟨localV j, localB j⟩⟩
  have raw := checks.project
  have comparisons : ProtectedComparisonPlan.Projection L T axes q V (fun u => answer (Q u)) :=
    ⟨raw.cut, raw.precedence⟩
  exact ⟨hA, ha, I, _, C, W, rfl, P.sorted, comparisons,
    (ProtectedComparisonPlan.guards_iff comparisons W C rfl forced clauses selected
      (fun u => annotation (Q u)) (fun _ _ => rfl)).mp hguards⟩

theorem existsCertifiedWithComparisons (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (forced : Fin k → Fin k → Prop)
    (accepted : isNonemptyWithComparisons L T axes A clauses selected = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family k axes q)
        (C : Certified I (fun j => V [] (L.name j)) T F),
        PrecedenceSlots.Sorted (fun j => V [] (L.name j)) ∧
        ∀ i (a : Point axes q i) (e : Fin clauses.length), selected (C.tag i a) e = true →
          ProtectedComparisonPlan.ClauseHolds F forced i a clauses[e.val] := by

  rw [isNonemptyWithComparisons, TreeExtrema.isExactNonempty_iff] at accepted
  obtain ⟨Q, X, run⟩ := accepted
  obtain ⟨hv, hb, I, F, C, _, _, sorted, _, witness⟩ :=
    certifyComparisonRun L T axes A clauses selected forced Q X run
  exact ⟨_, _, hv, hb, I, F, C, sorted, witness⟩



private def incomparableAxes (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  fun i => liftAxis (ProtectedComparisonPlan.Slots m c n) (comparisonAxes L T axes i)

private def incomparableLayout (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  liftLayout (ProtectedComparisonPlan.Slots m c n) (comparisonLayout L T axes)

private def incomparableQueries (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  ProtectedIncomparablePlan.queries (incomparableLayout L T axes) T (incomparableAxes L T axes)

private def witnessExactLayout (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) :=
  appendLayout (comparisonExactLayout L T axes) (TreeQueryCompiler.layout (incomparableQueries L T axes))

private def compileWithFallback (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d) (clauses : List (NormalForm.Clause k))
    (selected : Fin n → Fin clauses.length → Bool)
    (fallback : Fin (ComparisonStates L T axes) → Fin clauses.length → Bool)
    (skipComparisons : Bool := false) :=
  TreeQueryCompiler.compile
    (QueryAllocation.lift (compileWithComparisons L T axes A clauses
      (fun t e => !skipComparisons && selected t e))
      (ProtectedIncomparablePlan.guardsWithFallback clauses (incomparableLayout L T axes) T
        (incomparableAxes L T axes) selected fallback))
    (incomparableQueries L T axes)

private def isNonemptyWithFallback (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (fallback : Fin (ComparisonStates L T axes) → Fin clauses.length → Bool) : Bool :=
  TreeExtrema.isExactNonempty (witnessExactLayout L T axes)
    (compileWithFallback L T axes A clauses selected fallback)

private theorem certifyFallbackRun (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (fallback : Fin (ComparisonStates L T axes) → Fin clauses.length → Bool)
    (forced : Fin k → Fin k → Prop)
    (skipComparisons : Bool)
    (R : Node → Fin (States (ComparisonStates L T axes) (ProtectedIncomparablePlan.Slots n)))
    (Y : Node → Fin (Registers (ComparisonRegisters L T axes) (ProtectedIncomparablePlan.Slots n)) → Node)
    (run : (compileWithFallback L T axes A clauses selected fallback skipComparisons).ValidRun R Y ∧
      (compileWithFallback L T axes A clauses selected fallback skipComparisons).GenBuchiAccepts R Y ∧
      TreeExtrema.Exact (witnessExactLayout L T axes) Y) :
      let Q := baseStates R
      let X := baseValues Y
      let q := comparisonBaseStates L T axes Q
      let V := comparisonBaseValues L T axes X
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family k axes q)
        (C : Certified I (fun j => V [] (L.name j)) T F)
        (W : ProtectedTargetPlan.View L T axes q V F),
        C.tag = W.tag ∧ PrecedenceSlots.Sorted (fun j => V [] (L.name j)) ∧
        ProtectedComparisonPlan.Projection L T axes q V (fun u => answer (Q u)) ∧
        ProtectedIncomparablePlan.Ordered F ∧
        ∀ i (a : Point axes q i) (e : Fin clauses.length), selected (C.tag i a) e = true →
          (skipComparisons = false → ProtectedComparisonPlan.ClauseHolds F forced i a clauses[e.val]) ∧
          (ProtectedIncomparablePlan.ClauseHolds F i a clauses[e.val] ∨ fallback (Q a.val) e = true) := by
  simp only [witnessExactLayout,
    appendLayout_exact_iff, compileWithFallback, TreeQueryCompiler.compile_validRun_iff,
    TreeQueryCompiler.compile_buchi_iff, QueryAllocation.lift_validRun_iff,
    QueryAllocation.lift_buchi_iff] at run
  obtain ⟨⟨⟨hv, _, hguards⟩, localV⟩, ⟨hb, localB⟩, exactC, exactI⟩ := run
  let q := comparisonBaseStates L T axes (baseStates R)
  let V := comparisonBaseValues L T axes (baseValues Y)
  obtain ⟨init, buchi, I, F, C, W, tag, sorted, checked, comparisons⟩ :=
    certifyComparisonRun L T axes A clauses (fun t e => !skipComparisons && selected t e)
      forced _ _ ⟨hv, hb, exactC⟩
  have checks : ProtectedIncomparablePlan.Verified (incomparableLayout L T axes) T
      (incomparableAxes L T axes) R Y :=
    ⟨exactI, fun j => ⟨localV j, localB j⟩⟩
  have raw := checks.project
  have observed : ProtectedIncomparablePlan.Projection L T axes q V (fun u => answer (R u)) :=
    ⟨raw.earlier, raw.later, raw.order⟩
  obtain ⟨ord, incomparable⟩ :=
    (ProtectedIncomparablePlan.checkNode_iff observed W clauses selected
      (fun u => fallback (source (R u)))).mp hguards
  exact ⟨init, buchi, I, F, C, W, tag, sorted, checked, ord,
    fun i a e h => ⟨fun hs => comparisons i a e (by simp [hs, h]),
      incomparable i a e (by simpa only [← tag] using h)⟩⟩

private theorem existsCertifiedWithFallback (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (fallback : Fin (ComparisonStates L T axes) → Fin clauses.length → Bool)
    (forced : Fin k → Fin k → Prop)
    (accepted : isNonemptyWithFallback L T axes A clauses selected fallback = true) :
    ∃ (Q : Node → Fin (ComparisonStates L T axes)) (X : Node → Fin (ComparisonRegisters L T axes) → Node),
      let q := comparisonBaseStates L T axes Q
      let V := comparisonBaseValues L T axes X
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family k axes q)
        (C : Certified I (fun j => V [] (L.name j)) T F)
        (W : ProtectedTargetPlan.View L T axes q V F),
        C.tag = W.tag ∧ PrecedenceSlots.Sorted (fun j => V [] (L.name j)) ∧
        ProtectedComparisonPlan.Projection L T axes q V (fun u => answer (Q u)) ∧
        ProtectedIncomparablePlan.Ordered F ∧
        ∀ i (a : Point axes q i) (e : Fin clauses.length), selected (C.tag i a) e = true →
          ProtectedComparisonPlan.ClauseHolds F forced i a clauses[e.val] ∧
          (ProtectedIncomparablePlan.ClauseHolds F i a clauses[e.val] ∨ fallback (Q a.val) e = true) := by
  obtain ⟨Q, X, run⟩ := (TreeExtrema.isExactNonempty_iff _ _).mp accepted
  obtain ⟨hv, hb, I, F, C, W, tag, sorted, P, ord, hw⟩ :=
    certifyFallbackRun L T axes A clauses selected fallback forced false Q X run
  exact ⟨baseStates Q, baseValues X, hv, hb, I, F, C, W, tag, sorted, P, ord,
    fun i a e h => ⟨(hw i a e h).1 rfl, (hw i a e h).2⟩⟩

/-- Require the selected B6–B8 obligations to use protected targets. -/
def isNonemptyWithProtectedWitnesses (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool) : Bool :=
  isNonemptyWithFallback L T axes A clauses selected (fun _ _ => false)

theorem existsCertifiedWithProtectedWitnesses (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (forced : Fin k → Fin k → Prop)
    (accepted : isNonemptyWithProtectedWitnesses L T axes A clauses selected = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family k axes q)
        (C : Certified I (fun j => V [] (L.name j)) T F),
        PrecedenceSlots.Sorted (fun j => V [] (L.name j)) ∧
        ProtectedIncomparablePlan.Ordered F ∧
        ∀ i (a : Point axes q i) (e : Fin clauses.length), selected (C.tag i a) e = true →
          ProtectedComparisonPlan.ClauseHolds F forced i a clauses[e.val] ∧
          ProtectedIncomparablePlan.ClauseHolds F i a clauses[e.val] := by
  obtain ⟨Q, X, hv, hb, I, F, C, _, _, sorted, _, order, checks⟩ :=
    existsCertifiedWithFallback L T axes A clauses selected (fun _ _ => false) forced accepted
  exact ⟨_, _, hv, hb, I, F, C, sorted, order, fun i a e h => by simpa using checks i a e h⟩

private def freeB8Fallback (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (free : List (CutOrbits.FreeOrbit k m c))
    (p : Fin (ComparisonStates L T axes)) : NormalForm.Clause k → Bool
  | .b8 _ ts =>
    match L.tag (comparisonBaseStates L T axes (fun _ => p) []) with
    | none => false
    | some t =>
      let i := (T.label t).axis
      ProtectedAnchorPlan.hasTarget axes i (ProtectedAnchorPlan.pair axes i (answer p)) free ts
  | _ => false

/-- A selected B8 obligation may instead use a free orbit. Both checks read
the same accepting tree, using the existing cut comparison bits. -/
def isNonemptyWithFreeB8Targets (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (free : List (CutOrbits.FreeOrbit k m c)) (clauses : List (NormalForm.Clause k))
    (selected : Fin n → Fin clauses.length → Bool) : Bool :=
  isNonemptyWithFallback L T axes A clauses selected (fun p e => freeB8Fallback L T axes free p clauses[e.val])

def FreeB8Target {axes : Fin m → Axis s r c} {q : Node → Fin s}
    (I : Interpretation axes q) (pc : Fin c → Node)
    (free : List (CutOrbits.FreeOrbit k m c)) (i : Fin m) (a : Point axes q i) :
    NormalForm.Clause k → Prop
  | .b8 _ targets => ∃ d ∈ free, ∃ y, Realizes I pc y d ∧ y.color ∈ targets ∧ ¬ (y.lo i).val a ∧ (y.hi i).val a
  | _ => False

theorem existsCertifiedWithFreeB8Targets (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (free : List (CutOrbits.FreeOrbit k m c)) (legal : ∀ d ∈ free, d ∈ enumerate axes)
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (forced : Fin k → Fin k → Prop)
    (accepted : isNonemptyWithFreeB8Targets L T axes A free clauses selected = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family k axes q)
        (C : Certified I (fun j => V [] (L.name j)) T F),
        PrecedenceSlots.Sorted (fun j => V [] (L.name j)) ∧
        ProtectedIncomparablePlan.Ordered F ∧
        ∀ i (a : Point axes q i) (e : Fin clauses.length), selected (C.tag i a) e = true →
          ProtectedComparisonPlan.ClauseHolds F forced i a clauses[e.val] ∧
          (ProtectedIncomparablePlan.ClauseHolds F i a clauses[e.val] ∨
            FreeB8Target I (fun j => V [] (L.name j)) free i a clauses[e.val]) := by
  obtain ⟨Q, X, hv, hb, I, F, C, W, _, sorted, P, ord, checks⟩ :=
    existsCertifiedWithFallback L T axes A clauses selected
      (fun p e => freeB8Fallback L T axes free p clauses[e.val]) forced accepted
  refine ⟨_, _, hv, hb, I, F, C, sorted, ord, fun i a e hs => ?_⟩
  obtain ⟨comparison, protectedAnswer | freeAnswer⟩ := checks i a e hs
  · exact ⟨comparison, Or.inl protectedAnswer⟩
  refine ⟨comparison, Or.inr ?_⟩
  have tag : L.tag (comparisonBaseStates L T axes (fun _ => Q a.val) []) = some (W.tag i a) :=
    W.tagged i a
  cases he : clauses[e.val] <;> simp only [he, freeB8Fallback, Bool.false_eq_true, tag, W.axis] at freeAnswer
  case b8 src targets =>
    exact (ProtectedAnchorPlan.hasTarget_iff sorted F i a _
      (ProtectedAnchorPlan.pair_cell I P W i a) free targets legal).mp freeAnswer

open ProtectedFreeComparisonPlan (MembershipSlots membershipIndex membershipQueries)

private def witnessLayout (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  liftLayout (ProtectedIncomparablePlan.Slots n) (incomparableLayout L T axes)

private def witnessAxes (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  fun i => liftAxis (ProtectedIncomparablePlan.Slots n) (incomparableAxes L T axes i)

private abbrev WitnessStates (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  States (ComparisonStates L T axes) (ProtectedIncomparablePlan.Slots n)

private abbrev WitnessRegisters (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  Registers (ComparisonRegisters L T axes) (ProtectedIncomparablePlan.Slots n)

private def baseWindow (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (o : Fin ((3 * Registers (WitnessRegisters L T axes) (MembershipSlots m)) ^
      (3 * Registers (WitnessRegisters L T axes) (MembershipSlots m)))) :=
  projectWindow (PrecSlots n) (projectWindow (CutSlots L T axes)
    (projectWindow (ProtectedOrderPlan.Slots m) (projectWindow (ProtectedComparisonPlan.Slots m c n)
      (projectWindow (ProtectedIncomparablePlan.Slots n) (projectWindow (MembershipSlots m) o)))))

private theorem baseWindow_orderType (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c)
    (X : Node → Fin (Registers (WitnessRegisters L T axes) (MembershipSlots m)) → Node) (u : Node) :
    let V := comparisonBaseValues L T axes (baseValues (baseValues X))
    baseWindow L T axes (orderType _ (combine3 (X u) (X (u ++ [false])) (X (u ++ [true])))) =
      orderType _ (combine3 (V u) (V (u ++ [false])) (V (u ++ [true]))) := by
  simp only [baseWindow, projectWindow_orderType]
  rfl

private def comparisonGuard (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (free : List (CutOrbits.FreeOrbit k m c))
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (tag : Option (Fin n)) (marked : Fin m → Bool)
    (bits : Fin (ProtectedComparisonPlan.Slots m c n) → Bool)
    (membership : Fin m → Bool → Bool) (o : Fin (r ^ r)) : Bool :=
  match tag with
  | none => true
  | some t =>
    let i := (T.label t).axis
    let x := ProtectedFreeComparisonPlan.readSourceAt axes T L t bits membership o
    !(marked i) || (List.finRange clauses.length).all fun e =>
      !selected t e || (ProtectedComparisonPlan.clauseAnswer T t bits clauses[e.val] ||
        free.any (ProtectedFreeComparisonPlan.test axes i x clauses[e.val]))

private def comparisonGuardAt (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (free : List (CutOrbits.FreeOrbit k m c))
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (p : Fin (States (WitnessStates L T axes) (MembershipSlots m))) (o : Fin (r ^ r)) : Bool :=
  let point := source (source p)
  let base := comparisonBaseStates L T axes (fun _ => point) []
  comparisonGuard L T axes free clauses selected (L.tag base)
    (fun i => (axes i).labels.chain base) (answer point)
    (fun j hi => answer p (membershipIndex j hi)) o

private def membershipLayout (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  appendLayout (witnessExactLayout L T axes)
    (TreeQueryCompiler.layout (membershipQueries (witnessLayout L T axes) (witnessAxes L T axes)))

private def compileWithFreeTargets (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (free : List (CutOrbits.FreeOrbit k m c)) (clauses : List (NormalForm.Clause k))
    (selected : Fin n → Fin clauses.length → Bool) :=
  let B := TreeQueryCompiler.compile
    (QueryAllocation.lift
      (compileWithFallback L T axes A clauses selected
        (fun p e => freeB8Fallback L T axes free p clauses[e.val]) true)
      ⟨fun _ _ => true, fun _ _ => true⟩)
    (membershipQueries (witnessLayout L T axes) (witnessAxes L T axes))
  { B with trans := fun p l h o =>
      let base := baseWindow L T axes o
      B.trans p l h o && ProtectedFreeComparisonPlan.namesGuard L base &&
        comparisonGuardAt L T axes free clauses selected p (restrictBlock r ⟨0, by decide⟩ base) }

/-- On each marked node, use the protected-target queries or a retained free
orbit for each selected B6, B7 and B8 obligation. -/
def isNonemptyWithFreeTargets (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (free : List (CutOrbits.FreeOrbit k m c)) (clauses : List (NormalForm.Clause k))
    (selected : Fin n → Fin clauses.length → Bool) : Bool :=
  TreeExtrema.isExactNonempty (membershipLayout L T axes)
    (compileWithFreeTargets L T axes A free clauses selected)

def FreeComparisonTarget {axes : Fin m → Axis s r c} {q : Node → Fin s}
    (I : Interpretation axes q) (pc : Fin c → Node) (F : Family k axes q)
    (forced : Fin k → Fin k → Prop) (free : List (CutOrbits.FreeOrbit k m c))
    (i : Fin m) (a : Point axes q i) (cl : NormalForm.Clause k) : Prop :=
  ∃ o ∈ free, ∃ y, Realizes I pc y o ∧
    (match cl with
    | .b6 _ targets => y.color ∈ targets ∧ (F.data forced).Q (.inr ⟨i, a⟩) (.inl y)
    | .b7 _ targets => y.color ∈ targets ∧ (F.data forced).Q (.inl y) (.inr ⟨i, a⟩)
    | _ => False)

set_option maxHeartbeats 700000 in
private theorem certifyFreeTargetsRun (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (free : List (CutOrbits.FreeOrbit k m c)) (legal : ∀ o ∈ free, o ∈ enumerate axes)
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (forced : Fin k → Fin k → Prop)
    (Q : Node → Fin (States (WitnessStates L T axes) (MembershipSlots m)))
    (X : Node → Fin (Registers (WitnessRegisters L T axes) (MembershipSlots m)) → Node)
    (hv : (compileWithFreeTargets L T axes A free clauses selected).ValidRun Q X)
    (hb : (compileWithFreeTargets L T axes A free clauses selected).GenBuchiAccepts Q X)
    (he : TreeExtrema.Exact (membershipLayout L T axes) X) :
    let q := comparisonBaseStates L T axes (baseStates (baseStates Q))
    let V := comparisonBaseValues L T axes (baseValues (baseValues X))
    A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family k axes q)
        (C : Certified I (fun j => V [] (L.name j)) T F)
        (_W : ProtectedTargetPlan.View L T axes q V F),
        PrecedenceSlots.Sorted (fun j => V [] (L.name j)) ∧ ProtectedIncomparablePlan.Ordered F ∧
        ∀ i (a : Point axes q i) (e : Fin clauses.length), selected (C.tag i a) e = true →
          (ProtectedComparisonPlan.ClauseHolds F forced i a clauses[e.val] ∨
            FreeComparisonTarget I (fun j => V [] (L.name j)) F forced free i a clauses[e.val]) ∧
          (ProtectedIncomparablePlan.ClauseHolds F i a clauses[e.val] ∨
            FreeB8Target I (fun j => V [] (L.name j)) free i a clauses[e.val]) := by
  let q := comparisonBaseStates L T axes (baseStates (baseStates Q))
  let V := comparisonBaseValues L T axes (baseValues (baseValues X))
  let fallback := fun p (e : Fin clauses.length) => freeB8Fallback L T axes free p clauses[e.val]
  have ext := (appendLayout_exact_iff _ _ X).mp he
  have valid : (TreeQueryCompiler.compile (QueryAllocation.lift
      (compileWithFallback L T axes A clauses selected fallback true)
      ⟨fun _ _ => true, fun _ _ => true⟩)
      (membershipQueries (witnessLayout L T axes) (witnessAxes L T axes))).ValidRun Q X :=
    ⟨hv.1, fun u => (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (hv.2 u)).1 |>.1⟩
  have names : ∀ u j, V u (L.name j) = V [] (L.name j) := by
    apply ProtectedFreeComparisonPlan.names_at_root
    intro u
    have edge := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (hv.2 u)).1).2
    rw [baseWindow_orderType] at edge
    exact edge
  have localGuard (u : Node) :
      comparisonGuardAt L T axes free clauses selected (Q u) (orderType r (V u)) = true := by
    have h := (Bool.and_eq_true _ _).mp (hv.2 u) |>.2
    rw [baseWindow_orderType, (restrictBlock_orderType_combine3 ..).1] at h
    exact h
  obtain ⟨baseValid, localV⟩ :=
    (TreeQueryCompiler.compile_validRun_iff ..).mp valid
  obtain ⟨baseBuchi, localB⟩ := (TreeQueryCompiler.compile_buchi_iff ..).mp hb
  obtain ⟨init, buchi, I, F, C, W, tag, sorted, P, ord, witnesses⟩ :=
    certifyFallbackRun L T axes A clauses selected fallback forced true (baseStates Q) (baseValues X)
      ⟨(QueryAllocation.lift_validRun_iff ..).mp baseValid |>.1,
        (QueryAllocation.lift_buchi_iff ..).mp baseBuchi, ext.1⟩
  let members : ProtectedFreeComparisonPlan.VerifiedMembership
      (witnessLayout L T axes) (witnessAxes L T axes) Q X :=
    ⟨ext.2, fun j => ⟨localV j, localB j⟩⟩
  let F' : Family k (witnessAxes L T axes) (baseStates Q) :=
    ⟨F.color, fun i a =>
      let p := F.profile i a
      ⟨p.color, p.above, p.below, p.lo, p.hi, p.ordered, p.prec⟩,
      F.color_eq, F.before, F.through, F.monoLo, F.monoHi, F.monoPrec⟩
  let W' : ProtectedTargetPlan.View (witnessLayout L T axes) T (witnessAxes L T axes)
      (baseStates Q) (baseValues X) F' :=
    ⟨W.tag, W.tagged, W.colors, W.axis, W.above, W.below, W.precedence, W.cut⟩
  refine ⟨init, buchi, I, F, C, W, sorted, ord, fun i a e hs => ⟨?_, ?_⟩⟩
  · let bits := fun u => answer (source (source (Q u)))
    let member := fun j hi => answer (Q a.val) (membershipIndex j hi)
    have read := ProtectedFreeComparisonPlan.readSourceAt_eq (I := I) P W i a member
      (fun j hi _ => ProtectedFreeComparisonPlan.membership_answer_iff members W' i a j hi)
      (names a.val)
    have h : comparisonGuard L T axes free clauses selected (L.tag (q a.val))
        (fun j => (axes j).labels.chain (q a.val)) (bits a.val) member (orderType r (V a.val)) = true :=
      localGuard a.val
    have ht : L.tag (q a.val) = some (W.tag i a) := W.tagged i a
    have hm : (axes i).labels.chain (q a.val) = true := a.property
    simp only [ht, comparisonGuard, W.axis i a, hm,
      Bool.not_true, Bool.false_or, List.all_eq_true] at h
    have he := h e (List.mem_finRange e)
    have selectedHere : selected (W.tag i a) e = true := by rw [← tag]; exact hs
    rw [selectedHere, Bool.not_true, Bool.false_or, Bool.or_eq_true] at he
    rcases he with protectedAnswer | freeAnswer
    · exact Or.inl ((ProtectedComparisonPlan.clauseAnswer_iff P W C tag forced i a _).mp protectedAnswer)
    refine Or.inr ?_
    change ProtectedFreeComparisonPlan.readSourceAt axes T L (W.tag i a) (bits a.val) member
      (orderType r (V a.val)) =
      ProtectedFreeComparisonPlan.Source.ofProfile I (fun j => V [] (L.name j)) (F.profile i a) at read
    rw [read, List.any_eq_true] at freeAnswer
    obtain ⟨o, ho, h⟩ := freeAnswer
    have occupied := (mem_enumerate_iff I _ sorted o).mp (legal o ho)
    refine ⟨o, ho, ?_⟩
    cases cl : clauses[e.val] <;> simp only [cl, ProtectedFreeComparisonPlan.test, Bool.false_eq_true] at h
    case b6 src targets =>
      exact (ProtectedFreeComparisonPlan.test_iff sorted F forced i a true src targets o occupied).mp h
    case b7 src targets =>
      exact (ProtectedFreeComparisonPlan.test_iff sorted F forced i a false src targets o occupied).mp h
  · rcases (witnesses i a e hs).2 with protectedAnswer | freeAnswer
    · exact Or.inl protectedAnswer
    refine Or.inr ?_
    change freeB8Fallback L T axes free (source (source (Q a.val))) clauses[e.val] = true at freeAnswer
    have ht : L.tag (comparisonBaseStates L T axes (fun _ => source (source (Q a.val))) []) =
        some (W.tag i a) := W.tagged i a
    cases cl : clauses[e.val] <;> simp only [cl, freeB8Fallback, Bool.false_eq_true, ht, W.axis] at freeAnswer
    case b8 src targets =>
      exact (ProtectedAnchorPlan.hasTarget_iff sorted F i a _
        (ProtectedAnchorPlan.pair_cell I P W i a) free targets legal).mp freeAnswer

theorem existsCertifiedWithFreeTargets (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (free : List (CutOrbits.FreeOrbit k m c)) (legal : ∀ o ∈ free, o ∈ enumerate axes)
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (forced : Fin k → Fin k → Prop)
    (accepted : isNonemptyWithFreeTargets L T axes A free clauses selected = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family k axes q)
        (C : Certified I (fun j => V [] (L.name j)) T F),
        PrecedenceSlots.Sorted (fun j => V [] (L.name j)) ∧ ProtectedIncomparablePlan.Ordered F ∧
        ∀ i (a : Point axes q i) (e : Fin clauses.length), selected (C.tag i a) e = true →
          (ProtectedComparisonPlan.ClauseHolds F forced i a clauses[e.val] ∨
            FreeComparisonTarget I (fun j => V [] (L.name j)) F forced free i a clauses[e.val]) ∧
          (ProtectedIncomparablePlan.ClauseHolds F i a clauses[e.val] ∨
            FreeB8Target I (fun j => V [] (L.name j)) free i a clauses[e.val]) := by
  obtain ⟨Q, X, hv, hb, he⟩ := (TreeExtrema.isExactNonempty_iff _ _).mp accepted
  obtain ⟨hv, hb, I, F, C, _, sorted, ord, witnesses⟩ :=
    certifyFreeTargetsRun L T axes A free legal clauses selected forced Q X hv hb he
  exact ⟨_, _, hv, hb, I, F, C, sorted, ord, witnesses⟩

private def allLayout (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  liftLayout (MembershipSlots m) (witnessLayout L T axes)

private def allAxes (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  fun i => liftAxis (MembershipSlots m) (witnessAxes L T axes i)

abbrev entanglementSlots (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  PrecSlots n + CutSlots L T axes + ProtectedOrderPlan.Slots m + ProtectedComparisonPlan.Slots m c n +
    ProtectedIncomparablePlan.Slots n + MembershipSlots m + ProtectedEntanglementPlan.Slots m n

abbrev EntanglementStates (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  States (States (WitnessStates L T axes) (MembershipSlots m)) (ProtectedEntanglementPlan.Slots m n)

abbrev EntanglementRegisters (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  Registers (Registers (WitnessRegisters L T axes) (MembershipSlots m)) (ProtectedEntanglementPlan.Slots m n)

abbrev EntanglementBuchi (d : Nat) (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  d + PrecSlots n + CutSlots L T axes + ProtectedOrderPlan.Slots m + ProtectedComparisonPlan.Slots m c n +
    ProtectedIncomparablePlan.Slots n + MembershipSlots m + ProtectedEntanglementPlan.Slots m n

theorem entanglementStates_eq (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :
    EntanglementStates L T axes = s * 192 ^ (entanglementSlots L T axes) := by
  simp only [EntanglementStates, WitnessStates, ComparisonStates, OrderStates, States,
    entanglementSlots, Nat.pow_add, Nat.mul_assoc]

theorem entanglementRegisters_eq (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :
    EntanglementRegisters L T axes = r + entanglementSlots L T axes * 7 := by
  simp only [EntanglementRegisters, WitnessRegisters, ComparisonRegisters, OrderRegisters, Registers,
    entanglementSlots, Nat.add_mul, Nat.add_assoc]

theorem entanglementBuchi_eq (d : Nat) (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :
    EntanglementBuchi d L T axes = d + entanglementSlots L T axes := by
  simp only [EntanglementBuchi, entanglementSlots, Nat.add_assoc]

theorem entanglementSlots_le (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :
    entanglementSlots L T axes ≤ 9 * n + 13 * (m * c) + 10 * m + 4 * (m * m) + 28 * (n * m) := by
  have cuts : (ProtectedTargetPlan.cutChecks L T axes).length ≤ 4 * (n * m) := by
    have h := ProtectedTargetPlan.cutChecks_length_le L T axes
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.reduceMul] using h
  have cutSlots := Nat.mul_le_mul_right 5 cuts
  simp only [entanglementSlots, PrecSlots, CutSlots, CheckCount, ProtectedTargetPlan.Slots,
    ProtectedCutPlan.Slots, ProtectedCutPlan.DiagramSlots, ProtectedCutPlan.AxisSlots, NamedCutPlan.Slots,
    ProtectedOrderPlan.Slots, ProtectedOrderPlan.AxisSlots, ProtectedComparisonPlan.Slots,
    ProtectedComparisonPlan.CutSlots, ProtectedIncomparablePlan.Slots, MembershipSlots,
    ProtectedEntanglementPlan.slots_eq, Nat.mul_add, Nat.mul_one, Nat.reduceMul]
  have a : m * (c * 9) = (m * c) * 9 := (Nat.mul_assoc ..).symm
  have b : m * (4 * m) = (m * m) * 4 := by ac_rfl
  have e : n * (m * 8) = (n * m) * 8 := (Nat.mul_assoc ..).symm
  rw [a, b, e]
  rw [Nat.mul_comm 4 (n * m), Nat.mul_assoc] at cutSlots
  omega

private def entanglementQueries (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  ProtectedEntanglementPlan.queries (allLayout L T axes) T (allAxes L T axes)

def entanglementExactLayout (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :
    TreeExtrema.Layout (entanglementSlots L T axes) (EntanglementRegisters L T axes) :=
  appendLayout (membershipLayout L T axes) (TreeQueryCompiler.layout (entanglementQueries L T axes))

def compileWithEntanglement (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (free : List (CutOrbits.FreeOrbit k m c)) (clauses : List (NormalForm.Clause k))
    (selected : Fin n → Fin clauses.length → Bool) :
    GenTreeRegAuto (EntanglementStates L T axes) (EntanglementRegisters L T axes) (EntanglementBuchi d L T axes) :=
  TreeQueryCompiler.compile
    (QueryAllocation.lift (compileWithFreeTargets L T axes A free clauses selected)
      (ProtectedEntanglementPlan.guards (allLayout L T axes) T (allAxes L T axes) clauses))
    (entanglementQueries L T axes)

/-- Check B5a and B5b on the same tree as the B6–B8 witness checks. -/
def isNonemptyWithEntanglement (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (free : List (CutOrbits.FreeOrbit k m c)) (clauses : List (NormalForm.Clause k))
    (selected : Fin n → Fin clauses.length → Bool) : Bool :=
  TreeExtrema.isExactNonempty (entanglementExactLayout L T axes)
    (compileWithEntanglement L T axes A free clauses selected)

def EntanglementHolds {axes : Fin m → Axis s r c} {q : Node → Fin s} (F : Family k axes q)
    (forced : Fin k → Fin k → Prop) (clauses : List (NormalForm.Clause k)) : Prop :=
  ∀ i j (a : Point axes q i) (b : Point axes q j),
    ProtectedEntanglementPlan.required clauses (F.profile i a).color (F.profile j b).color = true →
      (⟨i, a⟩ : (t : Fin m) × Point axes q t) ≠ ⟨j, b⟩ →
      (F.data forced).Q (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) ∨
        (F.data forced).Q (.inr ⟨j, b⟩) (.inr ⟨i, a⟩)

structure RemainingChecks (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    {q : Node → Fin s} (V : Node → Fin r → Node) (I : Interpretation axes q) (F : Family k axes q)
    (forced : Fin k → Fin k → Prop) (free : List (CutOrbits.FreeOrbit k m c))
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (W : ProtectedTargetPlan.View L T axes q V F) : Prop where
  names : ∀ u j, V u (L.name j) = V [] (L.name j)
  ordered : ProtectedIncomparablePlan.Ordered F
  entangled : ∀ i j (a : Point axes q i) (b : Point axes q j), treeLt a.val b.val →
    ProtectedEntanglementPlan.required clauses (F.profile i a).color (F.profile j b).color = true →
      (F.data forced).Q (.inr ⟨i, a⟩) (.inr ⟨j, b⟩)
  codes : ∀ i j (a : Point axes q i) (b : Point axes q j) f lh rh,
      Reconstruction.Included (if lh then (F.profile i a).hi f else (F.profile i a).lo f).val
        (if rh then (F.profile j b).hi f else (F.profile j b).lo f).val →
      (ProtectedTargetPlan.code L q V f lh a.val).LE (ProtectedTargetPlan.code L q V f rh b.val)
  witnesses : ∀ i (a : Point axes q i) (e : Fin clauses.length), selected (W.tag i a) e = true →
    (ProtectedComparisonPlan.ClauseHolds F forced i a clauses[e.val] ∨
      FreeComparisonTarget I (fun j => V [] (L.name j)) F forced free i a clauses[e.val]) ∧
    (ProtectedIncomparablePlan.ClauseHolds F i a clauses[e.val] ∨
      FreeB8Target I (fun j => V [] (L.name j)) free i a clauses[e.val])

private theorem add_data {s r a b : Nat} (P : TreeExtrema.Layout a r) (req : Fin b → Request s r b)
    (reads : ∀ i, ReadsEarlier (req i) i) (q : Node → Fin s) (W : DataValues r)
    (lo hi : CountableOrderCompletion.DataValue)
    (bounds : CountableOrderCompletion.order.le lo hi ∧
      ∀ u j, CountableOrderCompletion.order.le lo (W u j) ∧ CountableOrderCompletion.order.le (W u j) hi)
    (exactP : CountableOrderCompletion.Exact P W) :
    ∃ (Q : Node → Fin (States s b)) (X : DataValues (Registers r b)),
      baseStates Q = q ∧ baseValues X = W ∧
      CountableOrderCompletion.Exact (appendLayout P (TreeQueryCompiler.layout (table req))) X ∧
      (∀ i, TreeQueryCompiler.LocalRunOver CountableOrderCompletion.order (table req i) Q X ∧
        TreeQueryCompiler.Breaks (table req i) Q) ∧
      ∀ u j, CountableOrderCompletion.order.le lo (X u j) ∧ CountableOrderCompletion.order.le (X u j) hi := by
  obtain ⟨bits, answers⟩ := TreeQueryRealization.exists_answers_of_readsEarlier req reads q W
  obtain ⟨Q, X, base, regs, _, exactQ, localRun, bounded⟩ :=
    TreeQueryRealization.realize_requests req q bits W lo hi bounds answers
  exact ⟨Q, X, base, funext fun u => funext (regs u),
    appendLayout_exactData _ _ X W regs exactP exactQ, localRun, bounded⟩

set_option maxHeartbeats 1600000 in
private theorem free_targets_of_checks (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (free : List (CutOrbits.FreeOrbit k m c)) (legal : ∀ o ∈ free, o ∈ enumerate axes)
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (forced : Fin k → Fin k → Prop)
    (Q : Node → Fin (States (WitnessStates L T axes) (MembershipSlots m)))
    (X : Node → Fin (Registers (WitnessRegisters L T axes) (MembershipSlots m)) → Node)
    (valid : (compileWithOrder L T axes A).ValidRun (baseStates (baseStates (baseStates Q)))
      (baseValues (baseValues (baseValues X))))
    (buchi : (compileWithOrder L T axes A).GenBuchiAccepts (baseStates (baseStates (baseStates Q)))
      (baseValues (baseValues (baseValues X))))
    (cmp : ProtectedComparisonPlan.Verified (comparisonLayout L T axes) T (comparisonAxes L T axes)
      (baseStates (baseStates Q)) (baseValues (baseValues X)))
    (inc : ProtectedIncomparablePlan.Verified (incomparableLayout L T axes) T (incomparableAxes L T axes)
      (baseStates Q) (baseValues X))
    (mem : ProtectedFreeComparisonPlan.VerifiedMembership (witnessLayout L T axes) (witnessAxes L T axes) Q X)
    {I : Interpretation axes (comparisonBaseStates L T axes (baseStates (baseStates Q)))}
    {F : Family k axes (comparisonBaseStates L T axes (baseStates (baseStates Q)))}
    (C : Certified I (fun j => comparisonBaseValues L T axes (baseValues (baseValues X)) [] (L.name j)) T F)
    (W : ProtectedTargetPlan.View L T axes (comparisonBaseStates L T axes (baseStates (baseStates Q)))
      (comparisonBaseValues L T axes (baseValues (baseValues X))) F)
    (tag : C.tag = W.tag)
    (sorted : PrecedenceSlots.Sorted (fun j => comparisonBaseValues L T axes (baseValues (baseValues X)) [] (L.name j)))
    (H : RemainingChecks L T axes (comparisonBaseValues L T axes (baseValues (baseValues X))) I F
      forced free clauses selected W) :
    (compileWithFreeTargets L T axes A free clauses selected).ValidRun Q X ∧
      (compileWithFreeTargets L T axes A free clauses selected).GenBuchiAccepts Q X := by
  let q := comparisonBaseStates L T axes (baseStates (baseStates Q))
  let V := comparisonBaseValues L T axes (baseValues (baseValues X))
  let fallback := fun p (e : Fin clauses.length) => freeB8Fallback L T axes free p clauses[e.val]
  let bits := fun u => answer (source (source (Q u)))
  have cmpP : ProtectedComparisonPlan.Projection L T axes q V bits :=
    ⟨cmp.project.cut, cmp.project.precedence⟩
  have incP : ProtectedIncomparablePlan.Projection L T axes q V (fun u => answer (source (Q u))) :=
    ⟨inc.project.earlier, inc.project.later, inc.project.order⟩
  have incGuards : ∀ u, ProtectedIncomparablePlan.checkNode clauses T selected
      (fallback (source (source (Q u)))) (L.tag (q u)) (fun i => (axes i).labels.chain (q u))
      (answer (source (Q u))) = true := by
    apply (ProtectedIncomparablePlan.checkNode_iff incP W clauses selected (fun u => fallback (source (source (Q u))))).mpr
    refine ⟨H.ordered, ?_⟩
    intro i a e picked
    rcases (H.witnesses i a e picked).2 with h | h
    · exact Or.inl h
    · apply Or.inr
      have ta : L.tag (comparisonBaseStates L T axes (fun _ => source (source (Q a.val))) []) =
          some (W.tag i a) := W.tagged i a
      cases cl : clauses[e.val] <;> simp only [cl, FreeB8Target] at h
      case b8 src targets =>
        simp only [fallback, cl, freeB8Fallback, ta, W.axis]
        exact (ProtectedAnchorPlan.hasTarget_iff sorted F i a _ (ProtectedAnchorPlan.pair_cell I cmpP W i a)
          free targets legal).mpr h
  let F' : Family k (witnessAxes L T axes) (baseStates Q) :=
    ⟨F.color, fun i a => let p := F.profile i a; ⟨p.color, p.above, p.below, p.lo, p.hi, p.ordered, p.prec⟩,
      F.color_eq, F.before, F.through, F.monoLo, F.monoHi, F.monoPrec⟩
  let W' : ProtectedTargetPlan.View (witnessLayout L T axes) T (witnessAxes L T axes)
      (baseStates Q) (baseValues X) F' :=
    ⟨W.tag, W.tagged, W.colors, W.axis, W.above, W.below, W.precedence, W.cut⟩
  have comparison (u : Node) : comparisonGuardAt L T axes free clauses selected (Q u) (orderType r (V u)) = true := by
    change comparisonGuard L T axes free clauses selected (L.tag (q u))
      (fun j => (axes j).labels.chain (q u)) (bits u) (fun j hi => answer (Q u) (membershipIndex j hi))
      (orderType r (V u)) = true
    cases ht : L.tag (q u) with
    | none => rfl
    | some t =>
      let i := (T.label t).axis
      cases hm : (axes i).labels.chain (q u) with
      | false => simp [comparisonGuard, show (axes (T.label t).axis).labels.chain (q u) = false from hm]
      | true =>
        let a : Point axes q i := ⟨u, hm⟩
        have ta : W.tag i a = t := Option.some.inj ((W.tagged i a).symm.trans ht)
        let member := fun j hi => answer (Q a.val) (membershipIndex j hi)
        have read := ProtectedFreeComparisonPlan.readSourceAt_eq (I := I) cmpP W i a member
          (fun j hi _ => ProtectedFreeComparisonPlan.membership_answer_iff mem W' i a j hi) (H.names a.val)
        rw [ta] at read
        simp only [comparisonGuard, show (axes (T.label t).axis).labels.chain (q u) = true from hm,
          Bool.not_true, Bool.false_or, List.all_eq_true]
        intro e _
        by_cases pick : selected t e = true
        · have picked : selected (W.tag i a) e = true := ta.symm ▸ pick
          simp only [pick, Bool.not_true, Bool.false_or, Bool.or_eq_true]
          rcases (H.witnesses i a e picked).1 with hp | hf
          · exact Or.inl (ta ▸ (ProtectedComparisonPlan.clauseAnswer_iff cmpP W C tag forced i a _).mpr hp)
          · apply Or.inr
            rw [read]
            obtain ⟨o, ho, y, hy, check⟩ := hf
            apply List.any_eq_true.mpr
            refine ⟨o, ho, ?_⟩
            cases cl : clauses[e.val] <;> simp only [cl] at check
            case b6 src targets =>
              exact (ProtectedFreeComparisonPlan.test_iff sorted F forced i a true src targets o ⟨y, hy⟩).mpr ⟨y, hy, check⟩
            case b7 src targets =>
              exact (ProtectedFreeComparisonPlan.test_iff sorted F forced i a false src targets o ⟨y, hy⟩).mpr ⟨y, hy, check⟩
        · have absent : selected t e = false := by simpa only [Bool.not_eq_true] using pick
          simp [absent]
  have validCmp : (compileWithComparisons L T axes A clauses (fun t e => !true && selected t e)).ValidRun
      (baseStates (baseStates Q)) (baseValues (baseValues X)) := by
    unfold compileWithComparisons
    apply (TreeQueryCompiler.compile_validRun_iff ..).mpr
    refine ⟨(QueryAllocation.lift_validRun_iff ..).mpr ⟨valid, rfl, ?_⟩, fun j => (cmp.localRun j).1⟩
    intro u
    unfold ProtectedComparisonPlan.guards
    simp only
    split <;> simp
  have validInc : (compileWithFallback L T axes A clauses selected fallback true).ValidRun (baseStates Q) (baseValues X) := by
    unfold compileWithFallback
    exact (TreeQueryCompiler.compile_validRun_iff ..).mpr
      ⟨(QueryAllocation.lift_validRun_iff ..).mpr ⟨validCmp, rfl, incGuards⟩, fun j => (inc.localRun j).1⟩
  have validMem := (TreeQueryCompiler.compile_validRun_iff _ (membershipQueries (witnessLayout L T axes) (witnessAxes L T axes)) Q X).mpr
    ⟨(QueryAllocation.lift_validRun_iff _ (⟨fun _ _ => true, fun _ _ => true⟩ : Guards _ _) _ _).mpr
      ⟨validInc, rfl, fun _ => rfl⟩, fun j => (mem.localRun j).1⟩
  constructor
  · refine ⟨validMem.1, fun u => Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨validMem.2 u, ?_⟩, ?_⟩⟩
    · rw [baseWindow_orderType]
      exact (ProtectedFreeComparisonPlan.namesGuard_iff L V u).mpr
        (fun j => ⟨(H.names u j).trans (H.names _ j).symm, (H.names u j).trans (H.names _ j).symm⟩)
    · rw [baseWindow_orderType, (restrictBlock_orderType_combine3 ..).1]
      exact comparison u
  · change (TreeQueryCompiler.compile (QueryAllocation.lift
      (compileWithFallback L T axes A clauses selected fallback true) ⟨fun _ _ => true, fun _ _ => true⟩)
      (membershipQueries (witnessLayout L T axes) (witnessAxes L T axes))).GenBuchiAccepts Q X
    simp only [TreeQueryCompiler.compile_buchi_iff, QueryAllocation.lift_buchi_iff, compileWithFallback, compileWithComparisons]
    exact ⟨⟨⟨buchi, fun j => (cmp.localRun j).2⟩, fun j => (inc.localRun j).2⟩, fun j => (mem.localRun j).2⟩

private theorem restore_base {r b : Nat} {atValue : Node → CountableOrderCompletion.DataValue}
    {V : Node → Fin (Registers r b) → Node} {X : DataValues (Registers r b)}
    (restored : ∀ u j, atValue (V u j) = X u j) :
    ∀ u j, atValue (baseValues V u j) = baseValues X u j :=
  fun u j => restored u (original b j)

set_option maxHeartbeats 3000000 in
/-- Construct a joint accepting run from bounded base data and its
model-specific semantic checks. All seven layers share one recoding. -/
theorem isNonemptyWithEntanglement_of_data (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (free : List (CutOrbits.FreeOrbit k m c)) (legal : ∀ o ∈ free, o ∈ enumerate axes)
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (forced : Fin k → Fin k → Prop) (goal : Prop)
    (p : Node → Fin s) (values : DataValues r) (lo hi : CountableOrderCompletion.DataValue)
    (bounds : let O := CountableOrderCompletion.order
      O.le lo hi ∧ ∀ u i, O.le lo (values u i) ∧ O.le (values u i) hi)
    (initial : ∀ V : Node → Fin r → Node, A.ValidRun p V ∧ A.GenBuchiAccepts p V)
    (target : ∀ (q : Node → ProtectedTargetPlan.State s n) (V : ProtectedTargetPlan.Values r n),
      baseStates q = p → TreeExtrema.Exact (TreeQueryCompiler.layout (ProtectedTargetPlan.queries L T axes)) V →
      (∀ i, TreeQueryCompiler.LocalRun (ProtectedTargetPlan.queries L T axes i) q V ∧
        TreeQueryCompiler.Breaks (ProtectedTargetPlan.queries L T axes i) q) →
      ∀ atValue : Node → CountableOrderCompletion.DataValue,
        (∀ x y, treeLt x y ↔ CountableOrderCompletion.order.lt (atValue x) (atValue y)) →
        (∀ u i, atValue (baseValues V u i) = values u i) → ProtectedTargetPlan.Verified L T axes q V)
    (projection : ∀ (q : Node → Fin s) (V : Node → Fin r → Node), q = p →
      ∀ atValue : Node → CountableOrderCompletion.DataValue,
        (∀ x y, treeLt x y ↔ CountableOrderCompletion.order.lt (atValue x) (atValue y)) →
        (∀ u i, atValue (V u i) = values u i) →
        ProtectedCutPlan.Projection axes (ProtectedTargetPlan.cutTable L T axes) q V ∧
        ProtectedOrderPlan.Projection L axes q V)
    (semantics : ∀ (q : Node → Fin s) (V : Node → Fin r → Node), q = p →
      ∀ (I : Interpretation axes q) (F : Family k axes q)
        (_C : Certified I (fun j => V [] (L.name j)) T F) (W : ProtectedTargetPlan.View L T axes q V F),
        PrecedenceSlots.Sorted (fun j => V [] (L.name j)) →
        ∀ atValue : Node → CountableOrderCompletion.DataValue,
          (∀ x y, treeLt x y ↔ CountableOrderCompletion.order.lt (atValue x) (atValue y)) →
          (∀ u i, atValue (V u i) = values u i) →
          goal ∧ RemainingChecks L T axes V I F forced free clauses selected W) :
    goal ∧ isNonemptyWithEntanglement L T axes A free clauses selected = true := by
  obtain ⟨q₂, X₂, source, stored, exact₂, check₁, check₂, bound₂⟩ := target_cut_data L T axes p values lo hi bounds
  obtain ⟨q₃, X₃, qeq₃, Xeq₃, exact₃, check₃, bound₃⟩ := add_data (layout L T axes)
    (ProtectedOrderPlan.requests (orderLayout L T axes) (orderAxes L T axes))
    (ProtectedOrderPlan.requests_readEarlier (orderLayout L T axes) (orderAxes L T axes)) q₂ X₂ lo hi ⟨bounds.1, bound₂⟩ exact₂
  obtain ⟨q₄, X₄, qeq₄, Xeq₄, exact₄, check₄, bound₄⟩ := add_data (orderExactLayout L T axes)
    (ProtectedComparisonPlan.requests (comparisonLayout L T axes) T (comparisonAxes L T axes))
    (ProtectedComparisonPlan.requests_readEarlier (comparisonLayout L T axes) T (comparisonAxes L T axes))
    q₃ X₃ lo hi ⟨bounds.1, bound₃⟩ exact₃
  obtain ⟨q₅, X₅, qeq₅, Xeq₅, exact₅, check₅, bound₅⟩ := add_data (comparisonExactLayout L T axes)
    (ProtectedIncomparablePlan.requests (incomparableLayout L T axes) T (incomparableAxes L T axes))
    (ProtectedIncomparablePlan.requests_readEarlier (incomparableLayout L T axes) T (incomparableAxes L T axes))
    q₄ X₄ lo hi ⟨bounds.1, bound₄⟩ exact₄
  obtain ⟨q₆, X₆, qeq₆, Xeq₆, exact₆, check₆, bound₆⟩ := add_data (witnessExactLayout L T axes)
    (ProtectedFreeComparisonPlan.membershipRequests (witnessLayout L T axes) (witnessAxes L T axes))
    (ProtectedFreeComparisonPlan.membershipRequests_readEarlier (witnessLayout L T axes) (witnessAxes L T axes))
    q₅ X₅ lo hi ⟨bounds.1, bound₅⟩ exact₅
  let final := ProtectedEntanglementPlan.requests (allLayout L T axes) T (allAxes L T axes)
  obtain ⟨q₇, X₇, qeq₇, Xeq₇, exact₇, check₇, _⟩ := add_data (membershipLayout L T axes) final
    (ProtectedEntanglementPlan.requests_readEarlier (allLayout L T axes) T (allAxes L T axes))
    q₆ X₆ lo hi ⟨bounds.1, bound₆⟩ exact₆
  subst q₂ X₂ q₃ X₃ q₄ X₄ q₅ X₅ q₆ X₆
  obtain ⟨V₇, _, _, exactValue, atValue, atOrder, restore₇⟩ := CountableOrderCompletion.recode_registers X₇
  have entire := exactValue _ exact₇
  obtain ⟨Vexact₆, outer₇⟩ := (appendLayout_exact_iff _ _ _).mp entire
  obtain ⟨Vexact₅, outer₆⟩ := (appendLayout_exact_iff _ _ _).mp Vexact₆
  obtain ⟨Vexact₄, outer₅⟩ := (appendLayout_exact_iff _ _ _).mp Vexact₅
  obtain ⟨Vexact₃, outer₄⟩ := (appendLayout_exact_iff _ _ _).mp Vexact₄
  obtain ⟨Vexact₂, outer₃⟩ := (appendLayout_exact_iff _ _ _).mp Vexact₃
  obtain ⟨outer₁, outer₂⟩ := (appendLayout_exact_iff _ _ _).mp Vexact₂
  let q₆ := baseStates q₇
  let q₅ := baseStates q₆
  let q₄ := baseStates q₅
  let q₃ := baseStates q₄
  let q₂ := baseStates q₃
  let q₁ := baseStates q₂
  let q := baseStates q₁
  let V₆ := baseValues V₇
  let V₅ := baseValues V₆
  let V₄ := baseValues V₅
  let V₃ := baseValues V₄
  let V₂ := baseValues V₃
  let V₁ := baseValues V₂
  let V := baseValues V₁
  have restore₆ := restore_base restore₇
  have restore₅ := restore_base restore₆
  have restore₄ := restore_base restore₅
  have restore₃ := restore_base restore₄
  have restore₂ := restore_base restore₃
  have restore₁ := restore_base restore₂
  have restore₀ (u j) : atValue (V u j) = values u j :=
    (restore_base restore₁ u j).trans (stored u j)
  have P := target q₁ V₁ source outer₁
    (recode_local_checks _ _ _ _ atValue atOrder restore₁ check₁) atValue atOrder restore₀
  obtain ⟨cuts, ord⟩ := projection q V source atValue atOrder restore₀
  let I := Interpretation.ofProjection cuts ord.density
  let W := ProtectedTargetPlan.viewOfRegisters P ⟨ord.ordering, P.profiles⟩
  let C := ProtectedTargetPlan.certify P cuts I W
  obtain ⟨done, H⟩ := semantics q V source I _ C W P.sorted atValue atOrder restore₀
  have base : A.ValidRun q V ∧ A.GenBuchiAccepts q V := by
    rw [show q = p from source]
    exact initial V
  have orderRun := (orderRun_iff L T axes A q₃ V₃).mpr ⟨⟨base.1, base.2, P,
    ⟨outer₂, recode_local_checks _ _ _ _ atValue atOrder restore₂ check₂⟩, cuts⟩,
    ⟨outer₃, recode_local_checks _ _ _ _ atValue atOrder restore₃ check₃⟩, ord⟩
  have run₆ := free_targets_of_checks L T axes A free legal clauses selected forced q₆ V₆ orderRun.1 orderRun.2.1
    ⟨outer₄, recode_local_checks _ _ _ _ atValue atOrder restore₄ check₄⟩
    ⟨outer₅, recode_local_checks _ _ _ _ atValue atOrder restore₅ check₅⟩
    ⟨outer₆, recode_local_checks _ _ _ _ atValue atOrder restore₆ check₆⟩ C W rfl P.sorted H
  let F := ProtectedTargetPlan.family P ⟨ord.ordering, P.profiles⟩
  let F' : Family k (allAxes L T axes) (baseStates q₇) :=
    ⟨F.color, fun i a =>
      let p := F.profile i a
      ⟨p.color, p.above, p.below, p.lo, p.hi, p.ordered, p.prec⟩,
      F.color_eq, F.before, F.through, F.monoLo, F.monoHi, F.monoPrec⟩
  let W' : ProtectedTargetPlan.View (allLayout L T axes) T (allAxes L T axes) (baseStates q₇) (baseValues V₇) F' :=
    ⟨W.tag, W.tagged, W.colors, W.axis, W.above, W.below, W.precedence, W.cut⟩
  let verified₇ : ProtectedEntanglementPlan.Verified (L := allLayout L T axes) (T := T) (axes := allAxes L T axes) q₇ V₇ :=
    ⟨outer₇, recode_local_checks _ _ _ _ atValue atOrder restore₇ check₇⟩
  have guards₇ := ProtectedEntanglementPlan.guards_of_comparable verified₇ W' forced clauses H.entangled H.codes
  refine ⟨done, (TreeExtrema.isExactNonempty_iff ..).mpr ⟨q₇, V₇, ?_, ?_, entire⟩⟩
  · exact (TreeQueryCompiler.compile_validRun_iff ..).mpr
      ⟨(QueryAllocation.lift_validRun_iff ..).mpr ⟨run₆.1, rfl, guards₇⟩, fun j => (verified₇.localRun j).1⟩
  · exact (TreeQueryCompiler.compile_buchi_iff ..).mpr
      ⟨(QueryAllocation.lift_buchi_iff ..).mpr run₆.2, fun j => (verified₇.localRun j).2⟩

set_option maxHeartbeats 700000 in
theorem existsCertifiedWithEntanglement (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (free : List (CutOrbits.FreeOrbit k m c)) (legal : ∀ o ∈ free, o ∈ enumerate axes)
    (clauses : List (NormalForm.Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (forced : Fin k → Fin k → Prop)
    (accepted : isNonemptyWithEntanglement L T axes A free clauses selected = true) :
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧
      ∃ (I : Interpretation axes q) (F : Family k axes q)
        (C : Certified I (fun j => V [] (L.name j)) T F),
        PrecedenceSlots.Sorted (fun j => V [] (L.name j)) ∧ ProtectedIncomparablePlan.Ordered F ∧
        EntanglementHolds F forced clauses ∧
        ∀ i (a : Point axes q i) (e : Fin clauses.length), selected (C.tag i a) e = true →
          (ProtectedComparisonPlan.ClauseHolds F forced i a clauses[e.val] ∨
            FreeComparisonTarget I (fun j => V [] (L.name j)) F forced free i a clauses[e.val]) ∧
          (ProtectedIncomparablePlan.ClauseHolds F i a clauses[e.val] ∨
            FreeB8Target I (fun j => V [] (L.name j)) free i a clauses[e.val]) := by
  simp only [isNonemptyWithEntanglement, entanglementExactLayout, compileWithEntanglement,
    TreeExtrema.isExactNonempty_iff, appendLayout_exact_iff,
    TreeQueryCompiler.compile_validRun_iff, TreeQueryCompiler.compile_buchi_iff,
    QueryAllocation.lift_validRun_iff, QueryAllocation.lift_buchi_iff] at accepted
  obtain ⟨Q, X, ⟨⟨hv, _, guards⟩, localV⟩, ⟨hb, localB⟩, exactBase, exactB5⟩ := accepted
  obtain ⟨hv, hb, I, F, C, W, sorted, ord, witnesses⟩ :=
    certifyFreeTargetsRun L T axes A free legal clauses selected forced _ _ hv hb exactBase
  let F' : Family k (allAxes L T axes) (baseStates Q) :=
    ⟨F.color, fun i a =>
      let p := F.profile i a
      ⟨p.color, p.above, p.below, p.lo, p.hi, p.ordered, p.prec⟩,
      F.color_eq, F.before, F.through, F.monoLo, F.monoHi, F.monoPrec⟩
  let W' : ProtectedTargetPlan.View (allLayout L T axes) T (allAxes L T axes)
      (baseStates Q) (baseValues X) F' :=
    ⟨W.tag, W.tagged, W.colors, W.axis, W.above, W.below, W.precedence, W.cut⟩
  let H : ProtectedEntanglementPlan.Verified (L := allLayout L T axes)
      (T := T) (axes := allAxes L T axes) Q X :=
    ⟨exactB5, fun j => ⟨localV j, localB j⟩⟩
  refine ⟨_, _, hv, hb, I, F, C, sorted, ord, ?_, witnesses⟩
  intro i j a b req ne
  rcases treeLt_total a.val b.val with eq | lt | lt
  · have ta := W.tagged i a
    have tb := W.tagged j b
    rw [eq] at ta
    have same := Option.some.inj (ta.symm.trans tb)
    have ij : i = j := (W.axis i a).symm.trans ((congrArg (fun t => (T.label t).axis) same).trans (W.axis j b))
    subst j
    exact (ne (congrArg (Sigma.mk i) (Subtype.ext eq))).elim
  · exact Or.inl (ProtectedEntanglementPlan.comparable H W' forced clauses ord guards i j a b req lt)
  · have reverse : ProtectedEntanglementPlan.required clauses (F.profile j b).color (F.profile i a).color =
        true := (ProtectedEntanglementPlan.required_comm clauses _ _).trans req
    exact Or.inr (ProtectedEntanglementPlan.comparable H W' forced clauses ord guards j i b a reverse lt)

end FO2PO.ProtectedTargetRun
