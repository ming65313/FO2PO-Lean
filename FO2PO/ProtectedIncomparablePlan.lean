import FO2PO.ProtectedComparisonPlan
import FO2PO.ProtectedIncomparableQueries

/-! Two queries per protected target class test its earlier and later B8
witnesses. A third query checks strict precedence in tree order across
all marked chains. -/
namespace FO2PO.ProtectedIncomparablePlan

open ModelPrep TreeRegisters TreeQueries TreeQueryCompiler QueryAllocation
open ProtectedCutPlan MixedFreeOrbits MixedProtectedWitnesses
open ProtectedTargetPlan (Layout View)
open OrbitPairs NormalForm

variable {s r m c k n : Nat}

abbrev Slots (n : Nat) := n * 3
abbrev State (s n : Nat) := Fin (States s (Slots n))
abbrev Values (r n : Nat) := Node → Fin (Registers r (Slots n)) → Node
abbrev Bits (n : Nat) := Fin (Slots n) → Bool

def index (t : Fin n) (slot : Fin 3) : Fin (Slots n) := pairIndex t slot

private def request (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (t : Fin n) (slot : Fin 3) : Request s r (Slots n) :=
  let i := (T.label t).axis
  let mask := fun p _ => ProtectedTargetPlan.mask L T axes t p
  match slot with
  | 0 => ⟨.side .before, false, fun p _ => !L.closed i false p,
      some ((axes i).rank, L.boundary i false), mask⟩
  | 1 => ⟨.side .after, true, fun p _ => L.closed i true p,
      some ((axes i).rank, L.boundary i true), mask⟩
  | _ => ⟨.side .before, false, fun _ _ => true, some (L.precedence, L.precedence), mask⟩

def requests (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (p : Fin (Slots n)) : Request s r (Slots n) :=
  let (t, slot) := pairIndices p
  request L T axes t slot

theorem requests_readEarlier (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (p : Fin (Slots n)) : ReadsEarlier (requests L T axes p) p := by
  have independent (t : Fin n) (j : Fin 3) : ReadsEarlier (request L T axes t j) p := by
    match j with
    | 0 | 1 | 2 => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  exact independent (pairIndices p).1 (pairIndices p).2

private theorem requests_index (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (t : Fin n) (slot : Fin 3) :
    requests L T axes (index t slot) = request L T axes t slot := by
  simp only [requests, index, pairIndices_index]

def queries (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  QueryAllocation.table (requests L T axes)

structure Verified (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (q : Node → State s n) (V : Values r n) : Prop where
  exact : TreeExtrema.Exact (TreeQueryCompiler.layout (queries L T axes)) V
  localRun : ∀ i, LocalRun (queries L T axes i) q V ∧ Breaks (queries L T axes i) q

def hasTarget (T : Table k m c n) (targets : List (Fin k)) (bits : Bits n) : Bool :=
  (List.finRange n).any fun t => targets.contains (T.colors (T.label t).axis) &&
    (bits (index t 0) || bits (index t 1))

def clauseAnswer (T : Table k m c n) (a : Fin n) (bits : Bits n) : Clause k → Bool
  | .b8 src targets => !(T.colors (T.label a).axis == src) || hasTarget T targets bits
  | _ => true

def checkNode (clauses : List (Clause k)) (T : Table k m c n)
    (selected : Fin n → Fin clauses.length → Bool) (fallback : Fin clauses.length → Bool)
    (tag : Option (Fin n)) (marked : Fin m → Bool) (bits : Bits n) : Bool :=
  match tag with
  | none => true
  | some a =>
    !(marked (T.label a).axis) ||
    ((List.finRange n).all fun t => !bits (index t 2)) &&
    ((List.finRange clauses.length).all fun e => !selected a e ||
      (clauseAnswer T a bits clauses[e.val] || fallback e))

def guardsWithFallback (clauses : List (Clause k)) (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (selected : Fin n → Fin clauses.length → Bool)
    (fallback : Fin s → Fin clauses.length → Bool) : QueryAllocation.Guards s (Slots n) where
  root _ _ := true
  node p notes := checkNode clauses T selected (fallback p) (L.tag p)
    (fun i => (axes i).labels.chain p) (fun j => (notes j).answer)

def guards (clauses : List (Clause k)) (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (selected : Fin n → Fin clauses.length → Bool) :
    QueryAllocation.Guards s (Slots n) :=
  guardsWithFallback clauses L T axes selected (fun _ _ => false)

/-- Semantic readings on the original tree, independent of any previously
allocated query coordinates. -/
structure Projection (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (q : Node → Fin s) (V : Node → Fin r → Node) (bits : Node → Bits n) : Prop where
  earlier : ∀ t u, bits u (index t 0) = true ↔
    ∃ v, ProtectedTargetPlan.mask L T axes t (q v) = true ∧ treeLt v u ∧
      ¬ (ProtectedTargetPlan.code L q V (T.label t).axis false u).Includes (V v (axes (T.label t).axis).rank)
  later : ∀ t u, bits u (index t 1) = true ↔
    ∃ v, ProtectedTargetPlan.mask L T axes t (q v) = true ∧ treeLt u v ∧
      (ProtectedTargetPlan.code L q V (T.label t).axis true u).Includes (V v (axes (T.label t).axis).rank)
  order : ∀ t u, bits u (index t 2) = false ↔
    ∀ v, ProtectedTargetPlan.mask L T axes t (q v) = true → treeLt v u →
      treeLt (V v L.precedence) (V u L.precedence)

section QuerySemantics

variable {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
  {q : Node → State s n} {V : Values r n}

private theorem earlier_iff (H : Verified L T axes q V) (t : Fin n) (u : Node) :
    answer (q u) (index t 0) = true ↔
      ∃ v, ProtectedTargetPlan.mask L T axes t (baseStates q v) = true ∧ treeLt v u ∧
        ¬ (ProtectedTargetPlan.code L (baseStates q) (baseValues V) (T.label t).axis false u).Includes
          (baseValues V v (axes (T.label t).axis).rank) := by
  let j := index t 0
  let i := (T.label t).axis
  have h := TreeQueryCompiler.query_answer_iff j (H.localRun j).1 (H.localRun j).2 H.exact u
  have entry : queries L T axes j = { storage j with
      scope := .side .before, lower := false
      weak := fun p => !L.closed i false (source p)
      value := original (Slots n) (axes i).rank
      threshold := original (Slots n) (L.boundary i false)
      mask := fun p => ProtectedTargetPlan.mask L T axes t (source p) } := by
    simp only [queries, QueryAllocation.table, j, requests_index]
    rfl
  rw [show (queries L T axes j).answer (q u) = answer (q u) j from query_answer_eq _ _ _, entry] at h
  refine h.trans (exists_congr fun v => ?_)
  simp only [Scope.contains, Side.inside, orientedOrder, Bool.false_eq_true, ite_false,
    ProtectedTargetPlan.code, baseStates, baseValues, i]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  let x := baseValues V v (axes (T.label t).axis).rank
  let p := baseValues V u (L.boundary (T.label t).axis false)
  let c := L.closed (T.label t).axis false (baseStates q u)
  change (if !c then treeAxisOrder.le p x else treeLt p x) ↔ ¬ (CutEncoding.Code.mk p c).Includes x
  cases c with
  | false =>
    simpa [AxisOrder.le, treeAxisOrder, or_comm, eq_comm] using
      (ProtectedIncomparableQueries.not_includes_iff p x false).symm
  | true => simpa using (ProtectedIncomparableQueries.not_includes_iff p x true).symm

private theorem later_iff (H : Verified L T axes q V) (t : Fin n) (u : Node) :
    answer (q u) (index t 1) = true ↔
      ∃ v, ProtectedTargetPlan.mask L T axes t (baseStates q v) = true ∧ treeLt u v ∧
        (ProtectedTargetPlan.code L (baseStates q) (baseValues V) (T.label t).axis true u).Includes
          (baseValues V v (axes (T.label t).axis).rank) := by
  let j := index t 1
  let i := (T.label t).axis
  have h := TreeQueryCompiler.query_answer_iff j (H.localRun j).1 (H.localRun j).2 H.exact u
  have entry : queries L T axes j = { storage j with
      scope := .side .after, lower := true
      weak := fun p => L.closed i true (source p)
      value := original (Slots n) (axes i).rank
      threshold := original (Slots n) (L.boundary i true)
      mask := fun p => ProtectedTargetPlan.mask L T axes t (source p) } := by
    simp only [queries, QueryAllocation.table, j, requests_index]
    rfl
  rw [show (queries L T axes j).answer (q u) = answer (q u) j from query_answer_eq _ _ _, entry] at h
  refine h.trans (exists_congr fun v => ?_)
  simp only [Scope.contains, Side.inside, orientedOrder, ite_true, ProtectedTargetPlan.code,
    baseStates, baseValues, i]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  cases L.closed (T.label t).axis true (source (q u)) <;>
    simp [CutEncoding.Code.Includes, AxisOrder.le, treeAxisOrder, or_comm, eq_comm]

private theorem order_iff (H : Verified L T axes q V) (t : Fin n) (u : Node) :
    answer (q u) (index t 2) = false ↔
      ∀ v, ProtectedTargetPlan.mask L T axes t (baseStates q v) = true → treeLt v u →
        treeLt (baseValues V v L.precedence) (baseValues V u L.precedence) := by
  let j := index t 2
  let mark := fun p : State s n => ProtectedTargetPlan.mask L T axes t (source p)
  have entry : queries L T axes j =
      ProtectedCutQueries.rankViolation (original (Slots n) L.precedence) mark (storage j) := by
    simp only [queries, QueryAllocation.table, j, requests_index]
    rfl
  simpa only [queries, QueryAllocation.table, query_answer_eq, mark, baseStates, baseValues] using
    ProtectedCutQueries.rankViolation_false_iff (original (Slots n) L.precedence) mark (storage j) j
      entry (H.localRun j).1 (H.localRun j).2 H.exact u

theorem Verified.project (H : Verified L T axes q V) :
    Projection L T axes (baseStates q) (baseValues V) (fun u => answer (q u)) :=
  ⟨earlier_iff H, later_iff H, order_iff H⟩

end QuerySemantics

section Semantics

variable {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
  {q : Node → Fin s} {V : Node → Fin r → Node} {bits : Node → Bits n}
  {F : Family k axes q}

def Ordered (F : Family k axes q) : Prop :=
  ∀ i j (a : Point axes q i) (b : Point axes q j), treeLt a.val b.val →
    treeLt (F.profile i a).prec (F.profile j b).prec

private theorem Ordered.iff_prec (ord : Ordered F) (W : View L T axes q V F)
    (i j : Fin m) (a : Point axes q i) (b : Point axes q j) :
    treeLt a.val b.val ↔ treeLt (F.profile i a).prec (F.profile j b).prec := by
  refine ⟨ord i j a b, fun lt => ?_⟩
  rcases treeLt_total a.val b.val with eq | h | h
  · rw [← W.precedence i a, ← W.precedence j b, eq] at lt
    exact (treeLt_irrefl _ lt).elim
  · exact h
  · exact (treeLt_irrefl _ (treeLt_trans lt (ord j i b a h))).elim

/-- The two geometric conditions supply a protected incomparable target.
Strict precedence separates the endpoints even when they have the same color. -/
def IncomparableTarget (F : Family k axes q) (i j : Fin m)
    (a : Point axes q i) (b : Point axes q j) : Prop :=
  (treeLt (F.profile j b).prec (F.profile i a).prec ∧ ¬ ((F.profile i a).lo j).val b) ∨
  (treeLt (F.profile i a).prec (F.profile j b).prec ∧ ((F.profile i a).hi j).val b)

def ClauseHolds (F : Family k axes q) (i : Fin m) (a : Point axes q i) : Clause k → Prop
  | .b8 src targets => (F.profile i a).color = src →
    ∃ (j : Fin m) (b : Point axes q j), (F.profile j b).color ∈ targets ∧ IncomparableTarget F i j a b
  | _ => True

private theorem target_bits (P : Projection L T axes q V bits) (W : View L T axes q V F)
    (ord : Ordered F) (i : Fin m) (a : Point axes q i) (t : Fin n) :
    (bits a.val (index t 0) || bits a.val (index t 1)) = true ↔
      ∃ b : Point axes q (T.label t).axis, W.tag (T.label t).axis b = t ∧
        IncomparableTarget F i (T.label t).axis a b := by
  let j := (T.label t).axis
  have earlier :
      bits a.val (index t 0) = true ↔ ∃ b : Point axes q j, W.tag j b = t ∧
        treeLt (F.profile j b).prec (F.profile i a).prec ∧ ¬ ((F.profile i a).lo j).val b := by
    rw [P.earlier t a.val]
    constructor
    · rintro ⟨v, hm, lt, hn⟩
      obtain ⟨b, hb, rfl⟩ := (W.mask_iff t v).mp hm
      exact ⟨b, hb, ord j i b a lt, fun h => hn ((W.cut i a j false b).mp h)⟩
    · rintro ⟨b, hb, lt, hn⟩
      exact ⟨b.val, (W.mask_iff t b.val).mpr ⟨b, hb, rfl⟩, (ord.iff_prec W j i b a).mpr lt,
        fun h => hn ((W.cut i a j false b).mpr h)⟩
  have later :
      bits a.val (index t 1) = true ↔ ∃ b : Point axes q j, W.tag j b = t ∧
        treeLt (F.profile i a).prec (F.profile j b).prec ∧ ((F.profile i a).hi j).val b := by
    rw [P.later t a.val]
    constructor
    · rintro ⟨v, hm, lt, h⟩
      obtain ⟨b, hb, rfl⟩ := (W.mask_iff t v).mp hm
      exact ⟨b, hb, ord i j a b lt, (W.cut i a j true b).mpr h⟩
    · rintro ⟨b, hb, lt, h⟩
      exact ⟨b.val, (W.mask_iff t b.val).mpr ⟨b, hb, rfl⟩, (ord.iff_prec W i j a b).mpr lt,
        (W.cut i a j true b).mp h⟩
  rw [Bool.or_eq_true, earlier, later]
  constructor
  · rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · exact ⟨b, hb, Or.inl h⟩
    · exact ⟨b, hb, Or.inr h⟩
  · rintro ⟨b, hb, l | r⟩
    · exact Or.inl ⟨b, hb, l⟩
    · exact Or.inr ⟨b, hb, r⟩

theorem hasTarget_iff (P : Projection L T axes q V bits) (W : View L T axes q V F)
    (ord : Ordered F) (i : Fin m) (a : Point axes q i) (targets : List (Fin k)) :
    hasTarget T targets (bits a.val) = true ↔
      ∃ (j : Fin m) (b : Point axes q j), (F.profile j b).color ∈ targets ∧ IncomparableTarget F i j a b := by
  simp only [hasTarget, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    List.contains_iff_mem, target_bits P W ord i a]
  constructor
  · rintro ⟨t, hc, b, _, h⟩
    exact ⟨_, b, by rwa [F.color_eq, ← W.colors], h⟩
  · have witness (j : Fin m) (b : Point axes q j) (t : Fin n) (ht : W.tag j b = t)
        (hc : (F.profile j b).color ∈ targets) (h : IncomparableTarget F i j a b) :
        ∃ t, T.colors (T.label t).axis ∈ targets ∧
          ∃ p : Point axes q (T.label t).axis, W.tag (T.label t).axis p = t ∧
            IncomparableTarget F i (T.label t).axis a p := by
      have hi := W.axis j b
      rw [ht] at hi
      subst j
      exact ⟨t, by rwa [W.colors, ← F.color_eq (T.label t).axis b], b, ht, h⟩
    rintro ⟨j, b, hc, h⟩
    exact witness j b _ rfl hc h

theorem clauseAnswer_iff (P : Projection L T axes q V bits) (W : View L T axes q V F)
    (ord : Ordered F) (i : Fin m) (a : Point axes q i) (cl : Clause k) :
    clauseAnswer T (W.tag i a) (bits a.val) cl = true ↔ ClauseHolds F i a cl := by
  have color : T.colors (T.label (W.tag i a)).axis = (F.profile i a).color := by
    rw [W.axis, F.color_eq, W.colors]
  cases cl <;> simp only [clauseAnswer, ClauseHolds, ProtectedPrecedence.guard_iff, beq_iff_eq,
    color, hasTarget_iff P W ord]

theorem checkNode_iff (P : Projection L T axes q V bits) (W : View L T axes q V F)
    (clauses : List (Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (fallback : Node → Fin clauses.length → Bool) :
    (∀ u, checkNode clauses T selected (fallback u) (L.tag (q u))
      (fun i => (axes i).labels.chain (q u)) (bits u) = true) ↔
      Ordered F ∧
      ∀ i (a : Point axes q i) (e : Fin clauses.length), selected (W.tag i a) e = true →
        ClauseHolds F i a clauses[e.val] ∨ fallback a.val e = true := by
  have neg (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  constructor
  · intro h
    have atPoint (i : Fin m) (a : Point axes q i) :
        (∀ t, bits a.val (index t 2) = false) ∧
        (∀ e : Fin clauses.length, selected (W.tag i a) e = false ∨
          clauseAnswer T (W.tag i a) (bits a.val) clauses[e.val] = true ∨ fallback a.val e = true) := by
      simpa only [checkNode, W.tagged, W.axis, a.property, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        List.all_eq_true, List.mem_finRange, true_implies, neg,
        Bool.or_eq_true] using h a.val
    have ord : Ordered F := by
      intro i j a b lt
      let t := W.tag i a
      have hm : ProtectedTargetPlan.mask L T axes t (q a.val) = true := by
        simp only [ProtectedTargetPlan.mask, t, W.tagged, beq_iff_eq, W.axis, a.property, and_self,
          Bool.and_eq_true]
      rw [← W.precedence i a, ← W.precedence j b]
      exact (P.order t b.val).mp ((atPoint j b).1 t) a.val hm lt
    refine ⟨ord, fun i a e hs => ?_⟩
    rcases (atPoint i a).2 e with no | h
    · rw [hs] at no
      cases no
    · exact h.imp_left ((clauseAnswer_iff P W ord i a _).mp)
  · rintro ⟨ord, witness⟩ u
    cases ht : L.tag (q u) with
    | none => simp [checkNode]
    | some t =>
      simp only [checkNode, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, neg,
        Bool.or_eq_true]
      by_cases hc : (axes (T.label t).axis).labels.chain (q u) = true
      · right
        obtain ⟨a, ha, rfl⟩ := (W.mask_iff t u).mp
          (by simp only [ProtectedTargetPlan.mask, Bool.and_eq_true, beq_iff_eq, ht, hc, and_self])
        constructor
        · intro j
          apply (P.order j a.val).mpr
          intro v hv lt
          obtain ⟨b, _, rfl⟩ := (W.mask_iff j v).mp hv
          rw [W.precedence, W.precedence]
          exact ord _ _ b a lt
        · intro e
          by_cases he : selected t e = true
          · right
            have he' : selected (W.tag (T.label t).axis a) e = true := by simpa only [ha] using he
            have h := (witness _ a e he').imp_left ((clauseAnswer_iff P W ord _ a _).mpr)
            simpa only [ha] using h
          · exact Or.inl (Bool.eq_false_iff.mpr he)
      · exact Or.inl (Bool.eq_false_iff.mpr hc)

theorem guards_iff (P : Projection L T axes q V bits) (W : View L T axes q V F)
    (clauses : List (Clause k)) (selected : Fin n → Fin clauses.length → Bool)
    (notes : Node → Fin (Slots n) → Annotation) (link : ∀ u j, (notes u j).answer = bits u j) :
    (∀ u, (guards clauses L T axes selected).node (q u) (notes u) = true) ↔
      Ordered F ∧
      ∀ i (a : Point axes q i) (e : Fin clauses.length), selected (W.tag i a) e = true →
        ClauseHolds F i a clauses[e.val] := by
  have flags (u : Node) : (fun j => (notes u j).answer) = bits u := funext (link u)
  simpa only [guards, guardsWithFallback, flags, Bool.false_eq_true, or_false] using
    checkNode_iff P W clauses selected (fun _ _ => false)

end Semantics

end FO2PO.ProtectedIncomparablePlan
