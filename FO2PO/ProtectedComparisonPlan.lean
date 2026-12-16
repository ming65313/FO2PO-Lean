import FO2PO.ProtectedOrderPlan
import FO2PO.ProtectedPrecedence

/-! Exact B6/B7 queries from a protected point to a protected target class.
Two membership queries compare a source cut with an actual named segment,
including when two distinct codes describe the same segment. -/
namespace FO2PO.ProtectedComparisonPlan

open ModelPrep TreeRegisters TreeQueries TreeQueryCompiler QueryAllocation
open ProtectedCutPlan MixedFreeOrbits MixedProtectedWitnesses MixedProtectedBounds
open ProtectedCutQueries (CutCode)
open ProtectedTargetPlan (Layout View)
open OrbitPairs Reconstruction NormalForm

variable {s r m c k n : Nat}

abbrev CutSlots (m c : Nat) := (m * c) * (2 * 2)
abbrev Slots (m c n : Nat) := CutSlots m c + n * 2
abbrev State (s m c n : Nat) := Fin (States s (Slots m c n))
abbrev Values (r m c n : Nat) := Node → Fin (Registers r (Slots m c n)) → Node

private def bitIndex (b : Bool) : Fin 2 := if b then 1 else 0

private theorem bitIndex_eq_one (b : Bool) : (bitIndex b == 1) = b := by
  cases b <;> decide

def cutIndex (n : Nat) (i : Fin m) (j : Fin c) (hi excess : Bool) : Fin (Slots m c n) :=
  (pairIndex (pairIndex i j) (pairIndex (bitIndex hi) (bitIndex excess))).castAdd (n * 2)

def precIndex (m c : Nat) (t : Fin n) (upper : Bool) : Fin (Slots m c n) :=
  (pairIndex t (bitIndex upper)).natAdd (CutSlots m c)

private def cutCode (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (i : Fin m) (j : Fin c) (hi : Bool) : CutCode s r :=
  ⟨(axes i).rank, L.boundary i hi, (axes i).labels.chain, (axes i).labels.member j, L.closed i hi⟩

private def cutRequest (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (i : Fin m) (j : Fin c) (hi excess : Bool) : Request s r (Slots m c n) :=
  let C := cutCode L axes i j hi
  ⟨.whole, excess, fun p _ => if excess then C.closed p else !C.closed p,
    some (C.rank, C.boundary), fun p _ => C.chain p && (if excess then !C.named p else C.named p)⟩

private def precRequest (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (t : Fin n) (upper : Bool) : Request s r (Slots m c n) :=
  ⟨.whole, !upper, fun _ _ => false, some (L.precedence, L.precedence),
    fun p _ => ProtectedTargetPlan.mask L T axes t p⟩

def requests (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (p : Fin (Slots m c n)) : Request s r (Slots m c n) :=
  Fin.addCases
    (fun a =>
      let (ij, bits) := pairIndices a
      let (i, j) := pairIndices ij
      let (hi, excess) := pairIndices bits
      cutRequest L axes i j (hi == 1) (excess == 1))
    (fun a =>
      let (t, upper) := pairIndices a
      precRequest L T axes t (upper == 1)) p

theorem requests_readEarlier (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (p : Fin (Slots m c n)) : ReadsEarlier (requests L T axes p) p := by
  induction p using Fin.addCases with
  | left j =>
    simp only [requests, Fin.addCases_left, cutRequest]
    exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | right j =>
    simp only [requests, Fin.addCases_right, precRequest]
    exact fun _ _ _ _ => ⟨rfl, rfl⟩

private theorem requests_cut (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (i : Fin m) (j : Fin c) (hi excess : Bool) :
    requests L T axes (cutIndex n i j hi excess) = cutRequest L axes i j hi excess := by
  simp only [requests, cutIndex, Fin.addCases_left, pairIndices_index, bitIndex_eq_one]

private theorem requests_prec (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (t : Fin n) (upper : Bool) :
    requests L T axes (precIndex m c t upper) = precRequest L T axes t upper := by
  simp only [requests, precIndex, Fin.addCases_right, pairIndices_index, bitIndex_eq_one]

def queries (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  QueryAllocation.table (requests L T axes)

structure Verified (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (q : Node → State s m c n) (V : Values r m c n) : Prop where
  exact : TreeExtrema.Exact (TreeQueryCompiler.layout (queries L T axes)) V
  localRun : ∀ i, LocalRun (queries L T axes i) q V ∧ Breaks (queries L T axes i) q

private abbrev Bits (m c n : Nat) := Fin (Slots m c n) → Bool

/-- Both inclusions are inspected. If equality is the only remaining possibility,
a witness exists precisely when the extremum is attained. -/
def admitsCut (upper attained excess deficit : Bool) : Bool :=
  if upper then !excess && (deficit || attained) else !deficit && (excess || attained)

def demandAnswer (b : Bounds m c) (upper : Bool) (t : Fin n) (bits : Bits m c n) :
    Demand m → Bool
  | .precedence => bits (precIndex m c t upper)
  | .cuts i hi targetHi =>
    let B := if targetHi then b.hi i else b.lo i
    admitsCut upper B.attained (bits (cutIndex n i B.bound hi true))
      (bits (cutIndex n i B.bound hi false))

-- The same class type check is used for every point carrying that class.
def classTypes (T : Table k m c n) (upper : Bool) (a t : Fin n) : Bool :=
  let A := T.label a
  let B := T.label t
  if upper then MixedOrbitPruning.typeCheck (T.colors A.axis) (T.colors B.axis)
    A.above A.below B.above B.below
  else MixedOrbitPruning.typeCheck (T.colors B.axis) (T.colors A.axis)
    B.above B.below A.above A.below

def classAnswer (T : Table k m c n) (upper : Bool) (a t : Fin n) (bits : Bits m c n) : Bool :=
  match T.bounds upper t with
  | none => false
  | some b => classTypes T upper a t &&
    (protectedDemands upper (T.label a).axis (T.label t).axis).all (demandAnswer b upper t bits)

def hasComparison (T : Table k m c n) (upper : Bool) (a : Fin n) (targets : List (Fin k))
    (bits : Bits m c n) : Bool :=
  (List.finRange n).any fun t => targets.contains (T.colors (T.label t).axis) &&
    classAnswer T upper a t bits

/-- Check the selected B6/B7 obligations through protected targets. Other
obligations can be dispatched to the free-target and incomparability checks. -/
def clauseAnswer (T : Table k m c n) (a : Fin n) (bits : Bits m c n) : Clause k → Bool
  | .b6 src targets => !(T.colors (T.label a).axis == src) || hasComparison T true a targets bits
  | .b7 src targets => !(T.colors (T.label a).axis == src) || hasComparison T false a targets bits
  | _ => true

def guards (clauses : List (Clause k)) (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (selected : Fin n → Fin clauses.length → Bool) :
    QueryAllocation.Guards s (Slots m c n) where
  root _ _ := true
  node p notes :=
    match L.tag p with
    | none => true
    | some a =>
      !(axes (T.label a).axis).labels.chain p ||
      (List.finRange clauses.length).all fun e => !selected a e ||
        clauseAnswer T a (fun j => (notes j).answer) clauses[e.val]


/-- Semantic readings of the extra bits, stated on the original tree so
that the comparison layer can be placed above other query layers. -/
structure Projection (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (q : Node → Fin s) (V : Node → Fin r → Node) (bits : Node → Bits m c n) : Prop where
  cut : ∀ u i j hi,
    let C := cutCode L axes i j hi
    (bits u (cutIndex n i j hi true) = false ↔
      Included (ProtectedCutQueries.cut C q V u) (ProtectedCutQueries.namedCut C q)) ∧
    (bits u (cutIndex n i j hi false) = false ↔
      Included (ProtectedCutQueries.namedCut C q) (ProtectedCutQueries.cut C q V u))
  precedence : ∀ upper t u,
    bits u (precIndex m c t upper) = true ↔
      ∃ v, ProtectedTargetPlan.mask L T axes t (q v) = true ∧
        (direction upper treeAxisOrder).lt (V u L.precedence) (V v L.precedence)

section QuerySemantics

variable {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
  {q : Node → State s m c n} {V : Values r m c n}

private theorem raw_cut (H : Verified L T axes q V) (u : Node) (i : Fin m) (j : Fin c) (hi : Bool) :
    let C := cutCode L axes i j hi
    let A := ProtectedCutQueries.cut C (baseStates q) (baseValues V) u
    let B := ProtectedCutQueries.namedCut C (baseStates q)
    (answer (q u) (cutIndex n i j hi true) = false ↔ Included A B) ∧
      (answer (q u) (cutIndex n i j hi false) = false ↔ Included B A) := by
  let C := liftCode (cutCode L axes i j hi) (Slots m c n)
  let e := cutIndex n i j hi true
  let d := cutIndex n i j hi false
  have he : queries L T axes e = ProtectedCutQueries.excess C (storage e) := by
    simp only [queries, QueryAllocation.table, e, requests_cut]
    rfl
  have hd : queries L T axes d = ProtectedCutQueries.deficit C (storage d) := by
    simp only [queries, QueryAllocation.table, d, requests_cut]
    rfl
  simpa only [queries, QueryAllocation.table, query_answer_eq, C, cut_liftCode, namedCut_liftCode] using
    ProtectedCutQueries.inclusion_answers C (storage e) (storage d) he hd H.localRun H.exact u

private theorem prec_bit (H : Verified L T axes q V) (upper : Bool) (t : Fin n) (u : Node) :
    answer (q u) (precIndex m c t upper) = true ↔
      ∃ v, ProtectedTargetPlan.mask L T axes t (baseStates q v) = true ∧
      (direction upper treeAxisOrder).lt (baseValues V u L.precedence) (baseValues V v L.precedence) := by
  let j := precIndex m c t upper
  have query := TreeQueryCompiler.query_answer_iff j (H.localRun j).1 (H.localRun j).2 H.exact u
  have comp : queries L T axes j = { storage j with
      scope := .whole
      lower := !upper
      weak := fun _ => false
      value := original (Slots m c n) L.precedence
      threshold := original (Slots m c n) L.precedence
      mask := fun p => ProtectedTargetPlan.mask L T axes t (source p) } := by
    simp only [queries, QueryAllocation.table, j, requests_prec]
    rfl
  have hAns : (queries L T axes j).answer (q u) = answer (q u) j := query_answer_eq _ _ _
  rw [hAns, comp] at query
  simpa only [Scope.contains, true_and, Bool.false_eq_true, ite_false, baseStates, baseValues, direction]
    using query


theorem Verified.project (H : Verified L T axes q V) :
    Projection L T axes (baseStates q) (baseValues V) (fun u => answer (q u)) :=
  ⟨raw_cut H, prec_bit H⟩

end QuerySemantics

section Semantics

variable {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
  {q : Node → Fin s} {V : Node → Fin r → Node} {bits : Node → Bits m c n}
  {I : Interpretation axes q} {F : Family k axes q}

theorem cut_bits (H : Projection L T axes q V bits) (W : View L T axes q V F)
    (i : Fin m) (a : Point axes q i) (j : Fin m) (name : Fin c) (hi : Bool) :
    let A := if hi then (F.profile i a).hi j else (F.profile i a).lo j
    let B := I.namedCut j name
    (bits a.val (cutIndex n j name hi true) = false ↔ Included A.val B.val) ∧
    (bits a.val (cutIndex n j name hi false) = false ↔ Included B.val A.val) := by
  let C := cutCode L axes j name hi
  have hb := H.cut a.val j name hi
  have named (u : Point axes q j) : (I.namedCut j name).val u ↔ C.named (q u.val) = true := by
    change NamedCutPlan.inside (axes j).labels q name u.val ↔ _
    simp only [NamedCutPlan.inside, NamedCutPlan.insideB, Bool.and_eq_true, u.property, true_and, C, cutCode]
  have outside : Included (ProtectedCutQueries.cut C q V a.val) (ProtectedCutQueries.namedCut C q) ↔
      Included (if hi then (F.profile i a).hi j else (F.profile i a).lo j).val (I.namedCut j name).val := by
    constructor
    · intro inc u hu
      exact (named u).mpr (inc ⟨u.property, (W.cut i a j hi u).mp hu⟩).2
    · intro inc u hu
      let p : Point axes q j := ⟨u, hu.1⟩
      exact ⟨hu.1, (named p).mp (inc (x := p) ((W.cut i a j hi p).mpr hu.2))⟩
  have inside : Included (ProtectedCutQueries.namedCut C q) (ProtectedCutQueries.cut C q V a.val) ↔
      Included (I.namedCut j name).val (if hi then (F.profile i a).hi j else (F.profile i a).lo j).val := by
    constructor
    · intro inc u hu
      exact (W.cut i a j hi u).mpr (inc ⟨u.property, (named u).mp hu⟩).2
    · intro inc u hu
      let p : Point axes q j := ⟨u, hu.1⟩
      exact ⟨hu.1, (W.cut i a j hi p).mp (inc (x := p) ((named p).mpr hu.2))⟩
  exact ⟨hb.1.trans outside, hb.2.trans inside⟩

private theorem false_iff_not {a : Bool} {P : Prop} (h : a = false ↔ P) :
    a = true ↔ ¬ P := by cases a <;> simp_all

private theorem compatible_iff {X : Type} (O : AxisOrder X) (x y : X)
    (out inside hit : Bool) (hx : out = false ↔ O.le x y) (hy : inside = false ↔ O.le y x) :
    (!out && (inside || hit)) = true ↔ FreeOrbitBounds.admits O true x ⟨y, hit⟩ := by
  have neg (a : Bool) : (!a) = true ↔ a = false := by cases a <;> decide
  simp only [Bool.and_eq_true, Bool.or_eq_true, neg, hx, false_iff_not hy,
    FreeOrbitBounds.admits, true_and]
  constructor
  · rintro ⟨le, hn | hhit⟩
    · rcases le with eq | lt
      · exact (hn (Or.inl eq.symm)).elim
      · exact Or.inl lt
    · exact le.elim (fun e => Or.inr ⟨e, hhit⟩) Or.inl
  · rintro (lt | ⟨eq, hhit⟩)
    · exact ⟨Or.inr lt, Or.inl (fun le => O.irrefl x (O.lt_of_lt_le lt le))⟩
    · exact ⟨Or.inl eq, Or.inr hhit⟩

private theorem admitsCut_iff {X : Type} (O : AxisOrder X) (x y : X)
    (upper hit excess deficit : Bool) (hx : excess = false ↔ O.le x y) (hy : deficit = false ↔ O.le y x) :
    admitsCut upper hit excess deficit = true ↔
      FreeOrbitBounds.admits (direction upper O) true x ⟨y, hit⟩ := by
  have rev := direction_le (O := O) false x y
  have rev' := direction_le (O := O) false y x
  cases upper
  · exact compatible_iff (direction false O) x y deficit excess hit (hy.trans rev.symm) (hx.trans rev'.symm)
  · exact compatible_iff O x y excess deficit hit hx hy

private theorem cutDemand_iff (H : Projection L T axes q V bits) (W : View L T axes (q) (V) F)
    (pc : Fin c → Node) (i : Fin m) (a : Point axes (q) i)
    (t : Fin n) (upper : Bool) (b : Bounds m c) (j : Fin m) (hi targetHi : Bool) :
    demandAnswer b upper t (bits a.val) (.cuts j hi targetHi) = true ↔
      (Demand.cuts j hi targetHi).attainable I pc upper (F.profile i a) b := by
  let B := if targetHi then b.hi j else b.lo j
  let x := if hi then (F.profile i a).hi j else (F.profile i a).lo j
  let y := I.namedCut j B.bound
  obtain ⟨ex, df⟩ := cut_bits (I := I) H W i a j B.bound hi
  exact admitsCut_iff (cutOrder (axes j).labels (q)) x y upper B.attained _ _
    (ex.trans cutOrder_le_iff.symm) (df.trans cutOrder_le_iff.symm)

private theorem precDemand_iff (H : Projection L T axes q V bits) (W : View L T axes (q) (V) F)
    {pc : Fin c → Node} (C : Certified I pc T F) (tag : C.tag = W.tag)
    (i : Fin m) (a : Point axes (q) i)
    (t : Fin n) (upper : Bool) (b : Bounds m c) (hb : T.bounds upper t = some b) :
    demandAnswer b upper t (bits a.val) .precedence = true ↔
      Demand.precedence.attainable I pc upper (F.profile i a) b := by
  have ex := (C.exact upper t b hb).precedence
  have attainment := ex.admits_iff false (F.profile i a).prec
  change _ ↔ FreeOrbitBounds.admits (direction upper treeAxisOrder) false (F.profile i a).prec
    ⟨pc b.precedence.bound, b.precedence.attained⟩
  rw [attainment]
  unfold demandAnswer
  rw [H.precedence upper t a.val, W.precedence i a]
  simp only [Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨v, hm, lt⟩
    obtain ⟨p, hp, rfl⟩ := (W.mask_iff t v).mp hm
    rw [W.precedence] at lt
    exact ⟨_, ⟨p, tag.symm ▸ hp, rfl⟩, lt⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, lt⟩
    exact ⟨p.val, (W.mask_iff t p.val).mpr ⟨p, tag ▸ hp, rfl⟩, by rwa [W.precedence]⟩

theorem classAnswer_iff (H : Projection L T axes q V bits) (W : View L T axes (q) (V) F)
    {pc : Fin c → Node} (C : Certified I pc T F) (tag : C.tag = W.tag)
    (i : Fin m) (a : Point axes (q) i) (t : Fin n) (upper : Bool) :
    classAnswer T upper (W.tag i a) t (bits a.val) = true ↔
      protectedClassAdmits (I := I) pc T upper i (F.profile i a) t := by
  have type : classTypes T upper (W.tag i a) t = classTypeTest T upper (F.profile i a) t := by
    simp only [classTypes, classTypeTest]
    rw [W.axis i a, F.color_eq i a, ← W.colors, W.above i a, W.below i a]
  unfold classAnswer protectedClassAdmits
  cases hb : T.bounds upper t with
  | none => simp
  | some b =>
    have demand (d : Demand m) :
        demandAnswer b upper t (bits a.val) d = true ↔
          d.attainable I pc upper (F.profile i a) b := by
      cases d with
      | precedence => exact precDemand_iff H W C tag i a t upper b hb
      | cuts j hi th => exact cutDemand_iff H W pc i a t upper b j hi th
    simp only [Bool.and_eq_true, List.all_eq_true, W.axis i a, type, demand]

theorem hasComparison_iff (H : Projection L T axes q V bits)
    (W : View L T axes (q) (V) F)
    {pc : Fin c → Node} (C : Certified I pc T F) (tag : C.tag = W.tag)
    (i : Fin m) (a : Point axes (q) i) (upper : Bool) (targets : List (Fin k)) :
    hasComparison T upper (W.tag i a) targets (bits a.val) = true ↔
      ∃ t, T.colors (T.label t).axis ∈ targets ∧
        protectedClassAdmits (I := I) pc T upper i (F.profile i a) t := by
  simp only [hasComparison, List.any_eq_true, Bool.and_eq_true, List.mem_finRange, true_and,
    List.contains_iff_mem, classAnswer_iff H W C tag]


/-- The comparison cases of a protected source's witness obligation. -/
def ClauseHolds {axes : Fin m → Axis s r c} {q : Node → Fin s} (F : Family k axes q)
    (forced : Fin k → Fin k → Prop) (i : Fin m) (a : Point axes q i) : Clause k → Prop
  | .b6 src targets => (F.profile i a).color = src →
    ∃ (j : Fin m) (b : Point axes q j), (F.profile j b).color ∈ targets ∧
      (F.data forced).Q (.inr ⟨i, a⟩) (.inr ⟨j, b⟩)
  | .b7 src targets => (F.profile i a).color = src →
    ∃ (j : Fin m) (b : Point axes q j), (F.profile j b).color ∈ targets ∧
      (F.data forced).Q (.inr ⟨j, b⟩) (.inr ⟨i, a⟩)
  | _ => True

private theorem hasTarget_iff (H : Projection L T axes q V bits) (W : View L T axes q V F)
    {pc : Fin c → Node} (C : Certified I pc T F) (tag : C.tag = W.tag)
    (forced : Fin k → Fin k → Prop) (i : Fin m) (a : Point axes q i) (upper : Bool)
    (targets : List (Fin k)) :
    hasComparison T upper (W.tag i a) targets (bits a.val) = true ↔
      ∃ (j : Fin m) (b : Point axes q j), (F.profile j b).color ∈ targets ∧
        if upper then (F.data forced).Q (.inr ⟨i, a⟩) (.inr ⟨j, b⟩)
        else (F.data forced).Q (.inr ⟨j, b⟩) (.inr ⟨i, a⟩) := by
  rw [hasComparison_iff H W C tag]
  simp only [protectedClassComparison_iff C forced upper i a]
  constructor
  · rintro ⟨t, hc, b, _, h⟩
    exact ⟨_, b, by rwa [F.color_eq, ← C.colors], h⟩
  · have witness (j : Fin m) (b : Point axes q j) (t : Fin n) (ht : C.tag j b = t)
        (hc : (F.profile j b).color ∈ targets)
        (h : if upper then (F.data forced).Q (.inr ⟨i, a⟩) (.inr ⟨j, b⟩)
          else (F.data forced).Q (.inr ⟨j, b⟩) (.inr ⟨i, a⟩)) :
        ∃ t, T.colors (T.label t).axis ∈ targets ∧
          ∃ p : Point axes q (T.label t).axis, C.tag (T.label t).axis p = t ∧
            if upper then (F.data forced).Q (.inr ⟨i, a⟩) (.inr ⟨(T.label t).axis, p⟩)
            else (F.data forced).Q (.inr ⟨(T.label t).axis, p⟩) (.inr ⟨i, a⟩) := by
      have haxis := C.axis j b
      rw [ht] at haxis
      subst j
      exact ⟨t, by rwa [C.colors, ← F.color_eq (T.label t).axis b], b, ht, h⟩
    rintro ⟨j, b, hc, h⟩
    exact witness j b _ rfl hc h

theorem clauseAnswer_iff (H : Projection L T axes q V bits) (W : View L T axes q V F)
    {pc : Fin c → Node} (C : Certified I pc T F) (tag : C.tag = W.tag)
    (forced : Fin k → Fin k → Prop) (i : Fin m) (a : Point axes q i) (cl : Clause k) :
    clauseAnswer T (W.tag i a) (bits a.val) cl = true ↔ ClauseHolds F forced i a cl := by
  have color : T.colors (T.label (W.tag i a)).axis = (F.profile i a).color := by
    rw [W.axis, F.color_eq, W.colors]
  cases cl <;>
    simp only [clauseAnswer, ClauseHolds, ProtectedPrecedence.guard_iff, beq_iff_eq, color,
      hasTarget_iff H W C tag forced, Bool.false_eq_true, ite_false, ite_true]

theorem guards_iff (H : Projection L T axes q V bits) (W : View L T axes q V F) {pc : Fin c → Node}
    (C : Certified I pc T F) (tag : C.tag = W.tag)
    (forced : Fin k → Fin k → Prop) (clauses : List (Clause k))
    (selected : Fin n → Fin clauses.length → Bool) (notes : Node → Fin (Slots m c n) → Annotation)
    (link : ∀ u j, (notes u j).answer = bits u j) :
    (∀ u, (guards clauses L T axes selected).node (q u) (notes u) = true) ↔
      ∀ i (a : Point axes q i) (e : Fin clauses.length), selected (W.tag i a) e = true →
        ClauseHolds F forced i a clauses[e.val] := by
  have flags (u : Node) : (fun j => (notes u j).answer) = bits u := funext (link u)
  constructor
  · intro h i a e hs
    have hnode := h a.val
    simp only [guards, W.tagged, W.axis, a.property, Bool.not_true, Bool.false_or, List.all_eq_true,
      List.mem_finRange, true_implies, ProtectedPrecedence.guard_iff, flags] at hnode
    exact (clauseAnswer_iff H W C tag forced i a _).mp (hnode e hs)
  · intro h u
    cases ht : L.tag (q u) with
    | none => simp [guards, ht]
    | some a =>
      simp only [guards, ht, ProtectedPrecedence.guard_iff, List.all_eq_true, List.mem_finRange, true_implies,
        flags]
      intro hc e hs
      obtain ⟨p, hp, rfl⟩ := (W.mask_iff a u).mp
        (by simp only [ProtectedTargetPlan.mask, Bool.and_eq_true, beq_iff_eq, ht, hc, and_self])
      have hsel : selected (W.tag (T.label a).axis p) e = true := by simpa only [hp] using hs
      have hanswer := (clauseAnswer_iff H W C tag forced (T.label a).axis p _).mpr (h _ p e hsel)
      simpa only [hp] using hanswer

end Semantics

end FO2PO.ProtectedComparisonPlan
