import FO2PO.ProtectedTargetExtrema

/-! Generate the finite queries that certify the bounds of protected classes. -/
namespace FO2PO.ProtectedTargetPlan

open ModelPrep TreeQueries TreeRegisters TreeQueryCompiler QueryAllocation
open MixedFreeOrbits MixedProtectedWitnesses ProtectedCutPlan
open MixedProtectedBounds (direction)
open FreeOrbitBounds (ExactBound)

variable {s r m c k n : Nat}

/-- Coordinates of the stored protected profiles on the base tree. -/
structure Layout (s r m c n : Nat) where
  tag : Fin s → Option (Fin n)
  precedence : Fin r
  name : Fin c → Fin r
  boundary : Fin m → Bool → Fin r
  closed : Fin m → Bool → Fin s → Bool

/-- A query selects the tag on its own marked chain. -/
def mask (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (t : Fin n) (p : Fin s) : Bool :=
  (L.tag p == some t) && (axes (T.label t).axis).labels.chain p


/-- Each marked node must have a tag belonging to its marked chain. -/
def tagsAgree (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (p : Fin s) : Bool :=
  (List.finRange m).all fun i =>
    !(axes i).labels.chain p || (L.tag p).any (fun t => (T.label t).axis == i)

theorem tagsAgree_iff (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (p : Fin s) :
    tagsAgree L T axes p = true ↔
      ∀ i, (axes i).labels.chain p = true → ∃ t, L.tag p = some t ∧ (T.label t).axis = i := by
  simp only [tagsAgree, List.all_eq_true, List.mem_finRange, true_implies]
  apply forall_congr'
  intro i
  cases (axes i).labels.chain p <;> cases L.tag p <;> simp


/-- Select the original register, open/closed bit and named cut for one bound. -/
def cutCheck (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (upper : Bool) (t : Fin n) (b : Bounds m c) (j : Fin m) (hi : Bool) :
    Constraint s r m c :=
  let e := if hi then b.hi j else b.lo j
  ⟨j, e.bound, L.boundary j hi, L.closed j hi, mask L T axes t, .extremum upper e.attained⟩

/-- Only occupied classes contribute cut constraints. The same mask is used
for every coordinate and for the precedence checks. -/
def cutChecks (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :
    List (Constraint s r m c) :=
  [false, true].flatMap fun upper => (List.finRange n).flatMap fun t =>
    match T.bounds upper t with
    | none => []
    | some b => (List.finRange m).flatMap fun j =>
      [cutCheck L T axes upper t b j false, cutCheck L T axes upper t b j true]

theorem cutChecks_length_le (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :
    (cutChecks L T axes).length ≤ 2 * (n * (m * 2)) := by
  apply FreeOrbitEnumeration.flatMap_length_le ([false, true] : List Bool) _ (n * (m * 2))
  intro upper _
  have h := FreeOrbitEnumeration.flatMap_length_le (List.finRange n)
    (fun t => match T.bounds upper t with
      | none => []
      | some b => (List.finRange m).flatMap fun j =>
        [cutCheck L T axes upper t b j false, cutCheck L T axes upper t b j true]) (m * 2) (by
          intro t _
          split
          · simp
          · simp [List.length_flatMap, List.map_const', List.sum_replicate_nat])
  simpa only [List.length_finRange] using h

theorem cutCheck_mem (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (upper : Bool) (t : Fin n) (b : Bounds m c) (j : Fin m) (hi : Bool)
    (h : T.bounds upper t = some b) :
    cutCheck L T axes upper t b j hi ∈ cutChecks L T axes := by
  apply List.mem_flatMap.mpr
  refine ⟨upper, by cases upper <;> simp, List.mem_flatMap.mpr ⟨t, List.mem_finRange _, ?_⟩⟩
  rw [h]
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, by cases hi <;> simp⟩

abbrev Slots (n : Nat) := n * 3
abbrev State (s n : Nat) := Fin (States s (Slots n))
abbrev Values (r n : Nat) := Node → Fin (Registers r (Slots n)) → Node

/-- Each class has presence, lower precedence and upper precedence slots. -/
def index (t : Fin n) (j : Fin 3) : Fin (Slots n) :=
  ⟨3 * t.val + j.val, by
    change 3 * t.val + j.val < n * 3
    have := t.isLt
    have := j.isLt
    omega⟩

def boundSlot (upper : Bool) : Fin 3 := if upper then 2 else 1

def requestFor (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (t : Fin n) (j : Fin 3) : Request s r (Slots n) :=
  if j = 0 then ⟨.whole, false, fun _ _ => true, none, fun p _ => mask L T axes t p⟩
  else
    let upper := j == 2
    match T.bounds upper t with
    | none => ⟨.whole, false, fun _ _ => true, none, fun _ _ => false⟩
    | some _ => ⟨.whole, !upper, fun _ _ => false, some (L.precedence, L.precedence),
        fun p _ => mask L T axes t p⟩

def requests (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (i : Fin (Slots n)) : Request s r (Slots n) :=
  requestFor L T axes
    ⟨i.val / 3, by have hi := i.isLt; change i.val < n * 3 at hi; omega⟩
    ⟨i.val % 3, by omega⟩

@[simp] theorem requests_index (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (t : Fin n) (j : Fin 3) :
    requests L T axes (index t j) = requestFor L T axes t j := by
  have hj := j.isLt
  have ht : (⟨(index t j).val / 3, by
      have hi := (index t j).isLt; change (index t j).val < n * 3 at hi; omega⟩ : Fin n) = t :=
    Fin.ext (by simp only [index]; omega)
  have hs : (⟨(index t j).val % 3, by omega⟩ : Fin 3) = j :=
    Fin.ext (by simp only [index]; omega)
  unfold requests
  rw [ht, hs]

theorem requests_readEarlier (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (i : Fin (Slots n)) :
    ReadsEarlier (requests L T axes i) i := by
  unfold requests requestFor
  split
  · exact fun _ _ _ _ => ⟨rfl, rfl⟩
  · dsimp only
    split <;> exact fun _ _ _ _ => ⟨rfl, rfl⟩

def queries (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  QueryAllocation.table (requests L T axes)

private theorem presence_query (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (t : Fin n) :
    queries L T axes (index t 0) =
      existence .whole (fun p => mask L T axes t (source p)) (storage (index t 0)) := by
  simp only [queries, QueryAllocation.table, requests_index]
  exact query_presence _ _ rfl

private theorem bound_query (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (upper : Bool) (t : Fin n) (b : Bounds m c)
    (h : T.bounds upper t = some b) :
    queries L T axes (index t (boundSlot upper)) =
      { storage (index t (boundSlot upper)) with
        scope := .whole
        lower := !upper
        weak := fun _ => false
        value := original (Slots n) L.precedence
        threshold := original (Slots n) L.precedence
        mask := fun p => mask L T axes t (source p) } := by
  simp only [queries, QueryAllocation.table, requests_index]
  cases upper <;> simp [query, requestFor, boundSlot, h]

private def present (T : Table k m c n) (p : State s n) : Bool :=
  (List.finRange n).all fun t =>
    let bit := answer p (index t 0)
    (bit == (T.bounds false t).isSome) && (bit == (T.bounds true t).isSome)

/-- The root also compares the actual ranks of each named precedence
register and the report from its whole-tree summary. -/
def root (L : Layout s r m c n) (T : Table k m c n)
    (p : State s n) (o : Fin ((Registers r (Slots n)) ^ (Registers r (Slots n)))) : Bool :=
  let rank := rankOfCode (Registers r (Slots n)) o
  let name := fun j => rank (original (Slots n) (L.name j))
  let sorted := (List.finRange c).all fun i => (List.finRange c).all fun j =>
    !decide (i.val < j.val) || decide ((name i).val < (name j).val)
  let bounds := [false, true].all fun upper => (List.finRange n).all fun t =>
    match T.bounds upper t with
    | none => true
    | some b =>
      let i := index t (boundSlot upper)
      ((annotation p i).resultHit == b.precedence.attained) &&
        (rank (register r i 6) == name b.precedence.bound)
  present T p && (sorted && bounds)

def named (L : Layout s r m c n) (V : Values r n) (j : Fin c) : Node :=
  baseValues V [] (L.name j)

private theorem root_sorted (L : Layout s r m c n) (T : Table k m c n)
    (p : State s n) (V : Values r n) (h : root L T p (orderType _ (V [])) = true) :
    PrecedenceSlots.Sorted (named L V) := by
  simp only [root, Bool.and_eq_true] at h
  have hs := h.2.1
  intro i j hij
  have hi := List.all_eq_true.mp hs i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  simpa only [hij, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq,
    rankOfCode_orderType_lt_iff, named, baseValues] using hj

private theorem root_bound (L : Layout s r m c n) (T : Table k m c n)
    {p : State s n} {V : Values r n} (h : root L T p (orderType _ (V [])) = true)
    (upper : Bool) (t : Fin n) (b : Bounds m c) (hb : T.bounds upper t = some b) :
    V [] (register r (index t (boundSlot upper)) 6) = named L V b.precedence.bound ∧
      (annotation p (index t (boundSlot upper))).resultHit = b.precedence.attained := by
  simp only [root, Bool.and_eq_true] at h
  have hs := h.2.2
  have hu := List.all_eq_true.mp hs upper (by cases upper <;> simp)
  have ht := List.all_eq_true.mp hu t (List.mem_finRange t)
  simp only [hb, Bool.and_eq_true, beq_iff_eq, rankOfCode_orderType_eq_iff] at ht
  exact ⟨ht.2, ht.1⟩

private theorem root_presence (L : Layout s r m c n) (T : Table k m c n)
    {p : State s n} {V : Values r n} (h : root L T p (orderType _ (V [])) = true)
    (upper : Bool) (t : Fin n) :
    answer p (index t 0) = (T.bounds upper t).isSome := by
  simp only [root, Bool.and_eq_true] at h
  have hs := List.all_eq_true.mp h.1 t (List.mem_finRange t)
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  cases upper
  · exact hs.1
  · exact hs.2

def code (L : Layout s r m c n) (q : Node → Fin s) (V : Node → Fin r → Node)
    (j : Fin m) (hi : Bool) (u : Node) : CutEncoding.Code :=
  ⟨V u (L.boundary j hi), L.closed j hi (q u)⟩


/-- Anchor cuts and cut ordering are local to a single marked node. -/
def localProfileGuard (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (p : Fin s) (o : Fin (r ^ r)) : Bool :=
  let rank := rankOfCode r o
  (List.finRange m).all fun i =>
    if (axes i).labels.chain p then
      ([false, true].all fun hi =>
        (rank (L.boundary i hi) == rank (axes i).rank) && (L.closed i hi p == hi)) &&
      ((List.finRange m).all fun j =>
        CutEncoding.leRanks (rank (L.boundary j false)).val (rank (L.boundary j true)).val
          (L.closed j false p) (L.closed j true p))
    else true

theorem localProfileGuard_iff (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (p : Fin s) (v : Fin r → Node) :
    localProfileGuard L axes p (orderType r v) = true ↔
      ∀ i, (axes i).labels.chain p = true →
        (∀ hi, (⟨v (L.boundary i hi), L.closed i hi p⟩ : CutEncoding.Code) =
          ⟨v (axes i).rank, hi⟩) ∧
        ∀ j, CutEncoding.Code.LE ⟨v (L.boundary j false), L.closed j false p⟩
          ⟨v (L.boundary j true), L.closed j true p⟩ := by
  simp only [localProfileGuard, List.all_eq_true, List.mem_finRange, true_implies]
  apply forall_congr'
  intro i
  cases h : (axes i).labels.chain p
  · simp
  · simp only [ite_true, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      CutEncoding.leRanks_orderType_iff]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro H hi
      have hh := H hi (by cases hi <;> simp)
      simpa only [Bool.and_eq_true, beq_iff_eq, rankOfCode_orderType_eq_iff, CutEncoding.Code.mk.injEq] using hh
    · intro H hi _
      simpa only [Bool.and_eq_true, beq_iff_eq, rankOfCode_orderType_eq_iff, CutEncoding.Code.mk.injEq] using H hi

structure LocalProfileChecks (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (q : Node → Fin s) (V : Node → Fin r → Node) : Prop where
  anchor : ∀ i (a : Point axes q i) hi,
    code L q V i hi a.val = ⟨V a.val (axes i).rank, hi⟩
  ordered : ∀ i (a : Point axes q i) j,
    (code L q V j false a.val).LE (code L q V j true a.val)

private theorem localProfiles_iff (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (q : Node → Fin s) (V : Node → Fin r → Node) :
    (∀ u, localProfileGuard L axes (q u) (orderType r (V u)) = true) ↔
      LocalProfileChecks L axes q V := by
  simp only [localProfileGuard_iff]
  exact ⟨fun H => ⟨fun i a => (H a.val i a.property).1, fun i a => (H a.val i a.property).2⟩,
    fun H u i hi => ⟨H.anchor i ⟨u, hi⟩, H.ordered i ⟨u, hi⟩⟩⟩

private def withLocalProfiles (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) : GenTreeRegAuto s r d :=
  { A with trans := fun p l h o =>
      A.trans p l h o && localProfileGuard L axes p (restrictBlock r 0 o) }

private theorem withLocalProfiles_valid (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) (q : Node → Fin s) (V : Node → Fin r → Node) :
    (withLocalProfiles L axes A).ValidRun q V ↔
      A.ValidRun q V ∧ LocalProfileChecks L axes q V := by
  have h (u : Node) :
      restrictBlock r 0 (orderType (3 * r) (combine3 (V u) (V (u ++ [false])) (V (u ++ [true])))) =
        orderType r (V u) := (restrictBlock_orderType_combine3 ..).1
  rw [← localProfiles_iff]
  simp only [withLocalProfiles, GenTreeRegAuto.ValidRun, Bool.and_eq_true, h, forall_and, and_assoc]


/-- A verified precedence run of the generated plan. -/
structure Verified (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (q : Node → State s n) (V : Values r n) : Prop where
  root : root L T (q []) (orderType _ (V [])) = true
  tagged : ∀ u, tagsAgree L T axes (baseStates q u) = true
  profiles : LocalProfileChecks L axes (baseStates q) (baseValues V)
  extrema : TreeExtrema.Exact (TreeQueryCompiler.layout (queries L T axes)) V
  localRun : ∀ i, LocalRun (queries L T axes i) q V ∧ Breaks (queries L T axes i) q

/-- Exact occupancy and precedence statistics imply the finite root test. -/
theorem verified_of_semantics {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
    {q : Node → State s n} {V : Values r n}
    (tagged : ∀ u, tagsAgree L T axes (baseStates q u) = true)
    (profiles : LocalProfileChecks L axes (baseStates q) (baseValues V))
    (extrema : TreeExtrema.Exact (TreeQueryCompiler.layout (queries L T axes)) V)
    (localRun : ∀ i, LocalRun (queries L T axes i) q V ∧ Breaks (queries L T axes i) q)
    (sorted : PrecedenceSlots.Sorted (named L V))
    (occupied : ∀ upper t, (T.bounds upper t).isSome = true ↔
      ∃ u, mask L T axes t (baseStates q u) = true)
    (bounds : ∀ upper t b, T.bounds upper t = some b →
      ExactBound (direction upper treeAxisOrder)
        (image (fun u => mask L T axes t (baseStates q u) = true)
          (fun u => baseValues V u L.precedence))
        ⟨named L V b.precedence.bound, b.precedence.attained⟩) :
    Verified L T axes q V := by
  have presence (t : Fin n) (upper : Bool) : answer (q []) (index t 0) = (T.bounds upper t).isSome := by
    apply Bool.eq_iff_iff.mpr
    have h := existence_answer_iff .whole (fun p => mask L T axes t (source p))
      (storage (index t 0)) (index t 0) (presence_query L T axes t)
      (localRun _).1 (localRun _).2 extrema []
    rw [queries, QueryAllocation.table, query_answer_eq] at h
    simpa only [Scope.contains, and_true, baseStates, occupied upper t] using h
  have reported (upper : Bool) (t : Fin n) (b : Bounds m c) (h : T.bounds upper t = some b) :
      V [] (register r (index t (boundSlot upper)) 6) = named L V b.precedence.bound ∧
        (annotation (q []) (index t (boundSlot upper))).resultHit = b.precedence.attained := by
    let i := index t (boundSlot upper)
    have hq := bound_query L T axes upper t b h
    have somePoint := (occupied upper t).mp (by simp [h])
    have actual := ProtectedTargetExtrema.precedenceFromQuery
      (P := fun u => mask L T axes t (baseStates q u) = true) (fun u => baseValues V u L.precedence)
      (qs := queries L T axes) i (localRun i).1 (localRun i).2 extrema
      (by rw [hq]) upper (by rw [hq]) (by simpa only [i, hq, baseStates] using somePoint)
      (by intro x; rw [hq]; rfl)
    have expected := bounds upper t b h
    have eq := (direction upper treeAxisOrder).le_antisymm (actual.least _ expected.bounds)
      (expected.least _ actual.bounds)
    have hit := Bool.eq_iff_iff.mpr (actual.attained.trans (eq ▸ expected.attained.symm))
    simpa only [i, hq, storage] using And.intro eq hit
  refine ⟨?_, tagged, profiles, extrema, localRun⟩
  simp only [root, present, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  refine ⟨fun t => ⟨presence t false, presence t true⟩, ?_, ?_⟩
  · intro i j
    by_cases h : i.val < j.val
    · have lt := sorted i j h
      simpa only [h, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq,
        rankOfCode_orderType_lt_iff, named, baseValues] using lt
    · simp [h]
  · intro upper _ t
    cases h : T.bounds upper t with
    | none => trivial
    | some b =>
      have ho := reported upper t b h
      simpa only [Bool.and_eq_true, beq_iff_eq, rankOfCode_orderType_eq_iff, named, baseValues] using ho.symm


/-- Read the actual class of a protected point from its verified base label. -/
def Verified.tag {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
    {q : Node → State s n} {V : Values r n} (H : Verified L T axes q V)
    (i : Fin m) (p : Point axes (baseStates q) i) : Fin n :=
  (L.tag (baseStates q p.val)).get (by
    obtain ⟨t, ht, _⟩ := (tagsAgree_iff L T axes _).mp (H.tagged p.val) i p.property
    simp [ht])

theorem Verified.tag_eq {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
    {q : Node → State s n} {V : Values r n} (H : Verified L T axes q V)
    (i : Fin m) (p : Point axes (baseStates q) i) :
    L.tag (baseStates q p.val) = some (H.tag i p) :=
  (Option.some_get _).symm

theorem Verified.tag_axis {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
    {q : Node → State s n} {V : Values r n} (H : Verified L T axes q V)
    (i : Fin m) (p : Point axes (baseStates q) i) :
    (T.label (H.tag i p)).axis = i := by
  obtain ⟨t, ht, hi⟩ := (tagsAgree_iff L T axes _).mp (H.tagged p.val) i p.property
  have eq := Option.some.inj ((H.tag_eq i p).symm.trans ht)
  simpa only [eq] using hi


theorem Verified.occupied {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
    {q : Node → State s n} {V : Values r n} (H : Verified L T axes q V)
    (upper : Bool) (t : Fin n) :
    (T.bounds upper t).isSome = true ↔ ∃ u, mask L T axes t (baseStates q u) = true := by
  have h := existence_answer_iff .whole (fun p => mask L T axes t (source p))
    (storage (index t 0)) (index t 0) (presence_query L T axes t)
    (H.localRun _).1 (H.localRun _).2 H.extrema []
  rw [queries, QueryAllocation.table, query_answer_eq, root_presence L T H.root upper t] at h
  simpa only [Scope.contains, and_true, baseStates] using h

theorem Verified.sorted {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
    {q : Node → State s n} {V : Values r n} (H : Verified L T axes q V) :
    PrecedenceSlots.Sorted (named L V) := root_sorted L T _ _ H.root

theorem Verified.precedence {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
    {q : Node → State s n} {V : Values r n} (H : Verified L T axes q V)
    (upper : Bool) (t : Fin n) (b : Bounds m c) (h : T.bounds upper t = some b) :
    ExactBound (direction upper treeAxisOrder)
      (image (fun u => mask L T axes t (baseStates q u) = true)
        (fun u => baseValues V u L.precedence))
      ⟨named L V b.precedence.bound, b.precedence.attained⟩ := by
  let i := index t (boundSlot upper)
  have hQuery := bound_query L T axes upper t b h
  have he := (H.occupied upper t).mp (by simp [h])
  have known := ProtectedTargetExtrema.precedenceFromQuery
    (P := fun u => mask L T axes t (baseStates q u) = true) (fun u => baseValues V u L.precedence)
    (qs := queries L T axes) i (H.localRun i).1 (H.localRun i).2 H.extrema
    (by rw [hQuery]) upper (by rw [hQuery]) (by simpa only [i, hQuery, baseStates] using he)
    (by intro x; rw [hQuery]; rfl)
  obtain ⟨hn, hh⟩ := root_bound L T H.root upper t b h
  simpa only [i, hQuery, storage, hn, hh] using known

private def lift (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d) :
    GenTreeRegAuto (States s (Slots n)) (Registers r (Slots n)) d :=
  let base := QueryAllocation.lift (withLocalProfiles L axes A) ⟨fun _ _ => true, fun p _ => tagsAgree L T axes p⟩
  { base with init := fun p v => base.init p v && root L T p v }


/-- Emptiness test for the precedence part of a proposed table. -/
def isNonempty (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) : Bool :=
  TreeQueryCompiler.isNonempty (lift L T axes A) (queries L T axes)

private theorem lift_valid_iff (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d) (q : Node → State s n) (V : Values r n) :
    (lift L T axes A).ValidRun q V ↔
      A.ValidRun (baseStates q) (baseValues V) ∧
      root L T (q []) (orderType _ (V [])) = true ∧
      (∀ u, tagsAgree L T axes (baseStates q u) = true) ∧
      LocalProfileChecks L axes (baseStates q) (baseValues V) := by
  let base := QueryAllocation.lift (withLocalProfiles L axes A) (k := Slots n) ⟨fun _ _ => true, fun p _ => tagsAgree L T axes p⟩
  have hb : base.ValidRun q V ↔
      (A.ValidRun (baseStates q) (baseValues V) ∧ LocalProfileChecks L axes (baseStates q) (baseValues V)) ∧
      ∀ u, tagsAgree L T axes (baseStates q u) = true := by
    simpa only [true_and, baseStates, withLocalProfiles_valid] using
      QueryAllocation.lift_validRun_iff (withLocalProfiles L axes A) (k := Slots n) ⟨fun _ _ => true, fun p _ => tagsAgree L T axes p⟩ q V
  have raw : (lift L T axes A).ValidRun q V ↔
      base.ValidRun q V ∧ root L T (q []) (orderType _ (V [])) = true := by
    change ((base.init _ _ && root L T _ _) = true ∧ _) ↔ (_ ∧ _) ∧ _
    simp only [Bool.and_eq_true]
    exact ⟨fun ⟨⟨hi, hr⟩, h⟩ => ⟨⟨hi, h⟩, hr⟩, fun ⟨⟨hi, h⟩, hr⟩ => ⟨⟨hi, hr⟩, h⟩⟩
  rw [raw, hb]
  exact ⟨fun ⟨⟨⟨h, hp⟩, ht⟩, hr⟩ => ⟨h, hr, ht, hp⟩, fun ⟨h, hr, ht, hp⟩ => ⟨⟨⟨h, hp⟩, ht⟩, hr⟩⟩

/-- The local and Büchi checks before enforcing exactness of extrema.
An outer query plan can share the same exactness test. -/
def compile (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (A : GenTreeRegAuto s r d) :
    GenTreeRegAuto (States s (Slots n)) (Registers r (Slots n)) (d + Slots n) :=
  TreeQueryCompiler.compile (lift L T axes A) (queries L T axes)

theorem compile_validRun_iff (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (q : Node → State s n) (V : Values r n) :
    (compile L T axes A).ValidRun q V ↔
      A.ValidRun (baseStates q) (baseValues V) ∧
      root L T (q []) (orderType _ (V [])) = true ∧
      (∀ u, tagsAgree L T axes (baseStates q u) = true) ∧
      LocalProfileChecks L axes (baseStates q) (baseValues V) ∧
      ∀ i, LocalRun (queries L T axes i) q V := by
  simp only [compile, TreeQueryCompiler.compile_validRun_iff, lift_valid_iff, and_assoc]

theorem compile_buchi_iff (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d)
    (q : Node → State s n) (V : Values r n) :
    (compile L T axes A).GenBuchiAccepts q V ↔
      A.GenBuchiAccepts (baseStates q) (baseValues V) ∧ ∀ i, Breaks (queries L T axes i) q := by
  rw [compile, TreeQueryCompiler.compile_buchi_iff]
  exact and_congr (QueryAllocation.lift_buchi_iff (withLocalProfiles L axes A) ⟨fun _ _ => true, fun p _ => tagsAgree L T axes p⟩ q V) Iff.rfl


theorem isNonempty_iff (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (A : GenTreeRegAuto s r d) :
    isNonempty L T axes A = true ↔
      ∃ q V, A.ValidRun (baseStates q) (baseValues V) ∧
        A.GenBuchiAccepts (baseStates q) (baseValues V) ∧ Verified L T axes q V := by
  have hacc (q : Node → State s n) (V : Values r n) :
      (lift L T axes A).GenBuchiAccepts q V ↔ A.GenBuchiAccepts (baseStates q) (baseValues V) :=
    QueryAllocation.lift_buchi_iff (withLocalProfiles L axes A) ⟨fun _ _ => true, fun p _ => tagsAgree L T axes p⟩ q V
  simp only [isNonempty, TreeQueryCompiler.isNonempty_iff, lift_valid_iff, hacc]
  exact ⟨by rintro ⟨q, V, ⟨h, hr, ht, hp⟩, ha, he, hl⟩; exact ⟨q, V, h, ha, ⟨hr, ht, hp, he, hl⟩⟩,
    by rintro ⟨q, V, h, ha, C⟩; exact ⟨q, V, ⟨h, C.root, C.tagged, C.profiles⟩, ha, C.extrema, C.localRun⟩⟩


/-- Feed the generated cut checks to the existing cut-plan compiler. -/
def cutTable (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (i : Fin (cutChecks L T axes).length) : Constraint s r m c :=
  (cutChecks L T axes)[i.val]

theorem cutCheck_holds {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
    {q : Node → Fin s} {V : Node → Fin r → Node}
    (H : ProtectedCutPlan.Projection axes (cutTable L T axes) q V)
    (upper : Bool) (t : Fin n) (b : Bounds m c) (j : Fin m) (hi : Bool)
    (h : T.bounds upper t = some b) :
    (cutCheck L T axes upper t b j hi).Holds axes q V := by
  obtain ⟨v, hv, eq⟩ := List.mem_iff_getElem.mp (cutCheck_mem L T axes upper t b j hi h)
  exact eq ▸ H.constraints ⟨v, hv⟩

/-- Interpret the marked labels and coordinates of the base register tree
as the profiles used by reconstruction. -/
structure View (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (q : Node → Fin s) (V : Node → Fin r → Node) (F : Family k axes q) where
  tag : (i : Fin m) → Point axes q i → Fin n
  tagged : ∀ i p, L.tag (q p.val) = some (tag i p)
  colors : T.colors = F.color
  axis : ∀ i p, (T.label (tag i p)).axis = i
  above : ∀ i p, (F.profile i p).above = (T.label (tag i p)).above
  below : ∀ i p, (F.profile i p).below = (T.label (tag i p)).below
  precedence : ∀ i p, V p.val L.precedence = (F.profile i p).prec
  cut : ∀ i p j hi (a : Point axes q j),
    (if hi then (F.profile i p).hi j else (F.profile i p).lo j).val a ↔
      treeLt (V a.val (axes j).rank) (V p.val (L.boundary j hi)) ∨
        (L.closed j hi (q p.val) = true ∧ V a.val (axes j).rank = V p.val (L.boundary j hi))

theorem View.mask_iff {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
    {q : Node → Fin s} {V : Node → Fin r → Node} {F : Family k axes q}
    (W : View L T axes q V F) (t : Fin n) (u : Node) :
    mask L T axes t (q u) = true ↔
      ∃ p : Point axes q (T.label t).axis, W.tag (T.label t).axis p = t ∧ p.val = u := by
  simp only [mask, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨htag, hchain⟩
    let p : Point axes q (T.label t).axis := ⟨u, hchain⟩
    exact ⟨p, Option.some.inj ((W.tagged _ p).symm.trans htag), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(W.tagged _ p).trans (congrArg some hp), p.property⟩


/-- The remaining protected-profile conditions comparing two marked nodes. -/
structure ProfileOrderChecks (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (q : Node → Fin s) (V : Node → Fin r → Node) : Prop where
  ranks : ∀ i (a b : Point axes q i), treeLt a.val b.val →
    treeLt (V a.val (axes i).rank) (V b.val (axes i).rank)
  mono : ∀ i (a b : Point axes q i), treeLt a.val b.val → ∀ j hi,
    (code L q V j hi a.val).LE (code L q V j hi b.val)
  precedence : ∀ i (a b : Point axes q i), treeLt a.val b.val →
    treeLt (V a.val L.precedence) (V b.val L.precedence)

structure ProfileChecks (L : Layout s r m c n) (axes : Fin m → Axis s r c)
    (q : Node → Fin s) (V : Node → Fin r → Node) : Prop
    extends ProfileOrderChecks L axes q V, LocalProfileChecks L axes q V


private theorem ProfileChecks.rank_lt_iff {L : Layout s r m c n} {axes : Fin m → Axis s r c}
    {q : Node → Fin s} {V : Node → Fin r → Node} (G : ProfileChecks L axes q V)
    {i : Fin m} {a b : Point axes q i} :
    treeLt (V a.val (axes i).rank) (V b.val (axes i).rank) ↔ treeLt a.val b.val := by
  refine ⟨fun h => ?_, G.ranks i a b⟩
  rcases treeLt_total a.val b.val with eq | lt | gt
  · exact (treeLt_irrefl _ (eq ▸ h)).elim
  · exact lt
  · exact (treeLt_irrefl _ (treeLt_trans h (G.ranks i b a gt))).elim

private theorem ProfileChecks.rank_eq_iff {L : Layout s r m c n} {axes : Fin m → Axis s r c}
    {q : Node → Fin s} {V : Node → Fin r → Node} (G : ProfileChecks L axes q V)
    {i : Fin m} {a b : Point axes q i} :
    V a.val (axes i).rank = V b.val (axes i).rank ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases treeLt_total a.val b.val with eq | lt | gt
  · exact Subtype.ext eq
  · exact (treeLt_irrefl _ (h ▸ G.ranks i a b lt)).elim
  · exact (treeLt_irrefl _ (h ▸ G.ranks i b a gt)).elim

private def profileCut {L : Layout s r m c n} {axes : Fin m → Axis s r c}
    {q : Node → Fin s} {V : Node → Fin r → Node} (G : ProfileChecks L axes q V)
    (j : Fin m) (hi : Bool) (u : Node) : Cut (axes j).labels q :=
  ⟨fun a => (code L q V j hi u).Includes (V a.val (axes j).rank), by
    intro a b hlt h
    rcases h with gt | ⟨_, eq⟩
    · exact Or.inl (treeLt_trans (G.ranks j a b hlt) gt)
    · exact Or.inl (eq ▸ G.ranks j a b hlt)⟩

/-- Decode the protected family by reading verified tags and rank boundaries. -/
def family {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
    {q : Node → State s n} {V : Values r n} (H : Verified L T axes q V)
    (G : ProfileChecks L axes (baseStates q) (baseValues V)) :
    Family k axes (baseStates q) where
  color := T.colors
  profile i a :=
    let tag := T.label (H.tag i a)
    ⟨T.colors i, tag.above, tag.below, fun j => profileCut G j false a.val,
      fun j => profileCut G j true a.val, fun j {_} h => CutEncoding.Code.includes_mono (G.ordered i a j) h,
      baseValues V a.val L.precedence⟩
  color_eq _ _ := rfl
  before i a := by
    funext b
    apply propext
    change (code L (baseStates q) (baseValues V) i false a.val).Includes _ ↔ _
    rw [G.anchor i a false]
    simp only [CutEncoding.Code.Includes, Bool.false_eq_true, false_and, or_false, G.rank_lt_iff]
  through i a := by
    funext b
    apply propext
    change (code L (baseStates q) (baseValues V) i true a.val).Includes _ ↔ _
    rw [G.anchor i a true]
    simp only [CutEncoding.Code.Includes, true_and, G.rank_lt_iff, G.rank_eq_iff]
    exact or_comm
  monoLo i {a b} hab := fun j {_} h => CutEncoding.Code.includes_mono (G.mono i a b hab j false) h
  monoHi i {a b} hab := fun j {_} h => CutEncoding.Code.includes_mono (G.mono i a b hab j true) h
  monoPrec i {a b} hab := G.precedence i a b hab

def viewOfRegisters {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
    {q : Node → State s n} {V : Values r n} (H : Verified L T axes q V)
    (G : ProfileChecks L axes (baseStates q) (baseValues V)) :
    View L T axes (baseStates q) (baseValues V) (family H G) where
  tag := H.tag
  tagged := H.tag_eq
  colors := rfl
  axis := H.tag_axis
  above _ _ := rfl
  below _ _ := rfl
  precedence _ _ := rfl
  cut _ _ _ hi _ := by cases hi <;> rfl


/-- The two verified projections on the same base tree supply the actual
certificate required by the free-orbit witness tests. -/
def certify {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
    {q : Node → State s n} {V : Values r n} (H : Verified L T axes q V)
    (cuts : ProtectedCutPlan.Projection axes (cutTable L T axes) (baseStates q) (baseValues V))
    (I : Interpretation axes (baseStates q)) {F : Family k axes (baseStates q)}
    (W : View L T axes (baseStates q) (baseValues V) F) :
    Certified I (named L V) T F where
  tag := W.tag
  colors := W.colors
  axis := W.axis
  above := W.above
  below := W.below
  empty := by
    intro upper t ht ⟨p, hp⟩
    have ha := (H.occupied upper t).mpr ⟨p.val, (W.mask_iff t p.val).mpr ⟨p, hp, rfl⟩⟩
    simp only [ht, Option.isSome_none, Bool.false_eq_true] at ha
  exact := by
    intro upper t b hb
    let i := (T.label t).axis
    let P (p : Point axes (baseStates q) i) := W.tag i p = t
    have hp : ∃ p, P p := by
      obtain ⟨u, hu⟩ := (H.occupied upper t).mp (by simp [hb])
      obtain ⟨p, hp, _⟩ := (W.mask_iff t u).mp hu
      exact ⟨p, hp⟩
    have same : image (fun u => mask L T axes t (baseStates q u) = true)
        (fun u => baseValues V u L.precedence) = image P (fun p => (F.profile i p).prec) := by
      funext x
      apply propext
      constructor
      · rintro ⟨u, hu, e⟩
        obtain ⟨p, hp, rfl⟩ := (W.mask_iff t u).mp hu
        exact ⟨p, hp, (W.precedence i p).symm.trans e⟩
      · rintro ⟨p, hp, e⟩
        exact ⟨p.val, (W.mask_iff t p.val).mpr ⟨p, hp, rfl⟩, (W.precedence i p).trans e⟩
    have hprec := H.precedence upper t b hb
    rw [same] at hprec
    have hcut (j : Fin m) (hi : Bool) :
        ExactBound (direction upper (MixedProtectedBounds.cutOrder (axes j).labels (baseStates q)))
          (image P (fun p => if hi then (F.profile i p).hi j else (F.profile i p).lo j))
          ⟨I.namedCut j (if hi then b.hi j else b.lo j).bound,
            (if hi then b.hi j else b.lo j).attained⟩ := by
      apply ProtectedTargetExtrema.cutFromConstraint I (cutCheck L T axes upper t b j hi) _ upper _ rfl
        (cutCheck_holds cuts upper t b j hi hb) (W.mask_iff t)
      intro p _ a
      have ha : (axes j).labels.chain (baseStates q a.val) = true := a.property
      simpa only [cutCheck, Constraint.code, ProtectedCutQueries.cut, ha, true_and]
        using W.cut i p j hi a
    exact ⟨hp, hprec, fun j => hcut j false, fun j => hcut j true⟩

/-- Once both projections are decoded from the same tree, the generated
bounds can drive the existing free-witness pruning algorithm. -/
def certifyPruning (J : NormalForm.Input) {L : Layout s r m c n} {T : Table J.colors m c n}
    {axes : Fin m → Axis s r c} {q : Node → State s n} {V : Values r n}
    (H : Verified L T axes q V)
    (cuts : ProtectedCutPlan.Projection axes (cutTable L T axes) (baseStates q) (baseValues V))
    (I : Interpretation axes (baseStates q)) {F : Family J.colors axes (baseStates q)}
    (W : View L T axes (baseStates q) (baseValues V) F)
    (allowed : CutOrbits.FreeOrbit J.colors m c → Bool) (forced : Fin J.colors → Fin J.colors → Bool) :=
  pruningCertificate J (certify H cuts I W) H.sorted allowed forced


end FO2PO.ProtectedTargetPlan
