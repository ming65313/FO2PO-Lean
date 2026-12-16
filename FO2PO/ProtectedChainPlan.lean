import FO2PO.QueryAllocation
import FO2PO.ProtectedCutQueries
import FO2PO.NormalForm

/-! The finite query plan for the chain part of protected normal forms. -/

namespace FO2PO.ProtectedChainPlan

open NormalForm TreeRegisters TreeQueries ModelPrep

abbrev Label (I : Input) := Fin (I.colors + 1)
abbrev Slots (I : Input) := 5 * I.colors
abbrev State (I : Input) := Fin (QueryAllocation.States (I.colors + 1) (Slots I))
abbrev Reg (I : Input) := Fin (QueryAllocation.Registers (I.colors + 1) (Slots I))

/-- The last label represents a tree node outside the protected universe. -/
def hasColor {I : Input} (t : Fin I.colors) (p : Label I) : Bool :=
  p.val == t.val

def isProtected (I : Input) (t : Fin I.colors) : Bool :=
  I.clauses.contains (.b1 t) || I.clauses.contains (.b5a t)

theorem isProtected_iff (I : Input) (t : Fin I.colors) :
    isProtected I t = true ↔ chainSpecified I t := by
  simp [isProtected, chainSpecified, or_comm]

def allowed (I : Input) (t : Fin I.colors) : Bool :=
  I.clauses.all fun
    | .b9 xs => xs.contains t
    | _ => true

theorem allowed_iff (I : Input) (t : Fin I.colors) :
    allowed I t = true ↔ ∀ xs, .b9 xs ∈ I.clauses → t ∈ xs := by
  simp only [allowed, List.all_eq_true]
  constructor
  · intro h xs hx
    simpa using h (.b9 xs) hx
  · intro h cl hc
    cases cl <;> simp_all

inductive Shape where
  | empty | singleton | dense
  deriving DecidableEq, Repr

def validShape (I : Input) (t : Fin I.colors) (a : Shape) : Bool :=
  (isProtected I t || a == .empty) &&
    (!I.clauses.contains (.b1 t) || a != .dense)

theorem validShape_iff (I : Input) (t : Fin I.colors) (a : Shape) :
    validShape I t a = true ↔
      (chainSpecified I t ∨ a = .empty) ∧ (.b1 t ∈ I.clauses → a ≠ .dense) := by
  classical
  simpa [validShape, isProtected_iff, not_or] using
    (show (isProtected I t = true ∨ a = .empty) ∧
        (¬ .b1 t ∈ I.clauses ∨ a ≠ .dense) ↔ _ from
      and_congr (or_congr (isProtected_iff I t) Iff.rfl) (Classical.or_iff_not_imp_left))

/-- The five queries per color, in order: presence, preceding point,
following point, nonincreasing rank, and suffix minimum attainment. -/
def index {I : Input} (t : Fin I.colors) (j : Fin 5) : Fin (Slots I) :=
  ⟨t.val * 5 + j.val, by change t.val * 5 + j.val < 5 * I.colors; have := t.isLt; have := j.isLt; omega⟩

def rank {I : Input} (t : Fin I.colors) : Fin (I.colors + 1) :=
  t.castAdd 1

abbrev Req (I : Input) := QueryAllocation.Request (I.colors + 1) (I.colors + 1) (Slots I)

def requestFor {I : Input} (t : Fin I.colors) (j : Fin 5) : Req I where
  scope := if j = 0 then .whole else if j = 2 ∨ j = 4 then .side .after else .side .before
  lower := j == 4
  weak _ _ := true
  operands := if j.val < 3 then none else some (rank t, rank t)
  mask p _ := hasColor t p

def requests (I : Input) (i : Fin (Slots I)) : Req I :=
  requestFor
    (⟨i.val / 5, by have hi := i.isLt; change i.val < 5 * I.colors at hi; omega⟩ : Fin I.colors)
    ⟨i.val % 5, by omega⟩

@[simp] theorem requests_index {I : Input} (t : Fin I.colors) (j : Fin 5) :
    requests I (index t j) = requestFor t j := by
  unfold requests
  congr 1 <;> apply Fin.ext <;> simp only [index] <;> have := j.isLt <;> omega

def queries (I : Input) := QueryAllocation.table (requests I)

private def shapeCheck (kind : Shape) (pred succ minimum : Bool) : Bool :=
  match kind with
  | .empty => false
  | .singleton => !pred
  | .dense => pred && succ && !minimum

/-- A B10 clause whose candidates are all protected must be witnessed
among the marked nodes. Other B10 clauses also need the free part. -/
def protectedExistence (I : Input) (present : Fin I.colors → Bool) : Bool :=
  I.clauses.all fun
    | .b10 xs => !(xs.all (isProtected I)) || xs.any present
    | _ => true

private theorem protectedExistence_iff (I : Input) (present : Fin I.colors → Bool) :
    protectedExistence I present = true ↔
      ∀ xs, .b10 xs ∈ I.clauses → (∀ t ∈ xs, chainSpecified I t) →
        ∃ t ∈ xs, present t = true := by
  simp only [protectedExistence, List.all_eq_true]
  constructor
  · intro h xs hc hx
    have hp : xs.all (isProtected I) = true := List.all_eq_true.mpr fun t ht =>
      (isProtected_iff I t).mpr (hx t ht)
    have hs := h (.b10 xs) hc
    simpa only [hp, Bool.not_true, Bool.false_or, List.any_eq_true] using hs
  · intro h c hc
    cases c with
    | b10 xs =>
      cases hp : xs.all (isProtected I)
      · simp only [hp, Bool.not_false, Bool.true_or]
      · have hx (t : Fin I.colors) (ht : t ∈ xs) : chainSpecified I t :=
          (isProtected_iff I t).mp (List.all_eq_true.mp hp t ht)
        simpa only [hp, Bool.not_true, Bool.false_or, List.any_eq_true] using h xs hc hx
    | _ => rfl

def guards (I : Input) (kind : Fin I.colors → Shape) :
    QueryAllocation.Guards (I.colors + 1) (Slots I) where
  root _ bits :=
    ((List.finRange I.colors).all fun t =>
      validShape I t (kind t) && ((bits (index t 0)).answer == (kind t != .empty))) &&
    protectedExistence I (fun t => (bits (index t 0)).answer)
  node p bits := (List.finRange I.colors).all fun t =>
    !hasColor t p || (allowed I t && !(bits (index t 3)).answer &&
      shapeCheck (kind t) (bits (index t 1)).answer (bits (index t 2)).answer (bits (index t 4)).resultHit)

def isNonempty (I : Input) (kind : Fin I.colors → Shape)
    (A : GenTreeRegAuto (I.colors + 1) (I.colors + 1) d) : Bool :=
  QueryAllocation.isNonempty A (guards I kind) (requests I)

abbrev Valuation (I : Input) := Node → Reg I → Node

def marked {I : Input} (q : Node → State I) (t : Fin I.colors) (u : Node) : Prop :=
  hasColor t (QueryAllocation.source (q u)) = true

def increasing {I : Input} (q : Node → State I) (V : Valuation I) (t : Fin I.colors) : Prop :=
  ∀ x y, marked q t x → marked q t y → treeLt x y →
    treeLt (V x (QueryAllocation.original (Slots I) (rank t)))
      (V y (QueryAllocation.original (Slots I) (rank t)))

def realizesShape {I : Input} (q : Node → State I) (t : Fin I.colors) : Shape → Prop
  | .empty => ∀ u, ¬ marked q t u
  | .singleton => (∃ u, marked q t u) ∧
      ∀ x y, marked q t x → marked q t y → x = y
  | .dense => (∃ u, marked q t u) ∧
      (∀ u, marked q t u → (∃ x, marked q t x ∧ treeLt x u) ∧
        (∃ y, marked q t y ∧ treeLt u y)) ∧
      ∀ x y, marked q t x → marked q t y → treeLt x y →
        ∃ u, marked q t u ∧ treeLt x u ∧ treeLt u y

/-- A well-formed protected-chain projection of a labelled tree. This
records all chain shapes and the restriction from B9 on marked nodes. -/
structure ChainProjection (I : Input) (kind : Fin I.colors → Shape)
    (q : Node → State I) (V : Valuation I) : Prop where
  valid : ∀ t, (chainSpecified I t ∨ kind t = .empty) ∧
    (.b1 t ∈ I.clauses → kind t ≠ .dense)
  shape : ∀ t, realizesShape q t (kind t)
  rankOrder : ∀ t, increasing q V t
  allowed : ∀ t u, marked q t u → ∀ xs, .b9 xs ∈ I.clauses → t ∈ xs
  protectedExistence : ∀ xs, .b10 xs ∈ I.clauses → (∀ t ∈ xs, chainSpecified I t) →
    ∃ t ∈ xs, ∃ u, marked q t u


/-- The run conditions supplied by the allocated query compiler. -/
structure Verified (I : Input) (q : Node → State I) (V : Valuation I) : Prop where
  exact : TreeExtrema.Exact (TreeQueryCompiler.layout (queries I)) V
  localRun : ∀ i, TreeQueryCompiler.LocalRun (queries I i) q V ∧
    TreeQueryCompiler.Breaks (queries I i) q

private def bit {I : Input} (q : Node → State I) (t : Fin I.colors) (j : Fin 5) (u : Node) : Bool :=
  QueryAllocation.answer (q u) (index t j)

private def minimumHit {I : Input} (q : Node → State I) (t : Fin I.colors) (u : Node) : Bool :=
  (QueryAllocation.annotation (q u) (index t 4)).resultHit

private theorem presence_flag {I : Input} {q : Node → State I} {V : Valuation I}
    (hv : Verified I q V) (t : Fin I.colors) (j : Fin 5) (hj : j.val < 3) (u : Node) :
    bit q t j u = true ↔ ∃ w, marked q t w ∧ (requestFor t j).scope.contains u w := by
  let ix := index t j
  let request := requestFor t j
  let mask := fun p : State I => hasColor t (QueryAllocation.source p)
  have hq : queries I ix = TreeQueryCompiler.existence request.scope mask (QueryAllocation.storage ix) := by
    unfold queries QueryAllocation.table ix
    rw [requests_index]
    apply QueryAllocation.query_presence
    simp [requestFor, hj]
  have ha := TreeQueryCompiler.existence_answer_iff request.scope mask (QueryAllocation.storage ix)
      ix hq (hv.localRun ix).1 (hv.localRun ix).2 hv.exact u
  simpa only [queries, QueryAllocation.table, ix, requests_index, QueryAllocation.query_answer_eq,
    bit, marked, mask, request] using ha

private theorem presence {I : Input} {q : Node → State I} {V : Valuation I}
    (hv : Verified I q V) (t : Fin I.colors) (u : Node) :
    bit q t 0 u = true ↔ ∃ w, marked q t w := by
  have h := presence_flag hv t 0 (by decide) u
  change bit q t 0 u = true ↔ ∃ w, marked q t w ∧ True at h
  simpa only [and_true] using h

private theorem pred_flag {I : Input} {q : Node → State I} {V : Valuation I}
    (hv : Verified I q V) (t : Fin I.colors) (u : Node) :
    bit q t 1 u = true ↔ ∃ w, marked q t w ∧ treeLt w u :=
  presence_flag hv t 1 (by decide) u

private theorem succ_flag {I : Input} {q : Node → State I} {V : Valuation I}
    (hv : Verified I q V) (t : Fin I.colors) (u : Node) :
    bit q t 2 u = true ↔ ∃ w, marked q t w ∧ treeLt u w :=
  presence_flag hv t 2 (by decide) u

private theorem rank_flag {I : Input} {q : Node → State I} {V : Valuation I}
    (hv : Verified I q V) (t : Fin I.colors) (u : Node) :
    bit q t 3 u = false ↔ ∀ w, marked q t w → treeLt w u →
      treeLt (V w (QueryAllocation.original (Slots I) (rank t)))
        (V u (QueryAllocation.original (Slots I) (rank t))) := by
  let ix := index t 3
  let mask := fun p : State I => hasColor t (QueryAllocation.source p)
  have he : queries I ix =
      ProtectedCutQueries.rankViolation (QueryAllocation.original (Slots I) (rank t)) mask
        (QueryAllocation.storage ix) := by
    unfold queries QueryAllocation.table ix
    rw [requests_index]
    rfl
  have h := ProtectedCutQueries.rankViolation_false_iff (QueryAllocation.original (Slots I) (rank t))
    mask (QueryAllocation.storage ix) ix he (hv.localRun ix).1 (hv.localRun ix).2 hv.exact u
  simpa only [queries, QueryAllocation.table, ix, requests_index, QueryAllocation.query_answer_eq,
    bit, marked, mask] using h

private theorem noMin_flag {I : Input} {q : Node → State I} {V : Valuation I}
    (hv : Verified I q V) (t : Fin I.colors) (hr : increasing q V t) :
    (∀ x y, marked q t x → marked q t y → treeLt x y →
      ∃ u, marked q t u ∧ treeLt x u ∧ treeLt u y) ↔
    (∀ u, marked q t u → minimumHit q t u = false) := by
  let ix := index t 4
  let mask := fun p : State I => hasColor t (QueryAllocation.source p)
  have he : queries I ix =
      ProtectedCutQueries.suffixMinimum (QueryAllocation.original (Slots I) (rank t)) mask
        (QueryAllocation.storage ix) := by
    unfold queries QueryAllocation.table ix
    rw [requests_index]
    rfl
  have h := ProtectedCutQueries.dense_iff_suffixMinimum_unattained
    (QueryAllocation.original (Slots I) (rank t)) mask (QueryAllocation.storage ix) ix he
    (hv.localRun ix).1 (hv.localRun ix).2 hv.exact hr
  simpa only [queries, QueryAllocation.table, ix, requests_index, QueryAllocation.query_hit_eq,
    minimumHit, marked, mask] using h

private theorem false_iff_not {b : Bool} {P : Prop} (h : b = true ↔ P) : b = false ↔ ¬ P := by
  cases b <;> simp_all

private theorem atMostOne_flag {I : Input} {q : Node → State I} {V : Valuation I}
    (hv : Verified I q V) (t : Fin I.colors) :
    (∀ a b, marked q t a → marked q t b → a = b) ↔
      ∀ u, marked q t u → bit q t 1 u = false := by
  constructor
  · intro h u hu
    apply (false_iff_not (pred_flag hv t u)).mpr
    rintro ⟨w, hm, hlt⟩
    rw [h w u hm hu] at hlt
    exact treeLt_irrefl _ hlt
  · intro h x y hx hy
    rcases treeLt_total x y with he | hxy | hyx
    · exact he
    · exact ((false_iff_not (pred_flag hv t y)).mp (h y hy) ⟨x, hx, hxy⟩).elim
    · exact ((false_iff_not (pred_flag hv t x)).mp (h x hx) ⟨y, hy, hyx⟩).elim


private theorem not_true_iff {a : Bool} : (!a) = true ↔ a = false := by
  cases a <;> decide

private theorem or_guard {p b : Bool} : (!p || b) = true ↔ (p = true → b = true) := by
  cases p <;> simp

private theorem root_iff {I : Input} (kind : Fin I.colors → Shape) (q : Node → State I) :
    (guards I kind).root (QueryAllocation.source (q [])) (QueryAllocation.annotation (q [])) = true ↔
    (∀ t, (chainSpecified I t ∨ kind t = .empty) ∧ (.b1 t ∈ I.clauses → kind t ≠ .dense) ∧
      bit q t 0 [] = (kind t != .empty)) ∧
    (∀ xs, .b10 xs ∈ I.clauses → (∀ t ∈ xs, chainSpecified I t) → ∃ t ∈ xs, bit q t 0 [] = true) := by
  simp only [guards, Bool.and_eq_true, protectedExistence_iff]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    beq_iff_eq, validShape_iff, bit, QueryAllocation.answer, and_assoc]

private theorem node_iff {I : Input} (kind : Fin I.colors → Shape) (q : Node → State I) (u : Node) :
    (guards I kind).node (QueryAllocation.source (q u)) (QueryAllocation.annotation (q u)) = true ↔
      ∀ t, marked q t u →
        (∀ xs, .b9 xs ∈ I.clauses → t ∈ xs) ∧ bit q t 3 u = false ∧
          shapeCheck (kind t) (bit q t 1 u) (bit q t 2 u) (minimumHit q t u) = true := by
  simp only [guards, List.all_eq_true, List.mem_finRange, true_implies, or_guard,
    Bool.and_eq_true, not_true_iff, allowed_iff, marked, bit, minimumHit, QueryAllocation.answer, and_assoc]

private theorem shape_iff {I : Input} {q : Node → State I} {V : Valuation I}
    (hv : Verified I q V) (t : Fin I.colors) (a : Shape) (hr : increasing q V t) :
    (bit q t 0 [] = (a != .empty) ∧ ∀ u, marked q t u →
      shapeCheck a (bit q t 1 u) (bit q t 2 u) (minimumHit q t u) = true) ↔
      realizesShape q t a := by
  cases a with
  | empty =>
    change (bit q t 0 [] = false ∧ ∀ u, marked q t u → false = true) ↔
      ∀ u, ¬ marked q t u
    constructor
    · rintro ⟨hp, _⟩ u hu
      exact (false_iff_not (presence hv t [])).mp hp ⟨u, hu⟩
    · intro h
      exact ⟨(false_iff_not (presence hv t [])).mpr (fun ⟨u, hu⟩ => h u hu),
        fun u hu => (h u hu).elim⟩
  | singleton =>
    change (bit q t 0 [] = true ∧ ∀ u, marked q t u → (!bit q t 1 u) = true) ↔
      (∃ u, marked q t u) ∧ ∀ x y, marked q t x → marked q t y → x = y
    rw [presence hv t [], atMostOne_flag hv t]
    simp only [not_true_iff]
  | dense =>
    have hn := noMin_flag hv t hr
    constructor
    · rintro ⟨hp, hlocal⟩
      have hf (u : Node) (hu : marked q t u) := hlocal u hu
      simp only [shapeCheck, Bool.and_eq_true, not_true_iff] at hf
      exact ⟨(presence hv t []).mp hp,
        fun u hu => ⟨(pred_flag hv t u).mp (hf u hu).1.1, (succ_flag hv t u).mp (hf u hu).1.2⟩,
        hn.mpr (fun u hu => (hf u hu).2)⟩
    · rintro ⟨hp, hend, hd⟩
      refine ⟨(presence hv t []).mpr hp, fun u hu => ?_⟩
      simp only [shapeCheck, Bool.and_eq_true, not_true_iff]
      exact ⟨⟨(pred_flag hv t u).mpr (hend u hu).1, (succ_flag hv t u).mpr (hend u hu).2⟩,
        hn.mp hd u hu⟩

/-- On any run with verified query annotations, the generated Boolean
guards check exactly the desired marked-chain conditions. -/
theorem guards_iff_projection {I : Input} {q : Node → State I} {V : Valuation I}
    (kind : Fin I.colors → Shape) (hv : Verified I q V) :
    ((guards I kind).root (QueryAllocation.source (q [])) (QueryAllocation.annotation (q [])) = true ∧
      ∀ u, (guards I kind).node (QueryAllocation.source (q u)) (QueryAllocation.annotation (q u)) = true) ↔
    ChainProjection I kind q V := by
  simp only [root_iff, node_iff]
  constructor
  · rintro ⟨hroot, hnode⟩
    have hr (t : Fin I.colors) : increasing q V t := by
      intro x y hx hy hxy
      exact (rank_flag hv t y).mp (hnode y t hy).2.1 x hx hxy
    refine ⟨fun t => ⟨(hroot.1 t).1, (hroot.1 t).2.1⟩, ?_, hr,
      fun t u hu => (hnode u t hu).1, ?_⟩
    · intro t
      exact (shape_iff hv t (kind t) (hr t)).mp ⟨(hroot.1 t).2.2, fun u hu => (hnode u t hu).2.2⟩
    · intro xs hc ht
      obtain ⟨t, hm, hp⟩ := hroot.2 xs hc ht
      exact ⟨t, hm, (presence hv t []).mp hp⟩
  · intro hp
    have sh (t : Fin I.colors) := (shape_iff hv t (kind t) (hp.rankOrder t)).mpr (hp.shape t)
    refine ⟨⟨fun t => ⟨(hp.valid t).1, (hp.valid t).2, (sh t).1⟩, ?_⟩, ?_⟩
    · intro xs hc ht
      obtain ⟨t, hm, hx⟩ := hp.protectedExistence xs hc ht
      exact ⟨t, hm, (presence hv t []).mpr hx⟩
    · intro u t hu
      exact ⟨hp.allowed t u hu, (rank_flag hv t u).mpr (fun x hx hxu => hp.rankOrder t x u hx hu hxu),
        (sh t).2 u hu⟩

theorem ChainProjection.b1 {I : Input} {kind : Fin I.colors → Shape}
    {q : Node → State I} {V : Valuation I}
    (h : ChainProjection I kind q V) {t : Fin I.colors} (hc : .b1 t ∈ I.clauses) :
    ∀ x y, marked q t x → marked q t y → x = y := by
  have hs := h.shape t
  cases hk : kind t with
  | empty =>
    rw [hk] at hs
    exact fun x _ hx _ => (hs x hx).elim
  | singleton =>
    rw [hk] at hs
    exact hs.2
  | dense => exact ((h.valid t).2 hc hk).elim

theorem ChainProjection.marked_protected {I : Input} {kind : Fin I.colors → Shape}
    {q : Node → State I} {V : Valuation I} (h : ChainProjection I kind q V)
    (t : Fin I.colors) (u : Node) (hu : marked q t u) : chainSpecified I t := by
  rcases (h.valid t).1 with hh | he
  · exact hh
  · have hs := h.shape t
    rw [he] at hs
    exact (hs u hu).elim

/-- The compiled program decides existence of an annotated run of the
original automaton with the generated chain constraints. -/
theorem isNonempty_iff (I : Input) (kind : Fin I.colors → Shape)
    (A : GenTreeRegAuto (I.colors + 1) (I.colors + 1) d) :
    isNonempty I kind A = true ↔
    ∃ (q : Node → State I) (V : Valuation I),
      A.ValidRun (QueryAllocation.baseStates q) (QueryAllocation.baseValues V) ∧
      A.GenBuchiAccepts (QueryAllocation.baseStates q) (QueryAllocation.baseValues V) ∧
      Verified I q V ∧ ChainProjection I kind q V := by
  rw [isNonempty, QueryAllocation.isNonempty_iff]
  constructor
  · rintro ⟨q, V, hA, hb, hg, hn, he, hs⟩
    let hv : Verified I q V := ⟨he, hs⟩
    exact ⟨q, V, hA, hb, hv, (guards_iff_projection kind hv).mp ⟨hg, hn⟩⟩
  · rintro ⟨q, V, hA, hb, hv, hp⟩
    obtain ⟨hg, hn⟩ := (guards_iff_projection kind hv).mpr hp
    exact ⟨q, V, hA, hb, hg, hn, hv.exact, hv.localRun⟩

theorem registerBudget (I : Input) :
    QueryAllocation.Registers (I.colors + 1) (Slots I) = 36 * I.colors + 1 := by
  change I.colors + 1 + (5 * I.colors) * 7 = _
  omega

theorem stateBudget (I : Input) :
    QueryAllocation.States (I.colors + 1) (Slots I) ≤ (I.colors + 1) * 2 ^ (40 * I.colors) := by
  have h := QueryAllocation.states_bound (I.colors + 1) (Slots I)
  have he : 8 * (5 * I.colors) = 40 * I.colors := by omega
  simpa only [Slots, he] using h


private def encodeShape : Shape → Fin 3
  | .empty => 0
  | .singleton => 1
  | .dense => 2

private def decodeShape (digit : Fin 3) : Shape :=
  if digit.val = 0 then .empty else if digit.val = 1 then .singleton else .dense

private theorem decode_encode (a : Shape) : decodeShape (encodeShape a) = a := by
  cases a <;> rfl

/-- The branch enumeration lists all assignments of the three chain shapes. -/
def allShapes (I : Input) : List (Fin I.colors → Shape) :=
  (List.finRange (3 ^ I.colors)).map fun code t =>
    decodeShape (unpackBase 3 I.colors (by decide) code t)

theorem allShapes_length (I : Input) : (allShapes I).length = 3 ^ I.colors := by
  simp [allShapes]

theorem mem_allShapes (I : Input) (kind : Fin I.colors → Shape) : kind ∈ allShapes I := by
  let code := packBase 3 I.colors (fun t => encodeShape (kind t))
  refine List.mem_map.mpr ⟨code, List.mem_finRange _, ?_⟩
  funext t
  simp only [code, unpackBase_packBase, decode_encode]

/-- Search across all chain-shape branches. It is still the protected-chain
stage; callers may constrain the projected labels and registers using A. -/
def isNonemptyAny (I : Input) (A : GenTreeRegAuto (I.colors + 1) (I.colors + 1) d) : Bool :=
  (allShapes I).any fun kind => isNonempty I kind A

theorem isNonemptyAny_iff (I : Input) (A : GenTreeRegAuto (I.colors + 1) (I.colors + 1) d) :
    isNonemptyAny I A = true ↔
    ∃ (kind : Fin I.colors → Shape) (q : Node → State I) (V : Valuation I),
      A.ValidRun (QueryAllocation.baseStates q) (QueryAllocation.baseValues V) ∧
      A.GenBuchiAccepts (QueryAllocation.baseStates q) (QueryAllocation.baseValues V) ∧
      Verified I q V ∧ ChainProjection I kind q V := by
  simp only [isNonemptyAny, List.any_eq_true, isNonempty_iff]
  constructor
  · rintro ⟨kind, _, h⟩
    exact ⟨kind, h⟩
  · rintro ⟨kind, h⟩
    exact ⟨kind, mem_allShapes I kind, h⟩

theorem isNonemptyAny_false_of_empty_requirement (I : Input)
    (A : GenTreeRegAuto (I.colors + 1) (I.colors + 1) d) (hc : .b10 [] ∈ I.clauses) :
    isNonemptyAny I A = false := by
  cases h : isNonemptyAny I A
  · rfl
  · obtain ⟨_, _, _, _, _, _, hp⟩ := (isNonemptyAny_iff I A).mp h
    obtain ⟨_, ht, _⟩ := hp.protectedExistence [] hc (by simp)
    simp at ht

end FO2PO.ProtectedChainPlan
