import FO2PO.NamedCutProjection
import FO2PO.CutExtremumQueries
import FO2PO.FiniteCutAxis

/-! Compile named cuts, separator inequalities and exact cut extrema together. -/
namespace FO2PO.ProtectedCutPlan

open ModelPrep TreeRegisters TreeQueries TreeQueryCompiler QueryAllocation ProtectedCutQueries
open Reconstruction (Included)

structure Axis (s r c : Nat) where
  rank : Fin r
  labels : NamedCutPlan.Labels s c
  kind : Fin c → CutOrbits.CutKind
  shape : ProtectedChainPlan.Shape := .dense

inductive Check where
  | upperBound | lowerBound | equal
  | extremum (upper attained : Bool)

structure Constraint (s r m c : Nat) where
  axis : Fin m
  name : Fin c
  boundary : Fin r
  closed : Fin s → Bool
  sources : Fin s → Bool
  check : Check

variable {s r d m c n : Nat}

/-- The same named segment is read by the diagram and every constraint that
refers to its index. -/
def Constraint.code (C : Constraint s r m c) (axes : Fin m → Axis s r c) : CutCode s r where
  rank := (axes C.axis).rank
  boundary := C.boundary
  chain := (axes C.axis).labels.chain
  named := (axes C.axis).labels.member C.name
  closed := C.closed

def Constraint.Holds (C : Constraint s r m c) (axes : Fin m → Axis s r c)
    (q : Node → Fin s) (V : Node → Fin r → Node) : Prop :=
  let K := C.code axes
  let actual := cut K q V
  let named := namedCut K q
  match C.check with
  | .upperBound => ∀ u, C.sources (q u) = true → Included (actual u) named
  | .lowerBound => ∀ u, C.sources (q u) = true → Included named (actual u)
  | .equal => ∀ u, C.sources (q u) = true → actual u = named
  | .extremum upper attained =>
    named = CutExtremumQueries.familyCut K C.sources upper q V ∧
      (attained = true ↔ ∃ u, C.sources (q u) = true ∧ actual u = named)

abbrev AxisSlots (c : Nat) := NamedCutPlan.Slots c + 2
abbrev DiagramSlots (m c : Nat) := m * AxisSlots c
abbrev Slots (m c n : Nat) := DiagramSlots m c + n * 5

def pairIndex {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.val * b + j.val, by
    have ha := Nat.mul_le_mul_right b i.isLt
    rw [Nat.succ_mul] at ha
    have hb := j.isLt
    omega⟩

def pairIndices {a b : Nat} (p : Fin (a * b)) : Fin a × Fin b :=
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro e; subst b; simpa using p.isLt)
  ⟨⟨p.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ p.isLt)⟩,
    ⟨p.val % b, Nat.mod_lt _ hb⟩⟩

@[simp] theorem pairIndices_index {a b : Nat} (i : Fin a) (j : Fin b) :
    pairIndices (pairIndex i j) = (i, j) := by
  have hb : 0 < b := Nat.zero_lt_of_lt j.isLt
  apply Prod.ext <;> apply Fin.ext
  · change (i.val * b + j.val) / b = i.val
    rw [Nat.mul_comm i.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · change (i.val * b + j.val) % b = j.val
    rw [Nat.mul_comm i.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private def axisIndex (n : Nat) (i : Fin m) (slot : Fin (AxisSlots c)) :
    Fin (Slots m c n) :=
  (pairIndex i slot).castAdd (n * 5)

def diagramIndex (n : Nat) (i : Fin m) (slot : Fin (NamedCutPlan.Slots c)) :
    Fin (Slots m c n) :=
  axisIndex n i (slot.castAdd 2)

/-- Positions 0 and 1 ask for a marked node and an earlier marked node. -/
def shapeIndex (n : Nat) (i : Fin m) (slot : Fin 2) : Fin (Slots m c n) :=
  axisIndex n i (slot.natAdd (NamedCutPlan.Slots c))

def constraintIndex (m c : Nat) (i : Fin n) (slot : Fin 5) : Fin (Slots m c n) :=
  (pairIndex i slot).natAdd (DiagramSlots m c)

private def Check.upper : Check → Bool
  | .extremum upper _ => upper
  | _ => true

private def constraintRequest (axes : Fin m → Axis s r c)
    (i : Fin n) (C : Constraint s r m c) (slot : Fin 5) : Request s r (Slots m c n) :=
  let K := C.code axes
  let upper := C.check.upper
  match slot with
  | 0 => ⟨.whole, true, fun p _ => K.closed p, some (K.rank, K.boundary),
      fun p _ => K.chain p && !K.named p⟩
  | 1 => ⟨.whole, false, fun p _ => !K.closed p, some (K.rank, K.boundary),
      fun p _ => K.chain p && K.named p⟩
  | 2 => ⟨.whole, !upper, fun _ _ => false == upper, some (K.boundary, K.rank),
      fun p _ => C.sources p && (K.closed p == false)⟩
  | 3 => ⟨.whole, !upper, fun _ _ => true == upper, some (K.boundary, K.rank),
      fun p _ => C.sources p && (K.closed p == true)⟩
  | _ => ⟨.whole, false, fun _ _ => true, none, fun p a => C.sources p &&
      (!a (constraintIndex m c i 0) && !a (constraintIndex m c i 1))⟩

private def shapeScope (slot : Fin 2) : Scope :=
  if slot = 0 then .whole else .side .before

private def shapeRequest (L : NamedCutPlan.Labels s c) (slot : Fin 2) : Request s r k :=
  ⟨shapeScope slot, false, fun _ _ => true, none, fun p _ => L.chain p⟩

private def axisRequest (n : Nat) (i : Fin m) (A : Axis s r c)
    (slot : Fin (AxisSlots c)) : Request s r (Slots m c n) :=
  Fin.addCases
    (NamedCutPlan.requestsAt (diagramIndex n i) A.labels)
    (shapeRequest A.labels) slot

def requests (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c)
    (j : Fin (Slots m c n)) : Request s r (Slots m c n) :=
  Fin.addCases
    (fun p => let (i, slot) := pairIndices p
      axisRequest n i (axes i) slot)
    (fun p => let (i, slot) := pairIndices p
      constraintRequest axes i (checks i) slot) j

@[simp] theorem requests_diagram (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c)
    (i : Fin m) (slot : Fin (NamedCutPlan.Slots c)) :
    requests axes checks (diagramIndex n i slot) =
      NamedCutPlan.requestsAt (diagramIndex n i) (axes i).labels slot := by
  simp [requests, diagramIndex, axisIndex, axisRequest]

@[simp] private theorem requests_shape (axes : Fin m → Axis s r c)
    (checks : Fin n → Constraint s r m c) (i : Fin m) (slot : Fin 2) :
    requests axes checks (shapeIndex (c := c) n i slot) = shapeRequest (axes i).labels slot := by
  simp [requests, shapeIndex, axisIndex, axisRequest]

@[simp] private theorem requests_constraint
    (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c) (i : Fin n) (slot : Fin 5) :
    requests axes checks (constraintIndex m c i slot) = constraintRequest axes i (checks i) slot := by
  simp [requests, constraintIndex]

private theorem pairIndex_indices {a b : Nat} (p : Fin (a * b)) :
    pairIndex (pairIndices p).1 (pairIndices p).2 = p := by
  apply Fin.ext
  change p.val / b * b + p.val % b = p.val
  rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

theorem requests_readEarlier (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c)
    (slot : Fin (Slots m c n)) : ReadsEarlier (requests axes checks slot) slot := by
  refine Fin.addCases (m := DiagramSlots m c) (n := n * 5) ?_ ?_ slot
  · intro p
    let i := (pairIndices (a := m) (b := AxisSlots c) p).1
    let j := (pairIndices (a := m) (b := AxisSlots c) p).2
    have e : pairIndex i j = p := pairIndex_indices p
    rw [← e]
    refine Fin.addCases (m := NamedCutPlan.Slots c) (n := 2) ?_ ?_ j
    · intro j
      change ReadsEarlier (requests axes checks (diagramIndex n i j)) (diagramIndex n i j)
      rw [requests_diagram]
      exact NamedCutPlan.requestsAt_readsEarlier _ _ (fun a b lt => by
        change i.val * AxisSlots c + a.val < i.val * AxisSlots c + b.val
        omega) j
    · intro j
      change ReadsEarlier (requests axes checks (shapeIndex (c := c) n i j)) (shapeIndex (c := c) n i j)
      rw [requests_shape]
      exact fun _ _ _ _ => ⟨rfl, rfl⟩
  · intro p
    let i := (pairIndices (a := n) (b := 5) p).1
    let j := (pairIndices (a := n) (b := 5) p).2
    have e : pairIndex i j = p := pairIndex_indices p
    rw [← e]
    change ReadsEarlier (requests axes checks (constraintIndex m c i j)) (constraintIndex m c i j)
    rw [requests_constraint]
    intro q a b agree
    have all : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
    rcases all j with h | h | h | h | h
    all_goals rw [h] at agree ⊢
    all_goals try exact ⟨rfl, rfl⟩
    have e0 := agree (constraintIndex m c i 0) (by
      change DiagramSlots m c + (i.val * 5 + 0) < DiagramSlots m c + (i.val * 5 + 4)
      omega)
    have e1 := agree (constraintIndex m c i 1) (by
      change DiagramSlots m c + (i.val * 5 + 1) < DiagramSlots m c + (i.val * 5 + 4)
      omega)
    simp only [constraintRequest, e0, e1, and_self]

abbrev State (s m c n : Nat) := Fin (States s (Slots m c n))
abbrev Values (r m c n : Nat) := Node → Fin (Registers r (Slots m c n)) → Node

structure Verified (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c)
    (q : Node → State s m c n) (V : Values r m c n) : Prop where
  exact : TreeExtrema.Exact (layout (table (requests axes checks))) V
  localRun : ∀ i, LocalRun (table (requests axes checks) i) q V ∧
    Breaks (table (requests axes checks) i) q

def liftCode (C : CutCode s r) (k : Nat) : CutCode (States s k) (Registers r k) where
  rank := original k C.rank
  boundary := original k C.boundary
  chain p := C.chain (source p)
  named p := C.named (source p)
  closed p := C.closed (source p)

private theorem chain_liftCode (C : CutCode s r) {k : Nat} (p : Fin (States s k)) :
    (liftCode C k).chain p = C.chain (source p) := rfl

private theorem member_liftCode (C : CutCode s r) {k : Nat} (p : Fin (States s k)) :
    (liftCode C k).named p = C.named (source p) := rfl

theorem cut_liftCode (C : CutCode s r) {k : Nat} (q : Node → Fin (States s k))
    (V : Node → Fin (Registers r k) → Node) (u : Node) :
    cut (liftCode C k) q V u = cut C (baseStates q) (baseValues V) u := rfl

theorem namedCut_liftCode (C : CutCode s r) {k : Nat} (q : Node → Fin (States s k)) :
    namedCut (liftCode C k) q = namedCut C (baseStates q) := rfl

private theorem familyCut_liftCode (C : CutCode s r) {k : Nat} (q : Node → Fin (States s k))
    (V : Node → Fin (Registers r k) → Node) (S : Fin s → Bool) (upper : Bool) :
    CutExtremumQueries.familyCut (liftCode C k) (fun p => S (source p)) upper q V =
      CutExtremumQueries.familyCut C S upper (baseStates q) (baseValues V) := rfl

private theorem excess_entry (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c) (i : Fin n) :
    table (requests axes checks) (constraintIndex m c i 0) =
      excess (liftCode ((checks i).code axes) _) (storage (constraintIndex m c i 0)) := by
  rw [table, requests_constraint]
  rfl

private theorem deficit_entry (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c) (i : Fin n) :
    table (requests axes checks) (constraintIndex m c i 1) =
      deficit (liftCode ((checks i).code axes) _) (storage (constraintIndex m c i 1)) := by
  rw [table, requests_constraint]
  rfl

private theorem witness_entry (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c)
    (i : Fin n) (closed : Bool) :
    let slot := constraintIndex m c i (if closed then 3 else 2)
    table (requests axes checks) slot =
      CutExtremumQueries.witnessQuery (liftCode ((checks i).code axes) _)
        (fun p => (checks i).sources (source p)) (checks i).check.upper closed (storage slot) := by
  cases closed <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    rw [table, requests_constraint] <;> rfl

private theorem hit_entry (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c) (i : Fin n) :
    let qs := table (requests axes checks)
    qs (constraintIndex m c i 4) =
      CutExtremumQueries.attainmentQuery (fun p => (checks i).sources (source p))
        (qs (constraintIndex m c i 0)) (qs (constraintIndex m c i 1))
        (storage (constraintIndex m c i 4)) := by
  dsimp only
  rw [excess_entry, deficit_entry, table, requests_constraint]
  rfl

private theorem entry_answer (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c)
    (i : Fin n) (slot : Fin 5) (p : State s m c n) :
    (table (requests axes checks) (constraintIndex m c i slot)).answer p =
      answer p (constraintIndex m c i slot) :=
  query_answer_eq _ _ _

/-- The two bits give the exact weak order in both directions, even when
different coded boundaries represent the same cut of a finite chain. -/
theorem inclusion_iff {axes : Fin m → Axis s r c} {checks : Fin n → Constraint s r m c}
    {q : Node → State s m c n} {V : Values r m c n} (H : Verified axes checks q V)
    (i : Fin n) (u : Node) :
    let C := (checks i).code axes
    let actual := cut C (baseStates q) (baseValues V) u
    let named := namedCut C (baseStates q)
    (answer (q u) (constraintIndex m c i 0) = false ↔ Included actual named) ∧
    (answer (q u) (constraintIndex m c i 1) = false ↔ Included named actual) := by
  simpa only [entry_answer, cut_liftCode, namedCut_liftCode, baseStates] using
    inclusion_answers (liftCode ((checks i).code axes) _) _ _ (excess_entry axes checks i)
      (deficit_entry axes checks i) H.localRun H.exact u

theorem attainment_iff {axes : Fin m → Axis s r c} {checks : Fin n → Constraint s r m c}
    {q : Node → State s m c n} {V : Values r m c n} (H : Verified axes checks q V)
    (i : Fin n) (u : Node) :
    let C := (checks i).code axes
    answer (q u) (constraintIndex m c i 4) = true ↔
      ∃ x, (checks i).sources (baseStates q x) = true ∧
        cut C (baseStates q) (baseValues V) x = namedCut C (baseStates q) := by
  simpa only [entry_answer, cut_liftCode, namedCut_liftCode, baseStates] using
    CutExtremumQueries.attainment_answer_iff (liftCode ((checks i).code axes) _)
      (fun p => (checks i).sources (source p)) _ _ _ (excess_entry axes checks i)
      (deficit_entry axes checks i) (hit_entry axes checks i) H.localRun H.exact u

private def extremumNode (C : CutCode s r) (sources : Fin s → Bool) (upper : Bool)
    (p : Fin s) (outward inward openWitness closedWitness : Bool) : Bool :=
  (!sources p || !(if upper then outward else inward)) &&
    (!(C.chain p && (C.named p == upper)) || openWitness || closedWitness)

private theorem extremum_iff {axes : Fin m → Axis s r c} {checks : Fin n → Constraint s r m c}
    {q : Node → State s m c n} {V : Values r m c n} (H : Verified axes checks q V)
    (i : Fin n) :
    let C := (checks i).code axes
    let upper := (checks i).check.upper
    (∀ u, extremumNode C (checks i).sources upper (baseStates q u)
      (answer (q u) (constraintIndex m c i 0)) (answer (q u) (constraintIndex m c i 1))
      (answer (q u) (constraintIndex m c i 2)) (answer (q u) (constraintIndex m c i 3)) = true) ↔
      namedCut C (baseStates q) =
        CutExtremumQueries.familyCut C (checks i).sources upper (baseStates q) (baseValues V) := by
  generalize he : (checks i).check.upper = upper
  cases upper
  · have hw0 := witness_entry axes checks i false
    have hw1 := witness_entry axes checks i true
    dsimp only at hw0 hw1
    rw [he] at hw0 hw1
    simpa only [CutExtremumQueries.checks, entry_answer, extremumNode, Bool.false_eq_true, ite_false, ite_true,
      namedCut_liftCode, familyCut_liftCode, chain_liftCode, member_liftCode, baseStates]
      using CutExtremumQueries.checks_iff_familyCut (liftCode ((checks i).code axes) _)
        (fun p => (checks i).sources (source p)) false _ _ _
        (deficit_entry axes checks i) hw0 hw1 H.localRun H.exact
  · have hw0 := witness_entry axes checks i false
    have hw1 := witness_entry axes checks i true
    dsimp only at hw0 hw1
    rw [he] at hw0 hw1
    simpa only [CutExtremumQueries.checks, entry_answer, extremumNode, Bool.false_eq_true, ite_false, ite_true,
      namedCut_liftCode, familyCut_liftCode, chain_liftCode, member_liftCode, baseStates]
      using CutExtremumQueries.checks_iff_familyCut (liftCode ((checks i).code axes) _)
        (fun p => (checks i).sources (source p)) true _ _ _
        (excess_entry axes checks i) hw0 hw1 H.localRun H.exact

private def constraintGuards (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c)
    (i : Fin n) : Guards s (Slots m c n) where
  root _ a :=
    match (checks i).check with
    | .extremum _ attained => (a (constraintIndex m c i 4)).answer == attained
    | _ => true
  node p a :=
    let C := checks i
    let out := (a (constraintIndex m c i 0)).answer
    let inward := (a (constraintIndex m c i 1)).answer
    match C.check with
    | .upperBound => !C.sources p || !out
    | .lowerBound => !C.sources p || !inward
    | .equal => !C.sources p || (!out && !inward)
    | .extremum upper _ => extremumNode (C.code axes) C.sources upper p out inward
        (a (constraintIndex m c i 2)).answer (a (constraintIndex m c i 3)).answer

private theorem requires_iff {source test : Bool} :
    (!source || test) = true ↔ (source = true → test = true) := by
  cases source <;> cases test <;> decide

private theorem bool_eq_iff {a b : Bool} : a = b ↔ (b = true ↔ a = true) := by
  cases a <;> cases b <;> decide

private theorem constraintGuards_iff {axes : Fin m → Axis s r c} {checks : Fin n → Constraint s r m c}
    {q : Node → State s m c n} {V : Values r m c n} (H : Verified axes checks q V) (i : Fin n) :
    ((constraintGuards axes checks i).root (source (q [])) (annotation (q [])) = true ∧
      ∀ u, (constraintGuards axes checks i).node (source (q u)) (annotation (q u)) = true) ↔
      (checks i).Holds axes (baseStates q) (baseValues V) := by
  have eqCut (u : Node) :
      cut ((checks i).code axes) (baseStates q) (baseValues V) u = namedCut ((checks i).code axes) (baseStates q) ↔
        Included (cut ((checks i).code axes) (baseStates q) (baseValues V) u)
            (namedCut ((checks i).code axes) (baseStates q)) ∧
        Included (namedCut ((checks i).code axes) (baseStates q))
            (cut ((checks i).code axes) (baseStates q) (baseValues V) u) := by
    constructor
    · intro h
      rw [h]
      exact ⟨fun {_} h => h, fun {_} h => h⟩
    · rintro ⟨h1, h2⟩
      exact funext fun _ => propext ⟨fun h => h1 h, fun h => h2 h⟩
  have first (u : Node) := (inclusion_iff H i u).1
  have second (u : Node) := (inclusion_iff H i u).2
  have ann (p : State s m c n) (j : Fin (Slots m c n)) : (annotation p j).answer = answer p j := rfl
  cases h : (checks i).check with
  | upperBound =>
    simp only [constraintGuards, h, true_and, Constraint.Holds, requires_iff, Bool.not_eq_true', ann, first]
    rfl
  | lowerBound =>
    simp only [constraintGuards, h, true_and, Constraint.Holds, requires_iff, Bool.not_eq_true', ann, second]
    rfl
  | equal =>
    simp only [constraintGuards, h, true_and, Constraint.Holds, requires_iff, Bool.and_eq_true,
      Bool.not_eq_true', ann, first, second, eqCut]
    rfl
  | extremum upper attained =>
    have ext := extremum_iff H i
    dsimp only at ext
    rw [h] at ext
    simp only [constraintGuards, h, Constraint.Holds, ann, beq_iff_eq]
    have ha := attainment_iff H i []
    dsimp only at ha
    rw [bool_eq_iff, ha]
    exact (and_congr Iff.rfl ext).trans and_comm

private theorem shape_answer_iff {axes : Fin m → Axis s r c} {checks : Fin n → Constraint s r m c}
    {q : Node → State s m c n} {V : Values r m c n} (H : Verified axes checks q V)
    (i : Fin m) (slot : Fin 2) (u : Node) :
    answer (q u) (shapeIndex (c := c) n i slot) = true ↔
      ∃ v, FiniteCutAxis.Marked (axes i).labels (baseStates q) v ∧ (shapeScope slot).contains u v := by
  let j := shapeIndex (c := c) n i slot
  let req := shapeRequest (s := s) (r := r) (k := Slots m c n) (axes i).labels slot
  have entry : table (requests axes checks) j =
      existence (shapeScope slot) (fun p => (axes i).labels.chain (source p)) (storage j) := by
    rw [table, show j = shapeIndex (c := c) n i slot from rfl, requests_shape]
    exact query_presence req j rfl
  have e := existence_answer_iff (shapeScope slot) _ _ j entry
    (H.localRun j).1 (H.localRun j).2 H.exact u
  rw [show (table (requests axes checks) j).answer (q u) = answer (q u) j from query_answer_eq _ _ _] at e
  exact e

private def finiteGuards (n : Nat) (i : Fin m) (A : Axis s r c) (one : Bool) :
    Guards s (Slots m c n) where
  root _ a := FiniteCutAxis.rootCheck one A.kind (a (shapeIndex (c := c) n i 0)).answer
  node p a := FiniteCutAxis.nodeCheck A.labels A.kind p (a (shapeIndex (c := c) n i 1)).answer

private def axisGuards (n : Nat) (i : Fin m) (A : Axis s r c) : Guards s (Slots m c n) :=
  match A.shape with
  | .empty => finiteGuards n i A false
  | .singleton => finiteGuards n i A true
  | .dense => NamedCutPlan.guardsAt (diagramIndex n i) A.labels A.kind

def Axis.Holds (A : Axis s r c) (q : Node → Fin s) : Prop :=
  match A.shape with
  | .empty => FiniteCutAxis.Diagram A.labels q false A.kind
  | .singleton => FiniteCutAxis.Diagram A.labels q true A.kind
  | .dense => NamedCutPlan.Diagram A.labels q A.kind

private theorem axisGuards_iff {axes : Fin m → Axis s r c} {checks : Fin n → Constraint s r m c}
    {q : Node → State s m c n} {V : Values r m c n} (H : Verified axes checks q V) (i : Fin m) :
    ((axisGuards n i (axes i)).root (source (q [])) (annotation (q [])) = true ∧
      ∀ u, (axisGuards n i (axes i)).node (source (q u)) (annotation (q u)) = true) ↔
      (axes i).Holds (baseStates q) := by
  have present : answer (q []) (shapeIndex (c := c) n i 0) = true ↔
      ∃ u, FiniteCutAxis.Marked (axes i).labels (baseStates q) u := by
    simpa only [shapeScope, ite_true, Scope.contains, and_true] using shape_answer_iff H i 0 []
  have pred (u : Node) : answer (q u) (shapeIndex (c := c) n i 1) = true ↔
      ∃ v, FiniteCutAxis.Marked (axes i).labels (baseStates q) v ∧ treeLt v u :=
    shape_answer_iff H i 1 u
  have finite (one : Bool) :
      ((finiteGuards n i (axes i) one).root (source (q [])) (annotation (q [])) = true ∧
        ∀ u, (finiteGuards n i (axes i) one).node (source (q u)) (annotation (q u)) = true) ↔
        FiniteCutAxis.Diagram (axes i).labels (baseStates q) one (axes i).kind :=
    FiniteCutAxis.guards_iff one (axes i).kind present pred
  cases h : (axes i).shape with
  | empty => simpa only [axisGuards, Axis.Holds, h] using finite false
  | singleton => simpa only [axisGuards, Axis.Holds, h] using finite true
  | dense =>
    have hv : NamedCutPlan.VerifiedAt (diagramIndex n i) (axes i).labels (table (requests axes checks)) q V :=
      ⟨H.exact, H.localRun, fun j => by simp only [table, requests_diagram]⟩
    simpa only [axisGuards, Axis.Holds, h] using NamedCutPlan.guardsAt_iff_diagram hv (axes i).kind

def guards (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c) :
    Guards s (Slots m c n) where
  root p a :=
    (List.finRange m).all (fun i => (axisGuards n i (axes i)).root p a) &&
    (List.finRange n).all (fun i => (constraintGuards axes checks i).root p a)
  node p a :=
    (List.finRange m).all (fun i => (axisGuards n i (axes i)).node p a) &&
    (List.finRange n).all (fun i => (constraintGuards axes checks i).node p a)

structure Projection (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c)
    (q : Node → Fin s) (V : Node → Fin r → Node) : Prop where
  diagram : ∀ i, (axes i).Holds q
  constraints : ∀ i, (checks i).Holds axes q V

theorem guards_iff_projection {axes : Fin m → Axis s r c} {checks : Fin n → Constraint s r m c}
    {q : Node → State s m c n} {V : Values r m c n} (H : Verified axes checks q V) :
    ((guards axes checks).root (source (q [])) (annotation (q [])) = true ∧
      ∀ u, (guards axes checks).node (source (q u)) (annotation (q u)) = true) ↔
      Projection axes checks (baseStates q) (baseValues V) := by
  simp only [guards, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨⟨hD, hC⟩, hnode⟩
    exact ⟨fun i => (axisGuards_iff H i).mp ⟨hD i, fun u => (hnode u).1 i⟩,
      fun i => (constraintGuards_iff H i).mp ⟨hC i, fun u => (hnode u).2 i⟩⟩
  · intro Hproj
    have hd (i : Fin m) := (axisGuards_iff H i).mpr (Hproj.diagram i)
    have hc (i : Fin n) := (constraintGuards_iff H i).mpr (Hproj.constraints i)
    exact ⟨⟨fun i => (hd i).1, fun i => (hc i).1⟩,
      fun u => ⟨fun i => (hd i).2 u, fun i => (hc i).2 u⟩⟩

theorem Axis.denseDiagram {A : Axis s r c} {q : Node → Fin s} (H : A.Holds q)
    (dense : DenseMarked (fun u => A.labels.chain (q u) = true)) :
    NamedCutPlan.Diagram A.labels q A.kind := by
  have notFinite {one : Bool} (h : FiniteCutAxis.Diagram A.labels q one A.kind) : False := by
    obtain ⟨x, hx⟩ := dense.inhabited
    obtain ⟨y, hy, hxy⟩ := dense.above x hx
    exact treeLt_irrefl x ((h.shape.unique y x hy hx) ▸ hxy)
  cases h : A.shape with
  | empty => exact (notFinite (show FiniteCutAxis.Diagram A.labels q false A.kind by
      simpa only [Axis.Holds, h] using H)).elim
  | singleton => exact (notFinite (show FiniteCutAxis.Diagram A.labels q true A.kind by
      simpa only [Axis.Holds, h] using H)).elim
  | dense => simpa only [Axis.Holds, h] using H

theorem Axis.finiteDiagram {A : Axis s r c} {q : Node → Fin s} (H : A.Holds q)
    {one : Bool} (h : A.shape = if one then .singleton else .empty) :
    FiniteCutAxis.Diagram A.labels q one A.kind := by
  cases one <;> simpa only [Axis.Holds, h, Bool.false_eq_true, ite_false, ite_true] using H

theorem Projection.finitePair_iff {axes : Fin m → Axis s r c} {checks : Fin n → Constraint s r m c}
    {q : Node → Fin s} {V : Node → Fin r → Node} (P : Projection axes checks q V)
    (i : Fin m) (one a b : Bool) (h : (axes i).shape = if one then .singleton else .empty)
    (g : OrbitPairs.AxisOrder.GapKind) :
    (a, b, g) ∈ FiniteCutAxis.pairs one ↔
      FiniteCutAxis.validCut one a = true ∧ FiniteCutAxis.validCut one b = true ∧
        FiniteCutAxis.PairGap g (FiniteCutAxis.decode (axes i).labels q a)
          (FiniteCutAxis.decode (axes i).labels q b) :=
  (Axis.finiteDiagram (P.diagram i) h).shape.mem_pairs_iff a b g

noncomputable def Projection.checkedAxes {axes : Fin m → Axis s r c} {checks : Fin n → Constraint s r m c}
    {q : Node → Fin s} {V : Node → Fin r → Node} (P : Projection axes checks q V)
    (dense : ∀ i, DenseMarked (fun u => (axes i).labels.chain (q u) = true))
    (i : Fin m) : NamedCutProjection.CheckedAxis s c :=
  NamedCutProjection.CheckedAxis.ofDense (axes i).labels q (axes i).kind
    (Axis.denseDiagram (P.diagram i) (dense i)) (dense i)

/-- The constants used by the bound and extremum checks give the same orbit
table as the interpreted cuts on the marked dense axes. -/
theorem mem_enumerate_iff {axes : Fin m → Axis s r c} {checks : Fin n → Constraint s r m c}
    {q : Node → Fin s} {V : Node → Fin r → Node} (P : Projection axes checks q V)
    (dense : ∀ i, DenseMarked (fun u => (axes i).labels.chain (q u) = true))
    (prec : Fin c → Node) (sorted : PrecedenceSlots.Sorted prec) {k : Nat}
    (o : CutOrbits.FreeOrbit k m c) :
    o ∈ CutPairCheck.enumerate (fun i => CutPairCheck.Table.fromKinds (axes i).kind) ↔
      ∃ x, CutOrbits.freeOrbitOf (NamedCutProjection.axisConstants (P.checkedAxes dense) prec sorted) x = o := by
  exact NamedCutProjection.mem_enumerate_iff (P.checkedAxes dense) prec sorted o

/-- Attach all named-cut and coordinate checks in one query allocation. -/
def isNonempty (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c)
    (A : GenTreeRegAuto s r d) : Bool :=
  QueryAllocation.isNonempty A (guards axes checks) (requests axes checks)

theorem isNonempty_iff (axes : Fin m → Axis s r c) (checks : Fin n → Constraint s r m c)
    (A : GenTreeRegAuto s r d) :
    isNonempty axes checks A = true ↔
      ∃ (q : Node → State s m c n) (V : Values r m c n),
        A.ValidRun (baseStates q) (baseValues V) ∧
        A.GenBuchiAccepts (baseStates q) (baseValues V) ∧
        Verified axes checks q V ∧ Projection axes checks (baseStates q) (baseValues V) := by
  rw [isNonempty, QueryAllocation.isNonempty_iff]
  constructor
  · rintro ⟨q, V, hr, hb, hroot, hn, hex, hloc⟩
    let hv : Verified axes checks q V := ⟨hex, hloc⟩
    exact ⟨q, V, hr, hb, hv, (guards_iff_projection hv).mp ⟨hroot, hn⟩⟩
  · rintro ⟨q, V, hr, hb, hv, hproj⟩
    obtain ⟨hroot, hn⟩ := (guards_iff_projection hv).mpr hproj
    exact ⟨q, V, hr, hb, hroot, hn, hv.exact, hv.localRun⟩

theorem registerBudget (r m c n : Nat) : Registers r (Slots m c n) = r + 63 * (m * c) + 14 * m + 35 * n := by
  change r + (m * (c * 9 + 2) + n * 5) * 7 = _
  rw [Nat.mul_add, ← Nat.mul_assoc m c 9]
  omega

theorem stateBudget (s m c n : Nat) : States s (Slots m c n) ≤ s * 2 ^ (72 * (m * c) + 16 * m + 40 * n) := by
  have h := states_bound s (Slots m c n)
  have he : 8 * Slots m c n = 72 * (m * c) + 16 * m + 40 * n := by
    change 8 * (m * (c * 9 + 2) + n * 5) = _
    rw [Nat.mul_add m, ← Nat.mul_assoc m c 9]
    omega
  simpa only [he] using h

end FO2PO.ProtectedCutPlan
