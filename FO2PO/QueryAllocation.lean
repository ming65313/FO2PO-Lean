import FO2PO.TreeQueryCompiler

/-! Allocate register and control-state coordinates for a finite query program. -/

namespace FO2PO.QueryAllocation

open TreeRegisters TreeQueryCompiler TreeQueries BuchiTree

/-- The input of a query contains only its semantic operands. Filters may
read the original label and the answer bits of the entire query table. -/
structure Request (s r k : Nat) where
  scope : Scope
  lower : Bool
  weak : Fin s → (Fin k → Bool) → Bool
  operands : Option (Fin r × Fin r)
  mask : Fin s → (Fin k → Bool) → Bool

/-- A request at slot `i` only needs the answers in slots before `i`. -/
def ReadsEarlier (req : Request s r k) (i : Fin k) : Prop :=
  ∀ p (a b : Fin k → Bool), (∀ j, j.val < i.val → a j = b j) →
    req.mask p a = req.mask p b ∧ req.weak p a = req.weak p b

/-- One control digit per query: a pointer direction and six Boolean flags. -/
structure Annotation where
  pointer : AttainDir
  subtreeHit : Bool
  outsideHit : Bool
  intermediateHit : Bool
  resultHit : Bool
  answer : Bool
  entryBreak : Bool
  deriving DecidableEq

private def directionCode : AttainDir → Nat
  | .here => 0
  | .left => 1
  | .right => 2

private def readDirection (n : Nat) : AttainDir :=
  if n = 0 then .here else if n = 1 then .left else .right

private theorem directionCode_lt (d : AttainDir) : directionCode d < 3 := by
  cases d <;> decide

private theorem decode_directionCode (d : AttainDir) : readDirection (directionCode d) = d := by
  cases d <;> rfl

private def Annotation.bits (a : Annotation) : Fin 6 → Fin 2
  | ⟨0, _⟩ => ⟨a.subtreeHit.toNat, by cases a.subtreeHit <;> decide⟩
  | ⟨1, _⟩ => ⟨a.outsideHit.toNat, by cases a.outsideHit <;> decide⟩
  | ⟨2, _⟩ => ⟨a.intermediateHit.toNat, by cases a.intermediateHit <;> decide⟩
  | ⟨3, _⟩ => ⟨a.resultHit.toNat, by cases a.resultHit <;> decide⟩
  | ⟨4, _⟩ => ⟨a.answer.toNat, by cases a.answer <;> decide⟩
  | ⟨5, _⟩ => ⟨a.entryBreak.toNat, by cases a.entryBreak <;> decide⟩

private def Annotation.encode (a : Annotation) : Fin 192 :=
  ⟨64 * directionCode a.pointer + (packBase 2 6 a.bits).val,
    by have := directionCode_lt a.pointer; have := (packBase 2 6 a.bits).isLt; omega⟩

private def Annotation.decode (a : Fin 192) : Annotation :=
  let bits := unpackBase 2 6 (by decide) ⟨a.val % 64, Nat.mod_lt _ (by decide)⟩
  let get := fun i => (bits i).val == 1
  ⟨readDirection (a.val / 64), get 0, get 1, get 2, get 3, get 4, get 5⟩

private theorem Annotation.decode_encode (a : Annotation) : decode a.encode = a := by
  have hp := (packBase 2 6 a.bits).isLt
  have hd : a.encode.val / 64 = directionCode a.pointer := by
    change (64 * directionCode a.pointer + (packBase 2 6 a.bits).val) / 64 = _
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hp, Nat.add_zero]
  have hm : (⟨a.encode.val % 64, Nat.mod_lt _ (by decide)⟩ : Fin (2 ^ 6)) =
      packBase 2 6 a.bits := by
    apply Fin.ext
    change (64 * directionCode a.pointer + (packBase 2 6 a.bits).val) % 64 = _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  cases a with
  | mk d a b c e f g =>
    simp only [decode, hd, hm, decode_directionCode, unpackBase_packBase, bits]
    cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> cases g <;> rfl

abbrev States (s k : Nat) := s * 192 ^ k
abbrev Registers (r k : Nat) := r + k * 7

def source {s k : Nat} (p : Fin (States s k)) : Fin s :=
  ⟨p.val / 192 ^ k, Nat.div_lt_of_lt_mul (by
    have hp := p.isLt
    change p.val < s * 192 ^ k at hp
    rwa [Nat.mul_comm])⟩

def annotation {s k : Nat} (p : Fin (States s k)) (i : Fin k) : Annotation :=
  Annotation.decode (unpackBase 192 k (by decide)
    ⟨p.val % (192 ^ k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ i)

def state {s k : Nat} (q : Fin s) (a : Fin k → Annotation) : Fin (States s k) :=
  let n := 192 ^ k
  let c := packBase 192 k (fun i => (a i).encode)
  ⟨n * q.val + c.val, by
    have hb := Nat.mul_le_mul_left n q.isLt
    rw [Nat.mul_succ] at hb
    have hc := c.isLt
    change n * q.val + c.val < s * n
    rw [Nat.mul_comm s n]
    omega⟩

@[simp] theorem source_state {s k : Nat} (q : Fin s) (a : Fin k → Annotation) :
    source (state q a) = q := by
  apply Fin.ext
  change (192 ^ k * q.val + (packBase 192 k fun i => (a i).encode).val) / 192 ^ k = _
  rw [Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero]

@[simp] theorem annotation_state {s k : Nat} (q : Fin s) (a : Fin k → Annotation) (i : Fin k) :
    annotation (state q a) i = a i := by
  have hc : (⟨(state q a).val % 192 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (192 ^ k)) =
      packBase 192 k (fun i => (a i).encode) := by
    apply Fin.ext
    change (192 ^ k * q.val + (packBase 192 k fun i => (a i).encode).val) % 192 ^ k = _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Fin.isLt _)]
  rw [annotation, hc, unpackBase_packBase, Annotation.decode_encode]

def original {r : Nat} (k : Nat) (i : Fin r) : Fin (Registers r k) :=
  i.castAdd (k * 7)

/-- The seven register slots used by a query are disjoint from every other
query's slots and from the original registers. -/
def register {k : Nat} (r : Nat) (i : Fin k) (slot : Fin 7) : Fin (Registers r k) :=
  ⟨r + i.val * 7 + slot.val, by
    change r + i.val * 7 + slot.val < r + k * 7
    have := i.isLt
    have := slot.isLt
    omega⟩

theorem register_disjoint {r k : Nat} (i : Fin r) (j : Fin k) (b : Fin 7) :
    original k i ≠ register r j b := by
  intro e
  have hv := congrArg Fin.val e
  change i.val = r + j.val * 7 + b.val at hv
  have := i.isLt
  omega

theorem register_inj {r k : Nat} {i j : Fin k} {a b : Fin 7}
    (h : register r i a = register r j b) : i = j ∧ a = b := by
  have hv := congrArg Fin.val h
  change r + i.val * 7 + a.val = r + j.val * 7 + b.val at hv
  have ha := a.isLt
  have hb := b.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

def answer {s k : Nat} (p : Fin (States s k)) (i : Fin k) : Bool :=
  (annotation p i).answer

def storage {s r k : Nat} (i : Fin k) : Query (States s k) (Registers r k) where
  scope := .whole
  lower := false
  weak _ := true
  value := register r i 0
  threshold := register r i 0
  sentinel := register r i 0
  masked := register r i 1
  subtreeLo := register r i 2
  subtreeHi := register r i 3
  outside := register r i 4
  intermediate := register r i 5
  result := register r i 6
  mask _ := false
  subtreeHit p := (annotation p i).subtreeHit
  outsideHit p := (annotation p i).outsideHit
  intermediateHit p := (annotation p i).intermediateHit
  resultHit p := (annotation p i).resultHit
  answer p := answer p i
  pointer p := (annotation p i).pointer
  entryBreak p := (annotation p i).entryBreak

def query (req : Request s r k) (i : Fin k) : Query (States s k) (Registers r k) :=
  let filter := fun p => req.mask (source p) (answer p)
  match req.operands with
  | none => existence req.scope filter (storage i)
  | some (value, threshold) => { storage i with
      scope := req.scope
      lower := req.lower
      weak p := req.weak (source p) (answer p)
      value := original k value
      threshold := original k threshold
      mask := filter }

def table (requests : Fin k → Request s r k) (i : Fin k) :
    Query (States s k) (Registers r k) :=
  query (requests i) i

theorem query_presence (req : Request s r k) (i : Fin k) (h : req.operands = none) :
    query req i = existence req.scope (fun p => req.mask (source p) (answer p)) (storage i) := by
  simp [query, h]

theorem query_compare (req : Request s r k) (i : Fin k) (v t : Fin r) (h : req.operands = some (v, t)) :
    query req i = { storage i with
      scope := req.scope
      lower := req.lower
      weak p := req.weak (source p) (answer p)
      value := original k v
      threshold := original k t
      mask p := req.mask (source p) (answer p) } := by
  simp [query, h]

theorem query_answer_eq (req : Request s r k) (i : Fin k) (p : Fin (States s k)) :
    (query req i).answer p = answer p i := by
  unfold query
  cases req.operands
  · rfl
  · rename_i pair
    cases pair
    rfl

theorem query_hit_eq (req : Request s r k) (i : Fin k) (p : Fin (States s k)) :
    (query req i).resultHit p = (annotation p i).resultHit := by
  unfold query
  cases req.operands
  · rfl
  · rename_i pair
    cases pair
    rfl

/-- Combine original register values and per-query entries. -/
def valuation {X : Type} {r k : Nat} (base : Fin r → X) (added : Fin k → Fin 7 → X)
    (reg : Fin (Registers r k)) : X :=
  if h : reg.val < r then base ⟨reg.val, h⟩
  else added ⟨(reg.val - r) / 7, by have hreg := reg.isLt; change reg.val < r + k * 7 at hreg; omega⟩
    ⟨(reg.val - r) % 7, Nat.mod_lt _ (by decide)⟩

@[simp] theorem valuation_original {X : Type} {r k : Nat} (base : Fin r → X)
    (added : Fin k → Fin 7 → X) (i : Fin r) :
    valuation base added (original k i) = base i := by
  simp [valuation, original, i.isLt]

@[simp] theorem valuation_register {X : Type} {r k : Nat} (base : Fin r → X)
    (added : Fin k → Fin 7 → X) (i : Fin k) (a : Fin 7) :
    valuation base added (register r i a) = added i a := by
  have hn : ¬ (register r i a).val < r := by
    change ¬ r + i.val * 7 + a.val < r
    omega
  rw [valuation, dite_eq_right hn]
  have ha := a.isLt
  congr 1 <;> apply Fin.ext <;> simp only [register] <;> omega

private def originalWindow {r : Nat} (k : Nat) (i : Fin (3 * r)) : Fin (3 * Registers r k) :=
  if h : i.val < r then blockIdx _ ⟨0, by decide⟩ (original k ⟨i.val, h⟩)
  else if h' : i.val < 2 * r then blockIdx _ ⟨1, by decide⟩ (original k ⟨i.val - r, by omega⟩)
  else blockIdx _ ⟨2, by decide⟩ (original k ⟨i.val - 2 * r, by have := i.isLt; omega⟩)

private theorem combine_project {r k : Nat} (a b c : Fin (Registers r k) → Node) (i : Fin (3 * r)) :
    combine3 a b c (originalWindow k i) =
      combine3 (fun j => a (original k j)) (fun j => b (original k j)) (fun j => c (original k j)) i := by
  by_cases h : i.val < r
  · calc
      _ = a (original k ⟨i.val, h⟩) := by simp only [originalWindow, dite_eq_left h, combine3_block0]
      _ = _ := by simp only [combine3, dite_eq_left h]
  · by_cases h' : i.val < 2 * r
    · calc
        _ = b (original k ⟨i.val - r, by omega⟩) := by
          simp only [originalWindow, dite_eq_right h, dite_eq_left h', combine3_block1]
        _ = _ := by simp only [combine3, dite_eq_right h, dite_eq_left h']
    · calc
        _ = c (original k ⟨i.val - 2 * r, by have := i.isLt; omega⟩) := by
          simp only [originalWindow, dite_eq_right h, dite_eq_right h', combine3_block2]
        _ = _ := by simp only [combine3, dite_eq_right h, dite_eq_right h']

/-- Read the original registers in all three blocks of a query-allocated transition. -/
def projectWindow {r : Nat} (k : Nat) := projectOrderType (originalWindow (r := r) k)

theorem projectWindow_orderType {r k : Nat} (p l h : Fin (Registers r k) → Node) :
    projectWindow k (orderType _ (combine3 p l h)) =
      orderType _ (combine3 (fun i => p (original k i))
        (fun i => l (original k i)) (fun i => h (original k i))) := by
  rw [projectWindow, projectOrderType_orderType]
  congr 1
  exact funext (combine_project p l h)

/-- The root predicate can read global query answers; the node predicate
checks every node. Both may read all query annotations. -/
structure Guards (s k : Nat) where
  root : Fin s → (Fin k → Annotation) → Bool
  node : Fin s → (Fin k → Annotation) → Bool

def baseValues {X : Type} {r k : Nat} (V : Node → Fin (Registers r k) → X) : Node → Fin r → X :=
  fun u i => V u (original k i)

def baseStates {s k : Nat} (q : Node → Fin (States s k)) : Node → Fin s :=
  fun u => source (q u)

/-- Lift the original automaton through the two projections and check
the additional guards on the allocated control labels. -/
def lift (A : GenTreeRegAuto s r d) (G : Guards s k) :
    GenTreeRegAuto (States s k) (Registers r k) d where
  init p v := A.init (source p) (projectOrderType (original k) v) &&
    G.root (source p) (annotation p)
  trans p l h v := A.trans (source p) (source l) (source h) (projectOrderType (originalWindow k) v) &&
    G.node (source p) (annotation p)
  accepts i p v := A.accepts i (source p) (projectOrderType (original k) v)

theorem lift_validRun_iff (A : GenTreeRegAuto s r d) (G : Guards s k)
    (q : Node → Fin (States s k)) (V : Node → Fin (Registers r k) → Node) :
    (lift A G).ValidRun q V ↔ A.ValidRun (baseStates q) (baseValues V) ∧
      G.root (source (q [])) (annotation (q [])) = true ∧
      ∀ u, G.node (source (q u)) (annotation (q u)) = true := by
  simp only [GenTreeRegAuto.ValidRun, lift, projectOrderType_orderType, Bool.and_eq_true,
    baseStates, combine_project]
  constructor
  · rintro ⟨⟨hi, hg⟩, ht⟩
    exact ⟨⟨hi, fun u => (ht u).1⟩, hg, fun u => (ht u).2⟩
  · rintro ⟨⟨hi, ht⟩, hg, hn⟩
    exact ⟨⟨hi, hg⟩, fun u => ⟨ht u, hn u⟩⟩

theorem lift_buchi_iff (A : GenTreeRegAuto s r d) (G : Guards s k)
    (q : Node → Fin (States s k)) (V : Node → Fin (Registers r k) → Node) :
    (lift A G).GenBuchiAccepts q V ↔ A.GenBuchiAccepts (baseStates q) (baseValues V) := by
  simp only [GenTreeRegAuto.GenBuchiAccepts, lift, projectOrderType_orderType]
  rfl

/-- The query table can be executed without manually allocating auxiliary
registers, flags or Büchi conditions. -/
def isNonempty (A : GenTreeRegAuto s r d) (G : Guards s k) (requests : Fin k → Request s r k) : Bool :=
  TreeQueryCompiler.isNonempty (lift A G) (table requests)

theorem isNonempty_iff (A : GenTreeRegAuto s r d) (G : Guards s k) (requests : Fin k → Request s r k) :
    isNonempty A G requests = true ↔
      ∃ (q : Node → Fin (States s k)) (V : Node → Fin (Registers r k) → Node),
        A.ValidRun (baseStates q) (baseValues V) ∧
        A.GenBuchiAccepts (baseStates q) (baseValues V) ∧
        G.root (source (q [])) (annotation (q [])) = true ∧
        (∀ u, G.node (source (q u)) (annotation (q u)) = true) ∧
        TreeExtrema.Exact (layout (table requests)) V ∧
        ∀ i, LocalRun (table requests i) q V ∧ Breaks (table requests i) q := by
  simp only [isNonempty, TreeQueryCompiler.isNonempty_iff, lift_validRun_iff, lift_buchi_iff]
  constructor
  · rintro ⟨q, V, ⟨hA, hg, hn⟩, hb, he, hl⟩
    exact ⟨q, V, hA, hb, hg, hn, he, hl⟩
  · rintro ⟨q, V, hA, hb, hg, hn, he, hl⟩
    exact ⟨q, V, ⟨hA, hg, hn⟩, hb, he, hl⟩

theorem states_bound (s k : Nat) : States s k ≤ s * 2 ^ (8 * k) := by
  unfold States
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_left s (Nat.pow_le_pow_left (by decide) k)

end FO2PO.QueryAllocation
