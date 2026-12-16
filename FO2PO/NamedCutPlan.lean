import FO2PO.QueryAllocation
import FO2PO.CutPairCheck

/-! The named-cut part of the protected-tree query program. -/
namespace FO2PO.NamedCutPlan

open ModelPrep TreeRegisters TreeQueryCompiler TreeQueries QueryAllocation
open CutOrbits OrbitPairs
open Reconstruction (Included Below)

structure Labels (s c : Nat) where
  chain : Fin s → Bool
  member : Fin c → Fin s → Bool

variable {s r d c : Nat}

def insideB (L : Labels s c) (i : Fin c) (p : Fin s) : Bool :=
  L.chain p && L.member i p

def outsideB (L : Labels s c) (i : Fin c) (p : Fin s) : Bool :=
  L.chain p && !L.member i p

def inside (L : Labels s c) (q : Node → Fin s) (i : Fin c) (u : Node) : Prop :=
  insideB L i (q u) = true

def outside (L : Labels s c) (q : Node → Fin s) (i : Fin c) (u : Node) : Prop :=
  outsideB L i (q u) = true

def diffB (L : Labels s c) (i j : Fin c) (p : Fin s) : Bool :=
  L.chain p && !L.member i p && L.member j p

def diff (L : Labels s c) (q : Node → Fin s) (i j : Fin c) (u : Node) : Prop :=
  diffB L i j (q u) = true

theorem diff_iff (L : Labels s c) (q : Node → Fin s) (i j : Fin c) (u : Node) :
    diff L q i j u ↔ inside L q j u ∧ ¬ inside L q i u := by
  unfold diff diffB inside insideB
  cases L.chain (q u) <;> cases L.member i (q u) <;> cases L.member j (q u) <;> decide

def Initial (L : Labels s c) (q : Node → Fin s) (i : Fin c) : Prop :=
  ∀ u v, L.chain (q u) = true → inside L q i v → treeLt u v → inside L q i u

def hasGreatest (P : Node → Prop) : Prop :=
  ∃ u, P u ∧ ∀ v, P v → ¬ treeLt u v

def hasLeast (P : Node → Prop) : Prop :=
  ∃ u, P u ∧ ∀ v, P v → ¬ treeLt v u

/-- The endpoint and existence facts checked for a named segment. -/
def KindSpec (L : Labels s c) (q : Node → Fin s) (i : Fin c) (k : CutKind) : Prop :=
  match k with
  | .empty => ¬ ∃ u, inside L q i u
  | .full => ¬ ∃ u, outside L q i u
  | .beforePoint => hasLeast (outside L q i)
  | .throughPoint => hasGreatest (inside L q i)
  | .irrational =>
    (∃ u, inside L q i u) ∧ (∃ u, outside L q i u) ∧
      ¬ hasGreatest (inside L q i) ∧ ¬ hasLeast (outside L q i)

def next (i : Fin c) : Option (Fin c) :=
  if h : i.val + 1 < c then some ⟨i.val + 1, h⟩ else none

theorem next_eq_some {i j : Fin c} : next i = some j ↔ i.val + 1 = j.val := by
  by_cases h : i.val + 1 < c
  · simp [next, h, Fin.ext_iff]
  · simp only [next, h, dite_false, reduceCtorEq, false_iff]
    omega

structure Shape (kind : Fin c → CutKind) : Prop where
  empty_named : ∃ i, kind i = .empty
  full_named : ∃ i, kind i = .full
  before_mate : ∀ i, kind i = .beforePoint → ∃ j, next i = some j ∧ kind j = .throughPoint
  through_mate : ∀ j, kind j = .throughPoint → ∃ i, next i = some j ∧ kind i = .beforePoint

def shapeCheck (kind : Fin c → CutKind) : Bool :=
  ((List.finRange c).any fun i => decide (kind i = .empty)) &&
  ((List.finRange c).any fun i => decide (kind i = .full)) &&
  ((List.finRange c).all fun i =>
    !decide (kind i = .beforePoint) ||
      ((List.finRange c).any fun j => decide (next i = some j ∧ kind j = .throughPoint))) &&
  ((List.finRange c).all fun j =>
    !decide (kind j = .throughPoint) ||
      ((List.finRange c).any fun i => decide (next i = some j ∧ kind i = .beforePoint)))

theorem shapeCheck_iff (kind : Fin c → CutKind) : shapeCheck kind = true ↔ Shape kind := by
  simp only [shapeCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and, true_implies,
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨hE, hF⟩, hB⟩, hT⟩
    exact ⟨hE, hF, fun i hi => (hB i).resolve_left (fun hn => hn hi),
      fun j hj => (hT j).resolve_left (fun hn => hn hj)⟩
  · intro h
    classical
    refine ⟨⟨⟨h.empty_named, h.full_named⟩, ?_⟩, ?_⟩
    · intro i
      by_cases hi : kind i = .beforePoint
      · exact Or.inr (h.before_mate i hi)
      · exact Or.inl hi
    · intro j
      by_cases hj : kind j = .throughPoint
      · exact Or.inr (h.through_mate j hj)
      · exact Or.inl hj

/-- The semantic obligations when the cut-label checks pass. -/
structure Diagram (L : Labels s c) (q : Node → Fin s) (kind : Fin c → CutKind) : Prop where
  shape : Shape kind
  initial : ∀ i, Initial L q i
  kinds : ∀ i, KindSpec L q i (kind i)
  step : ∀ i j, next i = some j →
    Included (inside L q i) (inside L q j) ∧ ∃ u, diff L q i j u
  mate : ∀ i j, next i = some j → kind i = .beforePoint →
    ∀ u v, diff L q i j u → diff L q i j v → u = v

abbrev Slots (c : Nat) := c * 9

def index (i : Fin c) (j : Fin 9) : Fin (Slots c) :=
  ⟨i.val * 9 + j.val, by change i.val * 9 + j.val < c * 9; have := i.isLt; have := j.isLt; omega⟩

private def presence (scope : Scope) (mask : Fin s → (Fin k → Bool) → Bool) :
    Request s r k :=
  ⟨scope, false, fun _ _ => true, none, mask⟩

private def scope : Fin 9 → Scope
  | 0 => .side .before
  | 1 => .side .after
  | 8 => .side .before
  | _ => .whole

private def mask (atSlot : Fin (Slots c) → Fin k) (L : Labels s c) (i : Fin c) :
    Fin 9 → Fin s → (Fin k → Bool) → Bool
  | 0 => fun p _ => outsideB L i p
  | 1 => fun p _ => insideB L i p
  | 2 => fun p _ => insideB L i p
  | 3 => fun p _ => outsideB L i p
  | 4 => fun p a => insideB L i p && !a (atSlot (index i 1))
  | 5 => fun p a => outsideB L i p && !a (atSlot (index i 0))
  | 6 => fun p _ => (next i).elim false (fun j => diffB L j i p)
  | _ => fun p _ => (next i).elim false (fun j => diffB L i j p)

private def request (atSlot : Fin (Slots c) → Fin k) (L : Labels s c) (i : Fin c) (j : Fin 9) : Request s r k :=
  presence (scope j) (mask atSlot L i j)

/-- Place this axis in a larger query table, including its answer dependencies. -/
def requestsAt (atSlot : Fin (Slots c) → Fin k) (L : Labels s c) (i : Fin (Slots c)) : Request s r k :=
  request atSlot L ⟨i.val / 9, by have := i.isLt; change i.val < c * 9 at this; omega⟩
    ⟨i.val % 9, Nat.mod_lt _ (by decide)⟩

@[simp] private theorem requestsAt_index (atSlot : Fin (Slots c) → Fin k) (L : Labels s c) (i : Fin c) (j : Fin 9) :
    requestsAt (r := r) atSlot L (index i j) = request atSlot L i j := by
  have hd : (⟨(index i j).val / 9, by have := i.isLt; have := j.isLt; dsimp [index]; omega⟩ :
      Fin c) = i := Fin.ext (by dsimp [index]; have := j.isLt; omega)
  have hm : (⟨(index i j).val % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = j :=
    Fin.ext (by dsimp [index]; have := j.isLt; omega)
  unfold requestsAt
  rw [hd, hm]

def requests (L : Labels s c) : Fin (Slots c) → Request s r (Slots c) :=
  requestsAt id L

theorem requestsAt_readsEarlier (atSlot : Fin (Slots c) → Fin k) (L : Labels s c)
    (mono : ∀ a b : Fin (Slots c), a.val < b.val → (atSlot a).val < (atSlot b).val)
    (slot : Fin (Slots c)) : ReadsEarlier (requestsAt (r := r) atSlot L slot) (atSlot slot) := by
  let i : Fin c := ⟨slot.val / 9, by have := slot.isLt; change slot.val < c * 9 at this; omega⟩
  let j : Fin 9 := ⟨slot.val % 9, Nat.mod_lt _ (by decide)⟩
  have e : index i j = slot := Fin.ext (by dsimp [index, i, j]; omega)
  rw [← e, requestsAt_index]
  intro p a b agree
  have all : ∀ t : Fin 9, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by
    decide
  rcases all j with h | h | h | h | h | h | h | h | h
  all_goals rw [h] at agree ⊢
  all_goals try exact ⟨rfl, rfl⟩
  · have same := agree (atSlot (index i 1)) (mono _ _ (by change i.val * 9 + 1 < i.val * 9 + 4; omega))
    simp only [request, presence, mask, same, and_self]
  · have same := agree (atSlot (index i 0)) (mono _ _ (by change i.val * 9 + 0 < i.val * 9 + 5; omega))
    simp only [request, presence, mask, same, and_self]

private def kindCheck (k : CutKind) (inside outside greatest least : Bool) : Bool :=
  match k with
  | .empty => !inside
  | .full => !outside
  | .beforePoint => least
  | .throughPoint => greatest
  | .irrational => inside && outside && !greatest && !least

def guards (L : Labels s c) (kind : Fin c → CutKind) : Guards s (Slots c) where
  root _ ann := shapeCheck kind && (List.finRange c).all (fun i =>
    kindCheck (kind i) (ann (index i 2)).answer (ann (index i 3)).answer
      (ann (index i 4)).answer (ann (index i 5)).answer &&
    ((next i).elim true (fun _ => !(ann (index i 6)).answer && (ann (index i 7)).answer)))
  node p ann := (List.finRange c).all (fun i =>
    (!insideB L i p || !(ann (index i 0)).answer) &&
    ((next i).elim true (fun j =>
      !decide (kind i = .beforePoint) || !diffB L i j p || !(ann (index i 8)).answer)))

def guardsAt (atSlot : Fin (Slots c) → Fin k) (L : Labels s c) (kind : Fin c → CutKind) :
    Guards s k where
  root p ann := (guards L kind).root p (ann ∘ atSlot)
  node p ann := (guards L kind).node p (ann ∘ atSlot)

abbrev State (s c : Nat) := Fin (States s (Slots c))
abbrev Values (r c : Nat) := Node → Fin (Registers r (Slots c)) → Node

structure Verified (L : Labels s c) (q : Node → State s c) (V : Values r c) : Prop where
  exact : TreeExtrema.Exact (layout (table (requests (r := r) L))) V
  localRun : ∀ j, LocalRun (table (requests (r := r) L) j) q V ∧ Breaks (table (requests (r := r) L) j) q

/-- A placed axis only relies on the entries assigned to it; other entries
may check independent constraints in the same run. -/
structure VerifiedAt (atSlot : Fin (Slots c) → Fin k) (L : Labels s c)
    (qs : Fin k → Query (States s k) (Registers r k))
    (q : Node → Fin (States s k)) (V : Node → Fin (Registers r k) → Node) : Prop where
  exact : TreeExtrema.Exact (layout qs) V
  localRun : ∀ j, LocalRun (qs j) q V ∧ Breaks (qs j) q
  placed : ∀ j, qs (atSlot j) = query (requestsAt (r := r) atSlot L j) (atSlot j)

private theorem raw_answer {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) (i : Fin c) (j : Fin 9) (u : Node) :
    answer (q u) (atSlot (index i j)) = true ↔ ∃ t,
      (request (r := r) atSlot L i j).mask (source (q t)) (answer (q t)) = true ∧
      (request (r := r) atSlot L i j).scope.contains u t := by
  let req := request (r := r) atSlot L i j
  let atIdx := atSlot (index i j)
  have placed : qs atIdx = query req atIdx := by
    simpa only [atIdx, req, requestsAt_index] using H.placed (index i j)
  have hEq := placed.trans (query_presence req atIdx rfl)
  have he := existence_answer_iff req.scope _ _ atIdx hEq
    (H.localRun atIdx).1 (H.localRun atIdx).2 H.exact u
  simpa only [placed, query_answer_eq] using he

private theorem no_answer {b : Bool} {P : Prop} (h : b = true ↔ P) :
    b = false ↔ ¬ P := by
  rw [← h]
  cases b <;> decide

private theorem prefix_outside {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) (i : Fin c) (u : Node) :
    answer (q u) (atSlot (index i 0)) = true ↔ ∃ t, outside L (baseStates q) i t ∧ treeLt t u := by
  exact raw_answer H i 0 u

private theorem suffix_inside {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) (i : Fin c) (u : Node) :
    answer (q u) (atSlot (index i 1)) = true ↔ ∃ t, inside L (baseStates q) i t ∧ treeLt u t := by
  exact raw_answer H i 1 u

private theorem exists_inside {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) (i : Fin c) (u : Node) :
    answer (q u) (atSlot (index i 2)) = true ↔ ∃ t, inside L (baseStates q) i t := by
  simpa only [request, presence, scope, mask, Scope.contains, and_true, inside, baseStates] using raw_answer H i 2 u

private theorem exists_outside {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) (i : Fin c) (u : Node) :
    answer (q u) (atSlot (index i 3)) = true ↔ ∃ t, outside L (baseStates q) i t := by
  simpa only [request, presence, scope, mask, Scope.contains, and_true, outside, baseStates] using raw_answer H i 3 u

private theorem greatest_answer {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) (i : Fin c) (u : Node) :
    answer (q u) (atSlot (index i 4)) = true ↔ hasGreatest (inside L (baseStates q) i) := by
  rw [raw_answer H i 4 u]
  simp only [request, presence, scope, mask, Scope.contains, and_true, Bool.and_eq_true,
    Bool.not_eq_true', no_answer (suffix_inside H i _), hasGreatest, not_exists, not_and]
  rfl

private theorem least_answer {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) (i : Fin c) (u : Node) :
    answer (q u) (atSlot (index i 5)) = true ↔ hasLeast (outside L (baseStates q) i) := by
  rw [raw_answer H i 5 u]
  simp only [request, presence, scope, mask, Scope.contains, and_true, Bool.and_eq_true,
    Bool.not_eq_true', no_answer (prefix_outside H i _), hasLeast, not_exists, not_and]
  rfl

private theorem backward_diff {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) {i j : Fin c} (hn : next i = some j) (u : Node) :
    answer (q u) (atSlot (index i 6)) = true ↔ ∃ t, diff L (baseStates q) j i t := by
  simpa only [request, presence, scope, mask, Scope.contains, and_true, hn, Option.elim_some, diff, baseStates]
    using raw_answer H i 6 u

private theorem forward_diff {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) {i j : Fin c} (hn : next i = some j) (u : Node) :
    answer (q u) (atSlot (index i 7)) = true ↔ ∃ t, diff L (baseStates q) i j t := by
  simpa only [request, presence, scope, mask, Scope.contains, and_true, hn, Option.elim_some, diff, baseStates]
    using raw_answer H i 7 u

private theorem prefix_diff {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) {i j : Fin c} (hn : next i = some j) (u : Node) :
    answer (q u) (atSlot (index i 8)) = true ↔ ∃ t, diff L (baseStates q) i j t ∧ treeLt t u := by
  simpa only [request, presence, scope, mask, Scope.contains, Side.inside, hn, Option.elim_some, diff, baseStates]
    using raw_answer H i 8 u

private theorem kind_check_iff {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) (i : Fin c) (k : CutKind) (u : Node) :
    kindCheck k (answer (q u) (atSlot (index i 2))) (answer (q u) (atSlot (index i 3)))
      (answer (q u) (atSlot (index i 4))) (answer (q u) (atSlot (index i 5))) = true ↔
      KindSpec L (baseStates q) i k := by
  cases k <;> simp only [kindCheck, KindSpec, Bool.and_eq_true, Bool.not_eq_true',
    exists_inside H, exists_outside H, greatest_answer H, least_answer H,
    no_answer (exists_inside H i u), no_answer (exists_outside H i u),
    no_answer (greatest_answer H i u), no_answer (least_answer H i u), and_assoc]

private theorem initial_iff {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) (i : Fin c) :
    (∀ u, inside L (baseStates q) i u → answer (q u) (atSlot (index i 0)) = false) ↔
      Initial L (baseStates q) i := by
  constructor
  · intro h u v hch hv huv
    have hn := (no_answer (prefix_outside H i v)).mp (h v hv)
    change L.chain (source (q u)) = true at hch
    change insideB L i (source (q u)) = true
    unfold insideB
    have hmem : L.member i (source (q u)) = true := by
      cases hm : L.member i (source (q u))
      · exact (hn ⟨u, by simp [outside, outsideB, baseStates, hch, hm], huv⟩).elim
      · rfl
    simp [hch, hmem]
  · intro h v hv
    apply (no_answer (prefix_outside H i v)).mpr
    rintro ⟨u, hu, huv⟩
    have hout : L.chain (source (q u)) = true ∧ L.member i (source (q u)) = false := by
      simpa only [outside, outsideB, baseStates, Bool.and_eq_true, Bool.not_eq_true'] using hu
    have hin : L.chain (source (q u)) = true ∧ L.member i (source (q u)) = true := by
      simpa only [inside, insideB, baseStates, Bool.and_eq_true] using h u v hout.1 hv huv
    rw [hout.2] at hin
    exact Bool.noConfusion hin.2

private theorem strict_step_iff {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) {i j : Fin c} (hn : next i = some j) :
    (answer (q []) (atSlot (index i 6)) = false ∧ answer (q []) (atSlot (index i 7)) = true) ↔
      Included (inside L (baseStates q) i) (inside L (baseStates q) j) ∧
        ∃ u, diff L (baseStates q) i j u := by
  rw [no_answer (backward_diff H hn []), forward_diff H hn []]
  refine and_congr ?_ Iff.rfl
  simp only [diff_iff, not_exists, not_and, Classical.not_not, Included]

private theorem unique_diff_iff {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) {i j : Fin c} (hn : next i = some j) :
    (∀ u, diff L (baseStates q) i j u → answer (q u) (atSlot (index i 8)) = false) ↔
      ∀ u v, diff L (baseStates q) i j u → diff L (baseStates q) i j v → u = v := by
  simp only [no_answer (prefix_diff H hn _), not_exists, not_and]
  constructor
  · intro h u v hu hv
    rcases treeLt_total u v with he | hl | hr
    · exact he
    · exact (h v hv u hu hl).elim
    · exact (h u hu v hv hr).elim
  · intro h u hu v hv
    rw [h v u hv hu]
    exact treeLt_irrefl _

theorem guardsAt_iff_diagram {L : Labels s c} {atSlot : Fin (Slots c) → Fin k}
    {q : Node → Fin (States s k)} {V : Node → Fin (Registers r k) → Node}
    {qs : Fin k → Query (States s k) (Registers r k)}
    (H : VerifiedAt atSlot L qs q V) (kind : Fin c → CutKind) :
    ((guardsAt atSlot L kind).root (source (q [])) (annotation (q [])) = true ∧
      ∀ u, (guardsAt atSlot L kind).node (source (q u)) (annotation (q u)) = true) ↔
      Diagram L (baseStates q) kind := by
  have ann (p : Fin (States s k)) (j : Fin k) : (annotation p j).answer = answer p j := rfl
  simp only [guardsAt, guards, Function.comp_apply, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    shapeCheck_iff, ann, kind_check_iff H, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hshape, hroot⟩, hnode⟩
    refine ⟨hshape, ?_, fun i => (hroot i).1, ?_, ?_⟩
    · intro i
      apply (initial_iff H i).mp
      intro u hi
      change insideB L i (source (q u)) = true at hi
      exact ((hnode u i).1).resolve_left (fun hn => by rw [hi] at hn; cases hn)
    · intro i j hn
      have h := (hroot i).2
      rw [hn] at h
      simp only [Option.elim_some, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact (strict_step_iff H hn).mp h
    · intro i j hn hk
      apply (unique_diff_iff H hn).mp
      intro u hu
      have h := (hnode u i).2
      rw [hn] at h
      change diffB L i j (source (q u)) = true at hu
      simpa [hk, hu] using h
  · intro h
    refine ⟨⟨h.shape, fun i => ⟨h.kinds i, ?_⟩⟩, ?_⟩
    · cases e : next i with
      | none => rfl
      | some j =>
        obtain ⟨h6, h7⟩ := (strict_step_iff H e).mpr (h.step i j e)
        simpa only [Option.elim_some, Bool.and_eq_true, Bool.not_eq_true', ann] using And.intro h6 h7
    · intro u i
      constructor
      · cases hi : insideB L i (source (q u))
        · exact Or.inl rfl
        · exact Or.inr ((initial_iff H i).mpr (h.initial i) u hi)
      · cases e : next i with
        | none => rfl
        | some j =>
          by_cases hk : kind i = .beforePoint
          · cases hd : diffB L i j (source (q u))
            · simp [hk, hd]
            · have h8 := (unique_diff_iff H e).mpr (h.mate i j e hk) u hd
              simp [hk, hd, answer] at h8 ⊢
              exact h8
          · simp [hk]

theorem guards_iff_diagram {L : Labels s c} {q : Node → State s c} {V : Values r c}
    (H : Verified L q V) (kind : Fin c → CutKind) :
    ((guards L kind).root (source (q [])) (annotation (q [])) = true ∧
      ∀ u, (guards L kind).node (source (q u)) (annotation (q u)) = true) ↔
      Diagram L (baseStates q) kind := by
  let placed : VerifiedAt id L (table (requests (r := r) L)) q V :=
    ⟨H.exact, H.localRun, fun _ => rfl⟩
  exact guardsAt_iff_diagram placed kind

/-- The original automaton with the cut-label query program attached. -/
def isNonempty (L : Labels s c) (kind : Fin c → CutKind)
    (A : GenTreeRegAuto s r d) : Bool :=
  QueryAllocation.isNonempty A (guards L kind) (requests L)

theorem isNonempty_iff (L : Labels s c) (kind : Fin c → CutKind) (A : GenTreeRegAuto s r d) :
    isNonempty L kind A = true ↔
      ∃ (q : Node → State s c) (V : Values r c),
        A.ValidRun (baseStates q) (baseValues V) ∧
        A.GenBuchiAccepts (baseStates q) (baseValues V) ∧
        Verified L q V ∧ Diagram L (baseStates q) kind := by
  rw [isNonempty, QueryAllocation.isNonempty_iff]
  constructor
  · rintro ⟨q, V, hr, hb, hroot, hn, hex, hloc⟩
    let hv : Verified L q V := ⟨hex, hloc⟩
    exact ⟨q, V, hr, hb, hv, (guards_iff_diagram hv kind).mp ⟨hroot, hn⟩⟩
  · rintro ⟨q, V, hr, hb, hv, hD⟩
    obtain ⟨hroot, hn⟩ := (guards_iff_diagram hv kind).mpr hD
    exact ⟨q, V, hr, hb, hroot, hn, hv.exact, hv.localRun⟩

theorem registerBudget (r c : Nat) : Registers r (Slots c) = r + 63 * c := by
  change r + c * 9 * 7 = _
  omega

theorem stateBudget (s c : Nat) : States s (Slots c) ≤ s * 2 ^ (72 * c) := by
  have h := states_bound s (Slots c)
  have he : 8 * Slots c = 72 * c := by change 8 * (c * 9) = 72 * c; omega
  simpa only [he] using h

end FO2PO.NamedCutPlan
