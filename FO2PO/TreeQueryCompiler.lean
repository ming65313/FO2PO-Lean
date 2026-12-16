import FO2PO.TreeQueries
import FO2PO.TreeExtrema
import FO2PO.Targets

/-! Finite local tests for filtered order queries on a labelled register tree. -/

namespace FO2PO.TreeQueryCompiler

open TreeRegisters TreeQueries ModelPrep OrbitPairs BuchiTree

inductive Scope where
  | whole
  | side (side : TreeQueries.Side)

def Scope.contains : Scope → Node → Node → Prop
  | .whole, _, _ => True
  | .side dir, source, target => dir.inside target source

/-- A query uses preallocated registers and bits in the control state. The
caller can share registers and bits across queries that have the same data. -/
structure Query (s r : Nat) where
  scope : Scope
  lower : Bool
  weak : Fin s → Bool
  value : Fin r
  threshold : Fin r
  sentinel : Fin r
  masked : Fin r
  subtreeLo : Fin r
  subtreeHi : Fin r
  outside : Fin r
  intermediate : Fin r
  result : Fin r
  mask : Fin s → Bool
  subtreeHit : Fin s → Bool
  outsideHit : Fin s → Bool
  intermediateHit : Fin s → Bool
  resultHit : Fin s → Bool
  answer : Fin s → Bool
  pointer : Fin s → AttainDir
  entryBreak : Fin s → Bool

def Query.bound (Q : Query s r) : Fin r :=
  if Q.lower then Q.subtreeLo else Q.subtreeHi

/-- Along a downward step, a break means the step was not the direction
recorded at its parent. Storing this bit in the child makes termination
checkable by an ordinary state Büchi condition. -/
def entryValid (Q : Query s r) (p c : Fin s) (b : Bool) : Prop :=
  Q.entryBreak c = !followsDir (Q.pointer p) b

def orientedOrder (lower : Bool) (O : AxisOrder X) : AxisOrder X :=
  if lower then {
    lt := fun a b => O.lt b a
    irrefl := O.irrefl
    trans := fun h₁ h₂ => O.trans h₂ h₁
    total := fun a b => (O.total b a).elim (fun e => Or.inl e.symm) Or.inr
  } else O

private theorem orientedOrder_lt (lower : Bool) (O : AxisOrder X) (x y : X) :
    (orientedOrder lower O).lt x y ↔ if lower then O.lt y x else O.lt x y := by
  cases lower <;> rfl

private theorem orientedOrder_congr (lower : Bool) (O : AxisOrder X) (P : AxisOrder Y)
    (f : X → Y) (h : ∀ a b, O.lt a b ↔ P.lt (f a) (f b)) (x y : X) :
    (orientedOrder lower O).lt x y ↔ (orientedOrder lower P).lt (f x) (f y) := by
  simp only [orientedOrder_lt]
  cases lower <;> simp [h]

private def natOrder : AxisOrder Nat where
  lt := Nat.lt
  irrefl := Nat.lt_irrefl
  trans := Nat.lt_trans
  total := fun x y => by change x = y ∨ x < y ∨ y < x; omega

/-- Each coordinate in the window denotes the current node, the left child,
or the right child. -/
private def childBlock (b : Bool) : Fin 3 := if b then ⟨2, by decide⟩ else ⟨1, by decide⟩

private abbrev current : Fin 3 := ⟨0, by decide⟩

private def localValue (tuple : Fin (3 * r) → X) (v : Fin 3) (i : Fin r) : X :=
  tuple (blockIdx r v i)

private theorem combine_localValue (V : Node → Fin r → X) (u : Node) (a : Fin r) :
    localValue (combine3 (V u) (V (u ++ [false])) (V (u ++ [true]))) current a = V u a :=
  combine3_block0 _ _ _ a

private theorem combine_localChild (V : Node → Fin r → X) (u : Node) (b : Bool) (a : Fin r) :
    localValue (combine3 (V u) (V (u ++ [false])) (V (u ++ [true]))) (childBlock b) a =
      V (u ++ [b]) a := by
  cases b
  · exact combine3_block1 _ _ _ a
  · exact combine3_block2 _ _ _ a

private def pointSummary (mask : Bool) (x bot : X) : Summary X :=
  if mask then ⟨x, true⟩ else ⟨bot, false⟩

private def threshold (O : AxisOrder X) (weak : Bool) (t : X) (a : Summary X) : Prop :=
  O.lt t a.bound ∨ (weak = true ∧ t = a.bound ∧ a.attained = true)

private def attainedAt (Q : Query s r) (p : Fin s) (child : Bool → Fin s)
    (val bound : Fin 3 → X) : Prop :=
  let here := Q.mask p = true ∧ val current = bound current
  let atLeft := Q.subtreeHit (child false) = true ∧ bound (childBlock false) = bound current
  let atRight := Q.subtreeHit (child true) = true ∧ bound (childBlock true) = bound current
  (Q.subtreeHit p = true →
      (Q.pointer p = .here ∧ here) ∨ (Q.pointer p = .left ∧ atLeft) ∨
        (Q.pointer p = .right ∧ atRight)) ∧
    ((here ∨ atLeft ∨ atRight) → Q.subtreeHit p = true)

private def initTests (Q : Query s r) (p : Fin s) (v : Fin r → X) : Prop :=
  match Q.scope with
  | .whole => v Q.result = v Q.bound ∧ Q.resultHit p = Q.subtreeHit p
  | .side _ => v Q.outside = v Q.sentinel ∧ Q.outsideHit p = false

private def scopeTests (Q : Query s r) (O : AxisOrder X) (p : Fin s) (child : Bool → Fin s)
    (v : Fin 3 → Fin r → X) : Prop :=
  let sub b : Summary X := ⟨v (childBlock b) Q.bound, Q.subtreeHit (child b)⟩
  let out : Summary X := ⟨v current Q.outside, Q.outsideHit p⟩
  let childOut b : Summary X := ⟨v (childBlock b) Q.outside, Q.outsideHit (child b)⟩
  let mid : Summary X := ⟨v current Q.intermediate, Q.intermediateHit p⟩
  let result : Summary X := ⟨v current Q.result, Q.resultHit p⟩
  match Q.scope with
  | .whole =>
    (∀ b, v (childBlock b) Q.result = result.bound ∧ Q.resultHit (child b) = result.attained)
  | .side side =>
    childOut side.near = out ∧
      Merge O out (pointSummary (Q.mask p) (v current Q.value) (v current Q.sentinel)) mid ∧
      Merge O mid (sub side.near) (childOut (!side.near)) ∧
      Merge O out (sub side.near) result

private def localTests (Q : Query s r) (O : AxisOrder X) (p l h : Fin s)
    (tuple : Fin (3 * r) → X) : Prop :=
  let v := localValue tuple
  let child := fun b => if b then h else l
  let cmp := orientedOrder Q.lower O
  (∀ b, v (childBlock b) Q.sentinel = v current Q.sentinel ∧ entryValid Q p (child b) b) ∧
  v current Q.masked = (if Q.mask p then v current Q.value else v current Q.sentinel) ∧
  cmp.le (v current Q.sentinel) (v current Q.value) ∧
  cmp.le (v current Q.sentinel) (v current Q.threshold) ∧
  attainedAt Q p child (fun t => v t Q.value) (fun t => v t Q.bound) ∧
  scopeTests Q cmp p child v ∧
  (Q.answer p = true ↔ threshold cmp (Q.weak p) (v current Q.threshold) ⟨v current Q.result, Q.resultHit p⟩)


private instance [DecidableEq X] (O : AxisOrder X) [DecidableRel O.lt] :
    DecidableRel O.le := fun a b => by
  unfold AxisOrder.le
  infer_instance

private instance [DecidableEq X] (O : AxisOrder X) [DecidableRel O.lt] (a b m : Summary X) :
    Decidable (Merge O a b m) :=
  decidable_of_iff
    (O.le a.bound m.bound ∧ O.le b.bound m.bound ∧ (m.bound = a.bound ∨ m.bound = b.bound) ∧
      (m.attained = true ↔ (a.attained = true ∧ a.bound = m.bound) ∨
        (b.attained = true ∧ b.bound = m.bound)))
    ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩,
      fun h => ⟨h.leftBound, h.rightBound, h.selected, h.attained⟩⟩

private instance [DecidableEq X] (a b : Summary X) : Decidable (a = b) :=
  decidable_of_iff (a.bound = b.bound ∧ a.attained = b.attained)
    ⟨by rcases a with ⟨a, t⟩; rcases b with ⟨b, u⟩; rintro ⟨rfl, rfl⟩; rfl,
      fun h => ⟨congrArg Summary.bound h, congrArg Summary.attained h⟩⟩

private instance (Q : Query s r) (p c : Fin s) (b : Bool) : Decidable (entryValid Q p c b) := by
  unfold entryValid
  infer_instance

private instance [DecidableEq X] (Q : Query s r) (p : Fin s) (child : Bool → Fin s)
    (val bound : Fin 3 → X) : Decidable (attainedAt Q p child val bound) := by
  unfold attainedAt
  infer_instance

private instance [DecidableEq X] (Q : Query s r) (p : Fin s) (v : Fin r → X) :
    Decidable (initTests Q p v) := by
  unfold initTests
  split <;> infer_instance

private instance [DecidableEq X] (Q : Query s r) (O : AxisOrder X) [DecidableRel O.lt]
    (p : Fin s) (child : Bool → Fin s) (v : Fin 3 → Fin r → X) :
    Decidable (scopeTests Q O p child v) := by
  unfold scopeTests
  split <;> infer_instance

private instance (O : AxisOrder X) [DecidableRel O.lt] [DecidableEq X] (weak : Bool)
    (t : X) (a : Summary X) : Decidable (threshold O weak t a) := by
  unfold threshold
  infer_instance

private instance (lower : Bool) (O : AxisOrder X) [DecidableRel O.lt] :
    DecidableRel (orientedOrder lower O).lt := fun a b =>
  decidable_of_iff (if lower then O.lt b a else O.lt a b) (orientedOrder_lt lower O a b).symm

private instance : DecidableRel natOrder.lt := fun a b => inferInstanceAs (Decidable (a < b))

private instance (Q : Query s r) (O : AxisOrder X) [DecidableRel O.lt] [DecidableEq X]
    (p l h : Fin s) (tuple : Fin (3 * r) → X) : Decidable (localTests Q O p l h tuple) := by
  unfold localTests
  infer_instance

private theorem summary_eq_iff {a b : Summary X} :
    a = b ↔ a.bound = b.bound ∧ a.attained = b.attained := by
  cases a; cases b
  simp

private theorem merge_iff (O : AxisOrder X) (a b m : Summary X) :
    Merge O a b m ↔ O.le a.bound m.bound ∧ O.le b.bound m.bound ∧
      (m.bound = a.bound ∨ m.bound = b.bound) ∧
      (m.attained = true ↔ (a.attained = true ∧ a.bound = m.bound) ∨
        (b.attained = true ∧ b.bound = m.bound)) :=
  ⟨fun h => ⟨h.leftBound, h.rightBound, h.selected, h.attained⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

private theorem initTests_congr (Q : Query s r) (p : Fin s) (v : Fin r → X) (w : Fin r → Y)
    (heq : ∀ i j, v i = v j ↔ w i = w j) :
    initTests Q p v ↔ initTests Q p w := by
  unfold initTests
  cases Q.scope <;> simp only [heq]

private theorem localTests_congr (Q : Query s r) (p l h : Fin s)
    (O : AxisOrder X) (P : AxisOrder Y) (a : Fin (3 * r) → X) (b : Fin (3 * r) → Y)
    (heq : ∀ i j, a i = a j ↔ b i = b j)
    (hlt : ∀ i j, O.lt (a i) (a j) ↔ P.lt (b i) (b j)) :
    localTests Q O p l h a ↔ localTests Q P p l h b := by
  have hl (i j : Fin (3 * r)) :
      (orientedOrder Q.lower O).lt (a i) (a j) ↔ (orientedOrder Q.lower P).lt (b i) (b j) := by
    simp only [orientedOrder_lt]
    cases Q.lower <;> simp [hlt]
  have hle (i j : Fin (3 * r)) :
      (orientedOrder Q.lower O).le (a i) (a j) ↔ (orientedOrder Q.lower P).le (b i) (b j) :=
    or_congr (heq ..) (hl ..)
  cases hs : Q.scope <;> cases hm : Q.mask p <;>
    simp only [localTests, scopeTests, hs, hm, localValue, pointSummary, Bool.false_eq_true,
      ite_false, ite_true, attainedAt, threshold, merge_iff, summary_eq_iff, heq, hl, hle]

/-- Add all filtered-query checks to the original local automaton. Each query
uses one further generalized Büchi condition for terminating attainment pointers. -/
def compile (A : GenTreeRegAuto s r d) (Q : Fin k → Query s r) : GenTreeRegAuto s r (d + k) where
  init p J := A.init p J &&
    (List.finRange k).all fun i => decide (initTests (Q i) p (fun a => (rankOfCode r J a).val))
  trans p l h J := A.trans p l h J &&
    (List.finRange k).all fun i =>
      decide (localTests (Q i) natOrder p l h (fun a => (rankOfCode (3 * r) J a).val))
  accepts i p J :=
    if hi : i.val < d then A.accepts ⟨i.val, hi⟩ p J
    else (Q ⟨i.val - d, by have := i.isLt; omega⟩).entryBreak p

def layout (Q : Fin k → Query s r) : TreeExtrema.Layout k r :=
  ⟨fun i => (Q i).masked, fun i => (Q i).subtreeLo, fun i => (Q i).subtreeHi⟩

/-- The executable test checks the query annotations and exact extrema at
the same time. -/
def isNonempty (A : GenTreeRegAuto s r d) (Q : Fin k → Query s r) : Bool :=
  TreeExtrema.isExactNonempty (layout Q) (compile A Q)

private theorem eq_rank (v : Fin r → Node) (i j : Fin r) :
    (rankOfCode r (orderType r v) i).val = (rankOfCode r (orderType r v) j).val ↔ v i = v j :=
  ⟨fun h => (rankOfCode_orderType_eq_iff ..).mp (Fin.ext h),
    fun h => congrArg Fin.val ((rankOfCode_orderType_eq_iff ..).mpr h)⟩

private theorem init_code (Q : Query s r) (p : Fin s) (v : Fin r → Node) :
    initTests Q p (fun i => (rankOfCode r (orderType r v) i).val) ↔ initTests Q p v :=
  initTests_congr Q p _ _ (eq_rank v)

private theorem local_code (Q : Query s r) (p l h : Fin s) (v : Fin (3 * r) → Node) :
    localTests Q natOrder p l h (fun i => (rankOfCode (3 * r) (orderType (3 * r) v) i).val) ↔
      localTests Q treeAxisOrder p l h v :=
  localTests_congr Q p l h _ _ _ _ (eq_rank v) (rankOfCode_orderType_lt_iff _ v)

/-- Finitary candidate conditions checked at each node, before applying the
semantic argument for query answers. -/
def LocalRunOver (O : AxisOrder X) (Q : Query s r) (q : Node → Fin s) (V : Node → Fin r → X) : Prop :=
  initTests Q (q []) (V []) ∧
    ∀ u, localTests Q O (q u) (q (u ++ [false])) (q (u ++ [true]))
      (combine3 (V u) (V (u ++ [false])) (V (u ++ [true])))

abbrev LocalRun (Q : Query s r) (q : Node → Fin s) (V : Node → Fin r → Node) :=
  LocalRunOver treeAxisOrder Q q V

/-- A change of representation that preserves register comparisons preserves
the local query transitions. The same labels still satisfy the Büchi tests. -/
theorem localRun_transport (O : AxisOrder X) (P : AxisOrder Y)
    (Q : Query s r) (q : Node → Fin s) (V : Node → Fin r → X) (W : Node → Fin r → Y)
    (eq : ∀ u i v j, V u i = V v j ↔ W u i = W v j)
    (lt : ∀ u i v j, O.lt (V u i) (V v j) ↔ P.lt (W u i) (W v j)) :
    LocalRunOver O Q q V ↔ LocalRunOver P Q q W := by
  let coord (u : Node) (i : Fin (3 * r)) : Node × Fin r :=
    if h : i.val < r then (u, ⟨i.val, h⟩)
    else if h' : i.val < 2 * r then (u ++ [false], ⟨i.val - r, by omega⟩)
    else (u ++ [true], ⟨i.val - 2 * r, by have := i.isLt; omega⟩)
  have window {Z : Type} (A : Node → Fin r → Z) (u : Node) (i : Fin (3 * r)) :
      combine3 (A u) (A (u ++ [false])) (A (u ++ [true])) i = A (coord u i).1 (coord u i).2 := by
    unfold combine3 coord
    split <;> (try split) <;> rfl
  unfold LocalRunOver
  refine and_congr (initTests_congr Q _ _ _ (eq [] · [] ·)) (forall_congr' fun u => ?_)
  apply localTests_congr
  · intro i j
    simp only [window, eq]
  · intro i j
    simp only [window, lt]

def Breaks (Q : Query s r) (q : Node → Fin s) : Prop :=
  ∀ (π : Nat → Bool) (n : Nat), ∃ m, n ≤ m ∧ Q.entryBreak (q (branchPrefix π m)) = true

theorem compile_validRun_iff (A : GenTreeRegAuto s r d) (Q : Fin k → Query s r)
    (q : Node → Fin s) (V : Node → Fin r → Node) :
    (compile A Q).ValidRun q V ↔ A.ValidRun q V ∧ ∀ i, LocalRun (Q i) q V := by
  simp only [GenTreeRegAuto.ValidRun, compile, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq, init_code, local_code, LocalRun, LocalRunOver]
  constructor
  · rintro ⟨⟨ha, hq⟩, ht⟩
    exact ⟨⟨ha, fun u => (ht u).1⟩, fun i => ⟨hq i, fun u => (ht u).2 i⟩⟩
  · rintro ⟨⟨ha, ht⟩, hq⟩
    exact ⟨⟨ha, fun i => (hq i).1⟩, fun u => ⟨ht u, fun i => (hq i).2 u⟩⟩

theorem compile_buchi_iff (A : GenTreeRegAuto s r d) (Q : Fin k → Query s r)
    (q : Node → Fin s) (V : Node → Fin r → Node) :
    (compile A Q).GenBuchiAccepts q V ↔ A.GenBuchiAccepts q V ∧ ∀ i, Breaks (Q i) q := by
  constructor
  · intro h
    refine ⟨fun π i n => ?_, fun i π n => ?_⟩
    · obtain ⟨m, hm, hv⟩ := h π (i.castAdd k) n
      exact ⟨m, hm, by simpa [compile, i.isLt] using hv⟩
    · obtain ⟨m, hm, hv⟩ := h π (i.natAdd d) n
      have hn : ¬ d + i.val < d := by omega
      exact ⟨m, hm, by simpa [compile, hn] using hv⟩
  · rintro ⟨hA, hQ⟩ π i n
    by_cases hi : i.val < d
    · obtain ⟨m, hm, hv⟩ := hA π ⟨i.val, hi⟩ n
      exact ⟨m, hm, by simpa [compile, hi] using hv⟩
    · obtain ⟨m, hm, hv⟩ := hQ ⟨i.val - d, by have := i.isLt; omega⟩ π n
      exact ⟨m, hm, by simpa [compile, hi] using hv⟩


private def treeValue (V : Node → Fin r → X) (u : Node) (b : Fin 3) (i : Fin r) : X :=
  if b = current then V u i else V (u ++ [decide (b = (⟨2, by decide⟩ : Fin 3))]) i

@[simp] private theorem treeValue_current (V : Node → Fin r → X) (u : Node) (i : Fin r) :
    treeValue V u current i = V u i := by simp [treeValue]

@[simp] private theorem treeValue_child (V : Node → Fin r → X) (u : Node) (b : Bool) (i : Fin r) :
    treeValue V u (childBlock b) i = V (u ++ [b]) i := by
  cases b <;> rfl

private theorem treeValue_eq_localValue (V : Node → Fin r → X) (u : Node) :
    treeValue V u =
      localValue (combine3 (V u) (V (u ++ [false])) (V (u ++ [true]))) := by
  funext b i
  have hb := b.isLt
  rcases (show b.val = 0 ∨ b.val = 1 ∨ b.val = 2 by omega) with h | h | h
  · have he : b = current := Fin.ext h
    rw [he, treeValue_current, combine_localValue]
  · have he : b = childBlock false := Fin.ext h
    rw [he, treeValue_child, combine_localChild]
  · have he : b = childBlock true := Fin.ext h
    rw [he, treeValue_child, combine_localChild]

private theorem forall_children {v : Node → X}
    (hv : ∀ u b, v (u ++ [b]) = v u) :
    ∀ u, v u = v [] := by
  have hrev (u : Node) : v u.reverse = v [] := by
    induction u with
    | nil => rfl
    | cons b u ih => simpa only [List.reverse_cons, hv] using ih
  intro u
  simpa only [List.reverse_reverse] using hrev u.reverse

private def childState (q : Node → Fin s) (u : Node) (b : Bool) : Fin s := q (u ++ [b])

private theorem childState_eq (q : Node → Fin s) (u : Node) :
    (fun b => if b then q (u ++ [true]) else q (u ++ [false])) = childState q u := by
  funext b
  cases b <;> rfl

/-- The local recurrence, expressed directly with summaries. -/
def ScopeRun (O : AxisOrder X) (scope : Scope) (bot : X) (val : Node → X) (mask : Node → Bool)
    (sub out mid result : Node → Summary X) : Prop :=
  match scope with
  | .whole => ∀ u, result u = sub []
  | .side side =>
    out [] = ⟨bot, false⟩ ∧
    (∀ u, out (u ++ [side.near]) = out u) ∧
    (∀ u, Merge O (out u) (point bot val mask u) (mid u)) ∧
    (∀ u, Merge O (mid u) (sub (u ++ [side.near])) (out (u ++ [!side.near]))) ∧
    (∀ u, Merge O (out u) (sub (u ++ [side.near])) (result u))

/-- Interpret a set of computed node summaries and attainment pointers as
the local transition checks for a query. -/
theorem localRun_of_summaries (O : AxisOrder X) (Q : Query s r)
    (q : Node → Fin s) (V : Node → Fin r → X) (bot : X)
    (sentinel : ∀ u, V u Q.sentinel = bot)
    (masked : ∀ u, V u Q.masked = if Q.mask (q u) then V u Q.value else bot)
    (valueBound : ∀ u, (orientedOrder Q.lower O).le bot (V u Q.value))
    (thresholdBound : ∀ u, (orientedOrder Q.lower O).le bot (V u Q.threshold))
    (pointer : LocalAttainValid (fun u => V u Q.value) (fun u => V u Q.bound)
      (fun u => Q.mask (q u)) (fun u => Q.subtreeHit (q u)) (fun u => Q.pointer (q u)))
    (entry : ∀ u b, entryValid Q (q u) (q (u ++ [b])) b)
    (scope : ScopeRun (orientedOrder Q.lower O) Q.scope bot
      (fun u => V u Q.value) (fun u => Q.mask (q u))
      (fun u => ⟨V u Q.bound, Q.subtreeHit (q u)⟩)
      (fun u => ⟨V u Q.outside, Q.outsideHit (q u)⟩)
      (fun u => ⟨V u Q.intermediate, Q.intermediateHit (q u)⟩)
      (fun u => ⟨V u Q.result, Q.resultHit (q u)⟩))
    (tested : ∀ u, Q.answer (q u) = true ↔
      (orientedOrder Q.lower O).lt (V u Q.threshold) (V u Q.result) ∨
        (Q.weak (q u) = true ∧ V u Q.threshold = V u Q.result ∧ Q.resultHit (q u) = true)) :
    LocalRunOver O Q q V := by
  constructor
  · cases hs : Q.scope with
    | whole =>
      have h := scope
      rw [ScopeRun.eq_def, hs] at h
      simpa only [initTests, hs, summary_eq_iff] using h []
    | side side =>
      have h := scope
      rw [ScopeRun.eq_def, hs] at h
      simpa only [initTests, hs, summary_eq_iff, sentinel] using h.1
  · intro u
    unfold localTests
    rw [← treeValue_eq_localValue, childState_eq]
    simp only [treeValue_current, treeValue_child, childState, sentinel]
    refine ⟨fun b => ⟨True.intro, entry u b⟩, masked u, valueBound u, thresholdBound u, ?_, ?_, tested u⟩
    · simpa only [attainedAt, treeValue_current, treeValue_child, childState] using pointer u
    · cases hs : Q.scope with
      | whole =>
        have h := scope
        rw [ScopeRun.eq_def, hs] at h
        simp only [scopeTests, hs, treeValue_current, treeValue_child, childState]
        intro b
        exact summary_eq_iff.mp ((h (u ++ [b])).trans (h u).symm)
      | side side =>
        have h := scope
        rw [ScopeRun.eq_def, hs] at h
        have mid := h.2.2.1 u
        have pt : pointSummary (Q.mask (q u)) (V u Q.value) bot =
            point bot (fun w => V w Q.value) (fun w => Q.mask (q w)) u := rfl
        simp only [scopeTests, hs, treeValue_current, treeValue_child, childState, sentinel, pt]
        exact ⟨h.2.1 u, mid, h.2.2.2.1 u, h.2.2.2.2 u⟩

theorem breaks_of_pointer {Q : Query s r} {q : Node → Fin s}
    (entry : ∀ u b, entryValid Q (q u) (q (u ++ [b])) b)
    (pointer : AttainBuchi (fun u => Q.pointer (q u))) : Breaks Q q := by
  intro π n
  obtain ⟨m, hm, h⟩ := pointer π n
  refine ⟨m + 1, by omega, ?_⟩
  have edge := entry (branchPrefix π m) (π m)
  change Q.entryBreak (q (branchPrefix π (m + 1))) =
    !followsDir (Q.pointer (q (branchPrefix π m))) (π m) at edge
  rwa [h] at edge

private theorem LocalRun.edges {Q : Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (h : LocalRun Q q V) (u : Node) (b : Bool) :
    V (u ++ [b]) Q.sentinel = V u Q.sentinel ∧ entryValid Q (q u) (q (u ++ [b])) b := by
  have he := (h.2 u).1 b
  simp only [combine_localValue, combine_localChild] at he
  change _ ∧ entryValid Q (q u) ((fun x => if x then q (u ++ [true]) else q (u ++ [false])) b) b at he
  rw [childState_eq] at he
  exact he

private theorem LocalRun.attain {Q : Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (h : LocalRun Q q V) :
    LocalAttainValid (fun u => V u Q.value) (fun u => V u Q.bound)
      (fun u => Q.mask (q u)) (fun u => Q.subtreeHit (q u)) (fun u => Q.pointer (q u)) := by
  intro u
  simpa only [attainedAt, combine_localValue, combine_localChild, ite_true, Bool.false_eq_true, ite_false] using
    (h.2 u).2.2.2.2.1

private theorem LocalRun.scopeAt {Q : Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (h : LocalRun Q q V) (u : Node) :
    scopeTests Q (orientedOrder Q.lower treeAxisOrder) (q u) (childState q u) (treeValue V u) := by
  rw [treeValue_eq_localValue, ← childState_eq]
  exact (h.2 u).2.2.2.2.2.1

private theorem Breaks.attainBuchi {Q : Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (h : LocalRun Q q V) (hb : Breaks Q q) : AttainBuchi (fun u => Q.pointer (q u)) := by
  intro π n
  obtain ⟨m, hm, hs⟩ := hb π (n + 1)
  cases m with
  | zero => omega
  | succ m =>
    have he := (h.edges (branchPrefix π m) (π m)).2
    change Q.entryBreak (q (branchPrefix π (m + 1))) =
      !followsDir (Q.pointer (q (branchPrefix π m))) (π m) at he
    rw [hs] at he
    refine ⟨m, by omega, ?_⟩
    cases hdir : followsDir (Q.pointer (q (branchPrefix π m))) (π m)
    · rfl
    · rw [hdir] at he
      contradiction

private def subSummary (Q : Query s r) (q : Node → Fin s) (V : Node → Fin r → Node) (u : Node) :
    Summary Node := ⟨V u Q.bound, Q.subtreeHit (q u)⟩

private def resSummary (Q : Query s r) (q : Node → Fin s) (V : Node → Fin r → Node) (u : Node) :
    Summary Node := ⟨V u Q.result, Q.resultHit (q u)⟩

private theorem LocalRun.subtree {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (i : Fin k) (h : LocalRun (qs i) q V) (hb : Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V) :
    ∀ u, Summarizes (orientedOrder (qs i).lower treeAxisOrder) (V [] (qs i).sentinel)
      (fun t => V t (qs i).value) (fun t => (qs i).mask (q t) = true ∧ InSubtree t u)
        (subSummary (qs i) q V u) := by

  let O := orientedOrder (qs i).lower treeAxisOrder
  have hs (u : Node) : V u (qs i).sentinel = V [] (qs i).sentinel :=
    forall_children (v := fun t => V t (qs i).sentinel) (fun u b => (h.edges u b).1) u
  have low (u : Node) : O.le (V [] (qs i).sentinel) (V u (qs i).value) := by
    simpa only [combine_localValue, hs] using (h.2 u).2.2.1
  have masked (u : Node) :
      V u (qs i).masked = if (qs i).mask (q u) then V u (qs i).value else V [] (qs i).sentinel := by
    simpa only [combine_localValue, hs] using (h.2 u).2.1
  have hsub (u : Node) : IsSubtreeSup O (fun t => V t (qs i).masked) u (V u (qs i).bound) := by
    have he := ex i u
    change IsSubtreeSup (orientedOrder (qs i).lower treeAxisOrder) (fun t => V t (qs i).masked) u
      (V u (if (qs i).lower then (qs i).subtreeLo else (qs i).subtreeHi))
    cases hh : (qs i).lower
    · simpa only [hh, Bool.false_eq_true, ite_false, orientedOrder, layout] using he.1
    · simp only [ite_true, orientedOrder, IsSubtreeSup, AxisOrder.le]
      exact he.2
  have hmasked : (fun t => V t (qs i).masked) =
      (fun t => if (qs i).mask (q t) then V t (qs i).value else V [] (qs i).sentinel) :=
    funext masked
  exact TreeQueries.subtreeSummary O _ _ _ low (subSummary (qs i) q V) (fun u => (qs i).pointer (q u))
    (fun u => by rw [← hmasked]; exact hsub u)
    h.attain (hb.attainBuchi h)

private theorem LocalRun.summaries {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (i : Fin k) (h : LocalRun (qs i) q V) (hb : Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V) :
    ∀ u, Summarizes (orientedOrder (qs i).lower treeAxisOrder) (V [] (qs i).sentinel)
      (fun t => V t (qs i).value)
      (fun t => (qs i).mask (q t) = true ∧ (qs i).scope.contains u t)
        (resSummary (qs i) q V u) := by

  let O := orientedOrder (qs i).lower treeAxisOrder
  have hsub := h.subtree i hb ex
  have hs (u : Node) : V u (qs i).sentinel = V [] (qs i).sentinel :=
    forall_children (v := fun t => V t (qs i).sentinel) (fun u b => (h.edges u b).1) u
  have low (u : Node) : O.le (V [] (qs i).sentinel) (V u (qs i).value) := by
    simpa only [combine_localValue, hs] using (h.2 u).2.2.1
  change ∀ u, Summarizes O (V [] (qs i).sentinel) (fun t => V t (qs i).value)
    (fun t => (qs i).mask (q t) = true ∧ (qs i).scope.contains u t) (resSummary (qs i) q V u)
  cases hscope : (qs i).scope with
  | whole =>
    have hi : resSummary (qs i) q V [] = subSummary (qs i) q V [] := by
      have hh := h.1
      simpa only [initTests, hscope, resSummary, subSummary, summary_eq_iff] using hh
    have hSame (u : Node) : resSummary (qs i) q V u = subSummary (qs i) q V [] := by
      rw [← hi]
      apply forall_children
      intro u b
      have hh := h.scopeAt u
      simp only [scopeTests, hscope, treeValue_child, treeValue_current, childState] at hh
      simpa only [resSummary, summary_eq_iff] using hh b
    intro u
    rw [hSame u]
    refine Summarizes.congr O _ _ (hsub []) (fun t => ?_)
    exact and_congr_right (fun _ => ⟨fun _ => trivial, fun _ => ⟨t, rfl⟩⟩)
  | side side =>
    let out (u : Node) : Summary Node := ⟨V u (qs i).outside, (qs i).outsideHit (q u)⟩
    let mid (u : Node) : Summary Node := ⟨V u (qs i).intermediate, (qs i).intermediateHit (q u)⟩
    have hi : out [] = ⟨V [] (qs i).sentinel, false⟩ := by
      have hh := h.1
      simpa only [initTests, hscope, out, summary_eq_iff] using hh
    have step u :=
      h.scopeAt u
    simp only [scopeTests, hscope, treeValue_child, treeValue_current, childState, hs] at step
    apply inorderSummary O _ _ side (fun u => (qs i).mask (q u)) low (subSummary (qs i) q V)
      out mid (resSummary (qs i) q V) hsub hi
    · intro u
      exact (step u).1
    · intro u
      have hh := (step u).2.1
      cases hm : (qs i).mask (q u) <;>
        simpa only [pointSummary, TreeQueries.point, hm, ite_true, Bool.false_eq_true, ite_false] using hh
    · intro u
      exact (step u).2.2.1
    · intro u
      exact (step u).2.2.2


/-- A verified query bit reports whether one actual candidate passes the
test, including the attainment requirement at a weak equality threshold. -/
theorem query_answer_iff {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (i : Fin k) (h : LocalRun (qs i) q V) (hb : Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V) (u : Node) :
    (qs i).answer (q u) = true ↔ ∃ t,
      (qs i).mask (q t) = true ∧ (qs i).scope.contains u t ∧
      if (qs i).weak (q u) then
        (orientedOrder (qs i).lower treeAxisOrder).le (V u (qs i).threshold) (V t (qs i).value)
      else
        (orientedOrder (qs i).lower treeAxisOrder).lt (V u (qs i).threshold) (V t (qs i).value) := by

  let O := orientedOrder (qs i).lower treeAxisOrder
  have hs : V u (qs i).sentinel = V [] (qs i).sentinel :=
    forall_children (v := fun t => V t (qs i).sentinel) (fun t b => (h.edges t b).1) u
  have ht : O.le (V [] (qs i).sentinel) (V u (qs i).threshold) := by
    simpa only [combine_localValue, hs] using (h.2 u).2.2.2.1
  have ha : (qs i).answer (q u) = true ↔ threshold O ((qs i).weak (q u)) (V u (qs i).threshold) (resSummary (qs i) q V u) := by
    simpa only [resSummary, combine_localValue] using (h.2 u).2.2.2.2.2.2
  have hsummary := h.summaries i hb ex u
  rw [ha]
  cases hw : (qs i).weak (q u)
  · simp only [threshold, Bool.false_eq_true, false_and, or_false, ite_false]
    refine (Summarizes.strictQuery O _ _ hsummary (V u (qs i).threshold) ht).trans ?_
    simp only [and_assoc, O]
  · simp only [threshold, true_and, ite_true]
    refine (Summarizes.weakQuery O _ _ hsummary (V u (qs i).threshold) ht).trans ?_
    simp only [and_assoc, O]

/-- Exact meaning of the compiled decision test. The control labels and
auxiliary registers are provided by the surrounding tree construction. -/
theorem isNonempty_iff (A : GenTreeRegAuto s r d) (qs : Fin k → Query s r) :
    isNonempty A qs = true ↔
    ∃ (q : Node → Fin s) (V : Node → Fin r → Node),
      A.ValidRun q V ∧ A.GenBuchiAccepts q V ∧ TreeExtrema.Exact (layout qs) V ∧
      ∀ i, LocalRun (qs i) q V ∧ Breaks (qs i) q := by
  simp only [isNonempty, TreeExtrema.isExactNonempty_iff, compile_validRun_iff, compile_buchi_iff]
  constructor
  · rintro ⟨q, V, ⟨ha, hl⟩, ⟨hb, hd⟩, he⟩
    exact ⟨q, V, ha, hb, he, fun i => ⟨hl i, hd i⟩⟩
  · rintro ⟨q, V, ha, hb, he, hc⟩
    exact ⟨q, V, ⟨ha, fun i => (hc i).1⟩, ⟨hb, fun i => (hc i).2⟩, he⟩


/-- A pure existence query is a weak comparison of the common sentinel to
itself. The filter and scope still apply to the candidate. -/
def existence (scope : Scope) (mask : Fin s → Bool) (storage : Query s r) : Query s r :=
  { storage with
    scope := scope
    lower := false
    weak := fun _ => true
    value := storage.sentinel
    threshold := storage.sentinel
    mask := mask }

theorem existence_answer_iff {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (scope : Scope) (mask : Fin s → Bool) (storage : Query s r) (i : Fin k)
    (he : qs i = existence scope mask storage)
    (h : LocalRun (qs i) q V) (hb : Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V) (u : Node) :
    (qs i).answer (q u) = true ↔ ∃ t, mask (q t) = true ∧ scope.contains u t := by
  have equalSentinel (t : Node) : V t storage.sentinel = V [] storage.sentinel := by
    apply forall_children (v := fun t => V t storage.sentinel)
    intro n b
    have e := (h.edges n b).1
    rwa [he] at e
  refine (query_answer_iff i h hb ex u).trans ?_
  simp only [he, existence, ite_true]
  constructor
  · rintro ⟨t, hm, hs, _⟩
    exact ⟨t, hm, hs⟩
  · rintro ⟨t, hm, hs⟩
    refine ⟨t, hm, hs, Or.inl ?_⟩
    rw [equalSentinel u, equalSentinel t]

/-- The numeric comparison tested by the query at an already eligible
candidate node. -/
def comparison (Q : Query s r) (q : Node → Fin s) (V : Node → Fin r → Node)
    (u t : Node) : Prop :=
  let O := orientedOrder Q.lower treeAxisOrder
  if Q.weak (q u) then O.le (V u Q.threshold) (V t Q.value)
  else O.lt (V u Q.threshold) (V t Q.value)

/-- Separate comparisons against a single chain of candidate nodes can be
combined when they are monotone in the same direction. The extra existence
bit is used even in the degenerate case of an empty list of comparisons. -/
theorem joint_target_iff {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (scope : Scope) (mask : Fin s → Bool) (storage : Query s r) (e : Fin k)
    (he : qs e = existence scope mask storage)
    (tests : List (Fin k)) (u : Node) (order : Node → Node → Prop)
    (h : ∀ i, LocalRun (qs i) q V ∧ Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V)
    (eligible : ∀ i ∈ tests, ∀ t,
      ((qs i).mask (q t) = true ∧ (qs i).scope.contains u t) ↔
        (mask (q t) = true ∧ scope.contains u t))
    (total : ∀ {a b}, (mask (q a) = true ∧ scope.contains u a) →
      (mask (q b) = true ∧ scope.contains u b) → order a b ∨ order b a)
    (mono : ∀ i ∈ tests, ∀ {a b}, (mask (q a) = true ∧ scope.contains u a) →
      (mask (q b) = true ∧ scope.contains u b) → order a b →
      comparison (qs i) q V u a → comparison (qs i) q V u b) :
    ((qs e).answer (q u) && tests.all (fun i => (qs i).answer (q u))) = true ↔
      ∃ t, (mask (q t) = true ∧ scope.contains u t) ∧
        ∀ i ∈ tests, comparison (qs i) q V u t := by
  let P (t : Node) : Prop := mask (q t) = true ∧ scope.contains u t
  have hExists := existence_answer_iff scope mask storage e he (h e).1 (h e).2 ex u
  have flags (i : Fin k) (hi : i ∈ tests) : (qs i).answer (q u) = true ↔
      ∃ t, P t ∧ comparison (qs i) q V u t := by
    refine (query_answer_iff i (h i).1 (h i).2 ex u).trans ?_
    exact exists_congr fun t => (and_assoc ..).symm.trans (and_congr (eligible i hi t) Iff.rfl)
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hex, hAll⟩
    let checks := tests.map (fun i => comparison (qs i) q V u)
    obtain ⟨t, hp, hc⟩ := Targets.common_target P order total (hExists.mp hex) checks
      (by
        intro c hm a b ha hb hab hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
        exact mono i hi ha hb hab hx)
      (by
        intro c hm
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
        exact (flags i hi).mp (hAll i hi))
    exact ⟨t, hp, fun i hi => hc _ (List.mem_map.mpr ⟨i, hi, rfl⟩)⟩
  · rintro ⟨t, hp, ht⟩
    exact ⟨hExists.mpr ⟨t, hp⟩, fun i hi => (flags i hi).mpr ⟨t, hp, ht i hi⟩⟩


/-- Expose the exact bound and attainment result computed for one query. -/
theorem result_summary {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (i : Fin k) (h : LocalRun (qs i) q V) (hb : Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V) (u : Node) :
    Summarizes (orientedOrder (qs i).lower treeAxisOrder) (V [] (qs i).sentinel)
      (fun t => V t (qs i).value)
      (fun t => (qs i).mask (q t) = true ∧ (qs i).scope.contains u t)
      ⟨V u (qs i).result, (qs i).resultHit (q u)⟩ :=
  h.summaries i hb ex u

theorem sentinel_le_value {Q : Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (h : LocalRun Q q V) (u : Node) :
    (orientedOrder Q.lower treeAxisOrder).le (V [] Q.sentinel) (V u Q.value) := by
  have hs := forall_children (v := fun t => V t Q.sentinel) (fun t b => (h.edges t b).1) u
  simpa only [combine_localValue, hs] using (h.2 u).2.2.1

end FO2PO.TreeQueryCompiler
