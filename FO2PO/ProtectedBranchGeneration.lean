import FO2PO.ProtectedPrunedDomain
import FO2PO.ProtectedClauseCompiler
import FO2PO.FiniteIndexOrder

/-! Enumerate finite protected branch data and give it a common tree layout. -/
namespace FO2PO.ProtectedBranchGeneration

open NormalForm ProtectedCutPlan ProtectedChainPlan TreeRegisters TreeQueries
open CutOrbits FreeOrbitEnumeration MixedProtectedWitnesses ProtectedRectangles

private def bits := [false, true]

private theorem mem_bits (b : Bool) : b ∈ bits := by cases b <;> simp [bits]

private def options (xs : List A) : List (Option A) := none :: xs.map some

private theorem mem_options {xs : List A} (x : Option A) (h : ∀ a, x = some a → a ∈ xs) :
    x ∈ options xs := by
  cases x with
  | none => simp [options]
  | some a => simp [options, h a rfl]

private def labels (k : Nat) : List (Label k k) :=
  (List.finRange k).flatMap fun i =>
    (assignments bits k).flatMap fun a => (assignments bits k).map fun b => ⟨i, a, b⟩

private theorem mem_labels (l : Label k k) : l ∈ labels k := by
  exact List.mem_flatMap.mpr ⟨l.axis, List.mem_finRange _, List.mem_flatMap.mpr
    ⟨l.above, mem_assignments _ _ _ (fun i => mem_bits (l.above i)),
      List.mem_map.mpr ⟨l.below, mem_assignments _ _ _ (fun i => mem_bits (l.below i)), by cases l; rfl⟩⟩⟩

private def summaries (c : Nat) : List (Summary (Fin c)) :=
  (List.finRange c).flatMap fun i => bits.map fun b => ⟨i, b⟩

private theorem mem_summaries (x : Summary (Fin c)) : x ∈ summaries c := by
  exact List.mem_flatMap.mpr ⟨x.bound, List.mem_finRange _,
    List.mem_map.mpr ⟨x.attained, mem_bits _, by cases x; rfl⟩⟩

private def bounds (k c : Nat) : List (Bounds k c) :=
  (summaries c).flatMap fun p =>
    (assignments (summaries c) k).flatMap fun lo =>
      (assignments (summaries c) k).map fun hi => ⟨p, lo, hi⟩

private theorem mem_bounds (x : Bounds k c) : x ∈ bounds k c := by
  exact List.mem_flatMap.mpr ⟨x.precedence, mem_summaries _, List.mem_flatMap.mpr
    ⟨x.lo, mem_assignments _ _ _ (fun _ => mem_summaries _),
      List.mem_map.mpr ⟨x.hi, mem_assignments _ _ _ (fun _ => mem_summaries _), by cases x; rfl⟩⟩⟩

private def limits (k c : Nat) : List (Limits k k c) :=
  (assignments bits k).flatMap fun a =>
    (assignments bits k).flatMap fun b =>
      (assignments (List.finRange c) k).flatMap fun lo =>
        (assignments (List.finRange c) k).flatMap fun hi =>
          (assignments (List.finRange c) k).flatMap fun left =>
            (assignments (List.finRange c) k).map fun right => ⟨a, b, lo, hi, left, right⟩

private theorem mem_limits (x : Limits k k c) : x ∈ limits k c := by
  have bb (f : Fin k → Bool) := mem_assignments bits k f (fun i => mem_bits (f i))
  have ff (f : Fin k → Fin c) := mem_assignments (List.finRange c) k f (fun i => List.mem_finRange (f i))
  exact List.mem_flatMap.mpr ⟨x.above, bb _, List.mem_flatMap.mpr
    ⟨x.below, bb _, List.mem_flatMap.mpr ⟨x.lo, ff _, List.mem_flatMap.mpr
      ⟨x.hi, ff _, List.mem_flatMap.mpr ⟨x.atLeft, ff _,
        List.mem_map.mpr ⟨x.atRight, ff _, by cases x; rfl⟩⟩⟩⟩⟩⟩

private def rectangles (k c : Nat) : List (Rectangle k k c) :=
  bits.map Rectangle.empty ++
    (List.finRange c).flatMap fun i => bits.flatMap fun strict =>
      (limits k c).map (Rectangle.separated i strict)

private theorem mem_rectangles (x : Rectangle k k c) : x ∈ rectangles k c := by
  cases x with
  | empty b => exact List.mem_append_left _ (List.mem_map.mpr ⟨b, mem_bits _, rfl⟩)
  | separated i strict R =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨strict, mem_bits _, List.mem_map.mpr ⟨R, mem_limits _, rfl⟩⟩⟩)

structure Branch (k : Nat) where
  classes : Nat
  names : Nat
  shape : Fin k → Shape
  kind : Fin k → Fin names → CutKind
  label : Fin classes → Label k k
  bounds : Bool → Fin classes → Option (Bounds k names)
  rectangle : Fin k → Fin k → Rectangle k k names

def classLimit (k : Nat) : Nat := k * (2 * k + 1)

/-- Include both endpoints, all cut extrema and separators, and the mates
of point cuts. The same number of slots is used on all axes. -/
def nameLimit (k n : Nat) : Nat := 2 + 8 * n + 8 * k * k

private def branchesAt (k n c : Nat) : List (Branch k) :=
  (assignments [.empty, .singleton, .dense] k).flatMap fun shape =>
    (assignments (assignments CutKind.all c) k).flatMap fun kinds =>
      (assignments (labels k) n).flatMap fun label =>
        (assignments (options (bounds k c)) n).flatMap fun lo =>
          (assignments (options (bounds k c)) n).flatMap fun hi =>
            (assignments (assignments (rectangles k c) k) k).map fun rectangle =>
              ⟨n, c, shape, kinds, label, fun upper => if upper then hi else lo, rectangle⟩

def enumerate (k : Nat) : List (Branch k) :=
  (List.range (classLimit k + 1)).flatMap fun n =>
    (List.range (nameLimit k n + 1)).flatMap fun c => branchesAt k n c

private theorem labels_length (k : Nat) : (labels k).length = k * (2 ^ k * 2 ^ k) := by
  simp [labels, bits, assignments_length, List.length_flatMap, List.map_const', List.sum_replicate_nat]

private theorem summaries_length (c : Nat) : (summaries c).length = 2 * c := by
  simp [summaries, bits, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.mul_comm]

private theorem bounds_length (k c : Nat) : (bounds k c).length = (2 * c) * ((2 * c) ^ k * (2 * c) ^ k) := by
  simp [bounds, summaries_length, assignments_length, List.length_flatMap, List.map_const', List.sum_replicate_nat]

private theorem limits_length (k c : Nat) : (limits k c).length = 2 ^ k * (2 ^ k * c ^ (4 * k)) := by
  simp only [limits, bits, assignments_length, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate_nat, List.length_finRange, List.length_cons, List.length_nil]
  rw [Nat.mul_comm 4 k, Nat.pow_mul]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]

private theorem rectangles_length (k c : Nat) : (rectangles k c).length = 2 + c * (2 * (2 ^ k * (2 ^ k * c ^ (4 * k)))) := by
  simp [rectangles, bits, limits_length, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.two_mul]
  omega

/-- Count the declarations, including empty options and descriptors later
discarded by semantic checks. The count is for the executable list. -/
def branchCount (k n c : Nat) : Nat :=
  3 ^ k * ((5 ^ c) ^ k * ((k * (2 ^ k * 2 ^ k)) ^ n *
    ((1 + (2 * c) * ((2 * c) ^ k * (2 * c) ^ k)) ^ n *
      ((1 + (2 * c) * ((2 * c) ^ k * (2 * c) ^ k)) ^ n *
        ((2 + c * (2 * (2 ^ k * (2 ^ k * c ^ (4 * k))))) ^ k) ^ k))))

private theorem branchesAt_length (k n c : Nat) : (branchesAt k n c).length = branchCount k n c := by
  simp [branchesAt, branchCount, CutKind.all, options, assignments_length, labels_length, bounds_length,
    rectangles_length, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.add_comm]

private theorem branchCount_mono {k n n' c c' : Nat} (hn : n ≤ n') (hc : c ≤ c')
    (hk : k = 0 → n' = 0) :
    branchCount k n c ≤ branchCount k n' c' := by
  have pow_mono {a b u v : Nat} (hab : a ≤ b) (bpos : 0 < b) (huv : u ≤ v) : a ^ u ≤ b ^ v :=
    Nat.le_trans (Nat.pow_le_pow_left hab u) (Nat.pow_le_pow_right bpos huv)
  have ac : 2 * c ≤ 2 * c' := Nat.mul_le_mul_left 2 hc
  have choices : (1 + (2 * c) * ((2 * c) ^ k * (2 * c) ^ k)) ^ n ≤
      (1 + (2 * c') * ((2 * c') ^ k * (2 * c') ^ k)) ^ n' := by
    have power := Nat.pow_le_pow_left ac k
    exact pow_mono (Nat.add_le_add_left (Nat.mul_le_mul ac (Nat.mul_le_mul power power)) 1) (by omega) hn
  by_cases zero : k = 0
  · have upper := hk zero
    have lower : n = 0 := by omega
    simp [branchCount, zero, upper, lower]
  · have types : (k * (2 ^ k * 2 ^ k)) ^ n ≤ (k * (2 ^ k * 2 ^ k)) ^ n' :=
      Nat.pow_le_pow_right (Nat.mul_pos (Nat.pos_of_ne_zero zero)
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))) hn
    have shapes := Nat.pow_le_pow_left (Nat.pow_le_pow_right (n := 5) (by decide) hc) k
    have rect := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.add_le_add_left
      (Nat.mul_le_mul hc (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2 ^ k)
        (Nat.mul_le_mul_left (2 ^ k) (Nat.pow_le_pow_left hc (4 * k)))))) 2) k) k
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul shapes (Nat.mul_le_mul types
      (Nat.mul_le_mul choices (Nat.mul_le_mul choices rect))))

theorem enumerate_length_le (k : Nat) : (enumerate k).length ≤
    (classLimit k + 1) * ((nameLimit k (classLimit k) + 1) *
      branchCount k (classLimit k) (nameLimit k (classLimit k))) := by
  unfold enumerate
  let count := branchCount k (classLimit k) (nameLimit k (classLimit k))
  have inner (n : Nat) (hn : n ∈ List.range (classLimit k + 1)) :
      ((List.range (nameLimit k n + 1)).flatMap (branchesAt k n)).length ≤
        (nameLimit k (classLimit k) + 1) * count := by
    have nle : n ≤ classLimit k := Nat.le_of_lt_succ (List.mem_range.mp hn)
    have names : nameLimit k n ≤ nameLimit k (classLimit k) := by unfold nameLimit; omega
    refine Nat.le_trans (flatMap_length_le _ _ _ ?_) (Nat.mul_le_mul_right _ ?_)
    · intro c hc
      rw [branchesAt_length]
      exact branchCount_mono nle (Nat.le_trans (Nat.le_of_lt_succ (List.mem_range.mp hc)) names)
        (by intro e; subst k; rfl)
    · simpa only [List.length_range] using Nat.add_le_add_right names 1
  simpa only [List.length_range] using flatMap_length_le _ _ _ inner

/-- Every branch whose dimensions meet the bounds is among the generated data. -/
theorem mem_enumerate (B : Branch k) (hn : B.classes ≤ classLimit k)
    (hc : B.names ≤ nameLimit k B.classes) : B ∈ enumerate k := by
  rcases B with ⟨n, c, shape, kind, label, bound, rect⟩
  have shapeMem (i : Fin k) : shape i ∈ ([.empty, .singleton, .dense] : List Shape) := by
    cases shape i <;> simp
  have allowed (u : Bool) := mem_assignments (options (bounds k c)) n (bound u)
    (fun i => mem_options _ (fun a _ => mem_bounds a))
  apply List.mem_flatMap.mpr
  refine ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le hn), List.mem_flatMap.mpr
    ⟨c, List.mem_range.mpr (Nat.lt_succ_of_le hc), ?_⟩⟩
  have eta : (fun u => if u then bound true else bound false) = bound :=
    funext fun u => by cases u <;> rfl
  refine List.mem_flatMap.mpr ⟨shape, mem_assignments _ _ _ shapeMem, List.mem_flatMap.mpr
    ⟨kind, mem_assignments _ _ _ (fun i => mem_assignments _ _ _ (fun j => CutKind.mem_all (kind i j))),
      List.mem_flatMap.mpr ⟨label, mem_assignments _ _ _ (fun i => mem_labels (label i)),
        List.mem_flatMap.mpr ⟨bound false, allowed false, List.mem_flatMap.mpr
          ⟨bound true, allowed true, List.mem_map.mpr ⟨rect, mem_assignments _ _ _
            (fun i => mem_assignments _ _ _ (fun j => mem_rectangles (rect i j))), ?_⟩⟩⟩⟩⟩⟩
  rw [eta]

theorem bounds_of_mem {B : Branch k} (h : B ∈ enumerate k) :
    B.classes ≤ classLimit k ∧ B.names ≤ nameLimit k B.classes := by
  obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
  unfold branchesAt at h
  obtain ⟨shape, _, kind, _, label, _, lo, _, hi, _, rect, _, rfl⟩ := by
    simpa only [List.mem_flatMap, List.mem_map] using h
  exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hn), Nat.le_of_lt_succ (List.mem_range.mp hc)⟩

private def indices (n : Nat) := FiniteIndex.ofList (List.finRange n)

private theorem indices_cover (i : Fin n) : (indices n).Covers i :=
  FiniteIndex.ofList_covers.mpr (List.mem_finRange i)

private def bitIndex := FiniteIndex.ofList bits

private theorem bitIndex_cover (b : Bool) : bitIndex.Covers b :=
  FiniteIndex.ofList_covers.mpr (mem_bits b)

private def labelIndex (k : Nat) : FiniteIndex (Label k k) :=
  ((indices k).prod ((bitIndex.vectors k).prod (bitIndex.vectors k))).map fun (axis, above, below) =>
    ⟨axis, above, below⟩

private theorem labelIndex_cover (v : Label k k) : (labelIndex k).Covers v := by
  refine FiniteIndex.map_covers.mpr ⟨(v.axis, v.above, v.below), ?_, by cases v; rfl⟩
  refine FiniteIndex.prod_covers.mpr ⟨indices_cover v.axis, FiniteIndex.prod_covers.mpr ⟨?_, ?_⟩⟩
  · exact (bitIndex.vectors_covers _).mpr fun _ => bitIndex_cover _
  · exact (bitIndex.vectors_covers _).mpr fun _ => bitIndex_cover _

private def summaryIndex (c : Nat) : FiniteIndex (Summary (Fin c)) :=
  ((indices c).prod bitIndex).map fun (bound, attained) => ⟨bound, attained⟩

private theorem summaryIndex_cover (s : Summary (Fin c)) : (summaryIndex c).Covers s :=
  FiniteIndex.map_covers.mpr ⟨(s.bound, s.attained),
    FiniteIndex.prod_covers.mpr ⟨indices_cover _, bitIndex_cover _⟩, by cases s; rfl⟩

private def boundsIndex (k c : Nat) : FiniteIndex (Bounds k c) :=
  let s := summaryIndex c
  (s.prod ((s.vectors k).prod (s.vectors k))).map fun (prec, lo, hi) => ⟨prec, lo, hi⟩

private theorem boundsIndex_cover (v : Bounds k c) : (boundsIndex k c).Covers v := by
  refine FiniteIndex.map_covers.mpr ⟨(v.precedence, v.lo, v.hi), ?_, by cases v; rfl⟩
  refine FiniteIndex.prod_covers.mpr ⟨summaryIndex_cover _, FiniteIndex.prod_covers.mpr ⟨?_, ?_⟩⟩
  · exact ((summaryIndex c).vectors_covers _).mpr fun _ => summaryIndex_cover _
  · exact ((summaryIndex c).vectors_covers _).mpr fun _ => summaryIndex_cover _

private def maybeBoundsIndex (k c : Nat) : FiniteIndex (Option (Bounds k c)) :=
  (FiniteIndex.ofList [none]).append ((boundsIndex k c).map some)

private theorem maybeBoundsIndex_cover (v : Option (Bounds k c)) : (maybeBoundsIndex k c).Covers v := by
  cases v with
  | none => exact FiniteIndex.append_covers.mpr (.inl (FiniteIndex.ofList_covers.mpr (by simp)))
  | some v => exact FiniteIndex.append_covers.mpr (.inr
      (FiniteIndex.map_covers.mpr ⟨v, boundsIndex_cover v, rfl⟩))

private def limitsIndex (k c : Nat) : FiniteIndex (Limits k k c) :=
  let bits := bitIndex.vectors k
  let cuts := (indices c).vectors k
  (bits.prod (bits.prod (cuts.prod (cuts.prod (cuts.prod cuts))))).map
    fun (above, below, lo, hi, left, right) => ⟨above, below, lo, hi, left, right⟩

private theorem limitsIndex_cover (v : Limits k k c) : (limitsIndex k c).Covers v := by
  rcases v with ⟨above, below, lo, hi, left, right⟩
  refine FiniteIndex.map_covers.mpr ⟨(above, below, lo, hi, left, right), ?_, rfl⟩
  repeat rw [FiniteIndex.prod_covers]
  simp only [FiniteIndex.vectors_covers]
  exact ⟨fun _ => bitIndex_cover _, fun _ => bitIndex_cover _, fun _ => indices_cover _,
    fun _ => indices_cover _, fun _ => indices_cover _, fun _ => indices_cover _⟩

private def rectangleIndex (k c : Nat) : FiniteIndex (Rectangle k k c) :=
  (bitIndex.map Rectangle.empty).append
    (((indices c).prod (bitIndex.prod (limitsIndex k c))).map
      fun (axis, strict, limits) => .separated axis strict limits)

private theorem rectangleIndex_cover (v : Rectangle k k c) : (rectangleIndex k c).Covers v := by
  cases v with
  | empty b => exact FiniteIndex.append_covers.mpr (.inl (FiniteIndex.map_covers.mpr ⟨b, bitIndex_cover b, rfl⟩))
  | separated axis strict limits =>
    exact FiniteIndex.append_covers.mpr (.inr (FiniteIndex.map_covers.mpr ⟨(axis, strict, limits),
      FiniteIndex.prod_covers.mpr ⟨indices_cover axis,
        FiniteIndex.prod_covers.mpr ⟨bitIndex_cover strict, limitsIndex_cover limits⟩⟩, rfl⟩))

private def shapeIndex : FiniteIndex Shape := FiniteIndex.ofList [.empty, .singleton, .dense]

private def kindIndex := FiniteIndex.ofList CutKind.all

/-- Decode a mixed-radix branch number with the class and name dimensions
already chosen. The decoder only indexes the fields of this branch. -/
def branchIndex (k n c : Nat) : FiniteIndex (Branch k) :=
  let kinds := (kindIndex.vectors c).vectors k
  let bounds := (maybeBoundsIndex k c).vectors n
  let rects := ((rectangleIndex k c).vectors k).vectors k
  ((shapeIndex.vectors k).prod (kinds.prod ((labelIndex k).vectors n |>.prod (bounds.prod (bounds.prod rects))))).map
    fun (shape, kind, label, lo, hi, rect) =>
      ⟨n, c, shape, kind, label, fun upper => if upper then hi else lo, rect⟩

theorem branchIndex_count (k n c : Nat) : (branchIndex k n c).count = branchCount k n c := by
  simp only [branchIndex, labelIndex, maybeBoundsIndex, boundsIndex, rectangleIndex, limitsIndex,
    summaryIndex, shapeIndex, kindIndex, bitIndex, indices, FiniteIndex.map, FiniteIndex.prod,
    FiniteIndex.append, FiniteIndex.vectors_count, FiniteIndex.ofList, bits, CutKind.all,
    List.length_finRange, List.length_cons, List.length_nil, branchCount]
  have power : c ^ k * (c ^ k * (c ^ k * c ^ k)) = c ^ (4 * k) := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  simp only [Nat.reduceAdd, power, Nat.mul_comm c 2]

theorem branchIndex_mem {k n c : Nat} (i : Fin (branchIndex k n c).count)
    (hn : n ≤ classLimit k) (hc : c ≤ nameLimit k n) :
    (branchIndex k n c).read i ∈ enumerate k := by
  exact mem_enumerate _ hn hc

theorem branchIndex_covers {B : Branch k} : (branchIndex k B.classes B.names).Covers B := by
  rcases B with ⟨n, c, shape, kind, label, bounds, rect⟩
  refine FiniteIndex.map_covers.mpr ⟨(shape, kind, label, bounds false, bounds true, rect), ?_, ?_⟩
  · repeat rw [FiniteIndex.prod_covers]
    simp only [FiniteIndex.vectors_covers]
    refine ⟨?_, fun i j => FiniteIndex.ofList_covers.mpr (CutKind.mem_all _),
      fun i => labelIndex_cover _, fun i => maybeBoundsIndex_cover _,
      fun i => maybeBoundsIndex_cover _, fun i j => rectangleIndex_cover _⟩
    intro i
    apply FiniteIndex.ofList_covers.mpr
    cases shape i <;> simp
  · have same : (fun upper => if upper then bounds true else bounds false) = bounds :=
      funext fun upper => by cases upper <;> rfl
    simp only [same]

theorem branchIndex_count_le {k n c : Nat} (hn : n ≤ classLimit k) (hc : c ≤ nameLimit k n) :
    (branchIndex k n c).count ≤ (enumerate k).length := by
  have lengthOf {α β : Type} (xs : List α) (f : α → List β) (a : α) (mem : a ∈ xs) :
      (f a).length ≤ (xs.flatMap f).length := by
    induction xs with
    | nil => simp at mem
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.mp mem with rfl | h
      · exact Nat.le_add_right ..
      · exact Nat.le_trans (ih h) (Nat.le_add_left ..)
  rw [branchIndex_count, ← branchesAt_length]
  exact Nat.le_trans
    (lengthOf (List.range (nameLimit k n + 1)) (branchesAt k n) c (List.mem_range.mpr (by omega)))
    (lengthOf (List.range (classLimit k + 1))
      (fun n => (List.range (nameLimit k n + 1)).flatMap (branchesAt k n))
      n (List.mem_range.mpr (by omega)))

private structure Mark (k n c : Nat) where
  tag : Option (Fin n)
  closed : Fin k → Fin 2 → Bool
  member : Fin c → Bool

private def marks (k n c : Nat) : List (Mark k n c) :=
  (options (List.finRange n)).flatMap fun tag =>
    (assignments (assignments bits 2) k).flatMap fun closed =>
      (assignments bits c).map fun member => ⟨tag, closed, member⟩

abbrev Branch.States {k : Nat} (B : Branch k) := (marks k B.classes B.names).length
abbrev Branch.Registers {k : Nat} (B : Branch k) := 1 + B.names + 3 * k

theorem Branch.states_eq {k : Nat} (B : Branch k) :
    B.States = (B.classes + 1) * (4 ^ k * 2 ^ B.names) := by
  simp [Branch.States, marks, options, bits, assignments_length, List.length_flatMap, List.map_const',
    List.sum_replicate_nat, Function.comp_def, Nat.add_mul, Nat.add_comm]

private def Branch.mark (B : Branch k) (p : Fin B.States) : Mark k B.classes B.names :=
  (marks k B.classes B.names)[p.val]

def Branch.layout (B : Branch k) : ProtectedTargetPlan.Layout B.States B.Registers k B.names B.classes where
  tag p := (B.mark p).tag
  precedence := ⟨0, by unfold Branch.Registers; omega⟩
  name i := ⟨1 + i.val, by have := i.isLt; unfold Branch.Registers; omega⟩
  boundary i hi := ⟨1 + B.names + k + 2 * i.val + hi.toNat, by
    have := i.isLt
    cases hi <;> simp <;> unfold Branch.Registers <;> omega⟩
  closed i hi p := (B.mark p).closed i (if hi then 1 else 0)

def Branch.axes (B : Branch k) (i : Fin k) : Axis B.States B.Registers B.names where
  rank := ⟨1 + B.names + i.val, by have := i.isLt; unfold Branch.Registers; omega⟩
  labels := ⟨fun p => (B.layout.tag p).any (fun t => (B.label t).axis == i), fun j p => (B.mark p).member j⟩
  kind := B.kind i
  shape := B.shape i

/-- Assign the register layout using one precedence coordinate, the names,
one rank per axis, and the two boundary coordinates of each axis. -/
def Branch.valuation {X : Type} (B : Branch k) (precedence : X) (name : Fin B.names → X)
    (rank : Fin k → X) (boundary : Fin k → Bool → X) (j : Fin B.Registers) : X :=
  if h0 : j.val = 0 then precedence
  else if h : j.val < 1 + B.names then name ⟨j.val - 1, by omega⟩
  else if h : j.val < 1 + B.names + k then rank ⟨j.val - (1 + B.names), by omega⟩
  else
    let n := j.val - (1 + B.names + k)
    boundary ⟨n / 2, by have hj := j.isLt; unfold Branch.Registers at hj; omega⟩ (decide (n % 2 = 1))

@[simp] theorem Branch.valuation_precedence {X : Type} (B : Branch k) (p : X)
    (n : Fin B.names → X) (r : Fin k → X) (b : Fin k → Bool → X) :
    B.valuation p n r b B.layout.precedence = p := rfl

@[simp] theorem Branch.valuation_name {X : Type} (B : Branch k) (p : X)
    (n : Fin B.names → X) (r : Fin k → X) (b : Fin k → Bool → X) (j : Fin B.names) :
    B.valuation p n r b (B.layout.name j) = n j := by
  dsimp only [Branch.valuation, Branch.layout]
  rw [dite_eq_right (show 1 + j.val ≠ 0 by omega),
    dite_eq_left (show 1 + j.val < 1 + B.names by have := j.isLt; omega)]
  congr 1
  apply Fin.ext
  simp

@[simp] theorem Branch.valuation_rank {X : Type} (B : Branch k) (p : X)
    (n : Fin B.names → X) (r : Fin k → X) (b : Fin k → Bool → X) (j : Fin k) :
    B.valuation p n r b ((B.axes j).rank) = r j := by
  dsimp only [Branch.valuation, Branch.axes]
  rw [dite_eq_right (show 1 + B.names + j.val ≠ 0 by omega),
    dite_eq_right (show ¬ 1 + B.names + j.val < 1 + B.names by omega),
    dite_eq_left (show 1 + B.names + j.val < 1 + B.names + k by have := j.isLt; omega)]
  congr 1
  apply Fin.ext
  simp

@[simp] theorem Branch.valuation_boundary {X : Type} (B : Branch k) (p : X)
    (n : Fin B.names → X) (r : Fin k → X) (b : Fin k → Bool → X) (j : Fin k) (hi : Bool) :
    B.valuation p n r b (B.layout.boundary j hi) = b j hi := by
  dsimp only [Branch.valuation, Branch.layout]
  let idx := 1 + B.names + k + 2 * j.val + hi.toNat
  rw [dite_eq_right (show idx ≠ 0 by unfold idx; omega),
    dite_eq_right (show ¬ idx < 1 + B.names by unfold idx; omega),
    dite_eq_right (show ¬ idx < 1 + B.names + k by unfold idx; omega)]
  change b ⟨(idx - (1 + B.names + k)) / 2, _⟩ (decide ((idx - (1 + B.names + k)) % 2 = 1)) = _
  have index : (idx - (1 + B.names + k)) / 2 = j.val := by unfold idx; cases hi <;> simp <;> omega
  have side : decide ((idx - (1 + B.names + k)) % 2 = 1) = hi := by
    unfold idx
    cases hi <;> simp <;> omega
  rw [side]
  exact congrArg (fun i => b i hi) (Fin.ext index)

theorem Branch.valuation_values {X : Type} (B : Branch k) (P : X → Prop) (p : X)
    (n : Fin B.names → X) (r : Fin k → X) (b : Fin k → Bool → X)
    (hp : P p) (hn : ∀ i, P (n i)) (hr : ∀ i, P (r i)) (hb : ∀ i hi, P (b i hi))
    (j : Fin B.Registers) : P (B.valuation p n r b j) := by
  unfold Branch.valuation
  split
  · exact hp
  · split
    · exact hn _
    · split
      · exact hr _
      · exact hb _ _

/-- Any class tag, set of cut endpoint bits, and named-cut memberships can
be represented by a state. An unmarked node uses the absent tag. -/
theorem Branch.existsState (B : Branch k) (tag : Option (Fin B.classes))
    (closed : Fin k → Bool → Bool) (member : Fin B.names → Bool) :
    ∃ p : Fin B.States, B.layout.tag p = tag ∧
      (∀ i hi, B.layout.closed i hi p = closed i hi) ∧
      ∀ i j, (B.axes i).labels.member j p = member j := by
  let c : Fin k → Fin 2 → Bool := fun i b => closed i (b == 1)
  have listed : (⟨tag, c, member⟩ : Mark k B.classes B.names) ∈ marks k B.classes B.names :=
    List.mem_flatMap.mpr ⟨tag, mem_options _ (fun _ _ => List.mem_finRange _), List.mem_flatMap.mpr
      ⟨c, mem_assignments _ _ _ (fun i => mem_assignments _ _ _ (fun j => mem_bits (c i j))),
        List.mem_map.mpr ⟨member, mem_assignments _ _ _ (fun j => mem_bits (member j)), rfl⟩⟩⟩
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem listed
  let p : Fin B.States := ⟨i, hi⟩
  have hm : B.mark p = ⟨tag, c, member⟩ := eq
  refine ⟨p, congrArg Mark.tag hm, ?_, fun _ j => congrArg (fun m => m.member j) hm⟩
  intro t hi
  change (B.mark p).closed t (if hi then 1 else 0) = closed t hi
  rw [hm]
  cases hi <;> rfl

def Branch.table (B : Branch k) : Table k k B.names B.classes :=
  ⟨id, B.label, B.bounds⟩

def Branch.base (B : Branch k) : GenTreeRegAuto B.States B.Registers 0 where
  init _ _ := true
  trans _ _ _ _ := true
  accepts i := Fin.elim0 i

def accepts (J : Input) (B : Branch J.colors) : Bool :=
  (List.finRange J.colors).all (fun t => validShape J t (B.shape t)) &&
    ProtectedPrunedDomain.isNonemptyWithTypeChecks J B.layout B.table B.axes B.base B.rectangle (fun _ => true)

theorem accepts_sound (J : Decision.ProtectedInput) (B : Branch J.val.colors)
    (h : accepts J.val B = true) : Decision.ProtectedSat J :=
  ProtectedPrunedDomain.satisfiable_of_branch J.val B.layout B.table B.axes B.base B.rectangle
    (fun _ => true) J.property ((Bool.and_eq_true _ _).mp h).2

def anyAccepts (J : Decision.ProtectedInput) : Bool :=
  (enumerate J.val.colors).any (accepts J.val)

theorem anyAccepts_iff (J : Decision.ProtectedInput) :
    anyAccepts J = true ↔ ∃ B : Branch J.val.colors,
      B.classes ≤ classLimit J.val.colors ∧ B.names ≤ nameLimit J.val.colors B.classes ∧ accepts J.val B = true := by
  rw [anyAccepts, List.any_eq_true]
  exact ⟨fun ⟨B, h, ok⟩ => ⟨B, (bounds_of_mem h).1, (bounds_of_mem h).2, ok⟩,
    fun ⟨B, hn, hc, ok⟩ => ⟨B, mem_enumerate B hn hc, ok⟩⟩

theorem generated_sound (J : Decision.ProtectedInput) (h : anyAccepts J = true) :
    Decision.ProtectedSat J := by
  obtain ⟨B, _, accepted⟩ := List.any_eq_true.mp h
  exact accepts_sound J B accepted

def inputTest (input : Decision.Input) : Bool :=
  (ProtectedClauseCompiler.protectedBranches input).any anyAccepts

theorem input_sound (input : Decision.Input) (h : inputTest input = true) : Decision.Sat input := by
  obtain ⟨J, hJ, accepted⟩ := List.any_eq_true.mp h
  exact (ProtectedClauseCompiler.protectedBranches_correct input).mpr ⟨J, hJ, generated_sound J accepted⟩

/-- The mixed-radix index follows the same order as the nested list
enumeration, including the optional bounds and the two rectangle cases. -/
theorem enumerate_index_order (k : Nat) :
    enumerate k = (List.range (classLimit k + 1)).flatMap fun n =>
      (List.range (nameLimit k n + 1)).flatMap fun c => (branchIndex k n c).rows := by
  simp only [enumerate, branchesAt, branchIndex, shapeIndex, kindIndex, labelIndex,
    maybeBoundsIndex, boundsIndex, summaryIndex, rectangleIndex, limitsIndex, bitIndex,
    indices, labels, options, bounds, summaries, rectangles, limits, FiniteIndex.rows_map,
    FiniteIndex.rows_prod, FiniteIndex.rows_append, FiniteIndex.rows_vectors,
    FiniteIndex.rows_list, List.map_flatMap, List.map_map, Function.comp_def,
    List.singleton_append]

end FO2PO.ProtectedBranchGeneration
