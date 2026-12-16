import FO2PO.Guarded
import FO2PO.Statements

/-! Unary address predicates for the guarded encoding of configurations.
Addresses list their least significant predicate first. The successor formula
checks ordinary increment, so the greatest address has no successor. -/
namespace FO2PO.Guarded.Addresses

def truth : Guarded n := .neg .falsum

def either (p q : Guarded n) : Guarded n := .neg (.and (.neg p) (.neg q))

@[simp] private theorem truth_holds (M : Model n) (e : Assignment M.Domain) : Holds M e truth := by
  simp [truth, Holds]

@[simp] private theorem either_holds (M : Model n) (e : Assignment M.Domain) (p q : Guarded n) :
    Holds M e (either p q) ↔ Holds M e p ∨ Holds M e q := by
  classical
  by_cases h : Holds M e p <;> simp [either, Holds, h]

open Classical in
noncomputable def digit (M : Model n) (p : Fin n) (a : M.Domain) : Nat := if M.unary p a then 1 else 0

noncomputable def position (M : Model n) (a : M.Domain) : List (Fin n) → Nat
  | [] => 0
  | p :: rest => 2 * position M a rest + digit M p a

theorem position_lt (M : Model n) (a : M.Domain) (ps : List (Fin n)) : position M a ps < 2 ^ ps.length := by
  induction ps with
  | nil => exact Nat.zero_lt_one
  | cons p rest ih =>
    have bit : digit M p a < 2 := by
      classical
      by_cases h : M.unary p a <;> simp [digit, h]
    simp only [position, List.length_cons, Nat.pow_succ]
    omega

def equal (u v : FO2PO.Var) : List (Fin n) → Guarded n
  | [] => truth
  | p :: rest =>
    .and (either (.and (.atom p u) (.atom p v)) (.and (.neg (.atom p u)) (.neg (.atom p v)))) (equal u v rest)

def successor (u v : FO2PO.Var) : List (Fin n) → Guarded n
  | [] => .falsum
  | p :: rest => either
      (.and (.and (.neg (.atom p u)) (.atom p v)) (successor u v rest))
      (.and (.and (.atom p u) (.neg (.atom p v))) (equal u v rest))

def equalTo (v : FO2PO.Var) : List (Fin n) → Nat → Guarded n
  | [], target => if target = 0 then truth else .falsum
  | p :: rest, target =>
    .and (if target % 2 = 0 then .neg (.atom p v) else .atom p v) (equalTo v rest (target / 2))

def atLeast (v : FO2PO.Var) : List (Fin n) → Nat → Guarded n
  | [], target => if target = 0 then truth else .falsum
  | p :: rest, target =>
    if target % 2 = 0 then atLeast v rest (target / 2)
    else either (atLeast v rest (target / 2 + 1)) (.and (.atom p v) (equalTo v rest (target / 2)))

theorem equal_holds (M : Model n) (e : Assignment M.Domain) (u v : FO2PO.Var) (ps : List (Fin n)) :
    Holds M e (equal u v ps) ↔ position M (e u) ps = position M (e v) ps := by
  classical
  induction ps with
  | nil => simp [equal, position]
  | cons p rest ih =>
    by_cases a : M.unary p (e u) <;> by_cases b : M.unary p (e v) <;>
      simp [equal, Holds, ih, position, digit, a, b] <;> omega

/-- The address of `u` is the address of `v` plus one, without wraparound. -/
theorem successor_holds (M : Model n) (e : Assignment M.Domain) (u v : FO2PO.Var) (ps : List (Fin n)) :
    Holds M e (successor u v ps) ↔ position M (e u) ps = position M (e v) ps + 1 := by
  classical
  induction ps with
  | nil => simp [successor, position, Holds]
  | cons p rest ih =>
    by_cases a : M.unary p (e u) <;> by_cases b : M.unary p (e v) <;>
      simp [successor, Holds, equal_holds, ih, position, digit, a, b] <;> omega

theorem equalTo_holds (M : Model n) (e : Assignment M.Domain) (v : FO2PO.Var) (ps : List (Fin n)) (target : Nat) :
    Holds M e (equalTo v ps target) ↔ position M (e v) ps = target := by
  classical
  induction ps generalizing target with
  | nil => by_cases zero : target = 0 <;> simp [equalTo, zero, position, Holds, eq_comm]
  | cons p rest ih =>
    have repr := Nat.mod_add_div target 2
    have bit := Nat.mod_lt target (by decide : 0 < 2)
    by_cases even : target % 2 = 0 <;> by_cases a : M.unary p (e v) <;>
      simp [equalTo, Holds, ih, position, digit, even, a] <;> omega

theorem atLeast_holds (M : Model n) (e : Assignment M.Domain) (v : FO2PO.Var) (ps : List (Fin n)) (target : Nat) :
    Holds M e (atLeast v ps target) ↔ target ≤ position M (e v) ps := by
  classical
  induction ps generalizing target with
  | nil => by_cases zero : target = 0 <;> simp [atLeast, zero, position, Holds]
  | cons p rest ih =>
    have repr := Nat.mod_add_div target 2
    have bit := Nat.mod_lt target (by decide : 0 < 2)
    by_cases even : target % 2 = 0 <;> by_cases a : M.unary p (e v) <;>
      simp [atLeast, Holds, ih, equalTo_holds, position, digit, even, a] <;> omega

theorem equal_nodes (u v : FO2PO.Var) (ps : List (Fin n)) : nodes (equal u v ps) ≤ 13 * ps.length + 2 := by
  induction ps with
  | nil => exact Nat.le_refl 2
  | cons p rest ih => simp only [equal, either, nodes, List.length_cons]; omega

theorem equalTo_nodes (v : FO2PO.Var) (ps : List (Fin n)) (target : Nat) :
    nodes (equalTo v ps target) ≤ 3 * ps.length + 2 := by
  induction ps generalizing target with
  | nil => by_cases zero : target = 0 <;> simp [equalTo, zero, truth, nodes]
  | cons p rest ih =>
    have tail := ih (target / 2)
    by_cases even : target % 2 = 0 <;> simp [equalTo, even, nodes] <;> omega

private theorem square_step (length : Nat) : (length + 1 + 1) ^ 2 = (length + 1) ^ 2 + 2 * length + 3 := by
  rw [Nat.pow_two, show (length + 1) ^ 2 = (length + 1) * (length + 1) from Nat.pow_two _]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

theorem successor_nodes (u v : FO2PO.Var) (ps : List (Fin n)) :
    nodes (successor u v ps) ≤ 16 * (ps.length + 1) ^ 2 := by
  induction ps with
  | nil => exact (by decide : 1 ≤ 16)
  | cons p rest ih =>
    have same := equal_nodes u v rest
    simp only [successor, either, nodes, List.length_cons, square_step, Nat.mul_add]
    omega

theorem atLeast_nodes (v : FO2PO.Var) (ps : List (Fin n)) (target : Nat) :
    nodes (atLeast v ps target) ≤ 16 * (ps.length + 1) ^ 2 := by
  induction ps generalizing target with
  | nil => by_cases zero : target = 0 <;> simp [atLeast, zero, truth, nodes]
  | cons p rest ih =>
    have same := equalTo_nodes v rest (target / 2)
    have keep := ih (target / 2)
    have carry := ih (target / 2 + 1)
    by_cases even : target % 2 = 0 <;>
      simp [atLeast, even, either, nodes, square_step, Nat.mul_add] <;> omega

/-- A labelled greatest address and a guarded predecessor for each labelled
    positive address generate a complete configuration row. -/
def initialSpine (label : Fin n) (ps : List (Fin n)) : Guarded n :=
  .and (.some .x (.and (.atom label .x) (equalTo .x ps (2 ^ ps.length - 1))))
    (.neg (.some .x (.and (.atom label .x) (.and (.neg (equalTo .x ps 0))
      (.neg (.move .x false (.and (.atom label .y) (successor .x .y ps))))))))

theorem initialSpine_holds (M : Model n) (e : Assignment M.Domain) (label : Fin n) (ps : List (Fin n)) :
    Holds M e (initialSpine label ps) ↔
      (∃ last, M.unary label last ∧ position M last ps = 2 ^ ps.length - 1) ∧
      ∀ a, M.unary label a → position M a ps ≠ 0 →
        ∃ b, M.T b a ∧ M.unary label b ∧ position M a ps = position M b ps + 1 := by
  classical
  simp [initialSpine, Holds, edge, Var.other, FO2PO.update, assignPair, equalTo_holds, successor_holds]

private theorem chainAt {D : Type u} (T : D → D → Prop) (trans : ∀ {a b c}, T a b → T b c → T a c)
    (tagged : D → Prop) (rank : D → Nat)
    (predecessor : ∀ a, tagged a → rank a ≠ 0 → ∃ b, T b a ∧ tagged b ∧ rank a = rank b + 1)
    (last : Nat) (tip : D) (tag : tagged tip) (address : rank tip = last) :
    ∃ cells : Nat → D, cells last = tip ∧ (∀ i ≤ last, tagged (cells i) ∧ rank (cells i) = i) ∧
      ∀ i j, i < j → j ≤ last → T (cells i) (cells j) := by
  induction last generalizing tip with
  | zero =>
    refine ⟨fun _ => tip, rfl, ?_, ?_⟩
    · intro i hi
      have zero : i = 0 := by omega
      exact ⟨tag, address.trans zero.symm⟩
    · intro i j ij bound
      omega
  | succ last ih =>
    obtain ⟨previous, edge, previousTag, previousAddress⟩ := predecessor tip tag (by omega)
    have place : rank previous = last := by omega
    obtain ⟨lower, lowerTip, describe, ordered⟩ := ih previous previousTag place
    let cells (i : Nat) := if i = last + 1 then tip else lower i
    refine ⟨cells, by simp [cells], ?_, ?_⟩
    · intro i hi
      by_cases top : i = last + 1
      · exact ⟨by simpa [cells, top] using tag, by simpa [cells, top] using address⟩
      · simpa [cells, top] using describe i (by omega)
    · intro i j ij hj
      have below : i ≠ last + 1 := by omega
      by_cases top : j = last + 1
      · have link : T (lower i) tip := by
          by_cases same : i = last
          · rw [same, lowerTip]
            exact edge
          · exact trans (ordered i last (by omega) (Nat.le_refl _)) (by rw [lowerTip]; exact edge)
        simpa [cells, below, top] using link
      · simpa [cells, below, top] using ordered i j ij (by omega)

/-- Recover one point at every address, ordered by the transitive guard. -/
theorem initialSpine_extract (M : Model n) (e : Assignment M.Domain) (label : Fin n) (ps : List (Fin n))
    (valid : Holds M e (initialSpine label ps)) :
    ∃ cells : Fin (2 ^ ps.length) → M.Domain,
      (∀ i, M.unary label (cells i) ∧ position M (cells i) ps = i.val) ∧
      ∀ i j, i.val < j.val → M.T (cells i) (cells j) := by
  obtain ⟨⟨tip, tagged, address⟩, predecessor⟩ := (initialSpine_holds M e label ps).mp valid
  obtain ⟨cells, _, positions, order⟩ := chainAt M.T M.trans (M.unary label) (fun a => position M a ps) predecessor _ tip tagged address
  exact ⟨fun i => cells i.val, fun i => positions _ (by have h := i.isLt; omega),
    fun _ j h => order _ _ h (by have h := j.isLt; omega)⟩

theorem initialSpine_nodes (label : Fin n) (ps : List (Fin n)) :
    nodes (initialSpine label ps) ≤ 40 * (ps.length + 1) ^ 2 := by
  have high := equalTo_nodes .x ps (2 ^ ps.length - 1)
  have low := equalTo_nodes .x ps 0
  have next := successor_nodes .x .y ps
  have linear : ps.length + 1 ≤ (ps.length + 1) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  simp only [initialSpine, nodes]
  omega

def onInitial (label : Fin n) (condition result : Guarded n) : Guarded n :=
  .neg (.some .x (.and (.atom label .x) (.and condition (.neg result))))

private theorem onInitial_holds (M : Model n) (e : Assignment M.Domain) (label : Fin n) (condition result : Guarded n) :
    Holds M e (onInitial label condition result) ↔
      ∀ a, M.unary label a → Holds M (update e .x a) condition → Holds M (update e .x a) result := by
  classical
  simp [onInitial, Holds]

def initialInputCell (label symbol : Fin n) (ps : List (Fin n)) (address : Nat) : Guarded n :=
  onInitial label (equalTo .x ps address) (.atom symbol .x)

theorem initialInputCell_nodes (label symbol : Fin n) (ps : List (Fin n)) (address : Nat) :
    nodes (initialInputCell label symbol ps address) ≤ 3 * ps.length + 9 := by
  have size := equalTo_nodes .x ps address
  simp only [initialInputCell, onInitial, nodes]
  omega

private def writeInput (label : Fin n) (symbols : Bool → Fin n) (ps : List (Fin n)) : Nat → List Bool → Guarded n
  | _, [] => truth
  | start, b :: rest => .and (initialInputCell label (symbols b) ps start)
      (writeInput label symbols ps (start + 1) rest)

private theorem writeInput_eq_fold (label : Fin n) (symbols : Bool → Fin n) (ps : List (Fin n))
    (start : Nat) (w : List Bool) :
    writeInput label symbols ps start w =
      (w.zipIdx start).foldr (fun entry tail => .and (initialInputCell label (symbols entry.1) ps entry.2) tail)
        (.neg .falsum) := by
  induction w generalizing start with
  | nil => rfl
  | cons b rest ih => simp only [writeInput, List.zipIdx_cons, List.foldr_cons, ih]

private theorem writeInput_holds (M : Model n) (e : Assignment M.Domain) (label : Fin n) (symbols : Bool → Fin n)
    (ps : List (Fin n)) (start : Nat) (w : List Bool) : Holds M e (writeInput label symbols ps start w) ↔
      ∀ i b, w[i]? = some b → ∀ a, M.unary label a → position M a ps = start + i → M.unary (symbols b) a := by
  induction w generalizing start with
  | nil => simp [writeInput]
  | cons b w ih =>
    simp only [writeInput, initialInputCell, Holds, onInitial_holds, equalTo_holds, update_self, ih]
    constructor
    · rintro ⟨first, next⟩ i x found a tagged address
      cases i with
      | zero =>
        have same : b = x := Option.some.inj found
        exact same ▸ first a tagged (by simpa using address)
      | succ i =>
        exact next i x found a tagged (by omega)
    · intro h
      refine ⟨fun a tagged address => h 0 b rfl a tagged (by simp [address]), ?_⟩
      intro i x found a tagged address
      exact h (i + 1) x found a tagged (by omega)

def initialHead (label head startState : Fin n) (ps : List (Fin n)) : Guarded n :=
  onInitial label (equalTo .x ps 0) (.and (.atom head .x) (.atom startState .x))

def initialBlanks (label blank : Fin n) (ps : List (Fin n)) (inputLength : Nat) : Guarded n :=
  onInitial label (atLeast .x ps inputLength) (.atom blank .x)

/-- Put the start state and head at address zero, write the input word, and
    require blank symbols at all remaining addresses of the initial row. -/
def initialTape (label head startState blank : Fin n) (symbols : Bool → Fin n) (ps : List (Fin n))
    (w : List Bool) : Guarded n :=
  .and (initialHead label head startState ps)
    (.and (writeInput label symbols ps 0 w) (initialBlanks label blank ps w.length))

theorem initialTape_holds (M : Model n) (e : Assignment M.Domain) (label head startState blank : Fin n)
    (symbols : Bool → Fin n) (ps : List (Fin n)) (w : List Bool) :
    Holds M e (initialTape label head startState blank symbols ps w) ↔
      (∀ a, M.unary label a → position M a ps = 0 → M.unary head a ∧ M.unary startState a) ∧
      (∀ i b, w[i]? = some b → ∀ a, M.unary label a → position M a ps = i → M.unary (symbols b) a) ∧
      (∀ a, M.unary label a → w.length ≤ position M a ps → M.unary blank a) := by
  simp only [initialTape, initialHead, initialBlanks, Holds, onInitial_holds, equalTo_holds, atLeast_holds, writeInput_holds, update_self, Nat.zero_add]

private theorem writeInput_nodes (label : Fin n) (symbols : Bool → Fin n) (ps : List (Fin n)) (start : Nat) (w : List Bool) :
    nodes (writeInput label symbols ps start w) ≤ (3 * ps.length + 10) * w.length + 2 := by
  induction w generalizing start with
  | nil => exact Nat.le_refl 2
  | cons b rest ih =>
    have address := equalTo_nodes .x ps start
    have tail := ih (start + 1)
    simp only [writeInput, initialInputCell, onInitial, nodes, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem initialTape_nodes (label head startState blank : Fin n) (symbols : Bool → Fin n) (ps : List (Fin n)) (w : List Bool) :
    nodes (initialTape label head startState blank symbols ps w) ≤
      (3 * ps.length + 10) * w.length + 16 * (ps.length + 1) ^ 2 + 3 * ps.length + 22 := by
  have zero := equalTo_nodes .x ps 0
  have write := writeInput_nodes label symbols ps 0 w
  have erase := atLeast_nodes .x ps w.length
  simp only [initialTape, initialHead, initialBlanks, onInitial, nodes]
  omega

def endAddress (forward : Bool) (ps : List (Fin n)) : Nat := if forward then 2 ^ ps.length - 1 else 0

/-- A row can be followed from its first address or recovered from its last. -/
def rowWalk (forward : Bool) (label : Fin n) (ps : List (Fin n)) : Guarded n :=
  onInitial label (.neg (equalTo .x ps (endAddress forward ps)))
    (.move .x forward (.and (.atom label .y)
      (if forward then successor .y .x ps else successor .x .y ps)))

theorem rowWalk_holds (M : Model n) (e : Assignment M.Domain) (forward : Bool) (label : Fin n) (ps : List (Fin n)) :
    Holds M e (rowWalk forward label ps) ↔ ∀ a, M.unary label a → position M a ps ≠ endAddress forward ps →
      ∃ b, edge M.T forward a b ∧ M.unary label b ∧
        (if forward then position M b ps = position M a ps + 1 else position M a ps = position M b ps + 1) := by
  cases forward <;> simp [rowWalk, onInitial_holds, Holds, edge, successor_holds, equalTo_holds,
    FO2PO.update, Var.other, assignPair]

structure Row (M : Model n) (label : Fin n) (ps : List (Fin n)) where
  cell : Fin (2 ^ ps.length) → M.Domain
  describe : ∀ i, M.unary label (cell i) ∧ position M (cell i) ps = i.val
  ordered : ∀ {i j}, i.val < j.val → M.T (cell i) (cell j)

private def first (ps : List (Fin n)) : Fin (2 ^ ps.length) := ⟨0, Nat.two_pow_pos _⟩

private def last (ps : List (Fin n)) : Fin (2 ^ ps.length) := ⟨2 ^ ps.length - 1, by have h := Nat.two_pow_pos ps.length; omega⟩

theorem row_from_last (M : Model n) (e : Assignment M.Domain) (label : Fin n) (ps : List (Fin n))
    (walk : Holds M e (rowWalk false label ps)) (tip : M.Domain) (tagged : M.unary label tip)
    (address : position M tip ps = (last ps).val) : ∃ row : Row M label ps, row.cell (last ps) = tip := by
  have step := (rowWalk_holds M e false label ps).mp walk
  obtain ⟨cells, same, positions, order⟩ := chainAt M.T M.trans (M.unary label) (fun a => position M a ps)
    step (last ps).val tip tagged address
  have fits (i : Fin (2 ^ ps.length)) : i.val ≤ (last ps).val := by have hi := i.isLt; simp only [last]; omega
  exact ⟨⟨fun i => cells i.val, fun i => positions i.val (fits i), fun {i j} ij => order _ _ ij (fits j)⟩, same⟩

theorem row_from_first (M : Model n) (e : Assignment M.Domain) (label : Fin n) (ps : List (Fin n))
    (walk : Holds M e (rowWalk true label ps)) (seed : M.Domain) (tagged : M.unary label seed)
    (address : position M seed ps = 0) : ∃ row : Row M label ps, row.cell (first ps) = seed := by
  let max := (last ps).val
  let rank (a : M.Domain) := max - position M a ps
  have bounded (a : M.Domain) : position M a ps ≤ max := by
    have inside := position_lt M a ps
    simp only [max, last]
    omega
  have step (a : M.Domain) (tag : M.unary label a) (positive : rank a ≠ 0) :
      ∃ b, M.T a b ∧ M.unary label b ∧ rank a = rank b + 1 := by
    have h : position M a ps ≠ endAddress true ps := by
      change position M a ps ≠ max
      dsimp only [rank] at positive
      omega
    obtain ⟨b, ab, tagB, next⟩ := (rowWalk_holds M e true label ps).mp walk a tag h
    refine ⟨b, ab, tagB, ?_⟩
    change position M b ps = position M a ps + 1 at next
    have bound := bounded b
    dsimp only [rank]
    omega
  obtain ⟨cells, endpoint, positions, order⟩ := chainAt (fun a b => M.T b a) (fun h₁ h₂ => M.trans h₂ h₁)
    (M.unary label) rank step max seed tagged (by simp [rank, address])
  let row : Fin (2 ^ ps.length) → M.Domain := fun i => cells (max - i.val)
  have allPositions (i : Fin (2 ^ ps.length)) : M.unary label (row i) ∧ position M (row i) ps = i.val := by
    obtain ⟨tag, h⟩ := positions (max - i.val) (Nat.sub_le _ _)
    have inside : i.val ≤ max := by have hi := i.isLt; simp only [max, last]; omega
    have bounds := bounded (row i)
    change max - position M (row i) ps = max - i.val at h
    exact ⟨tag, by omega⟩
  have increasing {i j : Fin (2 ^ ps.length)} (ij : i.val < j.val) : M.T (row i) (row j) := by
    have inside : j.val ≤ max := by have hj := j.isLt; simp only [max, last]; omega
    exact order (max - j.val) (max - i.val) (by omega) (Nat.sub_le _ _)
  exact ⟨⟨row, allPositions, increasing⟩, by simpa [row, first] using endpoint⟩

def childLinks (forward : Bool) (parent child₀ child₁ : Fin n) (ps : List (Fin n)) : Guarded n :=
  let child (tag : Fin n) := .move .x forward (.and (.atom tag .y) (equalTo .y ps (endAddress (!forward) ps)))
  onInitial parent (equalTo .x ps (endAddress forward ps)) (.and (child child₀) (child child₁))

theorem childLinks_holds (M : Model n) (e : Assignment M.Domain) (forward : Bool)
    (parent child₀ child₁ : Fin n) (ps : List (Fin n)) : Holds M e (childLinks forward parent child₀ child₁ ps) ↔
      ∀ a, M.unary parent a → position M a ps = endAddress forward ps →
        (∃ b, edge M.T forward a b ∧ M.unary child₀ b ∧ position M b ps = endAddress (!forward) ps) ∧
        (∃ b, edge M.T forward a b ∧ M.unary child₁ b ∧ position M b ps = endAddress (!forward) ps) := by
  simp [childLinks, onInitial_holds, Holds, equalTo_holds, FO2PO.update, Var.other, assignPair]

private theorem Row.from_first {M : Model n} {label : Fin n} {ps : List (Fin n)}
    (row : Row M label ps) {x : M.Domain} (edge : M.T x (row.cell (first ps))) (i : Fin (2 ^ ps.length)) : M.T x (row.cell i) := by
  by_cases same : first ps = i
  · exact same ▸ edge
  · have pos : 0 < i.val := by
      have nonzero : i.val ≠ 0 := fun zero => same (Fin.ext zero.symm)
      omega
    exact M.trans edge (row.ordered pos)

private theorem Row.to_last {M : Model n} {label : Fin n} {ps : List (Fin n)}
    (row : Row M label ps) {x : M.Domain} (edge : M.T (row.cell (last ps)) x) (i : Fin (2 ^ ps.length)) : M.T (row.cell i) x := by
  by_cases same : last ps = i
  · exact same ▸ edge
  · have lt : i.val < (last ps).val := by
      have outside : i.val ≠ (last ps).val := fun equ => same (Fin.ext equ.symm)
      have fits := i.isLt
      simp only [last] at outside ⊢
      omega
    exact M.trans (row.ordered lt) edge

/-- The boundary links force complete child rows and all parent-to-child guard
    comparisons in the direction prescribed for this layer. -/
theorem extract_children (M : Model n) (e : Assignment M.Domain) (forward : Bool)
    (parent child₀ child₁ : Fin n) (ps : List (Fin n)) (row : Row M parent ps)
    (linked : Holds M e (childLinks forward parent child₀ child₁ ps))
    (walk₀ : Holds M e (rowWalk forward child₀ ps)) (walk₁ : Holds M e (rowWalk forward child₁ ps)) :
    ∃ left : Row M child₀ ps, ∃ right : Row M child₁ ps,
      ∀ i j, edge M.T forward (row.cell i) (left.cell j) ∧ edge M.T forward (row.cell i) (right.cell j) := by
  have next := (childLinks_holds M e forward parent child₀ child₁ ps).mp linked
  cases forward with
  | true =>
    obtain ⟨⟨a, edge₀, label₀, start₀⟩, ⟨b, edge₁, label₁, start₁⟩⟩ :=
      next _ (row.describe (last ps)).1 (row.describe (last ps)).2
    obtain ⟨left, h₀⟩ := row_from_first M e child₀ ps walk₀ a label₀ start₀
    obtain ⟨right, h₁⟩ := row_from_first M e child₁ ps walk₁ b label₁ start₁
    have link₀ : M.T (row.cell (last ps)) (left.cell (first ps)) := h₀.symm ▸ edge₀
    have link₁ : M.T (row.cell (last ps)) (right.cell (first ps)) := h₁.symm ▸ edge₁
    exact ⟨left, right, fun i j => ⟨left.from_first (row.to_last link₀ i) j, right.from_first (row.to_last link₁ i) j⟩⟩
  | false =>
    obtain ⟨⟨a, edge₀, label₀, start₀⟩, ⟨b, edge₁, label₁, start₁⟩⟩ :=
      next _ (row.describe (first ps)).1 (row.describe (first ps)).2
    obtain ⟨left, h₀⟩ := row_from_last M e child₀ ps walk₀ a label₀ start₀
    obtain ⟨right, h₁⟩ := row_from_last M e child₁ ps walk₁ b label₁ start₁
    have link₀ : M.T (left.cell (last ps)) (row.cell (first ps)) := h₀.symm ▸ edge₀
    have link₁ : M.T (right.cell (last ps)) (row.cell (first ps)) := h₁.symm ▸ edge₁
    exact ⟨left, right, fun i j => ⟨left.to_last (row.from_first link₀ i) j, right.to_last (row.from_first link₁ i) j⟩⟩

theorem rowWalk_nodes (forward : Bool) (label : Fin n) (ps : List (Fin n)) :
    nodes (rowWalk forward label ps) ≤ 16 * (ps.length + 1) ^ 2 + 3 * ps.length + 13 := by
  have addr := equalTo_nodes .x ps (endAddress forward ps)
  have back := successor_nodes .x .y ps
  have next := successor_nodes .y .x ps
  cases forward <;> simp [rowWalk, onInitial, nodes] <;> omega

theorem childLinks_nodes (forward : Bool) (parent child₀ child₁ : Fin n) (ps : List (Fin n)) :
    nodes (childLinks forward parent child₀ child₁ ps) ≤ 9 * ps.length + 19 := by
  have addr := equalTo_nodes .x ps (endAddress forward ps)
  have next := equalTo_nodes .y ps (endAddress (!forward) ps)
  simp only [childLinks, onInitial, nodes]
  omega

def initialConfiguration (label head startState blank : Fin n) (symbols : Bool → Fin n)
    (ps : List (Fin n)) (w : List Bool) : Guarded n :=
  .and (initialSpine label ps) (initialTape label head startState blank symbols ps w)

/-- View the initial configuration as a fixed spine and head, one clause
per input position, and a blank region determined by the input length. -/
theorem initialConfiguration_eq_fold (label head startState blank : Fin n) (symbols : Bool → Fin n)
    (ps : List (Fin n)) (w : List Bool) :
    initialConfiguration label head startState blank symbols ps w =
      .and (initialSpine label ps) (.and (initialHead label head startState ps)
        (.and ((w.zipIdx).foldr (fun entry tail => .and (initialInputCell label (symbols entry.1) ps entry.2) tail)
          (.neg .falsum)) (initialBlanks label blank ps w.length))) := by
  simp only [initialConfiguration, initialTape, writeInput_eq_fold]

theorem initialConfiguration_extract (M : Model n) (e : Assignment M.Domain) (label head startState blank : Fin n)
    (symbols : Bool → Fin n) (ps : List (Fin n)) (w : List Bool)
    (valid : Holds M e (initialConfiguration label head startState blank symbols ps w)) :
    ∃ row : Row M label ps, M.unary head (row.cell (first ps)) ∧ M.unary startState (row.cell (first ps)) ∧
      (∀ i b, w[i.val]? = some b → M.unary (symbols b) (row.cell i)) ∧
      (∀ i, w.length ≤ i.val → M.unary blank (row.cell i)) := by
  obtain ⟨cells, places, ordered⟩ := initialSpine_extract M e label ps valid.1
  obtain ⟨start, written, after⟩ := (initialTape_holds M e label head startState blank symbols ps w).mp valid.2
  obtain ⟨atHead, atState⟩ := start _ (places (first ps)).1 (places (first ps)).2
  exact ⟨⟨cells, places, ordered _ _⟩, atHead, atState,
    fun i b read => written i.val b read _ (places i).1 (places i).2,
    fun i lo => after _ (places i).1 (by rw [(places i).2]; exact lo)⟩

def agree (p q : Guarded n) : Guarded n := either (.and p q) (.and (.neg p) (.neg q))

@[simp] private theorem agree_holds (M : Model n) (e : Assignment M.Domain) (p q : Guarded n) :
    Holds M e (agree p q) ↔ (Holds M e p ↔ Holds M e q) := by
  classical
  by_cases h : Holds M e p <;> simp [agree, Holds, h]

/-- Copy one alphabet predicate at equal addresses whenever the old cell
    is unscanned. Two orientations account for the alternating guard direction. -/
def copyUnscanned (forward : Bool) (parent child head symbol : Fin n) (ps : List (Fin n)) : Guarded n :=
  let a : FO2PO.Var := if forward then .x else .y
  let b := Var.other a
  .neg (.pair (.and (.atom parent a) (.and (.atom child b) (.and (.neg (.atom head a))
    (.and (equal a b ps) (.neg (agree (.atom symbol a) (.atom symbol b))))))))

theorem copyUnscanned_holds (M : Model n) (e : Assignment M.Domain) (forward : Bool) (parent child head symbol : Fin n)
    (ps : List (Fin n)) : Holds M e (copyUnscanned forward parent child head symbol ps) ↔
      ∀ a b, edge M.T forward a b → M.unary parent a → M.unary child b → ¬ M.unary head a →
        position M a ps = position M b ps → (M.unary symbol a ↔ M.unary symbol b) := by
  classical
  cases forward with
  | true => simp [copyUnscanned, Holds, edge, Var.other, assignPair, equal_holds]
  | false =>
    simp only [copyUnscanned, Bool.false_eq_true, ite_false, Holds, edge, Var.other, assignPair, equal_holds,
      not_exists, not_and, Classical.not_not, agree_holds]
    constructor <;> intro h a b <;> exact h b a

theorem copyUnscanned_row (M : Model n) (e : Assignment M.Domain) (forward : Bool) {parent child : Fin n}
    (head symbol : Fin n) (ps : List (Fin n)) (row : Row M parent ps) (next : Row M child ps)
    (copy : Holds M e (copyUnscanned forward parent child head symbol ps))
    (connected : ∀ i j, edge M.T forward (row.cell i) (next.cell j)) (i : Fin (2 ^ ps.length))
    (notScanned : ¬ M.unary head (row.cell i)) : M.unary symbol (row.cell i) ↔ M.unary symbol (next.cell i) :=
  (copyUnscanned_holds M e forward parent child head symbol ps).mp copy _ _ (connected i i)
    (row.describe i).1 (next.describe i).1 notScanned ((row.describe i).2.trans (next.describe i).2.symm)

open Statements (Direction)

def headState (head state : Fin n) (v : FO2PO.Var) : Guarded n := .and (.atom head v) (.atom state v)

/-- Enforce the new state on the selected head cell of a successor row. The
    universal guard checks every matching neighbor, including the one chosen
    by row extraction. -/
def moveHead (dir : Direction) (tag head state : Fin n) (v : FO2PO.Var) (ps : List (Fin n)) : Guarded n :=
  let other := Var.other v
  match dir with
  | .stay => headState head state v
  | .left => .neg (.move v false (.and (.atom tag other)
      (.and (successor v other ps) (.neg (headState head state other)))))
  | .right => .neg (.move v true (.and (.atom tag other)
      (.and (successor other v ps) (.neg (headState head state other)))))

theorem moveHead_holds (M : Model n) (e : Assignment M.Domain) (dir : Direction) (tag head state : Fin n)
    (v : FO2PO.Var) (ps : List (Fin n)) : Holds M e (moveHead dir tag head state v ps) ↔
      match dir with
      | .stay => M.unary head (e v) ∧ M.unary state (e v)
      | .left => ∀ a, M.T a (e v) → M.unary tag a → position M (e v) ps = position M a ps + 1 →
          M.unary head a ∧ M.unary state a
      | .right => ∀ a, M.T (e v) a → M.unary tag a → position M a ps = position M (e v) ps + 1 →
          M.unary head a ∧ M.unary state a := by
  classical
  cases dir <;> cases v <;> simp [moveHead, headState, Holds, edge, Var.other, successor_holds, FO2PO.update]

def movesTo (dir : Direction) (source dest : Nat) : Prop :=
  match dir with
  | .stay => dest = source
  | .left => source = dest + 1
  | .right => dest = source + 1

theorem moveHead_row (M : Model n) (e : Assignment M.Domain) (dir : Direction) {tag : Fin n} (head state : Fin n)
    (v : FO2PO.Var) (ps : List (Fin n)) (row : Row M tag ps) (i j : Fin (2 ^ ps.length)) (step : movesTo dir i.val j.val)
    (rule : Holds M (update e v (row.cell i)) (moveHead dir tag head state v ps)) :
    M.unary head (row.cell j) ∧ M.unary state (row.cell j) := by
  have atSource := (moveHead_holds M (update e v (row.cell i)) dir tag head state v ps).mp rule
  cases dir with
  | stay =>
    have same : j = i := Fin.ext step
    simpa only [same, update_self] using atSource
  | left =>
    change i.val = j.val + 1 at step
    have adjacent : position M (row.cell i) ps = position M (row.cell j) ps + 1 := by
      rw [(row.describe i).2, (row.describe j).2, step]
    simp only [update_self] at atSource
    exact atSource (row.cell j) (row.ordered (by omega)) (row.describe j).1 adjacent
  | right =>
    change j.val = i.val + 1 at step
    have adjacent : position M (row.cell j) ps = position M (row.cell i) ps + 1 := by
      rw [(row.describe i).2, (row.describe j).2, step]
    simp only [update_self] at atSource
    exact atSource (row.cell j) (row.ordered (by omega)) (row.describe j).1 adjacent

theorem copyUnscanned_nodes (forward : Bool) (parent child head symbol : Fin n) (ps : List (Fin n)) :
    nodes (copyUnscanned forward parent child head symbol ps) ≤ 13 * ps.length + 26 := by
  have xy := equal_nodes .x .y ps
  have yx := equal_nodes .y .x ps
  cases forward <;> simp [copyUnscanned, Var.other, agree, either, nodes] <;> omega

theorem moveHead_nodes (dir : Direction) (tag head state : Fin n) (v : FO2PO.Var) (ps : List (Fin n)) :
    nodes (moveHead dir tag head state v ps) ≤ 16 * (ps.length + 1) ^ 2 + 10 := by
  have before := successor_nodes v (Var.other v) ps
  have after := successor_nodes (Var.other v) v ps
  cases dir <;> simp only [moveHead, headState, nodes] <;> omega

structure Transition (n : Nat) where
  write : Fin n
  nextState : Fin n
  direction : Direction

def canMove (dir : Direction) (v : FO2PO.Var) (ps : List (Fin n)) : Guarded n :=
  match dir with
  | .stay => truth
  | .left => .neg (equalTo v ps 0)
  | .right => .neg (equalTo v ps (2 ^ ps.length - 1))

def applyTransition (tag head : Fin n) (v : FO2PO.Var) (ps : List (Fin n)) (action : Transition n) : Guarded n :=
  .and (.atom action.write v) (.and (canMove action.direction v ps) (moveHead action.direction tag head action.nextState v ps))

def transitionChoices (tag head : Fin n) (v : FO2PO.Var) (ps : List (Fin n)) : List (Transition n) → Guarded n
  | [] => .falsum
  | action :: rest => either (applyTransition tag head v ps action) (transitionChoices tag head v ps rest)

private theorem transitionChoices_holds (M : Model n) (e : Assignment M.Domain) (tag head : Fin n) (v : FO2PO.Var)
    (ps : List (Fin n)) (choices : List (Transition n)) :
    Holds M e (transitionChoices tag head v ps choices) ↔ ∃ action ∈ choices, Holds M e (applyTransition tag head v ps action) := by
  induction choices with
  | nil => simp [transitionChoices, Holds]
  | cons action rest ih =>
    simp only [transitionChoices, either_holds, ih, List.mem_cons]
    constructor
    · rintro (first | ⟨a, ha, rule⟩)
      · exact ⟨action, Or.inl rfl, first⟩
      · exact ⟨a, Or.inr ha, rule⟩
    · rintro ⟨a, rfl | ha, rule⟩
      · exact Or.inl rule
      · exact Or.inr ⟨a, ha, rule⟩

/-- A choice of transitions for a fixed source state and symbol. Singleton
    choice lists enforce an individual transition for a universal branch. -/
def transitionRule (forward : Bool) (parent child head state symbol : Fin n) (ps : List (Fin n))
    (choices : List (Transition n)) : Guarded n :=
  let a : FO2PO.Var := if forward then .x else .y
  let b := Var.other a
  .neg (.pair (.and (.atom parent a) (.and (.atom child b) (.and (.atom head a)
    (.and (.atom state a) (.and (.atom symbol a) (.and (equal a b ps)
      (.neg (transitionChoices child head b ps choices)))))))))

theorem transitionRule_holds (M : Model n) (e : Assignment M.Domain) (forward : Bool)
    (parent child head state symbol : Fin n) (ps : List (Fin n)) (choices : List (Transition n)) :
    Holds M e (transitionRule forward parent child head state symbol ps choices) ↔
      ∀ a b, edge M.T forward a b → M.unary parent a → M.unary child b → M.unary head a → M.unary state a →
        M.unary symbol a → position M a ps = position M b ps →
        ∃ action ∈ choices, Holds M (if forward then assignPair a b else assignPair b a)
          (applyTransition child head (if forward then .y else .x) ps action) := by
  classical
  cases forward with
  | true => simp [transitionRule, Holds, edge, Var.other, assignPair, transitionChoices_holds, equal_holds]
  | false =>
    simp [transitionRule, Holds, edge, Var.other, assignPair, transitionChoices_holds, equal_holds]
    constructor <;> intro h a b <;> exact h b a

private theorem has_destination (M : Model n) (e : Assignment M.Domain) (dir : Direction) (v : FO2PO.Var)
    (ps : List (Fin n)) (i : Fin (2 ^ ps.length)) (place : position M (e v) ps = i.val)
    (fits : Holds M e (canMove dir v ps)) : ∃ j : Fin (2 ^ ps.length), movesTo dir i.val j.val := by
  have hi := i.isLt
  cases dir with
  | stay => exact ⟨i, rfl⟩
  | left =>
    simp only [canMove, Holds, equalTo_holds, place] at fits
    exact ⟨⟨i.val - 1, by omega⟩, by change i.val = i.val - 1 + 1; omega⟩
  | right =>
    simp only [canMove, Holds, equalTo_holds, place] at fits
    exact ⟨⟨i.val + 1, by omega⟩, rfl⟩

theorem transitionRule_row (M : Model n) (e : Assignment M.Domain) (forward : Bool)
    {parent child : Fin n} (head state symbol : Fin n) (ps : List (Fin n)) (choices : List (Transition n))
    (row : Row M parent ps) (next : Row M child ps) (connected : ∀ i j, edge M.T forward (row.cell i) (next.cell j))
    (rule : Holds M e (transitionRule forward parent child head state symbol ps choices)) (i : Fin (2 ^ ps.length))
    (scanned : M.unary head (row.cell i)) (control : M.unary state (row.cell i)) (read : M.unary symbol (row.cell i)) :
    ∃ action ∈ choices, ∃ j : Fin (2 ^ ps.length), movesTo action.direction i.val j.val ∧
      M.unary action.write (next.cell i) ∧ M.unary head (next.cell j) ∧ M.unary action.nextState (next.cell j) := by
  let v : FO2PO.Var := if forward then .y else .x
  let target := if forward then assignPair (row.cell i) (next.cell i) else assignPair (next.cell i) (row.cell i)
  have selected : target v = next.cell i := by cases forward <;> rfl
  have equalAddress := (row.describe i).2.trans (next.describe i).2.symm
  obtain ⟨action, member, effect⟩ := (transitionRule_holds M e forward parent child head state symbol ps choices).mp rule
    _ _ (connected i i) (row.describe i).1 (next.describe i).1 scanned control read equalAddress
  change Holds M target (applyTransition child head v ps action) at effect
  obtain ⟨write, fits, moved⟩ := effect
  change M.unary action.write (target v) at write
  obtain ⟨j, legal⟩ := has_destination M target action.direction v ps i (by rw [selected]; exact (next.describe i).2) fits
  have sameAssignment : update target v (next.cell i) = target := by
    rw [← selected]
    funext u
    by_cases same : u = v <;> simp [FO2PO.update, same]
  rw [← sameAssignment] at moved
  obtain ⟨head', state'⟩ := moveHead_row M target action.direction head action.nextState v ps next i j legal moved
  exact ⟨action, member, j, legal, selected ▸ write, head', state'⟩

private theorem canMove_nodes (dir : Direction) (v : FO2PO.Var) (ps : List (Fin n)) :
    nodes (canMove dir v ps) ≤ 3 * ps.length + 3 := by
  have low := equalTo_nodes v ps 0
  have high := equalTo_nodes v ps (2 ^ ps.length - 1)
  cases dir <;> simp only [canMove, truth, nodes] <;> omega

private theorem transitionChoices_nodes (tag head : Fin n) (v : FO2PO.Var) (ps : List (Fin n)) (choices : List (Transition n)) :
    nodes (transitionChoices tag head v ps choices) ≤ (16 * (ps.length + 1) ^ 2 + 3 * ps.length + 20) * choices.length + 1 := by
  induction choices with
  | nil => exact Nat.le_refl 1
  | cons action rest ih =>
    have room := canMove_nodes action.direction v ps
    have next := moveHead_nodes action.direction tag head action.nextState v ps
    simp only [transitionChoices, applyTransition, either, nodes, List.length_cons, Nat.mul_add, Nat.mul_one] at ih ⊢
    omega

theorem transitionRule_nodes (forward : Bool) (parent child head state symbol : Fin n) (ps : List (Fin n))
    (choices : List (Transition n)) : nodes (transitionRule forward parent child head state symbol ps choices) ≤
      (16 * (ps.length + 1) ^ 2 + 3 * ps.length + 20) * choices.length + 13 * ps.length + 17 := by
  let v : FO2PO.Var := if forward then .x else .y
  have addr := equal_nodes v (Var.other v) ps
  have alternatives := transitionChoices_nodes child head (Var.other v) ps choices
  dsimp only [v] at addr alternatives
  simp only [transitionRule, nodes]
  omega

end FO2PO.Guarded.Addresses

namespace FO2PO.Guarded.ComputationTree

/-- Each path names a configuration, and each address names a tape cell in it. -/
structure Cell (width : Nat) where
  path : List Bool
  address : Fin (2 ^ width)

def Child (parent child : List Bool) : Prop := ∃ branch, child = branch :: parent

private def crosses (source target : List Bool) : Prop :=
  (source.length % 2 = 0 ∧ Child source target) ∨ (target.length % 2 = 1 ∧ Child target source)

def before (a b : Cell width) : Prop :=
  (a.path = b.path ∧ a.address.val < b.address.val) ∨ crosses a.path b.path

private theorem crosses_parity {source target : List Bool} (ab : crosses source target) :
    source.length % 2 = 0 ∧ target.length % 2 = 1 := by
  rcases ab with ⟨even, branch, rfl⟩ | ⟨odd, branch, rfl⟩ <;> simp only [List.length_cons] <;> omega

theorem before_trans {a b c : Cell width} (ab : before a b) (bc : before b c) : before a c := by
  rcases ab with ⟨same, lower⟩ | cross
  · rcases bc with ⟨same', upper⟩ | cross
    · exact Or.inl ⟨same.trans same', Nat.lt_trans lower upper⟩
    · exact Or.inr (same.symm ▸ cross)
  · rcases bc with ⟨same, _⟩ | cross'
    · exact Or.inr (same ▸ cross)
    · have odd := (crosses_parity cross).2
      have even := (crosses_parity cross').1
      omega

theorem before_irrefl (a : Cell width) : ¬ before a a := by
  rintro (⟨_, h⟩ | h)
  · exact Nat.lt_irrefl _ h
  · have ⟨even, odd⟩ := crosses_parity h
    omega

/-- A pair in the same depth class can be guarded only inside one row. -/
theorem before_same_class {a b : Cell width} (same : a.path.length % 4 = b.path.length % 4) :
    before a b ↔ a.path = b.path ∧ a.address.val < b.address.val := by
  constructor
  · rintro (inside | across)
    · exact inside
    · have ⟨even, odd⟩ := crosses_parity across
      omega
  · exact Or.inl

/-- Class increment modulo four selects children among the adjacent rows. -/
theorem guarded_next_class {a b : Cell width} (next : b.path.length % 4 = (a.path.length + 1) % 4) :
    edge before (decide (a.path.length % 2 = 0)) a b ↔ Child a.path b.path := by
  by_cases even : a.path.length % 2 = 0
  · rw [decide_eq_true even]
    change before a b ↔ _
    constructor
    · rintro (⟨same, _⟩ | ⟨_, child⟩ | ⟨_, branch, parent⟩)
      · rw [same] at next
        omega
      · exact child
      · rw [parent, List.length_cons] at next
        omega
    · exact fun child => Or.inr (Or.inl ⟨even, child⟩)
  · rw [decide_eq_false even]
    change before b a ↔ _
    constructor
    · rintro (⟨same, _⟩ | ⟨_, branch, parent⟩ | ⟨_, child⟩)
      · rw [same] at next
        omega
      · rw [parent, List.length_cons] at next
        omega
      · exact child
    · exact fun child => Or.inr (Or.inr ⟨by omega, child⟩)

/-- Interpret the transitive guard on the rows of the full binary tree. -/
def model (width : Nat) (label : Fin n → Cell width → Prop) : Model.{0} n where
  Domain := Cell width
  nonempty := ⟨⟨[], ⟨0, Nat.two_pow_pos _⟩⟩⟩
  unary := label
  T := before
  trans := before_trans

end FO2PO.Guarded.ComputationTree
