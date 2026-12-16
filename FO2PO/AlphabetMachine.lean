import FO2PO.MachineProgram

/-! Simulate a finite tape alphabet by blocks on the three-symbol tape. A block
has a fixed width and encodes its symbol by the number of leading ones. The
logical blank is all blank, so unwritten space also encodes logical blanks. -/
namespace FO2PO.Statements

abbrev Cell (k : Nat) := Fin (k + 1)

structure AlphabetTape (k : Nat) where
  left : List (Cell k)
  head : Cell k
  right : List (Cell k)

namespace AlphabetTape

def readSide (xs : List (Cell k)) : Cell k × List (Cell k) :=
  match xs with
  | [] => (0, [])
  | a :: as => (a, as)

def move (t : AlphabetTape k) (a : Cell k) : Direction → AlphabetTape k
  | .left => ⟨(readSide t.left).2, (readSide t.left).1, a :: t.right⟩
  | .right => ⟨a :: t.left, (readSide t.right).1, (readSide t.right).2⟩
  | .stay => ⟨t.left, a, t.right⟩

def pad (t : AlphabetTape k) (l r : Nat) : AlphabetTape k :=
  ⟨t.left ++ List.replicate l 0, t.head, t.right ++ List.replicate r 0⟩

def fill (dense : Bool) : Symbol := if dense then .zero else .blank

def block (a : Cell k) : List Symbol :=
  List.replicate a.val .one ++ List.replicate (k + 1 - a.val) (fill (a.val != 0))

@[simp] theorem block_length (a : Cell k) : (block a).length = k + 1 := by
  simp only [block, List.length_append, List.length_replicate]
  have := a.isLt
  omega

@[simp] theorem block_blank (k : Nat) : block (0 : Cell k) = List.replicate (k + 1) .blank := by
  simp [block, fill]

def leftBlocks (xs : List (Cell k)) : List Symbol := xs.flatMap fun a => (block a).reverse
def rightBlocks (xs : List (Cell k)) : List Symbol := xs.flatMap block

def encoded (t : AlphabetTape k) : Tape :=
  Tape.pointRight (leftBlocks t.left) (block t.head ++ rightBlocks t.right)

private theorem replicaBlocks (k n : Nat) : rightBlocks (List.replicate n (0 : Cell k)) =
    List.replicate (n * (k + 1)) .blank := by
  induction n with
  | zero => simp [rightBlocks]
  | succ n ih =>
    calc
      rightBlocks (List.replicate (n + 1) (0 : Cell k)) =
          block (0 : Cell k) ++ rightBlocks (List.replicate n (0 : Cell k)) := rfl
      _ = _ := by rw [block_blank, ih, List.replicate_append_replicate, Nat.succ_mul,
        Nat.add_comm (k + 1) (n * (k + 1))]

private theorem replicaLeftBlocks (k n : Nat) : leftBlocks (List.replicate n (0 : Cell k)) =
    List.replicate (n * (k + 1)) .blank := by
  have same : leftBlocks (List.replicate n (0 : Cell k)) = rightBlocks (List.replicate n (0 : Cell k)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold leftBlocks rightBlocks at ih ⊢
      have blankReverse : (block (0 : Cell k)).reverse = block (0 : Cell k) := by
        simp only [block_blank, List.reverse_replicate]
      rw [List.replicate_succ]
      simp only [List.flatMap_cons, blankReverse, ih]
  rw [same, replicaBlocks]

private theorem pointRight_pad (left right : List Symbol) (a b : Nat) :
    Tape.SameContents (Tape.pointRight (left ++ List.replicate a .blank) (right ++ List.replicate b .blank))
      (Tape.pointRight left right) := by
  cases right with
  | nil =>
    cases b with
    | zero => exact Tape.sameContents_pad (Tape.pointRight left []) a 0
    | succ m => exact Tape.sameContents_pad (Tape.pointRight left []) a m
  | cons h t => exact Tape.sameContents_pad (Tape.pointRight left (h :: t)) a b

theorem encoded_pad (t : AlphabetTape k) (l r : Nat) : (t.pad l r).encoded.SameContents t.encoded := by
  have left : leftBlocks ((t.pad l r).left) = leftBlocks t.left ++ List.replicate (l * (k + 1)) .blank := by
    change leftBlocks (t.left ++ List.replicate l 0) = _
    have step : leftBlocks (t.left ++ List.replicate l 0) = leftBlocks t.left ++ leftBlocks (List.replicate l 0) :=
      List.flatMap_append
    rw [step, replicaLeftBlocks]
  have right : rightBlocks ((t.pad l r).right) = rightBlocks t.right ++ List.replicate (r * (k + 1)) .blank := by
    change rightBlocks (t.right ++ List.replicate r 0) = _
    have step : rightBlocks (t.right ++ List.replicate r 0) = rightBlocks t.right ++ rightBlocks (List.replicate r 0) :=
      List.flatMap_append
    rw [step, replicaBlocks]
  unfold encoded
  rw [left, right, ← List.append_assoc]
  exact pointRight_pad ..

theorem encoded_pad_move (t : AlphabetTape k) (a : Cell k) (dir : Direction) :
    ((t.pad 1 1).move a dir).encoded.SameContents (t.move a dir).encoded := by
  cases t with
  | mk l h r =>
    cases dir with
    | stay => exact encoded_pad (⟨l, a, r⟩ : AlphabetTape k) 1 1
    | left =>
      cases l with
      | nil => exact encoded_pad (⟨[], 0, a :: r⟩ : AlphabetTape k) 0 1
      | cons x xs => exact encoded_pad (⟨xs, x, a :: r⟩ : AlphabetTape k) 1 1
    | right =>
      cases r with
      | nil => exact encoded_pad (⟨a :: l, 0, []⟩ : AlphabetTape k) 1 0
      | cons x xs => exact encoded_pad (⟨a :: l, x, xs⟩ : AlphabetTape k) 1 1

end AlphabetTape

inductive AlphabetAction (states k : Nat) where
  | halt (answer : Bool)
  | step (next : Fin states) (write : Cell k) (direction : Direction)

structure AlphabetMachine (k : Nat) where
  states : Nat
  start : Fin states
  transition : Fin states → Cell k → AlphabetAction states k

namespace AlphabetMachine

def runFrom (M : AlphabetMachine k) : Nat → Fin M.states → AlphabetTape k → Option (Bool × AlphabetTape k)
  | 0, _, _ => none
  | fuel + 1, q, t =>
    match M.transition q t.head with
    | .halt answer => some (answer, t)
    | .step next write direction => M.runFrom fuel next (t.move write direction)

private inductive Resume (states : Nat) where
  | start (q : Fin states)
  | halt (answer : Bool)
  deriving DecidableEq

private inductive Phase (states : Nat) where
  | read (q : Fin states) (remaining ones : Nat)
  | write (q : Fin states) (shift : Direction) (dense : Bool) (blanks ones : Nat)
  | walk (after : Resume states) (direction : Direction) (remaining : Nat)
  deriving DecidableEq

private def bitValue (a : Symbol) : Nat := if a == .one then 1 else 0

private def decode (k ones : Nat) : Cell k := if h : ones < k + 1 then ⟨ones, h⟩ else 0

private def distance (k : Nat) : Direction → Direction × Nat
  | .left => (.left, k)
  | .right => (.right, k + 2)
  | .stay => (.right, 1)

private def program (M : AlphabetMachine k) : Program (Phase M.states) where
  start := .read M.start (k + 1) 0
  command
    | .read q (r + 1) ones, a => .step (.read q r (min (k + 1) (ones + bitValue a))) a .right
    | .read q 0 ones, a =>
      match M.transition q (decode k ones) with
      | .halt answer => .step (.walk (.halt answer) .left (k + 1)) a .stay
      | .step next write shift =>
        .step (.write next shift (write.val != 0) (k + 1 - write.val) write.val) a .left
    | .write q shift dense (blanks + 1) ones, _ =>
      .step (.write q shift dense blanks ones) (AlphabetTape.fill dense) .left
    | .write q shift dense 0 (ones + 1), _ => .step (.write q shift dense 0 ones) .one .left
    | .write q shift _ 0 0, a => .step (.walk (.start q) (distance k shift).1 (distance k shift).2) a .stay
    | .walk after direction (remaining + 1), a => .step (.walk after direction remaining) a direction
    | .walk (.start q) _ 0, a => .step (.read q (k + 1) 0) a .stay
    | .walk (.halt answer) _ 0, _ => .halt answer

private def directions : List Direction := [.left, .right, .stay]
private def booleans : List Bool := [false, true]

private def resumes (m : Nat) : List (Resume m) :=
  ((List.finRange m).map Resume.start) ++ [.halt false, .halt true]

private def readings (M : AlphabetMachine k) : List (Phase M.states) :=
  (List.finRange M.states).flatMap fun q => (List.range (k + 2)).flatMap fun r =>
    (List.range (k + 2)).map fun a => .read q r a

private def writings (M : AlphabetMachine k) : List (Phase M.states) :=
  (List.finRange M.states).flatMap fun q => directions.flatMap fun d => booleans.flatMap fun useZero =>
    (List.range (k + 2)).flatMap fun b => (List.range (k + 2)).map fun o => .write q d useZero b o

private def walkers (M : AlphabetMachine k) : List (Phase M.states) :=
  (resumes M.states).flatMap fun next => directions.flatMap fun d => (List.range (k + 3)).map fun i => .walk next d i

private def bounded {m : Nat} (k : Nat) : Phase m → Prop
  | .read _ r a => r ≤ k + 1 ∧ a ≤ k + 1
  | .write _ _ _ b o => b ≤ k + 1 ∧ o ≤ k + 1
  | .walk _ _ i => i ≤ k + 2

private theorem mem_states (M : AlphabetMachine k) (s : Phase M.states) :
    s ∈ readings M ++ writings M ++ walkers M ↔ bounded k s := by
  have directions_all (d : Direction) : d ∈ directions := by cases d <;> decide
  have bool_all (b : Bool) : b ∈ booleans := by cases b <;> decide
  have resume_all (r : Resume M.states) : r ∈ resumes M.states := by
    cases r with
    | start q => exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange q))
    | halt a => cases a <;> simp [resumes]
  cases s <;> simp [readings, writings, walkers, bounded, directions_all, bool_all, resume_all, Nat.lt_succ_iff]
  case read q r a =>
    constructor
    · rintro ⟨_, _, hr, _, ha, rfl, rfl, rfl⟩
      exact ⟨hr, ha⟩
    · rintro ⟨hr, ha⟩
      exact ⟨q, r, hr, a, ha, rfl, rfl, rfl⟩
  case write q d dense b o =>
    cases dense <;> simp <;> constructor
    all_goals first
      | rintro ⟨_, _, _, hb, _, ho, rfl, rfl, rfl, rfl⟩
        exact ⟨hb, ho⟩
      | rintro ⟨hb, ho⟩
        exact ⟨q, d, b, hb, o, ho, rfl, rfl, rfl, rfl⟩
  case walk after d r =>
    constructor
    · rintro ⟨_, _, _, hr, rfl, rfl, rfl⟩
      exact hr
    · intro hr
      exact ⟨after, d, r, hr, rfl, rfl, rfl⟩

private theorem closed (M : AlphabetMachine k) {q r : Phase M.states} {a b : Symbol} {d : Direction}
    (hq : bounded k q) (edge : M.program.command q a = .step r b d) : bounded k r := by
  cases q with
  | read q remaining ones =>
    cases remaining with
    | zero =>
      cases action : M.transition q (decode k ones) with
      | halt answer =>
        simp [program, action] at edge
        obtain ⟨rfl, _, _⟩ := edge
        exact Nat.le_succ _
      | step next write shift =>
        simp [program, action] at edge
        obtain ⟨rfl, _, _⟩ := edge
        exact ⟨Nat.sub_le .., Nat.le_of_lt write.isLt⟩
    | succ r =>
      simp [program] at edge
      obtain ⟨rfl, _, _⟩ := edge
      exact ⟨by have := hq.1; omega, Nat.min_le_left ..⟩
  | write q shift dense blanks ones =>
    cases blanks with
    | zero =>
      cases ones with
      | zero =>
        simp [program] at edge
        obtain ⟨rfl, _, _⟩ := edge
        cases shift <;> simp [bounded, distance] <;> omega
      | succ o =>
        simp [program] at edge
        obtain ⟨rfl, _, _⟩ := edge
        exact ⟨hq.1, Nat.le_trans (Nat.le_succ _) hq.2⟩
    | succ b =>
      simp [program] at edge
      obtain ⟨rfl, _, _⟩ := edge
      exact ⟨Nat.le_trans (Nat.le_succ _) hq.1, hq.2⟩
  | walk after step remaining =>
    cases remaining with
    | zero =>
      cases after <;> simp [program] at edge
      obtain ⟨rfl, _, _⟩ := edge
      exact ⟨Nat.le_refl _, Nat.zero_le _⟩
    | succ i =>
      simp [program] at edge
      obtain ⟨rfl, _, _⟩ := edge
      exact Nat.le_trans (Nat.le_succ _) hq

private def control (M : AlphabetMachine k) : M.program.Control where
  states := readings M ++ writings M ++ walkers M
  start_mem := (mem_states _ _).mpr ⟨Nat.le_refl _, Nat.zero_le _⟩
  closed present edge := (mem_states _ _).mpr (M.closed ((mem_states _ _).mp present) edge)

def compile (M : AlphabetMachine k) : Machine := M.control.compile

private def onesIn : List Symbol → Nat
  | [] => 0
  | a :: rest => bitValue a + onesIn rest

private theorem onesIn_append (xs ys : List Symbol) : onesIn (xs ++ ys) = onesIn xs + onesIn ys := by
  induction xs with
  | nil => simp [onesIn]
  | cons a xs ih => simp [onesIn, ih, Nat.add_assoc]

private theorem onesIn_replicate (a : Symbol) (n : Nat) : onesIn (List.replicate n a) = n * bitValue a := by
  induction n with
  | zero => simp [onesIn]
  | succ n ih => simp [List.replicate_succ, onesIn, ih, Nat.succ_mul, Nat.add_comm]

private theorem onesIn_block (a : Cell k) : onesIn (AlphabetTape.block a) = a.val := by
  have hp (dense : Bool) : bitValue (AlphabetTape.fill dense) = 0 := by cases dense <;> rfl
  have hOne : bitValue .one = 1 := rfl
  simp [AlphabetTape.block, onesIn_append, onesIn_replicate, hp, hOne]

private theorem decode_cell (a : Cell k) : decode k a.val = a := by
  simp [decode, a.isLt]

private theorem readAlong (M : AlphabetMachine k) (q : Fin M.states) (xs left right : List Symbol) (found : Nat)
    (bound : found + onesIn xs ≤ k + 1) :
    M.program.Steps xs.length (.read q xs.length found) (Tape.pointRight left (xs ++ right))
      (.read q 0 (found + onesIn xs)) (Tape.pointRight (xs.reverse ++ left) right) := by
  induction xs generalizing found left with
  | nil => simp [onesIn]; exact .refl _ _
  | cons a xs ih =>
    have next : found + bitValue a + onesIn xs ≤ k + 1 := by simpa [onesIn, Nat.add_assoc] using bound
    have here : found + bitValue a ≤ k + 1 := by omega
    have command : M.program.command (.read q (xs.length + 1) found) a =
        .step (.read q xs.length (found + bitValue a)) a .right := by
      simp [program, Nat.min_eq_right here]
    simpa [onesIn, Nat.add_assoc, List.reverse_cons, List.append_assoc] using
      (Program.Steps.step (P := M.program) (t := Tape.pointRight left (a :: (xs ++ right)))
        command (ih (a :: left) (found + bitValue a) next))

private theorem walkRight (M : AlphabetMachine k) (after : Resume M.states) (xs left right : List Symbol) :
    M.program.Steps xs.length (.walk after .right xs.length) (Tape.pointRight left (xs ++ right))
      (.walk after .right 0) (Tape.pointRight (xs.reverse ++ left) right) := by
  induction xs generalizing left with
  | nil => exact .refl _ _
  | cons a xs ih =>
    simpa [List.reverse_cons, List.append_assoc] using
      (Program.Steps.step (P := M.program) (t := Tape.pointRight left (a :: (xs ++ right)))
        (show M.program.command (.walk after .right (xs.length + 1)) a =
          .step (.walk after .right xs.length) a .right from rfl) (ih (a :: left)))

private theorem walkLeft (M : AlphabetMachine k) (after : Resume M.states) (xs left right : List Symbol) :
    M.program.Steps xs.length (.walk after .left xs.length) (Tape.pointLeft (xs ++ left) right)
      (.walk after .left 0) (Tape.pointLeft left (xs.reverse ++ right)) := by
  induction xs generalizing right with
  | nil => exact .refl _ _
  | cons a xs ih =>
    simpa [List.reverse_cons, List.append_assoc] using
      (Program.Steps.step (P := M.program) (t := Tape.pointLeft (a :: (xs ++ left)) right)
        (show M.program.command (.walk after .left (xs.length + 1)) a =
          .step (.walk after .left xs.length) a .left from rfl) (ih (a :: right)))

private def writeOrder (dense : Bool) (blanks ones : Nat) : List Symbol :=
  List.replicate blanks (AlphabetTape.fill dense) ++ List.replicate ones .one

private theorem writeOrder_cell (a : Cell k) :
    writeOrder (a.val != 0) (k + 1 - a.val) a.val = (AlphabetTape.block a).reverse := by
  simp [writeOrder, AlphabetTape.block, List.reverse_append]

private theorem writeAlong (M : AlphabetMachine k) (q : Fin M.states) (shift : Direction) (dense : Bool)
    (old left right : List Symbol) (blanks ones : Nat) (fits : old.length = blanks + ones) :
    M.program.Steps old.length (.write q shift dense blanks ones) (Tape.pointLeft (old ++ left) right)
      (.write q shift dense 0 0) (Tape.pointLeft left ((writeOrder dense blanks ones).reverse ++ right)) := by
  induction old generalizing blanks ones right with
  | nil =>
    have hb : blanks = 0 := by simp at fits; omega
    have ho : ones = 0 := by simp at fits; omega
    subst blanks; subst ones
    exact .refl _ _
  | cons a old ih =>
    cases blanks with
    | zero =>
      cases ones with
      | zero => simp at fits
      | succ ones =>
        have rest : old.length = 0 + ones := by simp only [List.length_cons, Nat.zero_add] at fits ⊢; omega
        have digits : (writeOrder dense 0 (ones + 1)).reverse ++ right =
            (writeOrder dense 0 ones).reverse ++ .one :: right := by
          simp only [writeOrder, List.replicate_zero, List.nil_append, List.reverse_replicate]
          rw [List.replicate_succ', List.append_assoc]
          rfl
        rw [digits]
        exact Program.Steps.step (P := M.program) (t := Tape.pointLeft (a :: (old ++ left)) right)
          (show M.program.command (.write q shift dense 0 (ones + 1)) a =
            .step (.write q shift dense 0 ones) .one .left from rfl) (ih (.one :: right) 0 ones rest)
    | succ blanks =>
      have rest : old.length = blanks + ones := by simp only [List.length_cons] at fits; omega
      simpa [writeOrder, List.replicate_succ, List.reverse_cons, List.reverse_append, List.append_assoc] using
        (Program.Steps.step (P := M.program) (t := Tape.pointLeft (a :: (old ++ left)) right)
          (show M.program.command (.write q shift dense (blanks + 1) ones) a =
            .step (.write q shift dense blanks ones) (AlphabetTape.fill dense) .left from rfl)
          (ih (AlphabetTape.fill dense :: right) blanks ones rest))

private theorem block_cons (a : Cell k) : ∃ b rest, AlphabetTape.block a = b :: rest := by
  cases form : AlphabetTape.block a with
  | nil => have length := AlphabetTape.block_length a; rw [form] at length; simp at length
  | cons b rest => exact ⟨b, rest, rfl⟩

private theorem leftBlocks_nonempty {xs : List (Cell k)} (full : xs ≠ []) : AlphabetTape.leftBlocks xs ≠ [] := by
  cases xs with
  | nil => contradiction
  | cons a rest =>
    have positive : 0 < (AlphabetTape.leftBlocks (a :: rest)).length := by
      simp [AlphabetTape.leftBlocks] <;> omega
    exact List.length_pos_iff.mp positive

private theorem rightBlocks_nonempty {xs : List (Cell k)} (full : xs ≠ []) : AlphabetTape.rightBlocks xs ≠ [] := by
  cases xs with
  | nil => contradiction
  | cons a rest =>
    have positive : 0 < (AlphabetTape.rightBlocks (a :: rest)).length := by
      simp [AlphabetTape.rightBlocks] <;> omega
    exact List.length_pos_iff.mp positive

private theorem pointRight_left (left right : List Symbol) (full : right ≠ []) :
    (Tape.pointRight left right).move (Tape.pointRight left right).head .left = Tape.pointLeft left right := by
  cases right with
  | nil => contradiction
  | cons a as => cases left <;> rfl

private theorem pointLeft_right (left right : List Symbol) (full : left ≠ []) :
    (Tape.pointLeft left right).move (Tape.pointLeft left right).head .right = Tape.pointRight left right := by
  cases left with
  | nil => contradiction
  | cons a as => rfl

private theorem readBlock (M : AlphabetMachine k) (q : Fin M.states) (t : AlphabetTape k) :
    M.program.Steps (k + 1) (.read q (k + 1) 0) t.encoded (.read q 0 t.head.val)
      (Tape.pointRight ((AlphabetTape.block t.head).reverse ++ AlphabetTape.leftBlocks t.left)
        (AlphabetTape.rightBlocks t.right)) := by
  have fits : 0 + onesIn (AlphabetTape.block t.head) ≤ k + 1 := by
    simpa only [Nat.zero_add, onesIn_block] using Nat.le_of_lt t.head.isLt
  simpa only [AlphabetTape.encoded, AlphabetTape.block_length, onesIn_block, Nat.zero_add] using
    readAlong M q (AlphabetTape.block t.head) (AlphabetTape.leftBlocks t.left) (AlphabetTape.rightBlocks t.right) 0 fits

private theorem rewindBlock (M : AlphabetMachine k) (after : Resume M.states) (t : AlphabetTape k)
    (full : t.right ≠ []) :
    M.program.Steps (k + 1) (.walk after .left (k + 1))
      (Tape.pointRight ((AlphabetTape.block t.head).reverse ++ AlphabetTape.leftBlocks t.left)
        (AlphabetTape.rightBlocks t.right)) (.walk after .left 0) t.encoded := by
  let left := AlphabetTape.leftBlocks t.left
  let right := AlphabetTape.rightBlocks t.right
  let cursor := Tape.pointRight ((AlphabetTape.block t.head).reverse ++ left) right
  have one : M.program.Steps 1 (.walk after .left (k + 1)) cursor (.walk after .left k)
      (Tape.pointLeft ((AlphabetTape.block t.head).reverse ++ left) right) := by
    have step := Program.Steps.one (P := M.program) (t := cursor)
      (show M.program.command (.walk after .left (k + 1)) cursor.head =
        .step (.walk after .left k) cursor.head .left from rfl)
    rw [pointRight_left _ _ (rightBlocks_nonempty full)] at step
    exact step
  obtain ⟨h, rest, form⟩ := block_cons t.head
  have count : rest.length = k := by
    have length := AlphabetTape.block_length t.head
    rw [form] at length
    simpa using length
  have last : M.program.Steps k (.walk after .left k)
      (Tape.pointLeft ((AlphabetTape.block t.head).reverse ++ left) right)
      (.walk after .left 0) t.encoded := by
    simpa [AlphabetTape.encoded, left, right, form, count, List.reverse_cons, List.append_assoc,
      Tape.pointLeft, Tape.pointRight, Tape.readSide] using walkLeft M after rest.reverse (h :: left) right
  simpa only [Nat.add_comm 1 k] using one.trans last

private theorem align (M : AlphabetMachine k) (q : Fin M.states) (t : AlphabetTape k) (a : Cell k)
    (d : Direction) (leftFull : t.left ≠ []) (rightFull : t.right ≠ []) :
    M.program.Steps (distance k d).2 (.walk (.start q) (distance k d).1 (distance k d).2)
      (Tape.pointLeft (AlphabetTape.leftBlocks t.left) (AlphabetTape.block a ++ AlphabetTape.rightBlocks t.right))
      (.walk (.start q) (distance k d).1 0) (t.move a d).encoded := by
  let center := AlphabetTape.block a ++ AlphabetTape.rightBlocks t.right
  let left := AlphabetTape.leftBlocks t.left
  let cursor := Tape.pointLeft left center
  have firstRight (r : Nat) : M.program.Steps 1 (.walk (.start q) .right (r + 1)) cursor
      (.walk (.start q) .right r) (Tape.pointRight left center) := by
    have step := Program.Steps.one (P := M.program) (t := cursor)
      (show M.program.command (.walk (.start q) .right (r + 1)) cursor.head =
        .step (.walk (.start q) .right r) cursor.head .right from rfl)
    rw [pointLeft_right _ _ (leftBlocks_nonempty leftFull)] at step
    exact step
  cases d with
  | stay => exact firstRight 0
  | right =>
    have go : M.program.Steps (k + 1) (.walk (.start q) .right (k + 1)) (Tape.pointRight left center)
        (.walk (.start q) .right 0)
        (Tape.pointRight ((AlphabetTape.block a).reverse ++ left) (AlphabetTape.rightBlocks t.right)) := by
      simpa only [AlphabetTape.block_length] using
        walkRight M (.start q) (AlphabetTape.block a) left (AlphabetTape.rightBlocks t.right)
    have trace := (firstRight (k + 1)).trans go
    cases t with
    | mk l h r =>
      cases r with
      | nil => contradiction
      | cons next rs =>
        have count : 1 + (k + 1) = k + 2 := by omega
        simpa [distance, count, cursor, left, center, AlphabetTape.encoded, AlphabetTape.move,
          AlphabetTape.readSide, AlphabetTape.leftBlocks, AlphabetTape.rightBlocks] using trace
  | left =>
    cases t with
    | mk l h r =>
      cases l with
      | nil => contradiction
      | cons previous ls =>
        obtain ⟨b, rest, form⟩ := block_cons previous
        have count : rest.length = k := by
          have length := AlphabetTape.block_length previous
          rw [form] at length
          simpa using length
        simpa [distance, center, AlphabetTape.leftBlocks, AlphabetTape.rightBlocks, AlphabetTape.encoded, AlphabetTape.move,
          AlphabetTape.readSide, form, count, List.reverse_cons, List.append_assoc, Tape.pointLeft,
          Tape.pointRight, Tape.readSide] using
            walkLeft M (.start q) rest.reverse (b :: AlphabetTape.leftBlocks ls) center

private def stepCost (k : Nat) (d : Direction) : Nat :=
  (k + 1) + (1 + ((k + 1) + (1 + ((distance k d).2 + 1))))

private theorem internalStep (M : AlphabetMachine k) {q next : Fin M.states} (t : AlphabetTape k)
    {a : Cell k} {d : Direction} (action : M.transition q t.head = .step next a d)
    (leftFull : t.left ≠ []) (rightFull : t.right ≠ []) :
    M.program.Steps (stepCost k d) (.read q (k + 1) 0) t.encoded
      (.read next (k + 1) 0) (t.move a d).encoded := by
  let left := AlphabetTape.leftBlocks t.left
  let right := AlphabetTape.rightBlocks t.right
  let old := (AlphabetTape.block t.head).reverse
  let cursor := Tape.pointRight (old ++ left) right
  have enter : M.program.Steps 1 (.read q 0 t.head.val) cursor
      (.write next d (a.val != 0) (k + 1 - a.val) a.val) (Tape.pointLeft (old ++ left) right) := by
    have begin := Program.Steps.one (P := M.program) (t := cursor) (a := cursor.head) (d := .left)
      (q' := .write next d (a.val != 0) (k + 1 - a.val) a.val)
      (q := .read q 0 t.head.val) (by simp [program, decode_cell, action])
    rw [pointRight_left _ _ (rightBlocks_nonempty rightFull)] at begin
    exact begin
  have writes : M.program.Steps (k + 1) (.write next d (a.val != 0) (k + 1 - a.val) a.val)
      (Tape.pointLeft (old ++ left) right) (.write next d (a.val != 0) 0 0)
      (Tape.pointLeft left (AlphabetTape.block a ++ right)) := by
    have fits : old.length = k + 1 - a.val + a.val := by
      have lt := a.isLt
      simp only [old, List.length_reverse, AlphabetTape.block_length]
      omega
    simpa only [old, List.length_reverse, AlphabetTape.block_length, writeOrder_cell, List.reverse_reverse] using
      writeAlong M next d (a.val != 0) old left right (k + 1 - a.val) a.val fits
  have walks : M.program.Steps 1 (.write next d (a.val != 0) 0 0)
      (Tape.pointLeft left (AlphabetTape.block a ++ right)) (.walk (.start next) (distance k d).1 (distance k d).2)
      (Tape.pointLeft left (AlphabetTape.block a ++ right)) := .one (a := _) (d := .stay) rfl
  have restart : M.program.Steps 1 (.walk (.start next) (distance k d).1 0) (t.move a d).encoded
      (.read next (k + 1) 0) (t.move a d).encoded := .one (a := _) (d := .stay) rfl
  exact (readBlock M q t).trans (enter.trans (writes.trans (walks.trans ((align M next t a d leftFull rightFull).trans restart))))

private theorem simulateStep (M : AlphabetMachine k) {q next : Fin M.states} (t : AlphabetTape k)
    {a : Cell k} {d : Direction} (action : M.transition q t.head = .step next a d) :
    M.program.Steps (stepCost k d) (.read q (k + 1) 0) t.encoded (.read next (k + 1) 0) (t.move a d).encoded := by
  let padded := t.pad 1 1
  have leftFull : padded.left ≠ [] := by simp [padded, AlphabetTape.pad]
  have rightFull : padded.right ≠ [] := by simp [padded, AlphabetTape.pad]
  have initial : M.program.Steps 0 (.read q (k + 1) 0) t.encoded (.read q (k + 1) 0) padded.encoded :=
    .represent (t.encoded_pad 1 1).symm
  have output : M.program.Steps 0 (.read next (k + 1) 0) (padded.move a d).encoded
      (.read next (k + 1) 0) (t.move a d).encoded := .represent (t.encoded_pad_move a d)
  simpa only [Nat.zero_add, Nat.add_zero] using
    initial.trans ((internalStep M padded action leftFull rightFull).trans output)

private def haltCost (k : Nat) : Nat := (k + 1) + (1 + (k + 1))

private theorem simulateHalt (M : AlphabetMachine k) {q : Fin M.states} (t : AlphabetTape k)
    {answer : Bool} (action : M.transition q t.head = .halt answer) :
    M.program.Steps (haltCost k) (.read q (k + 1) 0) t.encoded (.walk (.halt answer) .left 0) t.encoded := by
  let padded := t.pad 1 1
  let cursor := Tape.pointRight ((AlphabetTape.block padded.head).reverse ++ AlphabetTape.leftBlocks padded.left)
    (AlphabetTape.rightBlocks padded.right)
  have rightFull : padded.right ≠ [] := by simp [padded, AlphabetTape.pad]
  have initial : M.program.Steps 0 (.read q (k + 1) 0) t.encoded (.read q (k + 1) 0) padded.encoded :=
    .represent (t.encoded_pad 1 1).symm
  have begin : M.program.Steps 1 (.read q 0 padded.head.val) cursor
      (.walk (.halt answer) .left (k + 1)) cursor := by
    apply Program.Steps.one (a := cursor.head) (d := .stay)
    have halted : M.transition q padded.head = .halt answer := action
    simp [program, decode_cell, halted]
  have output : M.program.Steps 0 (.walk (.halt answer) .left 0) padded.encoded
      (.walk (.halt answer) .left 0) t.encoded := .represent (t.encoded_pad 1 1)
  simpa only [haltCost, Nat.zero_add, Nat.add_zero] using initial.trans
    ((readBlock M q padded).trans (begin.trans ((rewindBlock M (.halt answer) padded rightFull).trans output)))

/-- One logical tape instruction incurs at most this many three-symbol instructions. -/
def instructionBound (k : Nat) : Nat := 3 * (k + 1) + 4

private theorem stepCost_le (k : Nat) (d : Direction) : stepCost k d ≤ instructionBound k := by
  cases d <;> simp [stepCost, instructionBound, distance] <;> omega

private theorem execution (M : AlphabetMachine k) {fuel : Nat} {q : Fin M.states} {t out : AlphabetTape k}
    {answer : Bool} (run : M.runFrom fuel q t = some (answer, out)) :
    ∃ steps, steps + 1 ≤ fuel * instructionBound k ∧
      M.program.Steps steps (.read q (k + 1) 0) t.encoded (.walk (.halt answer) .left 0) out.encoded := by
  induction fuel generalizing q t with
  | zero => simp [runFrom] at run
  | succ fuel ih =>
    simp only [runFrom] at run
    cases action : M.transition q t.head with
    | halt result =>
      have eq : (result, t) = (answer, out) := Option.some.inj (by simpa only [action] using run)
      have sameAnswer : result = answer := congrArg Prod.fst eq
      have sameTape : t = out := congrArg Prod.snd eq
      subst result; subst out
      refine ⟨haltCost k, ?_, simulateHalt M t action⟩
      rw [Nat.succ_mul]
      unfold haltCost instructionBound
      omega
    | step next a d =>
      have rest : M.runFrom fuel next (t.move a d) = some (answer, out) := by simpa only [action] using run
      obtain ⟨steps, budget, trace⟩ := ih rest
      refine ⟨stepCost k d + steps, ?_, (simulateStep M t action).trans trace⟩
      rw [Nat.succ_mul]
      have cost := stepCost_le k d
      omega

/-- A finite-alphabet execution on a block-encoded tape is simulated with a
constant number of three-symbol instructions per logical instruction. -/
theorem compile_run (M : AlphabetMachine k) {fuel : Nat} {t out : AlphabetTape k} {answer : Bool}
    (run : M.runFrom fuel M.start t = some (answer, out)) :
    ∃ result, M.compile.runFrom (fuel * instructionBound k) M.compile.start t.encoded = some (answer, result) ∧
      result.SameContents out.encoded := by
  obtain ⟨steps, bound, trace⟩ := M.execution run
  obtain ⟨result, compiled, contents⟩ := M.control.runTape_steps trace
    (show M.program.command (.walk (.halt answer) .left 0) _ = .halt answer from rfl)
  obtain ⟨extra, rest⟩ := Nat.exists_eq_add_of_le bound
  refine ⟨result, ?_, contents.symm⟩
  rw [rest]
  exact M.compile.runFrom_add compiled extra

private def pairCode (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have upper : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_mul, Nat.one_mul] at upper
    have := j.isLt
    omega⟩

private theorem pairCode_val_div (i : Fin m) (j : Fin n) :
    (pairCode i j).val / n = i.val := by
  change (i.val * n + j.val) / n = i.val
  rw [Nat.mul_comm i.val, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

private theorem pairCode_val_mod (i : Fin m) (j : Fin n) :
    (pairCode i j).val % n = j.val := by
  change (i.val * n + j.val) % n = j.val
  rw [Nat.mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private def unpair (n : Nat) (f : Nat → Nat → α) (x : Fin (m * n)) : α :=
  f (x.val / n) (x.val % n)

private theorem unpair_pair (f : Nat → Nat → α) (i : Fin m) (j : Fin n) :
    unpair n f (pairCode i j) = f i.val j.val := by
  simp only [unpair, pairCode_val_div, pairCode_val_mod]

private def directionCode : Direction → Fin 3
  | .left => 0
  | .right => 1
  | .stay => 2

private def decodeDirection (n : Nat) : Direction :=
  if n = 0 then .left else if n = 1 then .right else .stay

private def resumeCode (r : Resume m) : Fin (m + 2) :=
  match r with
  | .start q => q.castAdd 2
  | .halt b => (if b then (1 : Fin 2) else 0).natAdd m

private def decodeResume (m i : Nat) : Resume m :=
  if h : i < m then .start ⟨i, h⟩ else .halt (i == m + 1)

private theorem decodeResume_code (r : Resume m) : decodeResume m (resumeCode r).val = r := by
  cases r with
  | start q => simp [resumeCode, decodeResume, q.isLt]
  | halt b =>
    cases b <;> simp [resumeCode, decodeResume, Fin.val_natAdd]

private abbrev readSize (M : AlphabetMachine k) := M.states * (k + 2) * (k + 2)
private abbrev writeSize (M : AlphabetMachine k) := M.states * 3 * 2 * (k + 2) * (k + 2)
private abbrev walkSize (M : AlphabetMachine k) := (M.states + 2) * 3 * (k + 3)
private abbrev compactSize (M : AlphabetMachine k) := (readSize M + writeSize M) + walkSize M

private def encodePhase (M : AlphabetMachine k) (p : Phase M.states) (h : bounded k p) : Fin (compactSize M) :=
  match p with
  | .read q r a =>
    ((pairCode (pairCode q ⟨r, Nat.lt_succ_of_le h.1⟩) ⟨a, Nat.lt_succ_of_le h.2⟩).castAdd
      (writeSize M)).castAdd (walkSize M)
  | .write q d dense b o =>
    let marker : Fin 2 := if dense then 1 else 0
    let idx := pairCode (pairCode (pairCode (pairCode q (directionCode d)) marker)
      ⟨b, Nat.lt_succ_of_le h.1⟩) ⟨o, Nat.lt_succ_of_le h.2⟩
    (idx.natAdd (readSize M)).castAdd (walkSize M)
  | .walk after d r =>
    (pairCode (pairCode (resumeCode after) (directionCode d)) ⟨r, Nat.lt_succ_of_le h⟩).natAdd
      (readSize M + writeSize M)

private def stateModulo (M : AlphabetMachine k) (i : Nat) : Fin M.states :=
  ⟨i % M.states, Nat.mod_lt _ (Nat.zero_lt_of_lt M.start.isLt)⟩

private def decodePhase (M : AlphabetMachine k) : Fin (compactSize M) → Phase M.states :=
  Fin.addCases
    (Fin.addCases
      (unpair (k + 2) (fun qr a => .read (stateModulo M (qr / (k + 2))) (qr % (k + 2)) a))
      (unpair (k + 2) (fun qdb b => .write
        (stateModulo M (qdb / (k + 2) / 2 / 3))
        (decodeDirection (qdb / (k + 2) / 2 % 3)) (qdb / (k + 2) % 2 == 1) (qdb % (k + 2)) b)))
    (unpair (k + 3) fun rd r => .walk (decodeResume M.states (rd / 3)) (decodeDirection (rd % 3)) r)

private theorem finOfNat_state (M : AlphabetMachine k) (q : Fin M.states) :
    stateModulo M q.val = q := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt q.isLt

private theorem decode_encodePhase (M : AlphabetMachine k) (p : Phase M.states) (h : bounded k p) :
    decodePhase M (encodePhase M p h) = p := by
  cases p with
  | read q r a =>
    simp only [decodePhase, encodePhase, Fin.addCases_left, unpair_pair, pairCode_val_div,
      pairCode_val_mod, finOfNat_state]
  | write q d dense b o =>
    simp only [decodePhase, encodePhase, Fin.addCases_left, Fin.addCases_right, unpair_pair,
      pairCode_val_div, pairCode_val_mod, finOfNat_state]
    cases d <;> cases dense <;> rfl
  | walk after d r =>
    simp only [decodePhase, encodePhase, Fin.addCases_right, unpair_pair, pairCode_val_div,
      pairCode_val_mod, decodeResume_code]
    cases d <;> rfl

private instance (p : Phase m) : Decidable (bounded k p) := by
  cases p <;> simp only [bounded] <;> infer_instance

private def encodeBounded (M : AlphabetMachine k) (p : Phase M.states) : Fin (compactSize M) :=
  if h : bounded k p then encodePhase M p h else encodePhase M M.program.start ⟨Nat.le_refl _, Nat.zero_le _⟩

/-- Compile without building or scanning a list of finite control states. -/
abbrev compileCompact (M : AlphabetMachine k) : Machine where
  states := compactSize M
  start := encodePhase M M.program.start ⟨Nat.le_refl _, Nat.zero_le _⟩
  transition i a :=
    match M.program.command (decodePhase M i) a with
    | .halt answer => .halt answer
    | .step q b d => .step (encodeBounded M q) b d

private theorem compact_steps (M : AlphabetMachine k) {q r : Phase M.states}
    {s t : Tape} {count : Nat} {answer : Bool}
    (trace : M.program.Steps count q s r t) (present : bounded k q)
    (halted : M.program.command r t.head = .halt answer) :
    ∃ out, M.compileCompact.runFrom (count + 1) (encodePhase M q present) s = some (answer, out) ∧
      out.SameContents t := by
  induction trace with
  | refl q t =>
    refine ⟨t, ?_, Tape.SameContents.refl _⟩
    rw [Machine.runFrom.eq_2]
    simp [decode_encodePhase, halted]
  | same contents _ ih =>
    obtain ⟨middle, run, same⟩ := ih present halted
    obtain ⟨result, actual, layout⟩ := M.compileCompact.runFrom_sameContents contents.symm run
    exact ⟨result, actual, layout.symm.trans same⟩
  | @step count q t q' r u write dir cmd _ ih =>
    have reachable := M.closed present cmd
    obtain ⟨out, execution, same⟩ := ih reachable halted
    refine ⟨out, ?_, same⟩
    rw [Machine.runFrom.eq_2]
    simpa only [compileCompact, decode_encodePhase, cmd, encodeBounded, dite_eq_left reachable] using execution

theorem compileCompact_run (M : AlphabetMachine k) {fuel : Nat} {t out : AlphabetTape k} {answer : Bool}
    (run : M.runFrom fuel M.start t = some (answer, out)) :
    ∃ result, M.compileCompact.runFrom (fuel * instructionBound k) M.compileCompact.start t.encoded =
      some (answer, result) ∧ result.SameContents out.encoded := by
  obtain ⟨steps, bound, trace⟩ := M.execution run
  obtain ⟨result, compiled, contents⟩ := M.compact_steps trace ⟨Nat.le_refl _, Nat.zero_le _⟩
    (show M.program.command (.walk (.halt answer) .left 0) _ = .halt answer from rfl)
  obtain ⟨extra, rest⟩ := Nat.exists_eq_add_of_le bound
  refine ⟨result, ?_, contents⟩
  rw [rest]
  exact M.compileCompact.runFrom_add compiled extra

end AlphabetMachine
end FO2PO.Statements
