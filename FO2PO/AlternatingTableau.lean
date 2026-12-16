import FO2PO.Statements

/-! An alternating local verification of the deterministic tape tableau.
At each round the existential choice supplies three symbols in the previous
row. The three universal branches verify those symbols independently. -/
namespace FO2PO.Statements.AlternatingTableau

inductive Status (states : Nat) where
  | running (state : Fin states)
  | halted (answer : Bool)
  deriving DecidableEq

structure Snapshot (states : Nat) where
  tape : Tape
  head : Int
  status : Status states

structure Cell (states : Nat) where
  symbol : Symbol
  status : Option (Status states)
  deriving DecidableEq

private def relative (tape : Tape) : Int → Symbol
  | .ofNat 0 => tape.head
  | .ofNat (i + 1) => tape.right.getD i .blank
  | .negSucc i => tape.left.getD i .blank

private def offset : Direction → Int
  | .left => -1
  | .right => 1
  | .stay => 0

private theorem relative_move (tape : Tape) (write : Symbol) (dir : Direction) (position : Int) :
    relative (tape.move write dir) (position - offset dir) = if position = 0 then write else relative tape position := by
  cases dir with
  | left =>
    cases position with
    | ofNat n =>
      rw [show Int.ofNat n - offset .left = Int.ofNat (n + 1) by change (n : Int) - (-1) = ((n + 1 : Nat) : Int); omega]
      cases n with
      | zero => rfl
      | succ n =>
        have nonzero : Int.ofNat (n + 1) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n)
        simp only [ite_eq_right nonzero]
        rfl
    | negSucc n =>
      cases n with
      | zero => cases tape with | mk l h r => cases l <;> rfl
      | succ n =>
        rw [show Int.negSucc (n + 1) - offset .left = Int.negSucc n by change Int.negSucc (n + 1) - (-1) = _; omega]
        cases tape with | mk l h r => cases l <;> rfl
  | right =>
    cases position with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [show Int.ofNat (n + 1) - offset .right = Int.ofNat n by change ((n + 1 : Nat) : Int) - 1 = (n : Int); omega]
        have nonzero : Int.ofNat (n + 1) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n)
        simp only [ite_eq_right nonzero]
        cases tape with | mk l h r => cases r <;> cases n <;> rfl
    | negSucc n =>
      rw [show Int.negSucc n - offset .right = Int.negSucc (n + 1) by change Int.negSucc n - 1 = _; omega]
      rfl
  | stay =>
    rw [show position - offset .stay = position by simp [offset]]
    cases position with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        have nonzero : Int.ofNat (n + 1) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n)
        simp only [ite_eq_right nonzero]
        rfl
    | negSucc n => rfl

private structure Instruction (states : Nat) where
  status : Status states
  write : Symbol
  direction : Direction

private def instruction (M : Machine) (status : Status M.states) (symbol : Symbol) : Instruction M.states :=
  match status with
  | .halted a => ⟨.halted a, symbol, .stay⟩
  | .running q => match M.transition q symbol with
    | .halt a => ⟨.halted a, symbol, .stay⟩
    | .step q' write dir => ⟨.running q', write, dir⟩

def Snapshot.step (M : Machine) (s : Snapshot M.states) : Snapshot M.states :=
  let tick := instruction M s.status s.tape.head
  ⟨s.tape.move tick.write tick.direction, s.head + offset tick.direction, tick.status⟩

def Snapshot.observe (s : Snapshot states) (position : Int) : Cell states :=
  ⟨relative s.tape (position - s.head), if position = s.head then some s.status else none⟩

private def arriving (M : Machine) (dir : Direction) (cell : Cell M.states) : Option (Status M.states) :=
  cell.status.bind fun status =>
    let tick := instruction M status cell.symbol
    if tick.direction = dir then some tick.status else none

def localStep (M : Machine) (left center right : Cell M.states) : Cell M.states :=
  ⟨center.status.elim center.symbol (fun status => (instruction M status center.symbol).write),
    (arriving M .stay center).orElse (fun _ => (arriving M .right left).orElse (fun _ => arriving M .left right))⟩

private theorem arriving_observe (M : Machine) (s : Snapshot M.states) (dir : Direction) (position : Int) :
    arriving M dir (s.observe position) = if position = s.head ∧
        (instruction M s.status s.tape.head).direction = dir then some (instruction M s.status s.tape.head).status else none := by
  by_cases eq : position = s.head
  · subst position
    simp [arriving, Snapshot.observe, relative]
  · simp [arriving, Snapshot.observe, eq]

private theorem cell_eq {a b : Cell states} (symbol : a.symbol = b.symbol) (status : a.status = b.status) : a = b := by
  cases a
  cases b
  cases symbol
  cases status
  rfl

/-- A tape transition is determined at each cell by that cell and its two neighbors. -/
theorem step_observe (M : Machine) (s : Snapshot M.states) (position : Int) :
    (s.step M).observe position = localStep M (s.observe (position - 1)) (s.observe position) (s.observe (position + 1)) := by
  let tick := instruction M s.status s.tape.head
  have symbol : ((s.step M).observe position).symbol =
      if position = s.head then tick.write else relative s.tape (position - s.head) := by
    change relative (s.tape.move tick.write tick.direction) (position - (s.head + offset tick.direction)) = _
    rw [show position - (s.head + offset tick.direction) = (position - s.head) - offset tick.direction by omega, relative_move]
    by_cases h : position = s.head
    · simp [h]
    · have diff : position - s.head ≠ 0 := by omega
      simp [h, diff]
  apply cell_eq
  · rw [symbol]
    by_cases h : position = s.head
    · simp [localStep, Snapshot.observe, h, relative, tick]
    · simp [localStep, Snapshot.observe, h]
  · simp only [localStep, arriving_observe]
    change (if position = s.head + offset tick.direction then some tick.status else none) =
      (if position = s.head ∧ tick.direction = .stay then some tick.status else none).orElse
        (fun _ => (if position - 1 = s.head ∧ tick.direction = .right then some tick.status else none).orElse
          (fun _ => if position + 1 = s.head ∧ tick.direction = .left then some tick.status else none))
    cases tick.direction with
    | stay => simp [offset]
    | left =>
      have eq : (position + 1 = s.head) ↔ (position = s.head + (-1)) := by omega
      simp [offset, eq] <;> rfl
    | right =>
      have eq : (position - 1 = s.head) ↔ (position = s.head + 1) := by omega
      simp [offset, eq] <;> rfl

def trace (M : Machine) (s : Snapshot M.states) : Nat → Snapshot M.states
  | 0 => s
  | time + 1 => (trace M s time).step M

def initial (M : Machine) (input : Word) : Snapshot M.states := ⟨Tape.input input, 0, .running M.start⟩

theorem initial_observe (M : Machine) (input : Word) (p : Int) :
    (initial M input).observe p =
      ⟨if p < 0 then .blank else (input[p.toNat]?).elim .blank Symbol.ofBit,
        if p = 0 then some (.running M.start) else none⟩ := by
  simp only [Snapshot.observe, initial, Int.sub_zero]
  congr 1
  cases p with
  | negSucc i =>
    cases input <;> simp [Tape.input, Tape.readSide, relative]
  | ofNat n =>
    cases n with
    | zero => cases input <;> simp [Tape.input, Tape.readSide, relative]
    | succ n =>
      cases input with
      | nil => simp [Tape.input, Tape.readSide, relative, List.getD_eq_getElem?_getD]
      | cons b w =>
        change (w.map Symbol.ofBit).getD n .blank =
          if Int.ofNat (n + 1) < 0 then .blank else (w[n]?).elim .blank Symbol.ofBit
        have nonnegative : ¬Int.ofNat (n + 1) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
        rw [ite_eq_right nonnegative, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases w[n]? <;> rfl

/-- One existential choice of a predecessor neighborhood with three universal
checks, ending at the initial tape. -/
inductive Verify (M : Machine) (start : Snapshot M.states) : Nat → Int → Cell M.states → Prop where
  | initial (position : Int) : Verify M start 0 position (start.observe position)
  | step {time position left center right} :
      Verify M start time (position - 1) left → Verify M start time position center →
      Verify M start time (position + 1) right → Verify M start (time + 1) position (localStep M left center right)

theorem verify_iff_observe (M : Machine) (start : Snapshot M.states) (time : Nat) (position : Int) (value : Cell M.states) :
    Verify M start time position value ↔ value = (trace M start time).observe position := by
  induction time generalizing position value with
  | zero =>
    constructor
    · intro h
      cases h
      rfl
    · rintro rfl
      exact .initial position
  | succ time ih =>
    constructor
    · intro h
      cases h with
      | step l c r =>
        rw [(ih ..).mp l, (ih ..).mp c, (ih ..).mp r]
        exact (step_observe M _ _).symm
    · rintro rfl
      rw [trace, step_observe]
      exact .step ((ih ..).mpr rfl) ((ih ..).mpr rfl) ((ih ..).mpr rfl)

private theorem trace_first (M : Machine) (s : Snapshot M.states) (time : Nat) :
    trace M s (time + 1) = trace M (s.step M) time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change (trace M s (time + 1)).step M = (trace M (s.step M) time).step M
    rw [ih]

private theorem stay_tape (tape : Tape) : tape.move tape.head .stay = tape := by cases tape; rfl

private theorem trace_halted (M : Machine) (tape : Tape) (head : Int) (answer : Bool) (time : Nat) :
    trace M ⟨tape, head, .halted answer⟩ time = ⟨tape, head, .halted answer⟩ := by
  induction time with
  | zero => rfl
  | succ t ih => simp [trace, ih, Snapshot.step, instruction, offset, stay_tape]

/-- The tableau freezes the accepting or rejecting machine configuration
through the rest of the allotted time. -/
theorem trace_of_run (M : Machine) (tape : Tape) (head : Int) (q : Fin M.states)
    (time : Nat) (answer : Bool) (out : Tape) (ran : M.runFrom time q tape = some (answer, out)) :
    ∃ position, trace M ⟨tape, head, .running q⟩ time = ⟨out, position, .halted answer⟩ := by
  induction time generalizing tape head q with
  | zero => simp [Machine.runFrom] at ran
  | succ time ih =>
    rw [Machine.runFrom.eq_2] at ran
    rw [trace_first]
    cases tick : M.transition q tape.head with
    | halt b =>
      rw [tick] at ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ran)
      exact ⟨head, by simpa [Snapshot.step, instruction, tick, offset, stay_tape] using trace_halted M tape head b time⟩
    | step next write dir =>
      rw [tick] at ran
      simpa [Snapshot.step, instruction, tick] using ih (tape.move write dir) (head + offset dir) next ran

private theorem offset_le (dir : Direction) : -1 ≤ offset dir ∧ offset dir ≤ 1 := by cases dir <;> decide

theorem head_range (M : Machine) (input : Word) (time : Nat) :
    -(time : Int) ≤ (trace M (initial M input) time).head ∧ (trace M (initial M input) time).head ≤ time := by
  induction time with
  | zero => exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | succ t ih =>
    let old := trace M (initial M input) t
    let tick := instruction M old.status old.tape.head
    have motion := offset_le tick.direction
    change -(t : Int) ≤ old.head ∧ old.head ≤ t at ih
    change -((t + 1 : Nat) : Int) ≤ old.head + offset tick.direction ∧ old.head + offset tick.direction ≤ (t + 1 : Nat)
    omega

def acceptsAt (M : Machine) (input : Word) (time : Nat) : Prop :=
  ∃ position : Int, -(time : Int) ≤ position ∧ position ≤ time ∧
    ∃ symbol, Verify M (initial M input) time position ⟨symbol, some (.halted true)⟩

theorem acceptsAt_iff (M : Machine) (input : Word) (time : Nat) {answer : Bool} {out : Tape}
    (ran : M.run time input = some (answer, out)) : acceptsAt M input time ↔ answer = true := by
  obtain ⟨position, halt⟩ := trace_of_run M (Tape.input input) 0 M.start time answer out ran
  change trace M (initial M input) time = _ at halt
  constructor
  · rintro ⟨pos, _, _, symbol, valid⟩
    have equality := (verify_iff_observe M (initial M input) time pos _).mp valid
    rw [halt] at equality
    have head := congrArg Cell.status equality
    by_cases same : pos = position
    · simp [Snapshot.observe, same] at head
      exact head
    · simp [Snapshot.observe, same] at head
  · rintro rfl
    have bounds := head_range M input time
    rw [halt] at bounds
    refine ⟨position, bounds.1, bounds.2, out.head, (verify_iff_observe M (initial M input) time position _).mpr ?_⟩
    simp [halt, Snapshot.observe, relative]

/-- The first query is at an address of magnitude at most the time bound.
Every predecessor query preserves this inequality with its decremented time. -/
theorem neighbor_range (bound remaining : Nat) (position delta : Int)
    (h : -(2 * (bound : Int)) + (remaining + 1 : Nat) ≤ position ∧
      position ≤ 2 * (bound : Int) - (remaining + 1 : Nat)) (neighbor : -1 ≤ delta ∧ delta ≤ 1) :
    -(2 * (bound : Int)) + remaining ≤ position + delta ∧ position + delta ≤ 2 * (bound : Int) - remaining := by omega

theorem double_counter_bits (degree size : Nat) :
    Complexity.double degree size < 2 ^ (Complexity.single degree size + 1) ∧
      2 * Complexity.double degree size < 2 ^ (Complexity.single degree size + 2) := by
  let power := 2 ^ Complexity.single degree size
  have positive : 0 < power := Nat.two_pow_pos _
  change power < 2 ^ (Complexity.single degree size + 1) ∧ 2 * power < 2 ^ (Complexity.single degree size + 2)
  rw [Nat.pow_succ, Nat.pow_add]
  change power < power * 2 ∧ 2 * power < power * 4
  omega

theorem twoEXPTIME_tableau {language : Language} (inTime : TwoEXPTIME language) :
    ∃ machine : Machine, ∃ degree : Nat, ∀ w, language w ↔ acceptsAt machine w (Complexity.double degree w.length) := by
  obtain ⟨degree, machine, decider⟩ := inTime
  refine ⟨machine, degree, fun input => ?_⟩
  obtain ⟨answer, out, ran, accepted⟩ := decider input
  exact accepted.symm.trans (acceptsAt_iff machine input _ ran).symm

end FO2PO.Statements.AlternatingTableau
