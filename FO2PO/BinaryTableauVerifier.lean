import FO2PO.AlternatingTableau

/-! Binary control for local tableau verification. The time and address
registers are shared by all control states. Guesses range over a finite
list fixed by the simulated machine. -/
namespace FO2PO.Statements.AlternatingTableau.Binary

structure Neighborhood (states : Nat) where
  left : Cell states
  center : Cell states
  right : Cell states
  deriving DecidableEq

private def symbols : List Symbol := [.blank, .zero, .one]

private def statuses (states : Nat) : List (Option (Status states)) :=
  [none, some (.halted false), some (.halted true)] ++
    (List.finRange states).map (fun q => some (.running q))

private theorem mem_statuses (status : Option (Status states)) : status ∈ statuses states := by
  cases status with
  | none => simp [statuses]
  | some status =>
    cases status with
    | halted answer => cases answer <;> simp [statuses]
    | running q =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨q, by simp, rfl⟩)

def cells (states : Nat) : List (Cell states) :=
  symbols.flatMap (fun symbol => (statuses states).map (Cell.mk symbol))

theorem mem_cells (c : Cell states) : c ∈ cells states := by
  obtain ⟨symbol, status⟩ := c
  exact List.mem_flatMap.mpr
    ⟨symbol, by cases symbol <;> simp [symbols], List.mem_map.mpr ⟨status, mem_statuses _, rfl⟩⟩

def neighborhoods (states : Nat) : List (Neighborhood states) :=
  (cells states).flatMap fun l =>
    (cells states).flatMap fun c =>
      (cells states).map fun r => ⟨l, c, r⟩

theorem mem_neighborhoods (n : Neighborhood states) : n ∈ neighborhoods states := by
  obtain ⟨l, c, r⟩ := n
  exact List.mem_flatMap.mpr ⟨l, mem_cells _, List.mem_flatMap.mpr
    ⟨c, mem_cells _, List.mem_map.mpr ⟨r, mem_cells _, rfl⟩⟩⟩

inductive Instruction (σ : Type) where
  | halt (answer : Bool)
  | choose (left right : σ)
  | check (left right : σ)

def Instruction.successor : Instruction σ → Bool → Option σ
  | .halt _, _ => none
  | .choose l r, b | .check l r, b => some (if b then r else l)

inductive Accepts (execute : σ → Instruction σ) : σ → Prop where
  | halt {s} : execute s = .halt true → Accepts execute s
  | left {s l r} : execute s = .choose l r → Accepts execute l → Accepts execute s
  | right {s l r} : execute s = .choose l r → Accepts execute r → Accepts execute s
  | both {s l r} : execute s = .check l r → Accepts execute l → Accepts execute r → Accepts execute s

theorem accepts_iff (execute : σ → Instruction σ) (s : σ) :
    Accepts execute s ↔
      match execute s with
      | .halt answer => answer = true
      | .choose l r => Accepts execute l ∨ Accepts execute r
      | .check l r => Accepts execute l ∧ Accepts execute r := by
  constructor
  · intro h
    cases h with
    | halt code => simp [code]
    | left code valid => exact code.symm ▸ Or.inl valid
    | right code valid => exact code.symm ▸ Or.inr valid
    | both code left right => exact code.symm ▸ And.intro left right
  · cases code : execute s with
    | halt answer => rintro rfl; exact .halt code
    | choose l r =>
      rintro (hl | hr)
      · exact .left code hl
      · exact .right code hr
    | check l r => rintro ⟨hl, hr⟩; exact .both code hl hr

inductive Phase (states : Nat) where
  | seek
  | chooseSymbol
  | chooseBit
  | claim (wanted : Cell states)
  | guess (wanted : Cell states) (index : Fin ((neighborhoods states).length + 1))
  | all (proposal : Neighborhood states)
  | middleRight (center right : Cell states)
  | reject
  deriving DecidableEq

structure State (states : Nat) where
  phase : Phase states
  remaining : Nat
  address : Nat

def position (bound address : Nat) : Int :=
  (address : Int) - 2 * (bound : Int)

theorem initial_cell_at_address (M : Machine) (input : Word) (bound address : Nat) :
    (initial M input).observe (position bound address) =
      ⟨if address < 2 * bound then .blank else
          (input[address - 2 * bound]?).elim .blank Symbol.ofBit,
        if address = 2 * bound then some (.running M.start) else none⟩ := by
  rw [initial_observe]
  have negative : position bound address < 0 ↔ address < 2 * bound := by unfold position; omega
  have head : position bound address = 0 ↔ address = 2 * bound := by unfold position; omega
  have index : (position bound address).toNat = address - 2 * bound := by unfold position; omega
  rw [index]
  simp only [negative, head]

def haltedCell (symbol : Symbol) : Cell states := ⟨symbol, some (.halted true)⟩

def evaluate (M : Machine) (n : Neighborhood M.states) : Cell M.states :=
  localStep M n.left n.center n.right

def execute (M : Machine) (input : Word) (bound : Nat) :
    State M.states → Instruction (State M.states)
  | ⟨.seek, t, a⟩ =>
    .choose ⟨.chooseSymbol, t, a⟩ (if a < 3 * bound then ⟨.seek, t, a + 1⟩ else ⟨.reject, t, a⟩)
  | ⟨.chooseSymbol, t, a⟩ =>
    .choose ⟨.claim (haltedCell .blank), t, a⟩ ⟨.chooseBit, t, a⟩
  | ⟨.chooseBit, t, a⟩ =>
    .choose ⟨.claim (haltedCell .zero), t, a⟩ ⟨.claim (haltedCell .one), t, a⟩
  | ⟨.claim wanted, 0, a⟩ => .halt (decide (wanted = (initial M input).observe (position bound a)))
  | ⟨.claim wanted, t + 1, a⟩ =>
    let next : State M.states := ⟨.guess wanted ⟨0, Nat.zero_lt_succ _⟩, t, a⟩
    .choose next next
  | ⟨.guess wanted i, t, a⟩ =>
    if h : i.val < (neighborhoods M.states).length then
      let n := (neighborhoods M.states)[i.val]
      .choose ⟨if evaluate M n = wanted then .all n else .reject, t, a⟩
        ⟨.guess wanted ⟨i.val + 1, Nat.succ_lt_succ h⟩, t, a⟩
    else .halt false
  | ⟨.all n, t, a⟩ => .check ⟨.claim n.left, t, a - 1⟩ ⟨.middleRight n.center n.right, t, a⟩
  | ⟨.middleRight c r, t, a⟩ => .check ⟨.claim c, t, a⟩ ⟨.claim r, t, a + 1⟩
  | ⟨.reject, _, _⟩ => .halt false

def start (states bound : Nat) : State states := ⟨.seek, bound, bound⟩

private theorem accepts_neighborhood (M : Machine) (input : Word) (bound t a : Nat)
    (n : Neighborhood M.states) :
    Accepts (execute M input bound) ⟨.all n, t, a⟩ ↔
      Accepts (execute M input bound) ⟨.claim n.left, t, a - 1⟩ ∧
      Accepts (execute M input bound) ⟨.claim n.center, t, a⟩ ∧
      Accepts (execute M input bound) ⟨.claim n.right, t, a + 1⟩ := by
  rw [accepts_iff, execute]
  change (_ ∧ Accepts (execute M input bound) ⟨.middleRight n.center n.right, t, a⟩) ↔ _
  rw [accepts_iff (execute M input bound) ⟨.middleRight n.center n.right, t, a⟩, execute]

private theorem guess_accepts (M : Machine) (input : Word) (bound t a : Nat)
    (wanted : Cell M.states) (i : Fin ((neighborhoods M.states).length + 1)) :
    Accepts (execute M input bound) ⟨.guess wanted i, t, a⟩ ↔
      ∃ n ∈ (neighborhoods M.states).drop i.val, evaluate M n = wanted ∧
        Accepts (execute M input bound) ⟨.all n, t, a⟩ := by
  generalize hd : (neighborhoods M.states).length - i.val = d
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    by_cases h : i.val < (neighborhoods M.states).length
    · have hnext : (neighborhoods M.states).length - (i.val + 1) < d := by omega
      have tail := ih _ hnext ⟨i.val + 1, Nat.succ_lt_succ h⟩ rfl
      rw [accepts_iff, execute, dite_eq_left h, List.drop_eq_getElem_cons h]
      change (_ ∨ Accepts (execute M input bound) ⟨.guess wanted ⟨i.val + 1, _⟩, t, a⟩) ↔ _
      rw [tail]
      let n := (neighborhoods M.states)[i.val]
      change (Accepts (execute M input bound) ⟨if evaluate M n = wanted then .all n else .reject, t, a⟩ ∨ _) ↔
        (∃ p ∈ n :: _, evaluate M p = wanted ∧ _)
      have take : Accepts (execute M input bound)
          ⟨if evaluate M n = wanted then .all n else .reject, t, a⟩ ↔
          evaluate M n = wanted ∧ Accepts (execute M input bound) ⟨.all n, t, a⟩ := by
        by_cases valid : evaluate M n = wanted
        · simp [valid]
        · rw [ite_eq_right valid, accepts_iff, execute]
          simp [valid]
      rw [take]
      constructor
      · rintro (head | ⟨p, hp, valid⟩)
        · exact ⟨n, List.mem_cons_self, head⟩
        · exact ⟨p, List.mem_cons_of_mem _ hp, valid⟩
      · rintro ⟨p, hp, valid⟩
        rcases List.mem_cons.mp hp with rfl | tail
        · exact Or.inl valid
        · exact Or.inr ⟨p, tail, valid⟩
    · rw [accepts_iff, execute, dite_eq_right h, List.drop_eq_nil_of_le (Nat.le_of_not_gt h)]
      simp

theorem claim_accepts_iff (M : Machine) (input : Word) (bound t a : Nat)
    (wanted : Cell M.states) (lower : t ≤ a) :
    Accepts (execute M input bound) ⟨.claim wanted, t, a⟩ ↔
      Verify M (initial M input) t (position bound a) wanted := by
  induction t generalizing a wanted with
  | zero =>
    rw [accepts_iff, execute, verify_iff_observe]
    simp [trace]
  | succ t ih =>
    have left : position bound (a - 1) = position bound a - 1 := by
      unfold position
      omega
    have right : position bound (a + 1) = position bound a + 1 := by
      unfold position
      omega
    rw [accepts_iff, execute]
    simp only [or_self, guess_accepts, List.drop_zero]
    constructor
    · rintro ⟨n, _, equality, valid⟩
      obtain ⟨vl, vc, vr⟩ := (accepts_neighborhood M input bound t a n).mp valid
      have hl := (ih (a - 1) n.left (by omega)).mp vl
      have hc := (ih a n.center (by omega)).mp vc
      have hr := (ih (a + 1) n.right (by omega)).mp vr
      rw [left] at hl
      rw [right] at hr
      exact equality ▸ Verify.step hl hc hr
    · intro h
      cases h with
      | step hl hc hr =>
        refine ⟨⟨_, _, _⟩, mem_neighborhoods _, rfl, (accepts_neighborhood M input bound t a _).mpr ⟨?_, ?_, ?_⟩⟩
        · apply (ih (a - 1) _ (by omega)).mpr
          rwa [left]
        · exact (ih a _ (by omega)).mpr hc
        · apply (ih (a + 1) _ (by omega)).mpr
          rwa [right]

private theorem symbol_accepts (M : Machine) (input : Word) (bound t a : Nat) :
    Accepts (execute M input bound) ⟨.chooseSymbol, t, a⟩ ↔
      ∃ symbol, Accepts (execute M input bound) ⟨.claim (haltedCell symbol), t, a⟩ := by
  rw [accepts_iff, execute]
  change (_ ∨ Accepts (execute M input bound) ⟨.chooseBit, t, a⟩) ↔ _
  rw [accepts_iff (execute M input bound) ⟨.chooseBit, t, a⟩, execute]
  constructor
  · rintro (h | h | h)
    · exact ⟨.blank, h⟩
    · exact ⟨.zero, h⟩
    · exact ⟨.one, h⟩
  · rintro ⟨symbol, h⟩
    cases symbol
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

private theorem seek_accepts (M : Machine) (input : Word) (bound t a : Nat) (upper : a ≤ 3 * bound) :
    Accepts (execute M input bound) ⟨.seek, t, a⟩ ↔
      ∃ target, a ≤ target ∧ target ≤ 3 * bound ∧
        ∃ symbol, Accepts (execute M input bound) ⟨.claim (haltedCell symbol), t, target⟩ := by
  generalize hd : 3 * bound - a = d
  induction d using Nat.strongRecOn generalizing a with
  | ind d ih =>
    rw [accepts_iff, execute]
    change (Accepts (execute M input bound) ⟨.chooseSymbol, t, a⟩ ∨ _) ↔ _
    rw [symbol_accepts]
    by_cases h : a < 3 * bound
    · have tail := ih (3 * bound - (a + 1)) (by omega) (a + 1) (by omega) rfl
      rw [ite_eq_left h, tail]
      constructor
      · rintro (head | ⟨target, lower, limit, valid⟩)
        · exact ⟨a, Nat.le_refl _, upper, head⟩
        · exact ⟨target, by omega, limit, valid⟩
      · rintro ⟨target, lower, limit, valid⟩
        by_cases eq : target = a
        · subst target
          exact Or.inl valid
        · exact Or.inr ⟨target, by omega, limit, valid⟩
    · rw [ite_eq_right h, accepts_iff (execute M input bound) ⟨.reject, t, a⟩, execute]
      constructor
      · rintro (head | impossible)
        · exact ⟨a, Nat.le_refl _, upper, head⟩
        · nomatch impossible
      · rintro ⟨target, lower, limit, valid⟩
        have eq : target = a := by omega
        subst target
        exact Or.inl valid

theorem start_accepts_iff (M : Machine) (input : Word) (bound : Nat) :
    Accepts (execute M input bound) (start M.states bound) ↔ acceptsAt M input bound := by
  rw [start, seek_accepts M input bound bound bound (by omega)]
  constructor
  · rintro ⟨a, lower, upper, symbol, valid⟩
    refine ⟨position bound a, ?_, ?_, symbol, (claim_accepts_iff M input bound bound a _ lower).mp valid⟩
    · unfold position
      omega
    · unfold position
      omega
  · rintro ⟨p, lower, upper, symbol, valid⟩
    let a := (p + 2 * (bound : Int)).toNat
    have cast : (a : Int) = p + 2 * (bound : Int) := Int.toNat_of_nonneg (by omega)
    have addr : position bound a = p := by unfold position; omega
    refine ⟨a, by omega, by omega, symbol, (claim_accepts_iff M input bound bound a _ (by omega)).mpr ?_⟩
    rwa [addr]

private def overhead (bound a : Nat) : Phase states → Nat
  | .seek => 3 * bound - a + 4
  | .chooseSymbol => 3
  | .chooseBit => 2
  | .claim _ => 1
  | .guess _ i => (neighborhoods states).length - i.val + 4
  | .all _ => 3
  | .middleRight _ _ => 2
  | .reject => 0

def rank (bound : Nat) (s : State states) : Nat :=
  s.remaining * ((neighborhoods states).length + 6) + overhead bound s.address s.phase

theorem successor_rank (M : Machine) (input : Word) (bound : Nat)
    {s next : State M.states} {b : Bool}
    (step : (execute M input bound s).successor b = some next) :
    rank bound next < rank bound s := by
  obtain ⟨phase, t, a⟩ := s
  cases phase with
  | seek =>
    by_cases more : a < 3 * bound <;>
      cases b <;> simp [execute, Instruction.successor, more] at step <;>
      subst next <;> simp only [rank, overhead] <;> omega
  | chooseSymbol | chooseBit | all | middleRight =>
    cases b <;> simp [execute, Instruction.successor] at step <;>
      subst next <;> simp only [rank, overhead] <;> omega
  | claim wanted =>
    cases t with
    | zero => simp [execute, Instruction.successor] at step
    | succ t =>
      have eq : (⟨.guess wanted ⟨0, Nat.zero_lt_succ _⟩, t, a⟩ : State M.states) = next := by
        simpa [execute, Instruction.successor] using step
      subst next
      simp only [rank, overhead, Nat.succ_mul, Nat.sub_zero]
      omega
  | guess wanted i =>
    by_cases inside : i.val < (neighborhoods M.states).length
    · by_cases valid : evaluate M (neighborhoods M.states)[i.val] = wanted <;>
        cases b <;> simp [execute, Instruction.successor, inside, valid] at step <;>
        subst next <;> simp only [rank, overhead] <;> omega
    · simp [execute, Instruction.successor, inside] at step
  | reject => simp [execute, Instruction.successor] at step

def InRange (bound : Nat) (s : State states) : Prop :=
  s.remaining ≤ bound ∧
    match s.phase with
    | .seek | .chooseSymbol | .chooseBit =>
      s.remaining = bound ∧ bound ≤ s.address ∧ s.address ≤ 3 * bound
    | .claim _ | .reject => s.remaining ≤ s.address ∧ s.address + s.remaining ≤ 4 * bound
    | .guess _ _ | .all _ | .middleRight _ _ =>
      s.remaining + 1 ≤ s.address ∧ s.address + s.remaining + 1 ≤ 4 * bound

theorem start_inRange (states bound : Nat) : InRange bound (start states bound) := by
  change bound ≤ bound ∧ bound = bound ∧ bound ≤ bound ∧ bound ≤ 3 * bound
  omega

theorem successor_inRange (M : Machine) (input : Word) (bound : Nat)
    {s next : State M.states} {b : Bool} (safe : InRange bound s)
    (step : (execute M input bound s).successor b = some next) : InRange bound next := by
  obtain ⟨phase, t, a⟩ := s
  cases phase with
  | seek =>
    by_cases more : a < 3 * bound <;>
      cases b <;> simp [execute, Instruction.successor, more] at step <;>
      subst next <;> simp only [InRange] at safe ⊢ <;> omega
  | chooseSymbol | chooseBit | all | middleRight =>
    cases b <;> simp [execute, Instruction.successor] at step <;>
      subst next <;> simp only [InRange] at safe ⊢ <;> omega
  | claim wanted =>
    cases t with
    | zero => simp [execute, Instruction.successor] at step
    | succ t =>
      have eq : (⟨.guess wanted ⟨0, Nat.zero_lt_succ _⟩, t, a⟩ : State M.states) = next := by
        simpa [execute, Instruction.successor] using step
      subst next
      simp only [InRange] at safe ⊢
      omega
  | guess wanted i =>
    by_cases inside : i.val < (neighborhoods M.states).length
    · by_cases valid : evaluate M (neighborhoods M.states)[i.val] = wanted <;>
        cases b <;> simp [execute, Instruction.successor, inside, valid] at step <;>
        subst next <;> simp only [InRange] at safe ⊢ <;> omega
    · simp [execute, Instruction.successor, inside] at step
  | reject => simp [execute, Instruction.successor] at step

theorem register_bounds {s : State states} (safe : InRange bound s) :
    s.remaining ≤ bound ∧ s.address ≤ 4 * bound := by
  refine ⟨safe.1, ?_⟩
  obtain ⟨phase, t, a⟩ := s
  cases phase <;> simp only [InRange] at safe <;> change a ≤ 4 * bound <;> omega

theorem register_bits (degree size : Nat) {s : State states}
    (safe : InRange (Complexity.double degree size) s) :
    s.remaining < 2 ^ (Complexity.single degree size + 3) ∧
      s.address < 2 ^ (Complexity.single degree size + 3) := by
  have bounds := register_bounds safe
  let pow := 2 ^ Complexity.single degree size
  have positive : 0 < pow := Nat.two_pow_pos _
  change s.remaining ≤ pow ∧ s.address ≤ 4 * pow at bounds
  rw [Nat.pow_add]
  change s.remaining < pow * 8 ∧ s.address < pow * 8
  omega

inductive Path (execute : σ → Instruction σ) (start : σ) : Nat → σ → Prop where
  | start : Path execute start 0 start
  | step {count current next branch} : Path execute start count current →
      (execute current).successor branch = some next → Path execute start (count + 1) next

theorem path_from_start (M : Machine) (input : Word) (bound : Nat) {steps : Nat} {s : State M.states}
    (path : Path (execute M input bound) (start M.states bound) steps s) :
    InRange bound s ∧ steps + rank bound s ≤ rank bound (start M.states bound) := by
  induction path with
  | start => exact ⟨start_inRange _ _, by simp⟩
  | step _ executed ih =>
    exact ⟨successor_inRange M input bound ih.1 executed, by
      have decreases := successor_rank M input bound executed
      omega⟩

theorem twoEXPTIME_binary {language : Language} (inTime : TwoEXPTIME language) :
    ∃ M : Machine, ∃ degree : Nat, ∀ input,
      let bound := Complexity.double degree input.length
      language input ↔ Accepts (execute M input bound) (start M.states bound) := by
  obtain ⟨M, degree, correct⟩ := twoEXPTIME_tableau inTime
  exact ⟨M, degree, fun input => (correct input).trans (start_accepts_iff M input _).symm⟩

end FO2PO.Statements.AlternatingTableau.Binary
