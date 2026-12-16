import FO2PO.BinaryTableauVerifier

/-! Separate the finite part of binary tableau control from its register
tests and arithmetic. The same program is used for every tape width. -/
namespace FO2PO.Statements.AlternatingTableau.Binary

def phases (states : Nat) : List (Phase states) :=
  [.seek, .chooseSymbol, .chooseBit, .reject] ++
  (cells states).map .claim ++
  (cells states).flatMap (fun c =>
    (List.finRange ((neighborhoods states).length + 1)).map (.guess c)) ++
  (neighborhoods states).map .all ++
  (cells states).flatMap (fun c => (cells states).map (.middleRight c))

theorem phase_mem (p : Phase states) : p ∈ phases states := by
  have guessMem (c : Cell states) (i : Fin ((neighborhoods states).length + 1)) :
      Phase.guess c i ∈
        (cells states).flatMap (fun c =>
          (List.finRange ((neighborhoods states).length + 1)).map (.guess c)) :=
    List.mem_flatMap.mpr ⟨c, mem_cells c, List.mem_map.mpr ⟨i, by simp, rfl⟩⟩
  have rightMem (c r : Cell states) :
      Phase.middleRight c r ∈ (cells states).flatMap (fun c => (cells states).map (.middleRight c)) :=
    List.mem_flatMap.mpr ⟨c, mem_cells c, List.mem_map.mpr ⟨r, mem_cells r, rfl⟩⟩
  cases p with
  | seek | chooseSymbol | chooseBit | reject => simp [phases]
  | claim c => simp only [phases, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem (mem_cells c)))))
  | guess c i => simp only [phases, List.mem_append]; exact Or.inl (Or.inl (Or.inr (guessMem c i)))
  | all n => simp only [phases, List.mem_append]; exact Or.inl (Or.inr (List.mem_map_of_mem (mem_neighborhoods n)))
  | middleRight c r => exact List.mem_append_right _ (rightMem c r)

def phaseCode (p : Phase states) : Fin (phases states).length :=
  ⟨(phases states).idxOf p, List.idxOf_lt_length_of_mem (phase_mem p)⟩

def decodePhase (code : Fin (phases states).length) : Phase states :=
  (phases states)[code.val]

@[simp] theorem decode_phaseCode (p : Phase states) : decodePhase (phaseCode p) = p :=
  List.getElem_idxOf _

inductive Edit where
  | keep | decrementTime | decrementAddress | incrementAddress

inductive Branch (states : Nat) where
  | jump (edit : Edit) (next : Phase states)
  | testAddress (below limit : Phase states)

inductive Control (states : Nat) where
  | reject
  | choose (left right : Branch states)
  | check (left right : Branch states)
  | verify (wanted : Cell states) (predecessor : Phase states)

def control (M : Machine) : Phase M.states → Control M.states
  | .seek => .choose (.jump .keep .chooseSymbol) (.testAddress .seek .reject)
  | .chooseSymbol => .choose (.jump .keep (.claim (haltedCell .blank))) (.jump .keep .chooseBit)
  | .chooseBit => .choose (.jump .keep (.claim (haltedCell .zero))) (.jump .keep (.claim (haltedCell .one)))
  | .claim wanted => .verify wanted (.guess wanted ⟨0, Nat.zero_lt_succ _⟩)
  | .guess wanted i =>
    if within : i.val < (neighborhoods M.states).length then
      let n := (neighborhoods M.states)[i.val]
      .choose (.jump .keep (if evaluate M n = wanted then .all n else .reject))
        (.jump .keep (.guess wanted ⟨i.val + 1, Nat.succ_lt_succ within⟩))
    else .reject
  | .all proposal =>
    .check (.jump .decrementAddress (.claim proposal.left))
      (.jump .keep (.middleRight proposal.center proposal.right))
  | .middleRight center right =>
    .check (.jump .keep (.claim center)) (.jump .incrementAddress (.claim right))
  | .reject => .reject

def Edit.apply (edit : Edit) (next : Phase states) (remaining address : Nat) : State states :=
  match edit with
  | .keep => ⟨next, remaining, address⟩
  | .decrementTime => ⟨next, remaining - 1, address⟩
  | .decrementAddress => ⟨next, remaining, address - 1⟩
  | .incrementAddress => ⟨next, remaining, address + 1⟩

def Branch.apply (branch : Branch states) (bound remaining address : Nat) : State states :=
  match branch with
  | .jump edit next => edit.apply next remaining address
  | .testAddress below limit =>
    if address < 3 * bound then ⟨below, remaining, address + 1⟩ else ⟨limit, remaining, address⟩

def Control.apply (M : Machine) (input : Word) (bound remaining address : Nat) :
    Control M.states → Instruction (State M.states)
  | .reject => .halt false
  | .choose left right => .choose (left.apply bound remaining address) (right.apply bound remaining address)
  | .check left right => .check (left.apply bound remaining address) (right.apply bound remaining address)
  | .verify wanted predecessor =>
    match remaining with
    | 0 => .halt (decide (wanted = (initial M input).observe (position bound address)))
    | t + 1 =>
      let next : State M.states := ⟨predecessor, t, address⟩
      .choose next next

theorem execute_control (M : Machine) (input : Word) (bound : Nat) (s : State M.states) :
    execute M input bound s =
      (control M s.phase).apply M input bound s.remaining s.address := by
  obtain ⟨phase, t, a⟩ := s
  cases phase with
  | claim wanted => cases t <;> rfl
  | guess wanted i =>
    by_cases inside : i.val < (neighborhoods M.states).length
    · simp only [control, execute, inside, dite_eq_left, Control.apply, Branch.apply, Edit.apply]
    · simp only [control, execute, dite_eq_right inside, Control.apply]
  | seek | chooseSymbol | chooseBit | all | middleRight | reject => rfl

def controlAt (M : Machine) (code : Fin (phases M.states).length) : Control M.states :=
  control M (decodePhase code)

theorem execute_controlAt (M : Machine) (input : Word) (bound : Nat) (s : State M.states) :
    execute M input bound s =
      (controlAt M (phaseCode s.phase)).apply M input bound s.remaining s.address := by
  simpa only [controlAt, decode_phaseCode] using execute_control M input bound s

def Edit.Valid (edit : Edit) (bound remaining address : Nat) : Prop :=
  match edit with
  | .keep => True
  | .decrementTime => 0 < remaining
  | .decrementAddress => 0 < address
  | .incrementAddress => address < 4 * bound

def Branch.Valid (branch : Branch states) (bound remaining address : Nat) : Prop :=
  match branch with
  | .jump edit _ => edit.Valid bound remaining address
  | .testAddress _ _ => address < 3 * bound → Edit.incrementAddress.Valid bound remaining address

def Control.Valid (code : Control states) (bound remaining address : Nat) : Prop :=
  match code with
  | .reject => True
  | .verify _ _ => remaining ≠ 0 → Edit.decrementTime.Valid bound remaining address
  | .choose left right | .check left right => left.Valid bound remaining address ∧ right.Valid bound remaining address

theorem control_valid (M : Machine) {bound : Nat} {s : State M.states} (safe : InRange bound s) :
    (control M s.phase).Valid bound s.remaining s.address := by
  obtain ⟨phase, t, a⟩ := s
  cases phase with
  | seek | claim _ | all _ | middleRight _ _ =>
    simp only [InRange] at safe
    simp only [control, Control.Valid, Branch.Valid, Edit.Valid, true_and, and_true]
    omega
  | chooseSymbol | chooseBit | reject => simp [control, Control.Valid, Branch.Valid, Edit.Valid]
  | guess wanted i =>
    by_cases inside : i.val < (neighborhoods M.states).length
    · simp only [control, dite_eq_left inside, Control.Valid, Branch.Valid, Edit.Valid, and_self]
    · simp only [control, dite_eq_right inside, Control.Valid]

end FO2PO.Statements.AlternatingTableau.Binary
