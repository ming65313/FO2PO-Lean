import FO2PO.GuardedTableauSeed
import FO2PO.GuardedMacroSimulation

/-! A finite control block for each phase of the tableau verifier. The
entry of a block performs the alternating choice. Inside each branch,
the register operation runs deterministically and returns to a phase
entry or to the program that verifies an initial cell. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open FO2PO.Statements.AlternatingTableau.Binary
open TableauFrame Subroutine

abbrev PhaseCode (s : Nat) := Fin (phases s).length
abbrev Slots := 1 + (34 + (34 + 76))
abbrev States (s : Nat) := (phases s).length * Slots

private def pack (key : PhaseCode s) (slot : Fin Slots) : Fin (States s) :=
  ⟨key.val * Slots + slot.val, by
    have hk := key.isLt
    have hs := slot.isLt
    change key.val * 145 + slot.val < (phases s).length * 145
    change slot.val < 145 at hs
    omega⟩

private def keyOf (q : Fin (States s)) : PhaseCode s :=
  ⟨q.val / Slots, by
    have h := q.isLt
    change q.val < (phases s).length * 145 at h
    change q.val / 145 < (phases s).length
    omega⟩

private def slotOf (q : Fin (States s)) : Fin Slots :=
  ⟨q.val % Slots, Nat.mod_lt _ (by decide)⟩

@[simp] private theorem keyOf_pack (q : PhaseCode s) (slot : Fin Slots) : keyOf (pack q slot) = q := by
  apply Fin.ext
  have h := slot.isLt
  change slot.val < 145 at h
  change (q.val * 145 + slot.val) / 145 = q.val
  omega

@[simp] private theorem slotOf_pack (q : PhaseCode s) (slot : Fin Slots) : slotOf (pack q slot) = slot := by
  apply Fin.ext
  have h := slot.isLt
  change slot.val < 145 at h
  change (q.val * 145 + slot.val) % 145 = slot.val
  omega

def phaseState (p : Phase s) : Fin (States s) := pack (phaseCode p) 0

private def workSlot (side : Bool) (q : Fin 34) : Fin Slots :=
  if side then ((q.castAdd 76).natAdd 34).natAdd 1 else (q.castAdd (34 + 76)).natAdd 1

private def baseSlot (q : Fin 76) : Fin Slots := ((q.natAdd 34).natAdd 34).natAdd 1

private def bySlot (gate : α) (work : Bool → Fin 34 → α) (base : Fin 76 → α) : Fin Slots → α :=
  Fin.addCases (fun (_ : Fin 1) => gate)
    (Fin.addCases (work false) (Fin.addCases (work true) base))

@[simp] private theorem bySlot_zero (gate : α) (work : Bool → Fin 34 → α) (base : Fin 76 → α) :
    bySlot gate work base 0 = gate := by rfl

@[simp] private theorem bySlot_work (gate : α) (work : Bool → Fin 34 → α) (base : Fin 76 → α)
    (side : Bool) (q : Fin 34) : bySlot gate work base (workSlot side q) = work side q := by
  cases side <;> simp [bySlot, workSlot, Fin.addCases_right]

@[simp] private theorem bySlot_base (gate : α) (work : Bool → Fin 34 → α) (base : Fin 76 → α) (q : Fin 76) :
    bySlot gate work base (baseSlot q) = base q := by
  simp [bySlot, baseSlot, Fin.addCases_right]

private structure Job (total : Nat) where
  machine : AlphabetMachine 4
  fits : machine.states ≤ 34
  leave : Bool → Fin total

private def Job.entry (job : Job (States s)) (key : PhaseCode s) (side : Bool) (q : Fin job.machine.states) :
    Fin (States s) :=
  pack key (workSlot side (q.castLE job.fits))

private def branchJob (branch : Branch s) : Job (States s) where
  machine := branchMachine branch
  fits := by
    cases branch with
    | jump edit next =>
      cases edit
      · change 1 ≤ 34; decide
      · change 17 ≤ 34; decide
      · change 6 ≤ 34; decide
      · change 6 ≤ 34; decide
    | testAddress below limit => change 18 ≤ 34; decide
  leave answer := phaseState (branchTarget branch answer)

private def claimJob (M : Machine) (key : PhaseCode M.states) (wanted : AlternatingTableau.Cell M.states)
    (next : Phase M.states) : Job (States M.states) where
  machine := claimGate
  fits := by decide
  leave zero :=
    if zero then pack key (baseSlot (InitialCell.program M wanted).start) else phaseState next

private def jobAt (M : Machine) (key : PhaseCode M.states) (side : Bool) : Option (Job (States M.states)) :=
  match controlAt M key with
  | .choose left right | .check left right => some (branchJob (if side then right else left))
  | .verify wanted next => if side then none else some (claimJob M key wanted next)
  | .reject => none

private def entryKind : Control s → Kind
  | .reject => .reject
  | .check .. => .universal
  | _ => .existential

private def gateNext (M : Machine) (key : PhaseCode M.states) (branch : Bool) : Fin (States M.states) :=
  let side := match controlAt M key with
    | .verify .. => false
    | _ => branch
  match jobAt M key side with
  | some job => job.entry key side job.machine.start
  | none => pack key 0

private def workKind (job : Option (Job total)) (q : Fin 34) : Kind :=
  match job with
  | some j => if q.val < j.machine.states then .existential else .reject
  | none => .reject

private def workStep (key : PhaseCode s) (side : Bool) (job : Option (Job (States s)))
    (a : Cell 4) (q : Fin 34) : Action (States s) 5 :=
  match job with
  | some j =>
    if h : q.val < j.machine.states then
      command j.machine (j.entry key side) j.leave ⟨q.val, h⟩ a
    else ⟨a, pack key 0, .stay⟩
  | none => ⟨a, pack key 0, .stay⟩

def program (M : Machine) : Program (States M.states) 5 where
  kind q :=
    let key := keyOf q
    bySlot (entryKind (controlAt M key)) (fun side => workKind (jobAt M key side))
      (fun localState =>
        match controlAt M key with
        | .verify wanted _ => (InitialCell.program M wanted).kind localState
        | _ => .reject) (slotOf q)
  transition q a b :=
    let key := keyOf q
    bySlot ⟨a, gateNext M key b, .stay⟩ (fun side => workStep key side (jobAt M key side) a)
      (fun localState =>
        match controlAt M key with
        | .verify wanted _ =>
          ((InitialCell.program M wanted).transition localState a b).mapState (fun q => pack key (baseSlot q))
        | _ => ⟨a, pack key 0, .stay⟩) (slotOf q)
  start := phaseState .seek
  blank := 0
  inputSymbol b := if b then 2 else 1

private theorem gate_kind (M : Machine) (key : PhaseCode M.states) :
    (program M).kind (pack key 0) = entryKind (controlAt M key) := by simp [program]

private theorem gate_transition (M : Machine) (key : PhaseCode M.states) (a : Cell 4) (b : Bool) :
    (program M).transition (pack key 0) a b = ⟨a, gateNext M key b, .stay⟩ := by simp [program]

private def installedJob (M : Machine) (key : PhaseCode M.states) (side : Bool) (job : Job (States M.states))
    (selected : jobAt M key side = some job) : Installed job.machine (program M) where
  entry := job.entry key side
  leave := job.leave
  kind q := by simp [program, Job.entry, selected, workKind, q.isLt]
  transition q a b := by
    simp [program, Job.entry, selected, workStep, q.isLt]

private theorem base_embedded (M : Machine) (key : PhaseCode M.states)
    (wanted : AlternatingTableau.Cell M.states) (next : Phase M.states)
    (code : controlAt M key = .verify wanted next) :
    Embedding (InitialCell.program M wanted) (program M) (fun q => pack key (baseSlot q)) where
  kind q := by simp [program, code]
  transition q a b := by simp [program, code]

def atPhase (M : Machine) (f : Frame) (fit : f.size = 2 ^ width) (phase : Phase M.states) :
    Config width (States M.states) 5 :=
  config f.atAddress (f.address_span.trans fit) (phaseState phase)

def Related (M : Machine) (input : Word) (exponent : Nat)
    (s : State M.states) (c : Config width (States M.states) 5) : Prop :=
  ∃ f : Frame, ∃ fit : f.size = 2 ^ width,
    TableauFrame.Represents f exponent s ∧ f.input = input ∧ c = atPhase M f fit s.phase

def stepBudget (exponent length : Nat) : Nat :=
  2 * editBudget exponent + InitialCell.budget (exponent + 3) length + 1

private theorem enter (M : Machine) (f : Frame) (fit : f.size = 2 ^ width)
    (phase : Phase M.states) (b : Bool) {q : Fin (States M.states)}
    (next : gateNext M (phaseCode phase) b = q) :
    Step (atPhase M f fit phase) ((program M).action (atPhase M f fit phase) b)
      (config f.atAddress (f.address_span.trans fit) q) := by
  unfold Program.action at *
  change Step (atPhase M f fit phase)
    ((program M).transition (pack (phaseCode phase) 0) ((atPhase M f fit phase).tape (atPhase M f fit phase).head) b) _
  have head : (atPhase M f fit phase).tape (atPhase M f fit phase).head = f.atAddress.head := config_read ..
  rw [head, gate_transition, next]
  exact config_return ..

private theorem branch_route (M : Machine) (f : Frame) (fit : f.size = 2 ^ width) (exponent : Nat)
    {s : State M.states} (rep : TableauFrame.Represents f exponent s) (b : Bool) (branch : Branch M.states)
    (valid : branch.Valid (2 ^ exponent) s.remaining s.address)
    (selected : jobAt M (phaseCode s.phase) b = some (branchJob branch))
    (target : gateNext M (phaseCode s.phase) b =
      (branchJob branch).entry (phaseCode s.phase) b (branchMachine branch).start) :
    MacroSimulation.Route (program M) (Related M f.input exponent) (stepBudget exponent f.input.length)
      (atPhase M f fit s.phase) b (branch.apply (2 ^ exponent) s.remaining s.address) := by
  let runner := installedJob M (phaseCode s.phase) b (branchJob branch) selected
  obtain ⟨answer, out, fitOut, ⟨count, bound, path⟩, enc, input, dest⟩ :=
    branch_segment f exponent rep branch valid fit runner
  have outSize : out.size = 2 ^ width := out.address_span.symm.trans fitOut
  refine ⟨_, _, count, ?_, enter M f fit s.phase b target, path, out, outSize, enc, input, ?_⟩
  · unfold stepBudget; omega
  · change config out.atAddress fitOut (phaseState (branchTarget branch answer)) =
      atPhase M out outSize (branch.apply (2 ^ exponent) s.remaining s.address).phase
    rw [dest]
    rfl

private theorem claim_unfolds (M : Machine) (f : Frame) (fit : f.size = 2 ^ width) (exponent : Nat)
    {s : State M.states} (rep : TableauFrame.Represents f exponent s)
    (wanted : AlternatingTableau.Cell M.states) (predecessor : Phase M.states)
    (code : controlAt M (phaseCode s.phase) = .verify wanted predecessor) :
    MacroSimulation.Unfolds (program M) (Related M f.input exponent) (stepBudget exponent f.input.length)
      (atPhase M f fit s.phase)
      ((Control.verify wanted predecessor).apply M f.input (2 ^ exponent) s.remaining s.address) := by
  let key := phaseCode s.phase
  let job := claimJob M key wanted predecessor
  have selected : jobAt M key false = some job := by simp [jobAt, key, code, job]
  let runner := installedJob M key false job selected
  have atGate (b : Bool) : gateNext M key b = runner.entry claimGate.start := by
    simp only [gateNext, key, code]
    change (match jobAt M key false with
      | some j => j.entry key false j.machine.start
      | none => pack key 0) = _
    rw [selected]
    rfl
  have art := claim_gate_segment f exponent rep predecessor fit runner
  have kind : (program M).kind (atPhase M f fit s.phase).state = .existential := by
    change (program M).kind (pack key 0) = _
    rw [gate_kind, code]; rfl
  cases remaining : s.remaining with
  | zero =>
    simp only [remaining, decide_true, ↓reduceIte] at art
    obtain ⟨fitOut, ⟨count, bound, path⟩, _, _⟩ := art
    obtain ⟨reads, readBound, last, base, stopped⟩ := InitialCell.check_segment M wanted
      (4 :: TableauRegisterTape.cells f.time.reverse ++ 3 :: f.left) f.right
      exponent f.input f.address rep.addressWidth fitOut
    let embedded := base_embedded M key wanted predecessor code
    have tail := base.mapState embedded
    have path' := path.trans tail
    have first : Edge (program M) (atPhase M f fit s.phase)
        (config f.atAddress (f.address_span.trans fit) (runner.entry claimGate.start)) :=
      ⟨kind, fun b => enter M f fit s.phase b (atGate b)⟩
    refine ⟨_, count + reads + 1, ?_, .cons first path', ?_⟩
    · unfold stepBudget
      rw [rep.addressWidth] at readBound
      omega
    · exact (embedded.kind last.state).trans (by simpa only [rep.addressValue] using stopped)
  | succ time =>
    have notZero : s.remaining ≠ 0 := by omega
    simp only [notZero, decide_false, Bool.false_eq_true, ↓reduceIte] at art
    obtain ⟨fitOut, ⟨count, bound, path⟩, input, enc⟩ := art
    have outSize := f.decrementTime.address_span.symm.trans fitOut
    have encoded := enc True.intro
    rw [remaining] at encoded
    let next : State M.states := ⟨predecessor, time, s.address⟩
    have route (b : Bool) : MacroSimulation.Route (program M) (Related M f.input exponent)
        (stepBudget exponent f.input.length) (atPhase M f fit s.phase) b next := by
      refine ⟨_, _, count, ?_, enter M f fit s.phase b (atGate b), path,
        f.decrementTime, outSize, encoded, input, rfl⟩
      unfold stepBudget
      omega
    exact ⟨kind, route false, route true⟩

private theorem local_unfolds (M : Machine) (f : Frame) (fit : f.size = 2 ^ width) (exponent : Nat)
    {s : State M.states} (rep : TableauFrame.Represents f exponent s) (safe : InRange (2 ^ exponent) s) :
    MacroSimulation.Unfolds (program M) (Related M f.input exponent) (stepBudget exponent f.input.length)
      (atPhase M f fit s.phase) (execute M f.input (2 ^ exponent) s) := by
  rw [execute_controlAt]
  have valid : (controlAt M (phaseCode s.phase)).Valid (2 ^ exponent) s.remaining s.address := by
    simpa only [Statements.AlternatingTableau.Binary.controlAt, decode_phaseCode] using control_valid M safe
  have atEntry : (program M).kind (atPhase M f fit s.phase).state = entryKind (controlAt M (phaseCode s.phase)) :=
    gate_kind M _
  cases code : controlAt M (phaseCode s.phase) with
  | reject =>
    rw [code] at atEntry
    exact ⟨_, 0, Nat.zero_le _, .nil _, atEntry⟩
  | verify wanted predecessor => exact claim_unfolds M f fit exponent rep wanted predecessor code
  | choose left right | check left right =>
    rw [code] at valid atEntry
    let route (b : Bool) := branch_route M f fit exponent rep b (if b then right else left)
    refine ⟨atEntry, ?_, ?_⟩
    · have selected : jobAt M (phaseCode s.phase) false = some (branchJob left) := by simp [jobAt, code]
      exact route false valid.1 selected (by simp only [gateNext, code, selected]; rfl)
    · have selected : jobAt M (phaseCode s.phase) true = some (branchJob right) := by simp [jobAt, code]
      exact route true valid.2 selected (by simp only [gateNext, code, selected]; rfl)

theorem simulation (M : Machine) (input : Word) (exponent width : Nat) :
    MacroSimulation.Simulation (width := width) (program M) (Related M input exponent)
      (execute M input (2 ^ exponent)) (InRange (2 ^ exponent)) (rank (2 ^ exponent))
      (stepBudget exponent input.length) where
  local_step safe related := by
    obtain ⟨f, fit, rep, rfl, rfl⟩ := related
    exact local_unfolds M f fit exponent rep safe
  safe_next safe moved := successor_inRange M input (2 ^ exponent) safe moved
  rank_next moved := successor_rank M input (2 ^ exponent) moved

theorem prepared_correct (M : Machine) (f : Frame) (fit : f.size = 2 ^ width) (exponent : Nat)
    {s : State M.states} (rep : TableauFrame.Represents f exponent s) (safe : InRange (2 ^ exponent) s) :
    let source := atPhase M f fit s.phase
    (Accepts (program M) source ↔ Statements.AlternatingTableau.Binary.Accepts (execute M f.input (2 ^ exponent)) s) ∧
      ∀ length c, ReachableIn (program M) source length c →
        length ≤ stepBudget exponent f.input.length * (rank (2 ^ exponent) s + 1) := by
  let sim := simulation M f.input exponent width
  have related : Related M f.input exponent s (atPhase M f fit s.phase) := ⟨f, fit, rep, rfl, rfl⟩
  exact ⟨sim.accepts_iff safe related, fun _ _ path => sim.path_bound safe related path⟩

theorem seed_correct (M : Machine) (degree : Nat) (input : Word) :
    let f := seed degree input
    let p := program M
    let c := atPhase M f (seed_size degree input) .seek
    (Accepts p c ↔ AlternatingTableau.acceptsAt M input (Complexity.double degree input.length)) ∧
      Nonempty (Terminating p c) := by
  let exponent := Complexity.single degree input.length
  let f := seed degree input
  let fits := seed_size degree input
  let next := start M.states (2 ^ exponent)
  have rep : TableauFrame.Represents f exponent next := seed_represents degree input M.states
  have verified := prepared_correct M f fits exponent rep (start_inRange M.states (2 ^ exponent))
  refine ⟨verified.1.trans (start_accepts_iff M input (2 ^ exponent)), ?_⟩
  exact ⟨terminating_of_boundedPaths _ _ _ verified.2⟩

end FO2PO.Guarded.Alternation.TableauMachine
