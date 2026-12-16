import FO2PO.GuardedTableauFrame

/-! Validation of the concrete register operations referenced by each
entry of the finite tableau control table. At a call boundary the head
is always at the first address digit. -/
namespace FO2PO.Guarded.Alternation.TableauFrame

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open FO2PO.Statements.AlternatingTableau.Binary (Branch Edit Phase State)
open Subroutine

structure Represents (f : Frame) (exponent : Nat) (s : State states) : Prop where
  timeWidth : f.time.length = exponent + 3
  addressWidth : f.address.length = exponent + 3
  timeValue : value f.time = s.remaining
  addressValue : value f.address = s.address

def editTape (edit : Edit) (f : Frame) : Frame :=
  match edit with
  | .keep => f
  | .decrementTime => f.decrementTime
  | .decrementAddress => f.adjustAddress false
  | .incrementAddress => f.adjustAddress true

@[simp] theorem edit_size (edit : Edit) (f : Frame) : (editTape edit f).size = f.size := by
  cases edit <;> simp only [editTape, Frame.decrementTime_size, Frame.adjustAddress_size]

def editMachine : Edit → AlphabetMachine 4
  | .keep => ⟨1, 0, fun _ _ => .halt false⟩
  | .decrementTime => decrementTime
  | .decrementAddress => machine false
  | .incrementAddress => machine true

def editBudget (exponent : Nat) : Nat := 4 * (exponent + 3) + 11

private theorem run_widen (M : AlphabetMachine k) {cost budget}
    {t out : AlphabetTape k} {answer : Bool} (limit : cost ≤ budget)
    (run : M.runFrom cost M.start t = some (answer, out)) :
    M.runFrom budget M.start t = some (answer, out) := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le limit
  exact M.runFrom_add run extra

theorem edit_correct (f : Frame) (exponent : Nat) {s : State states} (rep : Represents f exponent s)
    (edit : Edit) (next : Phase states) (valid : edit.Valid (2 ^ exponent) s.remaining s.address) :
    let out := editTape edit f
    let m := editMachine edit
    m.runFrom (editBudget exponent) m.start f.atAddress = some (false, out.atAddress) ∧
      Represents out exponent (edit.apply next s.remaining s.address) := by
  cases edit with
  | keep => exact ⟨rfl, ⟨rep.timeWidth, rep.addressWidth, rep.timeValue, rep.addressValue⟩⟩
  | decrementTime =>
    have positive : 0 < value f.time := by rw [rep.timeValue]; exact valid
    obtain ⟨noBorrow, newValue⟩ := decrement f.time positive
    have ran := run_decrementTime_atAddress f
    rw [noBorrow, rep.timeWidth] at ran
    exact ⟨ran, ⟨(adjust_length false true f.time).trans rep.timeWidth, rep.addressWidth,
      newValue.trans (congrArg (· - 1) rep.timeValue), rep.addressValue⟩⟩
  | decrementAddress =>
    have positive : 0 < value f.address := by rw [rep.addressValue]; exact valid
    obtain ⟨noBorrow, newValue⟩ := decrement f.address positive
    have ran := run_adjustAddress f false
    rw [noBorrow, rep.addressWidth] at ran
    exact ⟨run_widen (machine false) (by unfold editBudget; omega) ran,
      ⟨rep.timeWidth, (adjust_length false true f.address).trans rep.addressWidth,
        rep.timeValue, newValue.trans (congrArg (· - 1) rep.addressValue)⟩⟩
  | incrementAddress =>
    have room : value f.address + 1 < 2 ^ f.address.length := by
      rw [rep.addressValue, rep.addressWidth, Nat.pow_add]
      change s.address + 1 < 2 ^ exponent * 8
      change s.address < 4 * 2 ^ exponent at valid
      omega
    obtain ⟨noCarry, newValue⟩ := increment f.address room
    have ran := run_adjustAddress f true
    rw [noCarry, rep.addressWidth] at ran
    exact ⟨run_widen (machine true) (by unfold editBudget; omega) ran,
      ⟨rep.timeWidth, (adjust_length true true f.address).trans rep.addressWidth,
        rep.timeValue, newValue.trans (congrArg (· + 1) rep.addressValue)⟩⟩

theorem time_test_correct (f : Frame) (exponent : Nat) {s : State states} (rep : Represents f exponent s) :
    testTime.runFrom (editBudget exponent) testTime.start f.atAddress =
      some (decide (s.remaining = 0), f.atAddress) := by
  simpa only [editBudget, rep.timeWidth, rep.timeValue] using run_testTime_atAddress f

theorem address_test_correct (f : Frame) (exponent : Nat) {s : State states} (rep : Represents f exponent s) :
    seekMachine.runFrom (editBudget exponent) seekMachine.start f.atAddress =
      some (decide (s.address < 3 * 2 ^ exponent), f.atAddress) := by
  have ran := run_testAddress f exponent rep.addressWidth
  rw [rep.addressWidth, rep.addressValue] at ran
  exact run_widen seekMachine (by unfold editBudget; omega) ran

theorem edit_segment {P : Program controller 5} (f : Frame) (exponent : Nat) {s : State states}
    (rep : Represents f exponent s) (edit : Edit) (next : Phase states)
    (valid : edit.Valid (2 ^ exponent) s.remaining s.address) (fit : f.size = 2 ^ width)
    (runner : Installed (editMachine edit) P) :
    let out := editTape edit f
    let fitOut : span out.atAddress = 2 ^ width :=
      out.address_span.trans ((edit_size edit f).trans fit)
    (∃ count ≤ editBudget exponent,
      Segment P count (config f.atAddress (f.address_span.trans fit) (runner.entry (editMachine edit).start))
        (config out.atAddress fitOut (runner.leave false))) ∧
      Represents out exponent (edit.apply next s.remaining s.address) := by
  let out := editTape edit f
  have fitOut : span out.atAddress = 2 ^ width := out.address_span.trans ((edit_size edit f).trans fit)
  obtain ⟨ran, repr⟩ := edit_correct f exponent rep edit next valid
  exact ⟨run_segment (editMachine edit) runner (f.address_span.trans fit) fitOut ran, repr⟩

private def growAddress : AlphabetMachine 4 := (machine true).withAnswer true

private def seekReturn (below : Bool) : Option (Fin growAddress.states) :=
  if below then some growAddress.start else none

def branchMachine : Branch states → AlphabetMachine 4
  | .jump edit _ => editMachine edit
  | .testAddress _ _ => seekMachine.link growAddress seekReturn

def branchTarget (branch : Branch states) (answer : Bool) : Phase states :=
  match branch with
  | .jump _ next => next
  | .testAddress below limit => if answer then below else limit

theorem branch_correct (f : Frame) (exponent : Nat) {s : State states}
    (rep : Represents f exponent s) (branch : Branch states)
    (valid : branch.Valid (2 ^ exponent) s.remaining s.address) :
    let m := branchMachine branch
    let next := branch.apply (2 ^ exponent) s.remaining s.address
    ∃ answer out,
      m.runFrom (2 * editBudget exponent) m.start f.atAddress = some (answer, out.atAddress) ∧
        Represents out exponent next ∧ out.size = f.size ∧ out.input = f.input ∧ branchTarget branch answer = next.phase := by
  cases branch with
  | jump edit next =>
    obtain ⟨ran, enc⟩ := edit_correct f exponent rep edit next valid
    refine ⟨false, editTape edit f, run_widen _ (by omega) ran, enc, edit_size edit f, ?_, ?_⟩
    · cases edit <;> rfl
    · cases edit <;> rfl
  | testAddress below limit =>
    have tested := address_test_correct f exponent rep
    by_cases within : s.address < 3 * 2 ^ exponent
    · simp only [within, decide_true] at tested
      obtain ⟨advanced, enc⟩ := edit_correct f exponent rep .incrementAddress below (valid within)
      let out := editTape .incrementAddress f
      have grown : growAddress.runFrom (editBudget exponent) growAddress.start f.atAddress =
          some (true, out.atAddress) := (machine true).withAnswer_run true advanced
      have joined := seekMachine.link_continue growAddress seekReturn tested rfl grown
      rw [← Nat.two_mul] at joined
      refine ⟨true, out, joined, ?_, edit_size .incrementAddress f, rfl, ?_⟩
      · simpa only [Branch.apply, ite_eq_left within, Edit.apply] using enc
      · simp only [branchTarget, Branch.apply, ite_eq_left within, ↓reduceIte]
    · simp only [within, decide_false] at tested
      have stopped := seekMachine.link_stop growAddress seekReturn tested rfl
      refine ⟨false, f, run_widen _ (by omega) stopped, ?_, rfl, rfl, ?_⟩
      · simp only [Branch.apply, ite_eq_right within]
        exact ⟨rep.timeWidth, rep.addressWidth, rep.timeValue, rep.addressValue⟩
      · simp only [branchTarget, Branch.apply, ite_eq_right within, Bool.false_eq_true, ↓reduceIte]

theorem branch_segment {P : Program controller 5} (f : Frame) (exponent : Nat) {s : State states}
    (rep : Represents f exponent s) (branch : Branch states)
    (valid : branch.Valid (2 ^ exponent) s.remaining s.address) (fit : f.size = 2 ^ width)
    (runner : Installed (branchMachine branch) P) :
    let next := branch.apply (2 ^ exponent) s.remaining s.address
    ∃ (answer : Bool) (out : Frame) (fitOut : span out.atAddress = 2 ^ width),
      (∃ count ≤ 2 * editBudget exponent,
        Segment P count (config f.atAddress (f.address_span.trans fit) (runner.entry (branchMachine branch).start))
          (config out.atAddress fitOut (runner.leave answer))) ∧
        Represents out exponent next ∧ out.input = f.input ∧ branchTarget branch answer = next.phase := by
  obtain ⟨answer, out, ran, enc, size, input, target⟩ := branch_correct f exponent rep branch valid
  have fitOut : span out.atAddress = 2 ^ width := out.address_span.trans (size.trans fit)
  exact ⟨answer, out, fitOut, run_segment (branchMachine branch) runner (f.address_span.trans fit) fitOut ran,
    enc, input, target⟩

private def afterTestTime (zero : Bool) : Option (Fin decrementTime.states) :=
  if zero then none else some decrementTime.start

/-- Return true for a time-zero claim, or decrement the time and return false. -/
def claimGate : AlphabetMachine 4 := testTime.link decrementTime afterTestTime

theorem claim_gate_correct (f : Frame) (exponent : Nat) {s : State states}
    (rep : Represents f exponent s) (predecessor : Phase states) :
    let zero := decide (s.remaining = 0)
    let out := if zero then f else f.decrementTime
    claimGate.runFrom (2 * editBudget exponent) claimGate.start f.atAddress = some (zero, out.atAddress) ∧
      out.size = f.size ∧ out.input = f.input ∧
      (zero = false → Represents out exponent (Edit.decrementTime.apply predecessor s.remaining s.address)) := by
  have tested := time_test_correct f exponent rep
  by_cases zero : s.remaining = 0
  · simp only [zero, decide_true] at tested
    have halted := testTime.link_stop decrementTime afterTestTime tested rfl
    simp only [zero, decide_true, ↓reduceIte]
    exact ⟨run_widen _ (by omega) halted, True.intro, True.intro, fun impossible => nomatch impossible⟩
  · simp only [zero, decide_false] at tested
    have positive : Edit.decrementTime.Valid (2 ^ exponent) s.remaining s.address := Nat.zero_lt_of_ne_zero zero
    obtain ⟨decreased, enc⟩ := edit_correct f exponent rep .decrementTime predecessor positive
    have joined := testTime.link_continue decrementTime afterTestTime tested rfl decreased
    rw [← Nat.two_mul] at joined
    simp only [zero, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨joined, f.decrementTime_size, rfl, fun _ => enc⟩

theorem claim_gate_segment {P : Program controller 5} (f : Frame) (exponent : Nat) {s : State states}
    (rep : Represents f exponent s) (predecessor : Phase states) (fit : f.size = 2 ^ width)
    (runner : Installed claimGate P) :
    let zero := decide (s.remaining = 0)
    let out := if zero then f else f.decrementTime
    ∃ fitOut : span out.atAddress = 2 ^ width,
      (∃ count ≤ 2 * editBudget exponent,
        Segment P count (config f.atAddress (f.address_span.trans fit) (runner.entry claimGate.start))
          (config out.atAddress fitOut (runner.leave zero))) ∧ out.input = f.input ∧
      (zero = false → Represents out exponent (Edit.decrementTime.apply predecessor s.remaining s.address)) := by
  let out := if decide (s.remaining = 0) then f else f.decrementTime
  obtain ⟨ran, size, input, enc⟩ := claim_gate_correct f exponent rep predecessor
  have fitOut : span out.atAddress = 2 ^ width := out.address_span.trans (size.trans fit)
  exact ⟨fitOut, run_segment claimGate runner (f.address_span.trans fit) fitOut ran, input, enc⟩

end FO2PO.Guarded.Alternation.TableauFrame
