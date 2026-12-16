import FO2PO.MachineProgram

/-! A finite-state transducer that reads a binary word from right to left and
prepends each emitted fragment. The single-tape implementation uses a blank
cell as a divider between the unread input and the output. -/
namespace FO2PO.Statements

structure RightTransducer (n : Nat) where
  start : Fin n
  emit : Fin n → Bool → Fin n × Word
  accept : Fin n → Bool
  width : Nat
  emit_le : ∀ q b, (emit q b).2.length ≤ width

namespace RightTransducer

def runFrom (T : RightTransducer n) : Word → Fin n → Word → Bool × Word
  | [], q, out => (T.accept q, out)
  | b :: bs, q, out => T.runFrom bs (T.emit q b).1 ((T.emit q b).2 ++ out)

def run (T : RightTransducer n) (w : Word) : Bool × Word := T.runFrom w.reverse T.start []

private inductive State (n : Nat) where
  | scan (q : Fin n)
  | read (q : Fin n)
  | toDivider (q : Fin n) (pending : Word)
  | toLeft (q : Fin n) (pending : Word)
  | write (q : Fin n) (pending : Word)
  | toSource (q : Fin n)
  | rewind (q : Fin n)
  | done (q : Fin n)
  deriving DecidableEq

private def readBit (T : RightTransducer n) (q : Fin n) (b : Bool) : Command (State n) :=
  let (next, frag) := T.emit q b
  .step (.toDivider next frag.reverse) .blank .left

private def program (T : RightTransducer n) : Program (State n) where
  start := .scan T.start
  command
    | .scan q, .blank => .step (.read q) .blank .left
    | .scan q, bit => .step (.scan q) bit .right
    | .read q, .blank => .step (.rewind q) .blank .left
    | .read q, .zero => readBit T q false
    | .read q, .one => readBit T q true
    | .toDivider q frag, .blank => .step (.toLeft q frag) .blank .left
    | .toDivider q frag, bit => .step (.toDivider q frag) bit .left
    | .toLeft q frag, .blank => .step (.write q frag) .blank .stay
    | .toLeft q frag, bit => .step (.toLeft q frag) bit .left
    | .write q [], _ => .step (.toSource q) .blank .right
    | .write q (b :: frag), _ => .step (.write q frag) (Symbol.ofBit b) .left
    | .toSource q, .blank => .step (.scan q) .blank .right
    | .toSource q, bit => .step (.toSource q) bit .right
    | .rewind q, .blank => .step (.done q) .blank .right
    | .rewind q, bit => .step (.rewind q) bit .left
    | .done q, _ => .halt (T.accept q)

private def words : Nat → List Word
  | 0 => [[]]
  | limit + 1 => [] :: (words limit).flatMap fun w => [false :: w, true :: w]

private theorem mem_words (w : Word) (limit : Nat) : w ∈ words limit ↔ w.length ≤ limit := by
  induction limit generalizing w with
  | zero => cases w <;> simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons b bs => cases b <;> simp [words, ih, Nat.succ_le_succ_iff]

private def statesAt (fragments : List Word) (q : Fin n) : List (State n) :=
  [.scan q, .read q, .toSource q, .rewind q, .done q] ++
    fragments.flatMap fun w => [.toDivider q w, .toLeft q w, .write q w]

private def stateBound (cap : Nat) : State n → Prop
  | .toDivider _ p | .toLeft _ p | .write _ p => p.length ≤ cap
  | _ => True

private theorem mem_states (cap : Nat) (s : State n) :
    s ∈ (List.finRange n).flatMap (statesAt (words cap)) ↔ stateBound cap s := by
  cases s <;> simp [statesAt, stateBound, mem_words]

private theorem bounded_step (T : RightTransducer n) {q r : State n} {a b : Symbol} {d : Direction}
    (bound : stateBound T.width q) (edge : T.program.command q a = .step r b d) :
    stateBound T.width r := by
  cases q with
  | read q =>
    cases a <;> simp [program, readBit] at edge <;> obtain ⟨rfl, _, _⟩ := edge
    · trivial
    · simpa [stateBound] using T.emit_le q false
    · simpa [stateBound] using T.emit_le q true
  | write q frag =>
    cases frag <;> simp [program] at edge <;> obtain ⟨rfl, _, _⟩ := edge
    · trivial
    · simp only [stateBound, List.length_cons] at bound ⊢
      omega
  | done q => simp [program] at edge
  | scan q | toSource q | rewind q | toDivider q w | toLeft q w =>
    cases a <;> simp [program] at edge <;> obtain ⟨rfl, _, _⟩ := edge <;>
      first | exact bound | trivial

private def control (T : RightTransducer n) : T.program.Control where
  states := (List.finRange n).flatMap (statesAt (words T.width))
  start_mem := (mem_states _ _).mpr trivial
  closed present edge := (mem_states _ _).mpr (bounded_step T ((mem_states _ _).mp present) edge)

def machine (T : RightTransducer n) : Machine := T.control.compile

private def suffixes : Word → List Word
  | [] => [[]]
  | a :: rest => (a :: rest) :: suffixes rest

private theorem mem_suffixes_self (w : Word) : w ∈ suffixes w := by
  cases w <;> simp [suffixes]

private theorem mem_suffixes_tail {b : Bool} {w whole : Word}
    (mem : b :: w ∈ suffixes whole) : w ∈ suffixes whole := by
  induction whole with
  | nil => simp [suffixes] at mem
  | cons a rest ih =>
    simp only [suffixes, List.mem_cons, List.cons.injEq] at mem ⊢
    rcases mem with ⟨rfl, rfl⟩ | h
    · exact Or.inr (mem_suffixes_self w)
    · exact Or.inr (ih h)

private def fragments (T : RightTransducer n) : List Word :=
  (List.finRange n).flatMap fun q =>
    suffixes (T.emit q false).2.reverse ++ suffixes (T.emit q true).2.reverse

private theorem fragment_emit (T : RightTransducer n) (q : Fin n) (b : Bool) :
    (T.emit q b).2.reverse ∈ fragments T := by
  apply List.mem_flatMap.mpr
  refine ⟨q, List.mem_finRange q, ?_⟩
  cases b
  · exact List.mem_append_left _ (mem_suffixes_self _)
  · exact List.mem_append_right _ (mem_suffixes_self _)

private theorem fragment_tail (T : RightTransducer n) {b : Bool} {w : Word}
    (mem : b :: w ∈ fragments T) : w ∈ fragments T := by
  obtain ⟨q, present, source⟩ := List.mem_flatMap.mp mem
  exact List.mem_flatMap.mpr ⟨q, present, (List.mem_append.mp source).elim
    (fun h => List.mem_append_left _ (mem_suffixes_tail h))
    (fun h => List.mem_append_right _ (mem_suffixes_tail h))⟩

private def stateUses (frags : List Word) : State n → Prop
  | .toDivider _ w | .toLeft _ w | .write _ w => w ∈ frags
  | _ => True

private theorem mem_fragment_states (frags : List Word) (s : State n) :
    s ∈ (List.finRange n).flatMap (statesAt frags) ↔ stateUses frags s := by
  cases s <;> simp [statesAt, stateUses]

private theorem fragment_step (T : RightTransducer n) {q r : State n} {a b : Symbol} {d : Direction}
    (present : stateUses T.fragments q) (edge : T.program.command q a = .step r b d) :
    stateUses T.fragments r := by
  cases q with
  | read q =>
    cases a <;> simp [program, readBit] at edge <;> obtain ⟨rfl, _, _⟩ := edge
    · trivial
    · exact T.fragment_emit q false
    · exact T.fragment_emit q true
  | write q w =>
    cases w with
    | nil =>
      simp [program] at edge
      obtain ⟨rfl, _, _⟩ := edge
      trivial
    | cons bit tail =>
      simp [program] at edge
      obtain ⟨rfl, _, _⟩ := edge
      exact T.fragment_tail present
  | done q => simp [program] at edge
  | scan q | toSource q | rewind q | toDivider q w | toLeft q w =>
    cases a <;> simp [program] at edge <;> obtain ⟨rfl, _, _⟩ := edge <;>
      first | exact present | trivial

private def controlCompact (T : RightTransducer n) : T.program.Control where
  states := (List.finRange n).flatMap (statesAt T.fragments)
  start_mem := (mem_fragment_states _ _).mpr trivial
  closed present edge :=
    (mem_fragment_states _ _).mpr (T.fragment_step ((mem_fragment_states _ _).mp present) edge)

/-- Use only suffixes of fragments the transducer can emit. -/
def machineCompact (T : RightTransducer n) : Machine := T.controlCompact.compile

private abbrev bits (w : Word) : List Symbol := w.map Symbol.ofBit

/-- The head is on the blank just past the remaining input. The input list
is in scan order, and the current output is in its final left-to-right order. -/
private def boundary (remaining output : Word) : Tape :=
  ⟨bits remaining ++ .blank :: bits output.reverse, .blank, []⟩

private theorem emitSteps (T : RightTransducer n) (q : Fin n) (pending : Word) (right : List Symbol) :
    T.program.Steps pending.length (.write q pending) (Tape.pointLeft [] right)
      (.write q []) (Tape.pointLeft [] (bits pending.reverse ++ right)) := by
  induction pending generalizing right with
  | nil => exact .refl _ _
  | cons b pending ih =>
    simpa only [List.length_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append] using
      (Program.Steps.step (P := T.program) (t := Tape.pointLeft [] right) (show
        T.program.command (.write q (b :: pending)) .blank = .step (.write q pending) (Symbol.ofBit b) .left from rfl)
        (ih (Symbol.ofBit b :: right)))

private def passCost (remaining output fragment : Word) : Nat :=
  2 * remaining.length + 2 * output.length + 2 * fragment.length + 6

private theorem pass (T : RightTransducer n) (q : Fin n) (b : Bool) (bs out : Word) :
    T.program.Steps (passCost bs out (T.emit q b).2) (.scan q) (boundary (b :: bs) out)
      (.scan (T.emit q b).1) (boundary bs ((T.emit q b).2 ++ out)) := by
  let next := (T.emit q b).1
  let frag := (T.emit q b).2
  let unread := bits bs.reverse ++ [.blank, .blank]
  let left := bits bs ++ .blank :: bits out.reverse
  have first : T.program.Steps 1 (.scan q) (boundary (b :: bs) out)
      (.read q) (Tape.pointLeft (Symbol.ofBit b :: left) [.blank]) := .one (a := .blank) (d := .left) rfl
  have read : T.program.Steps 1 (.read q) (Tape.pointLeft (Symbol.ofBit b :: left) [.blank])
      (.toDivider next frag.reverse) (Tape.pointLeft left [.blank, .blank]) := by
    apply Program.Steps.one (a := .blank) (d := .left)
    cases b with
    | false => cases e : T.emit q false <;> simp [program, Tape.pointLeft, Tape.readSide, Symbol.ofBit, readBit, next, frag, e]
    | true => cases e : T.emit q true <;> simp [program, Tape.pointLeft, Tape.readSide, Symbol.ofBit, readBit, next, frag, e]
  have source := Program.sweepLeft (P := T.program) (q := .toDivider next frag.reverse)
    (by intro x; cases x <;> rfl) bs (.blank :: bits out.reverse) [.blank, .blank]
  have divider : T.program.Steps 1 (.toDivider next frag.reverse)
      (Tape.pointLeft (.blank :: bits out.reverse) unread)
      (.toLeft next frag.reverse) (Tape.pointLeft (bits out.reverse) (.blank :: unread)) :=
    .one (a := .blank) (d := .left) rfl
  have output : T.program.Steps out.length (.toLeft next frag.reverse)
      (Tape.pointLeft (bits out.reverse) (.blank :: unread))
      (.toLeft next frag.reverse) (Tape.pointLeft [] (bits out ++ .blank :: unread)) := by
    simpa using Program.sweepLeft (P := T.program) (q := .toLeft next frag.reverse)
      (by intro x; cases x <;> rfl) out.reverse [] (.blank :: unread)
  have startWrite : T.program.Steps 1 (.toLeft next frag.reverse)
      (Tape.pointLeft [] (bits out ++ .blank :: unread))
      (.write next frag.reverse) (Tape.pointLeft [] (bits out ++ .blank :: unread)) :=
    .one (a := .blank) (d := .stay) rfl
  have writing : T.program.Steps frag.length (.write next frag.reverse)
      (Tape.pointLeft [] (bits out ++ .blank :: unread))
      (.write next []) (Tape.pointLeft [] (bits (frag ++ out) ++ .blank :: unread)) := by
    simpa [List.map_append, List.append_assoc] using T.emitSteps next frag.reverse (bits out ++ .blank :: unread)
  have finishWrite : T.program.Steps 1 (.write next [])
      (Tape.pointLeft [] (bits (frag ++ out) ++ .blank :: unread))
      (.toSource next) (Tape.pointRight [.blank] (bits (frag ++ out) ++ .blank :: unread)) :=
    .one (a := .blank) (d := .right) rfl
  have written := Program.sweepRight (P := T.program) (q := .toSource next)
    (by intro x; cases x <;> rfl) (frag ++ out) [.blank] (.blank :: unread)
  have back : T.program.Steps 1 (.toSource next)
      (Tape.pointRight (bits (frag ++ out).reverse ++ [.blank]) (.blank :: unread))
      (.scan next) (Tape.pointRight (.blank :: (bits (frag ++ out).reverse ++ [.blank])) unread) :=
    .one (a := .blank) (d := .right) rfl
  have scan := Program.sweepRight (P := T.program) (q := .scan next)
    (by intro x; cases x <;> rfl) bs.reverse (.blank :: (bits (frag ++ out).reverse ++ [.blank])) [.blank, .blank]
  have padded : T.program.Steps 0 (.scan next)
      (Tape.pointRight (bits bs.reverse.reverse ++ .blank :: (bits (frag ++ out).reverse ++ [.blank])) [.blank, .blank])
      (.scan next) (boundary bs (frag ++ out)) := by
    apply Program.Steps.represent
    simpa [Tape.pointRight, Tape.readSide, boundary, List.append_assoc] using
      Tape.sameContents_pad (boundary bs (frag ++ out)) 1 1
  have leftTrip := first.trans (read.trans (source.trans (divider.trans (output.trans startWrite))))
  have rightTrip := finishWrite.trans (written.trans (back.trans (scan.trans padded)))
  have trace := leftTrip.trans (writing.trans rightTrip)
  simp only [List.length_reverse, List.length_append, Nat.add_zero] at trace
  have cost : passCost bs out frag = (1 + (1 + (bs.length + (1 + (out.length + 1))))) +
      (frag.length + (1 + (frag.length + out.length + (1 + bs.length)))) := by
    unfold passCost
    omega
  exact cost.symm ▸ trace

private theorem rewind (T : RightTransducer n) (q : Fin n) (out : Word) :
    T.program.Steps (out.length + 3) (.scan q) (boundary [] out) (.done q) (Tape.input out) := by
  have first : T.program.Steps 1 (.scan q) (boundary [] out) (.read q)
      (Tape.pointLeft (.blank :: bits out.reverse) [.blank]) := .one (a := .blank) (d := .left) rfl
  have read : T.program.Steps 1 (.read q) (Tape.pointLeft (.blank :: bits out.reverse) [.blank])
      (.rewind q) (Tape.pointLeft (bits out.reverse) [.blank, .blank]) := .one (a := .blank) (d := .left) rfl
  have left : T.program.Steps out.length (.rewind q) (Tape.pointLeft (bits out.reverse) [.blank, .blank])
      (.rewind q) (Tape.pointLeft [] (bits out ++ [.blank, .blank])) := by
    simpa using Program.sweepLeft (P := T.program) (q := .rewind q)
      (by intro b; cases b <;> rfl) out.reverse [] [.blank, .blank]
  have finish : T.program.Steps 1 (.rewind q) (Tape.pointLeft [] (bits out ++ [.blank, .blank]))
      (.done q) (Tape.pointRight [.blank] (bits out ++ [.blank, .blank])) := .one (a := .blank) (d := .right) rfl
  have point : T.program.Steps 0 (.done q) (Tape.pointRight [.blank] (bits out ++ [.blank, .blank]))
      (.done q) (Tape.input out) := by
    exact .represent (Tape.pointRight_blanks out 1 2)
  have trace := first.trans (read.trans (left.trans (finish.trans point)))
  have cost : out.length + 3 = 1 + (1 + (out.length + (1 + 0))) := by omega
  exact cost.symm ▸ trace

private def steps (T : RightTransducer n) : Word → Fin n → Word → Nat
  | [], _, out => out.length + 3
  | bit :: rest, q, out => passCost rest out (T.emit q bit).2 +
      T.steps rest (T.emit q bit).1 ((T.emit q bit).2 ++ out)

private theorem execute (T : RightTransducer n) (remaining : Word) (q : Fin n) (out : Word) :
    ∃ final, T.program.Steps (T.steps remaining q out) (.scan q) (boundary remaining out)
      (.done final) (Tape.input (T.runFrom remaining q out).2) ∧
      T.accept final = (T.runFrom remaining q out).1 := by
  induction remaining generalizing q out with
  | nil => exact ⟨q, T.rewind q out, rfl⟩
  | cons b bs ih =>
    obtain ⟨final, rest, accept⟩ := ih (T.emit q b).1 ((T.emit q b).2 ++ out)
    exact ⟨final, (T.pass q b bs out).trans rest, accept⟩

private theorem steps_le (T : RightTransducer n) (remaining : Word) (q : Fin n) (out : Word) (limit : Nat)
    (source : remaining.length ≤ limit) (space : out.length + T.width * remaining.length ≤ limit) :
    T.steps remaining q out ≤ remaining.length * (4 * limit + 6) + limit + 3 := by
  induction remaining generalizing q out with
  | nil => simp [steps] at space ⊢; omega
  | cons b bs ih =>
    have bytes := T.emit_le q b
    have smaller : bs.length ≤ limit := by simp only [List.length_cons] at source; omega
    have room : ((T.emit q b).2 ++ out).length + T.width * bs.length ≤ limit := by
      simp only [List.length_append, List.length_cons, Nat.mul_succ] at space ⊢
      omega
    have following := ih (T.emit q b).1 ((T.emit q b).2 ++ out) smaller room
    have passBound : passCost bs out (T.emit q b).2 ≤ 4 * limit + 6 := by
      simp only [List.length_append] at room
      unfold passCost
      omega
    calc
      T.steps (b :: bs) q out ≤ (4 * limit + 6) + (bs.length * (4 * limit + 6) + limit + 3) :=
        Nat.add_le_add passBound following
      _ = (b :: bs).length * (4 * limit + 6) + limit + 3 := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

/-- The initial sweep plus one round trip per input bit and a final rewind. -/
def time (T : RightTransducer n) (size : Nat) : Nat :=
  let limit := (T.width + 1) * size
  size + (size * (4 * limit + 6) + limit + 3) + 1

theorem time_quadratic (T : RightTransducer n) (size : Nat) :
    T.time size ≤ (5 * (T.width + 1) + 11) * (size + 2) ^ 2 := by
  let c := T.width + 1
  let square := (size + 2) ^ 2
  have squared : size * size ≤ square := by
    rw [show square = (size + 2) * (size + 2) from Nat.pow_two _]
    exact Nat.mul_le_mul (by omega) (by omega)
  have linear : size ≤ square := by
    have growth : size + 2 ≤ (size + 2) ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_trans (by omega) growth
  have one : 1 ≤ square := Nat.one_le_pow 2 (size + 2) (by omega)
  calc
    T.time size = (4 * c) * (size * size) + (c + 7) * size + 4 * 1 := by
      change size + (size * (4 * (c * size) + 6) + c * size + 3) + 1 = _
      have rearrange : size * (4 * (c * size)) = 4 * c * (size * size) := by ac_rfl
      rw [Nat.mul_add size, Nat.add_mul c 7 size, rearrange, Nat.mul_comm size 6]
      omega
    _ ≤ (4 * c) * square + (c + 7) * square + 4 * square := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ squared) (Nat.mul_le_mul_left _ linear))
        (Nat.mul_le_mul_left _ one)
    _ = (5 * c + 11) * square := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      congr 1
      omega

theorem time_le_poly (T : RightTransducer n) (size : Nat) :
    T.time size ≤ Complexity.poly (5 * (T.width + 1) + 13) size := by
  let c := 5 * (T.width + 1) + 11
  have coef : c ≤ (size + 2) ^ c :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := c))) (Nat.pow_le_pow_left (by omega) c)
  exact Nat.le_trans (T.time_quadratic size) (by
    change c * (size + 2) ^ 2 ≤ (size + 2) ^ (c + 2)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ coef)

private theorem control_run (T : RightTransducer n) (C : T.program.Control) (w : Word) :
    ∃ out, C.compile.run (T.time w.length) w = some ((T.run w).1, out) ∧
      out.SameContents (Tape.input (T.run w).2) := by
  have divider : T.program.Steps 0 T.program.start (Tape.input w) (.scan T.start)
      (Tape.pointRight [.blank] (bits w)) := by
    exact .represent (by simpa using (Tape.pointRight_blanks w 1 0).symm)
  have scan : T.program.Steps w.length (.scan T.start) (Tape.pointRight [.blank] (bits w))
      (.scan T.start) (boundary w.reverse []) := by
    simpa [boundary, Tape.pointRight, Tape.readSide] using Program.sweepRight (P := T.program) (q := .scan T.start)
      (by intro b; cases b <;> rfl) w [.blank] []
  obtain ⟨final, execute, accepts⟩ := T.execute w.reverse T.start []
  have trace := divider.trans (scan.trans execute)
  have halt : T.program.command (.done final) (Tape.input (T.run w).2).head = .halt (T.run w).1 := by
    show Command.halt (T.accept final) = Command.halt (T.run w).1
    exact congrArg Command.halt accepts
  obtain ⟨out, run, contents⟩ := C.run_steps trace halt
  let limit := (T.width + 1) * w.length
  have room : w.reverse.length ≤ limit := by
    simp [limit, Nat.succ_mul]
  have space : ([] : Word).length + T.width * w.reverse.length ≤ limit := by
    simp [limit, Nat.succ_mul]
  have cost := T.steps_le w.reverse T.start [] limit room space
  have enough : 0 + (w.length + T.steps w.reverse T.start []) + 1 ≤ T.time w.length := by
    simpa only [Nat.zero_add, List.length_reverse, time, limit] using
      Nat.add_le_add_right (Nat.add_le_add_left cost w.length) 1
  exact ⟨out, C.compile.run_mono enough run, contents.symm⟩

theorem machine_run (T : RightTransducer n) (w : Word) :
    ∃ out, T.machine.run (T.time w.length) w = some ((T.run w).1, out) ∧
      out.SameContents (Tape.input (T.run w).2) :=
  T.control_run T.control w

theorem machineCompact_run (T : RightTransducer n) (w : Word) :
    ∃ out, T.machineCompact.run (T.time w.length) w = some ((T.run w).1, out) ∧
      out.SameContents (Tape.input (T.run w).2) :=
  T.control_run T.controlCompact w

/-- Use a right-to-left transducer directly as the witness for a polynomial-time reduction. -/
theorem polyTimeManyOne (T : RightTransducer n) {A B : Language}
    (correct : ∀ w, A w ↔ B (T.run w).2) : PolyTimeManyOne A B := by
  refine ⟨T.machine, 5 * (T.width + 1) + 13, fun w => ?_⟩
  obtain ⟨out, run, contents⟩ := T.machine_run w
  have eq : out.output = (T.run w).2 := contents.output_eq.trans (Tape.input_output _)
  exact ⟨(T.run w).1, out, T.machine.run_mono (T.time_le_poly w.length) run,
    (correct w).trans (eq ▸ Iff.rfl)⟩

end RightTransducer
end FO2PO.Statements
