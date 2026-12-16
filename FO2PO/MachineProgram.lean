import FO2PO.MachineSimulation

/-! Finite control with named states and exact counts of single-tape steps. -/
namespace FO2PO.Statements

inductive Command (α : Type) where
  | halt (answer : Bool)
  | step (next : α) (write : Symbol) (direction : Direction)

structure Program (α : Type) where
  start : α
  command : α → Symbol → Command α

namespace Tape

/-- Put the head on the first cell of the right list. -/
def pointRight (left right : List Symbol) : Tape :=
  ⟨left, (readSide right).1, (readSide right).2⟩

/-- Put the head on the first cell of the reversed left list. -/
def pointLeft (left right : List Symbol) : Tape :=
  ⟨(readSide left).2, (readSide left).1, right⟩

@[simp] theorem pointRight_move_cons (ls rs : List Symbol) (a b : Symbol) :
    (pointRight ls (a :: rs)).move b .right = pointRight (b :: ls) rs := rfl

@[simp] theorem pointLeft_move_cons (ls rs : List Symbol) (a b : Symbol) :
    (pointLeft (a :: ls) rs).move b .left = pointLeft ls (b :: rs) := rfl

@[simp] theorem pointLeft_move_empty (rs : List Symbol) (a : Symbol) :
    (pointLeft [] rs).move a .left = pointLeft [] (a :: rs) := rfl

theorem input_eq_pointRight (w : Word) : input w = pointRight [] (w.map Symbol.ofBit) := by
  cases w <;> rfl

theorem pointRight_blanks (w : Word) (left right : Nat) :
    SameContents (pointRight (List.replicate left .blank) (w.map Symbol.ofBit ++ List.replicate right .blank))
      (input w) := by
  cases w with
  | nil =>
    cases right with
    | zero => exact sameContents_pad (input []) left 0
    | succ r => exact sameContents_pad (input []) left r
  | cons bit rest => exact sameContents_pad (input (bit :: rest)) left right

end Tape

namespace Program

/-- A finite set of states that contains the start state and is closed under transitions. -/
structure Control (P : Program α) where
  states : List α
  start_mem : P.start ∈ states
  closed : ∀ {q a q' b d}, q ∈ states → P.command q a = .step q' b d → q' ∈ states

/-- Execution of exactly `k` transitions before halting or entering another subroutine. -/
inductive Steps (P : Program α) : Nat → α → Tape → α → Tape → Prop where
  | refl (q t) : Steps P 0 q t q t
  | same {k q t t' r u} (contents : t.SameContents t') (rest : Steps P k q t' r u) :
      Steps P k q t r u
  | step {k q t q' r u write direction} (command : P.command q t.head = .step q' write direction)
      (rest : Steps P k q' (t.move write direction) r u) : Steps P (k + 1) q t r u

theorem Steps.one {P : Program α} {q q' : α} {t : Tape} {a : Symbol} {d : Direction}
    (command : P.command q t.head = .step q' a d) : P.Steps 1 q t q' (t.move a d) :=
  .step command (.refl _ _)

theorem Steps.trans {P : Program α} {m n : Nat} {q r s : α} {t u v : Tape}
    (first : P.Steps m q t r u) (second : P.Steps n r u s v) : P.Steps (m + n) q t s v := by
  induction first with
  | refl => simpa using second
  | same contents _ ih => exact .same contents (ih second)
  | @step k q t q' r u write direction command rest ih =>
    rw [Nat.succ_add]
    exact .step command (ih second)

theorem Steps.represent {P : Program α} {q : α} {t u : Tape} (same : t.SameContents u) :
    P.Steps 0 q t q u := .same same (.refl _ _)

/-- A state that leaves binary symbols in place can scan a whole binary region to the right. -/
theorem sweepRight {P : Program α} {q : α} (command : ∀ b : Bool,
    P.command q (Symbol.ofBit b) = .step q (Symbol.ofBit b) .right)
    (w : Word) (left right : List Symbol) :
    P.Steps w.length q (Tape.pointRight left (w.map Symbol.ofBit ++ right))
      q (Tape.pointRight (w.reverse.map Symbol.ofBit ++ left) right) := by
  induction w generalizing left with
  | nil => exact .refl _ _
  | cons b w ih =>
    simpa only [List.length_cons, List.map_cons, List.cons_append, List.reverse_cons, List.map_append,
      List.append_assoc, List.singleton_append, List.map_nil, List.nil_append] using
      (Steps.step (t := Tape.pointRight left (Symbol.ofBit b :: (w.map Symbol.ofBit ++ right)))
        (command b) (ih (Symbol.ofBit b :: left)))

/-- A state that leaves binary symbols in place can scan a whole binary region to the left. -/
theorem sweepLeft {P : Program α} {q : α} (command : ∀ b : Bool,
    P.command q (Symbol.ofBit b) = .step q (Symbol.ofBit b) .left)
    (w : Word) (left right : List Symbol) :
    P.Steps w.length q (Tape.pointLeft (w.map Symbol.ofBit ++ left) right)
      q (Tape.pointLeft left (w.reverse.map Symbol.ofBit ++ right)) := by
  induction w generalizing right with
  | nil => exact .refl _ _
  | cons b w ih =>
    simpa only [List.length_cons, List.map_cons, List.cons_append, List.reverse_cons, List.map_append,
      List.append_assoc, List.singleton_append, List.map_nil, List.nil_append] using
      (Steps.step (t := Tape.pointLeft (Symbol.ofBit b :: (w.map Symbol.ofBit ++ left)) right)
        (command b) (ih (Symbol.ofBit b :: right)))

namespace Control

variable [BEq α] [LawfulBEq α] {P : Program α} (C : P.Control)

private def code {q : α} (present : q ∈ C.states) : Fin C.states.length :=
  ⟨C.states.idxOf q, List.idxOf_lt_length_of_mem present⟩

private theorem decode_code {q : α} (present : q ∈ C.states) : C.states[(C.code present).val] = q :=
  List.getElem_idxOf _

private def encode (q : α) : Fin C.states.length :=
  if h : C.states.idxOf q < C.states.length then ⟨C.states.idxOf q, h⟩ else C.code C.start_mem

private theorem encode_eq {q : α} (present : q ∈ C.states) : C.encode q = C.code present := by
  simp [encode, code, List.idxOf_lt_length_of_mem present]

/-- Compile a closed list of control states into the finitary definition of `Machine`. -/
def compile : Machine where
  states := C.states.length
  start := C.code C.start_mem
  transition i a :=
    match P.command C.states[i.val] a with
    | .halt answer => .halt answer
    | .step q b d => .step (C.encode q) b d

theorem runFrom_steps {k : Nat} {q r : α} {t u : Tape} {answer : Bool}
    (trace : P.Steps k q t r u) (present : q ∈ C.states)
    (halted : P.command r u.head = .halt answer) :
    ∃ out, C.compile.runFrom (k + 1) (C.code present) t = some (answer, out) ∧
      u.SameContents out := by
  induction trace with
  | refl q t =>
    refine ⟨t, ?_, Tape.SameContents.refl _⟩
    refine (Machine.runFrom.eq_2 C.compile (C.code present) t 0).trans ?_
    simp [compile, decode_code, halted]
  | same contents _ ih =>
    obtain ⟨middle, run, out⟩ := ih present halted
    obtain ⟨result, actual, same⟩ := C.compile.runFrom_sameContents contents.symm run
    exact ⟨result, actual, out.trans same⟩
  | @step k q t q' r u write direction command rest ih =>
    have reached := C.closed present command
    obtain ⟨out, execution, same⟩ := ih reached halted
    refine ⟨out, ?_, same⟩
    refine (Machine.runFrom.eq_2 C.compile (C.code present) t (k + 1)).trans ?_
    simpa [compile, decode_code, command, encode_eq C reached] using execution

theorem runTape_steps {k : Nat} {q : α} {s t : Tape} {answer : Bool}
    (trace : P.Steps k P.start s q t) (halted : P.command q t.head = .halt answer) :
    ∃ out, C.compile.runFrom (k + 1) C.compile.start s = some (answer, out) ∧ t.SameContents out :=
  C.runFrom_steps trace C.start_mem halted

theorem run_steps {w : Word} {k : Nat} {q : α} {t : Tape} {answer : Bool}
    (trace : P.Steps k P.start (Tape.input w) q t) (halted : P.command q t.head = .halt answer) :
    ∃ out, C.compile.run (k + 1) w = some (answer, out) ∧ t.SameContents out :=
  C.runTape_steps trace halted

end Control

end Program

namespace Machine

private def appendProgram (bit : Bool) : Program (Fin 3) where
  start := 0
  command q a :=
    if q.val = 0 then
      match a with
      | .blank => .step 1 (Symbol.ofBit bit) .stay
      | b => .step 0 b .right
    else if q.val = 1 then
      match a with
      | .blank => .step 2 .blank .right
      | b => .step 1 b .left
    else .halt true

private def appendControl (bit : Bool) : (appendProgram bit).Control where
  states := List.finRange 3
  start_mem := List.mem_finRange _
  closed := fun {_ _ q' _ _} _ _ => List.mem_finRange q'

def appendBit (bit : Bool) : Machine := (appendControl bit).compile

/-- Append one bit and return to the beginning in a pair of sweeps. -/
theorem appendBit_run (bit : Bool) (w : Word) :
    ∃ out, (appendBit bit).run (2 * w.length + 4) w = some (true, out) ∧
      out.SameContents (Tape.input (w ++ [bit])) := by
  let P := appendProgram bit
  let bits := fun (xs : Word) => xs.map Symbol.ofBit
  have scan : P.Steps w.length 0 (Tape.input w) 0 (Tape.pointRight (bits w.reverse) []) := by
    simpa only [Tape.input_eq_pointRight, List.append_nil] using
      Program.sweepRight (P := P) (q := 0) (by intro b; cases b <;> rfl) w [] []
  have write : P.Steps 1 0 (Tape.pointRight (bits w.reverse) []) 1
      (Tape.pointLeft (bits (w ++ [bit]).reverse) []) := by
    simp [bits, List.reverse_append]
    exact .one (a := Symbol.ofBit bit) (d := .stay) rfl
  have back : P.Steps (w.length + 1) 1 (Tape.pointLeft (bits (w ++ [bit]).reverse) []) 1
      (Tape.pointLeft [] (bits (w ++ [bit]))) := by
    simpa [bits] using Program.sweepLeft (P := P) (q := 1) (by intro b; cases b <;> rfl) (w ++ [bit]).reverse [] []
  have position : P.Steps 1 1 (Tape.pointLeft [] (bits (w ++ [bit]))) 2
      (Tape.pointRight [.blank] (bits (w ++ [bit]))) := .one (a := .blank) (d := .right) rfl
  have ready : P.Steps 0 2 (Tape.pointRight [.blank] (bits (w ++ [bit]))) 2 (Tape.input (w ++ [bit])) :=
    .represent (by simpa [bits] using Tape.pointRight_blanks (w ++ [bit]) 1 0)
  have trace := scan.trans (write.trans (back.trans (position.trans ready)))
  obtain ⟨out, run, contents⟩ := (appendControl bit).run_steps trace (show P.command 2 _ = .halt true from rfl)
  have fuel : w.length + (1 + (w.length + 1 + (1 + 0))) + 1 = 2 * w.length + 4 := by omega
  exact ⟨out, fuel ▸ run, contents.symm⟩

end Machine
end FO2PO.Statements
