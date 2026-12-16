import FO2PO.NumeralMachine
import FO2PO.PrefixRewrite
import FO2PO.MachineFrame
import FO2PO.AlphabetEmbed

/-! Each guarded operator expands to a fixed binary prefix. Predicate atoms
are the only tokens whose replacement has an unbounded field. -/
namespace FO2PO.Decoding.GuardedWord

open Statements

inductive Operator where
  | falsum | neg | and | some (v : Var) | diagonal (v : Var) | move (v : Var) (forward : Bool) | pair

namespace Operator

def source : Operator → Word
  | .falsum => encodeNat 0
  | .neg => encodeNat 2
  | .and => encodeNat 3
  | .some v => encodeNat 4 ++ encodeVar v
  | .diagonal v => encodeNat 5 ++ encodeVar v
  | .move v forward => encodeNat 6 ++ encodeVar v ++ [forward]
  | .pair => encodeNat 7

private def existsWord (v : Var) : Word := encodeNat 6 ++ encodeVar v

private def diagonalWord (v : Var) : Word := encodeNat 3 ++ encodeNat 0 ++ encodeVar v

private def guardWord (v w : Var) : Word :=
  encodeNat 4 ++ encodeNat 5 ++ encodeNat 4 ++ encodeNat 2 ++ encodeVar v ++ encodeVar w ++
    encodeNat 4 ++ encodeNat 5 ++ encodeNat 1 ++ encodeVar v ++ encodeVar w ++ diagonalWord v

def target : Operator → Word
  | .falsum => encodeNat 0
  | .neg => encodeNat 4
  | .and => encodeNat 5
  | .some v => existsWord v
  | .diagonal v => existsWord v ++ encodeNat 5 ++ diagonalWord v
  | .move v forward =>
    let w := Guarded.Var.other v
    existsWord w ++ encodeNat 5 ++ if forward then guardWord v w else guardWord w v
  | .pair => existsWord .x ++ existsWord .y ++ encodeNat 5 ++ guardWord .x .y

def arity : Operator → Nat
  | .falsum => 0
  | .and => 2
  | _ => 1

private def allOperators : List Operator :=
  [.falsum, .neg, .and, .some .x, .some .y, .diagonal .x, .diagonal .y,
    .move .x false, .move .x true, .move .y false, .move .y true, .pair]

private def rewrite : PrefixRewrite :=
  PrefixRewrite.ofTable (allOperators.map fun op => (op.source, op.target))

def machine : Machine := rewrite.machine

def time : Nat := rewrite.steps + 1

private theorem rewrite_matches (op : Operator) : rewrite.exactMatch op.source = Option.some op.target := by
  cases op with
  | some v | diagonal v => cases v <;> decide
  | move v d => cases v <;> cases d <;> decide
  | _ => decide

/-- Apply a single operator's rewrite without reading or consuming its operand words. -/
theorem machine_run (op : Operator) (operands : Word) :
    ∃ out, machine.run time (op.source ++ operands) = Option.some (true, out) ∧
      out.SameContents (Tape.input (op.target ++ operands)) := by
  have hasMatch := PrefixRewrite.apply_exactMatch (rewrite_matches op) operands
  obtain ⟨out, run, same⟩ := rewrite.machine_run (op.source ++ operands)
  exact ⟨out, by simpa [hasMatch, machine, time] using run, same _ hasMatch⟩

theorem machine_run_framed (op : Operator) (gap : Nat) (left : List Symbol) (next : Symbol)
    (right : List Symbol) (room : op.target.length < gap + op.source.length) :
    ∃ actual, machine.runFrom (op.source.length + op.target.length + 3) machine.start
      (Tape.pointRight (List.replicate gap .blank ++ left) (op.source.map Symbol.ofBit ++ next :: right)) =
      Option.some (true, actual) ∧ actual.SameContents (Tape.pointRight
        (List.replicate (gap + op.source.length - op.target.length) .blank ++ left)
        (op.target.map Symbol.ofBit ++ next :: right)) :=
  PrefixRewrite.machine_run_framed gap left next right (rewrite_matches op) room

theorem target_length_le (op : Operator) : op.target.length ≤ 80 := by
  cases op with
  | some v | diagonal v => cases v <;> decide
  | move v d => cases v <;> cases d <;> decide
  | _ => decide

private theorem encode_diagonalWord (n : Nat) (v : Var) :
    encodeFormula (Guarded.predicate (n := n) 0 v) = diagonalWord v := by
  have index : 0 < (Guarded.signature n).length := by simp [Guarded.signature]
  have arity : (Guarded.signature n)[0]'index = 1 := List.getElem_replicate index
  change encodeNat 3 ++ encodeNat 0 ++
    (List.finRange ((Guarded.signature n)[0]'index)).flatMap (fun _ => encodeVar v) = _
  have singleton : List.finRange 1 = [0] := by decide
  rw [arity, singleton]
  simp [diagonalWord]

private theorem encode_guardWord (n : Nat) (v w : Var) :
    encodeFormula (Guarded.guard (n := n) v w) = guardWord v w := by
  simp [Guarded.guard, Formula.or, encodeFormula, encode_diagonalWord, guardWord, List.append_assoc]

@[simp] theorem encode_falsum (n : Nat) :
    encodeFormula (Guarded.translate (.falsum : Guarded.Guarded n)) = (Operator.falsum).target := rfl

@[simp] theorem encode_neg (p : Guarded.Guarded n) :
    encodeFormula (Guarded.translate (.neg p)) = (Operator.neg).target ++ encodeFormula (Guarded.translate p) := rfl

@[simp] theorem encode_and (p q : Guarded.Guarded n) :
    encodeFormula (Guarded.translate (.and p q)) = (Operator.and).target ++
      encodeFormula (Guarded.translate p) ++ encodeFormula (Guarded.translate q) := rfl

@[simp] theorem encode_some (v : Var) (p : Guarded.Guarded n) :
    encodeFormula (Guarded.translate (.some v p)) = (Operator.some v).target ++ encodeFormula (Guarded.translate p) := by
  simp [Guarded.translate, encodeFormula, target, existsWord, List.append_assoc]

@[simp] theorem encode_diagonal (v : Var) (p : Guarded.Guarded n) :
    encodeFormula (Guarded.translate (.diagonal v p)) =
      (Operator.diagonal v).target ++ encodeFormula (Guarded.translate p) := by
  simp [Guarded.translate, encodeFormula, target, existsWord, encode_diagonalWord, List.append_assoc]

@[simp] theorem encode_move (v : Var) (d : Bool) (p : Guarded.Guarded n) :
    encodeFormula (Guarded.translate (.move v d p)) = (Operator.move v d).target ++
      encodeFormula (Guarded.translate p) := by
  cases d <;> simp [Guarded.translate, encodeFormula, target, existsWord, encode_guardWord, List.append_assoc]

@[simp] theorem encode_pair (p : Guarded.Guarded n) :
    encodeFormula (Guarded.translate (.pair p)) = (Operator.pair).target ++ encodeFormula (Guarded.translate p) := by
  simp [Guarded.translate, encodeFormula, target, existsWord, encode_guardWord, List.append_assoc]

end Operator

/-- A token has a fixed operator or a unary predicate field. Children are read
after the token in prefix order. -/
inductive Token (n : Nat) where
  | operator (op : Operator)
  | atom (index : Fin n) (v : Var)

namespace Token

def arity : Token n → Nat
  | .operator op => op.arity
  | .atom .. => 0

def source : Token n → Word
  | .operator op => op.source
  | .atom p v => encodeNat 1 ++ encodeNat p.val ++ encodeVar v

def target : Token n → Word
  | .operator op => op.target
  | .atom p v => encodeNat 3 ++ encodeNat (p.val + 1) ++ encodeVar v

theorem source_nonempty (token : Token n) : 0 < token.source.length := by
  cases token with
  | atom p v =>
    have : 3 ≤ (encodeNat 1).length := EncodingBounds.encodeNat_length_ge _
    simp only [source, List.length_append]
    omega
  | operator op => cases op <;> simp [source, Operator.source, EncodingBounds.encodeNat_length] <;> omega

theorem target_nonempty (token : Token n) : 0 < token.target.length := by
  cases token with
  | atom p v =>
    have tag : 0 < (encodeNat 3).length := by decide
    simp only [target, List.length_append]
    omega
  | operator op =>
    change 0 < op.target.length
    cases op with
    | some v | diagonal v => cases v <;> decide
    | move v d => cases v <;> cases d <;> decide
    | _ => decide

theorem target_length_le (token : Token n) : token.target.length ≤ 80 * token.source.length := by
  cases token with
  | operator op =>
    exact Nat.le_trans (Operator.target_length_le op) (Nat.le_mul_of_pos_right _ (source_nonempty (.operator op)))
  | atom p v =>
    have grow := EncodedSuccessor.encodeNat_succ_length_le p.val
    have fromTag : (encodeNat 1).length = 3 := by decide
    have toTag : (encodeNat 3).length = 5 := by decide
    have fixed : (encodeVar v).length = 1 := by cases v <;> rfl
    simp only [source, target, List.length_append, fromTag, toTag, fixed]
    omega

private inductive Dispatch where
  | first | second (good : Bool) | third (good : Bool) | back (answer : Bool) | done (answer : Bool)
  deriving DecidableEq

private def dispatch : Program Dispatch where
  start := .first
  command
    | .first, s => .step (.second (s == .one)) s .right
    | .second good, s => .step (.third (good && (s == .zero))) s .right
    | .third good, s => .step (.back (good && (s == .one))) s .left
    | .back answer, s => .step (.done answer) s .left
    | .done answer, _ => .halt answer

private def dispatchStates : List Dispatch :=
  [.first, .second false, .second true, .third false, .third true,
    .back false, .back true, .done false, .done true]

private theorem mem_dispatch (q : Dispatch) : q ∈ dispatchStates := by
  cases q with
  | first => decide
  | second b | third b | back b | done b => cases b <;> decide

private def dispatchControl : dispatch.Control where
  states := dispatchStates
  start_mem := mem_dispatch _
  closed := fun {_ _ q' _ _} _ _ => mem_dispatch q'

private def dispatchMachine : Machine := dispatchControl.compile

private theorem dispatch_run (a b c : Bool) (tail : Word) :
    dispatchMachine.run 5 (a :: b :: c :: tail) =
      some ((a && !b && c), Tape.input (a :: b :: c :: tail)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem dispatch_operator (op : Operator) :
    dispatchMachine.run 5 op.source = some (false, Tape.input op.source) := by
  cases op with
  | some v | diagonal v => cases v <;> rfl
  | move v d => cases v <;> cases d <;> rfl
  | _ => rfl

/-- Choose the arithmetic route for the atom tag `101`, with the input still
in place, and route all other tokens through the finite operator table. -/
def machine : Machine := (dispatchMachine.seqWhen sourceAtomMachine id).seqWhen Operator.machine (!·)

def time (size : Nat) : Nat := 5 + max Operator.time (9 * size + 60)

theorem time_le_linear {size : Nat} (positive : 0 < size) : time size ≤ (Operator.time + 74) * size := by
  have fixed : Operator.time ≤ Operator.time * size := Nat.le_mul_of_pos_right _ positive
  unfold time
  rw [Nat.add_mul]
  have each : max Operator.time (9 * size + 60) ≤ Operator.time * size + 74 * size - 5 :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  omega

/-- One machine translates every isolated token in the source encoding. -/
theorem machine_run (token : Token n) :
    ∃ out, machine.run (time token.source.length) token.source = some (true, out) ∧
      out.SameContents (Tape.input token.target) := by
  cases token with
  | operator op =>
    obtain ⟨out, run, same⟩ := Operator.machine_run op []
    simp only [List.append_nil] at run same
    have first := dispatchMachine.seqWhen_stop sourceAtomMachine id (dispatch_operator op) rfl
    have complete := (dispatchMachine.seqWhen sourceAtomMachine id).seqWhen_continue Operator.machine (!·)
      first rfl run
    exact ⟨out, machine.run_mono (Nat.add_le_add_left (Nat.le_max_left ..) 5) complete, same⟩
  | atom p v =>
    obtain ⟨out, run, same⟩ := sourceAtomMachine_run p v
    rw [translated_atom_encoding] at same
    have sourceEq : (Token.atom p v).source = true :: false :: true :: (encodeNat p.val ++ encodeVar v) := by
      have tag : encodeNat 1 = [true, false, true] := by decide
      simp [source, tag]
    have classify : dispatchMachine.run 5 (Token.atom p v).source =
        some (true, Tape.input (Token.atom p v).source) := by
      rw [sourceEq]
      exact dispatch_run true false true _
    have first := dispatchMachine.seqWhen_continue sourceAtomMachine id classify rfl run
    have complete := (dispatchMachine.seqWhen sourceAtomMachine id).seqWhen_stop Operator.machine (!·) first rfl
    exact ⟨out, machine.run_mono (Nat.add_le_add_left (Nat.le_max_right ..) 5) complete, same⟩

/-- In a larger tape, a token can be translated using blank gaps whose size is
linear in its length. Both lists beyond the gaps remain present verbatim. -/
theorem machine_run_framed (token : Token n) (leftFrame rightFrame : List Symbol) :
    let fuel := time token.source.length
    ∃ (leftGap rightGap : Nat) (out : Tape), 0 < leftGap ∧ 0 < rightGap ∧
      machine.runFrom fuel machine.start ((Tape.input token.source).withFrame (fuel + 1) (fuel + 1) leftFrame rightFrame) =
        some (true, out.withFrame leftGap rightGap leftFrame rightFrame) ∧
      (out.withFrame leftGap rightGap leftFrame rightFrame).output = token.target := by
  dsimp only
  obtain ⟨out, execution, output⟩ := machine_run token
  obtain ⟨leftGap, rightGap, leftBound, rightBound, run⟩ := machine.run_framed execution
    (time token.source.length + 1) (time token.source.length + 1) leftFrame rightFrame (by omega) (by omega)
  have remains : 0 < rightGap := by omega
  exact ⟨leftGap, rightGap, out, by omega, remains, run,
    (out.output_withFrame leftGap rightGap leftFrame rightFrame remains).trans
      (output.output_eq.trans (Tape.input_output _))⟩

def workMachine : AlphabetMachine 7 := machine.withAlphabet 5

/-- Invoke the verified token translator on the same logical tape used for
header and numeral scanning, with space reserved before each work frame. -/
theorem workMachine_run (token : Token n) (left right : List (Cell 7)) :
    let fuel := time token.source.length
    ∃ (leftGap rightGap : Nat) (out : Tape), 0 < leftGap ∧ 0 < rightGap ∧ out.output = token.target ∧
      workMachine.runFrom fuel workMachine.start
        ((AlphabetTape.binaryInput 5 token.source).withFrame (fuel + 1) (fuel + 1) left right) =
        some (true, (AlphabetTape.fromTape 5 out).withFrame leftGap rightGap left right) := by
  dsimp only
  obtain ⟨out, ran, written⟩ := machine_run token
  obtain ⟨leftGap, rightGap, leftRoom, rightRoom, run⟩ := machine.withAlphabet_run_framed 5 ran
    (time token.source.length + 1) (time token.source.length + 1) left right (by omega) (by omega)
  rw [AlphabetTape.fromTape_input] at run
  exact ⟨leftGap, rightGap, out, by omega, by omega, written.output_eq.trans (Tape.input_output _), run⟩

end Token

end FO2PO.Decoding.GuardedWord
