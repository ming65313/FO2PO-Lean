import FO2PO.MachineProgram

/-! Compile a finite set of binary prefix replacements to a single-tape machine.
The machine erases the recognized prefix, writes its replacement from right
to left and leaves the remaining input immediately after the replacement. -/
namespace FO2PO.Statements

inductive PrefixRewrite where
  | reject
  | replace (word : Word)
  | read (zero one : PrefixRewrite)
  deriving DecidableEq

namespace PrefixRewrite

def apply : PrefixRewrite → Word → Option Word
  | .reject, _ => none
  | .replace replacement, rest => some (replacement ++ rest)
  | .read _ _, [] => none
  | .read zero _, false :: rest => zero.apply rest
  | .read _ one, true :: rest => one.apply rest

/-- The maximum number of transitions before the final halt instruction. -/
def steps : PrefixRewrite → Nat
  | .reject => 0
  | .replace replacement => replacement.length + 2
  | .read zero one => max zero.steps one.steps + 1

private inductive Phase where
  | consume (rule : PrefixRewrite)
  | write (pending : Word)
  | done
  deriving DecidableEq

private def program (R : PrefixRewrite) : Program Phase where
  start := .consume R
  command
    | .consume .reject, _ => .halt false
    | .consume (.replace w), a => .step (.write w.reverse) a .left
    | .consume (.read z _), .zero => .step (.consume z) .blank .right
    | .consume (.read _ o), .one => .step (.consume o) .blank .right
    | .consume (.read _ _), .blank => .halt false
    | .write (b :: w), _ => .step (.write w) (Symbol.ofBit b) .left
    | .write [], _ => .step .done .blank .right
    | .done, _ => .halt true

private def writing : Word → List Phase
  | [] => [.write [], .done]
  | b :: bs => .write (b :: bs) :: writing bs

private def states : PrefixRewrite → List Phase
  | .reject => [.consume .reject]
  | .replace w => .consume (.replace w) :: writing w.reverse
  | .read z o => .consume (.read z o) :: (states z ++ states o)

private theorem consume_mem (R : PrefixRewrite) : .consume R ∈ states R := by cases R <;> simp [states]

private theorem writing_closed {R : PrefixRewrite} {w : Word} {q r : Phase} {a b : Symbol} {d : Direction}
    (listed : q ∈ writing w) (edge : (program R).command q a = .step r b d) : r ∈ writing w := by
  induction w with
  | nil =>
    simp only [writing, List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
    rcases listed with rfl | rfl <;> simp [program] at edge
    exact Or.inr edge.1.symm
  | cons x xs ih =>
    rcases List.mem_cons.mp listed with rfl | rest
    · simp [program] at edge
      rw [← edge.1]
      exact List.mem_cons_of_mem _ (by cases xs <;> simp [writing])
    · exact List.mem_cons_of_mem _ (ih rest)

private theorem states_closed {R S : PrefixRewrite} {q r : Phase} {a b : Symbol} {d : Direction}
    (listed : q ∈ states S) (edge : (program R).command q a = .step r b d) : r ∈ states S := by
  induction S with
  | reject =>
    have same : q = .consume .reject := by simpa [states] using listed
    subst q
    simp [program] at edge
  | replace w =>
    rcases List.mem_cons.mp listed with rfl | rest
    · simp [program] at edge
      rw [← edge.1]
      exact List.mem_cons_of_mem _ (by cases w.reverse <;> simp [writing])
    · exact List.mem_cons_of_mem _ (writing_closed rest edge)
  | read z o iz io =>
    rcases List.mem_cons.mp listed with rfl | rest
    · cases a <;> simp [program] at edge
      · rw [← edge.1]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (consume_mem z))
      · rw [← edge.1]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (consume_mem o))
    · rcases List.mem_append.mp rest with hz | ho
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (iz hz))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (io ho))

private def control (R : PrefixRewrite) : (program R).Control where
  states := states R
  start_mem := consume_mem R
  closed := states_closed

def machine (R : PrefixRewrite) : Machine := (control R).compile

private theorem writeBack (R : PrefixRewrite) (pending : Word) (right : List Symbol) :
    (program R).Steps pending.length (.write pending) (Tape.pointLeft [] right)
      (.write []) (Tape.pointLeft [] (pending.reverse.map Symbol.ofBit ++ right)) := by
  induction pending generalizing right with
  | nil => exact .refl _ _
  | cons b bs ih =>
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using
      Program.Steps.step (P := program R) (t := Tape.pointLeft [] right)
        (show (program R).command (.write (b :: bs)) .blank = .step (.write bs) (Symbol.ofBit b) .left from rfl)
        (ih (Symbol.ofBit b :: right))

private theorem replaceSteps (R : PrefixRewrite) (put rest : Word) :
    (program R).Steps (put.length + 2) (.consume (.replace put)) (Tape.input rest)
      .done (Tape.input (put ++ rest)) := by
  let bits := fun (w : Word) => w.map Symbol.ofBit
  have begin : (program R).Steps 1 (.consume (.replace put)) (Tape.input rest)
      (.write put.reverse) (Tape.pointLeft [] (bits rest ++ [.blank])) := by
    have step := Program.Steps.one (P := program R) (t := Tape.input rest)
      (show (program R).command (.consume (.replace put)) (Tape.input rest).head =
        .step (.write put.reverse) (Tape.input rest).head .left from rfl)
    cases rest with
    | nil => exact step
    | cons b bs =>
      have same : (Tape.input (b :: bs)).move (Tape.input (b :: bs)).head .left |>.SameContents
          (Tape.pointLeft [] (bits (b :: bs) ++ [.blank])) := by
        exact (Tape.sameContents_pad (Tape.pointLeft [] (bits (b :: bs))) 0 1).symm
      simpa only [Nat.add_zero] using step.trans (.represent same)
  have writingStep : (program R).Steps put.length (.write put.reverse)
      (Tape.pointLeft [] (bits rest ++ [.blank])) (.write [])
      (Tape.pointLeft [] (bits (put ++ rest) ++ [.blank])) := by
    simpa [bits, List.map_append, List.append_assoc] using writeBack R put.reverse (bits rest ++ [.blank])
  have finish : (program R).Steps 1 (.write []) (Tape.pointLeft [] (bits (put ++ rest) ++ [.blank]))
      .done (Tape.pointRight [.blank] (bits (put ++ rest) ++ [.blank])) := .one (a := .blank) (d := .right) rfl
  have ready : (program R).Steps 0 .done (Tape.pointRight [.blank] (bits (put ++ rest) ++ [.blank]))
      .done (Tape.input (put ++ rest)) := .represent (Tape.pointRight_blanks (put ++ rest) 1 1)
  have count : 1 + (put.length + (1 + 0)) = put.length + 2 := by omega
  exact count ▸ begin.trans (writingStep.trans (finish.trans ready))

private def agrees (tape : Tape) : Option Word → Prop
  | none => True
  | some w => tape.SameContents (Tape.input w)

private theorem trace (R S : PrefixRewrite) (w : Word) :
    ∃ k q t, k ≤ S.steps ∧ (program R).Steps k (.consume S) (Tape.input w) q t ∧
      (program R).command q t.head = .halt (S.apply w).isSome ∧ agrees t (S.apply w) := by
  induction S generalizing w with
  | reject => exact ⟨0, .consume .reject, Tape.input w, Nat.le_refl _, .refl _ _, rfl, trivial⟩
  | replace replacement =>
    exact ⟨_, .done, Tape.input (replacement ++ w), Nat.le_refl _, replaceSteps R replacement w, rfl, .refl _⟩
  | read z o iz io =>
    cases w with
    | nil => exact ⟨0, .consume (.read z o), Tape.input [], Nat.zero_le _, .refl _ _, rfl, trivial⟩
    | cons b bs =>
      let chosen := if b then o else z
      have child : ∃ k q t, k ≤ chosen.steps ∧ (program R).Steps k (.consume chosen) (Tape.input bs) q t ∧
          (program R).command q t.head = .halt (chosen.apply bs).isSome ∧ agrees t (chosen.apply bs) :=
        by cases b; exact iz bs; exact io bs
      obtain ⟨k, q, t, bound, run, halt, out⟩ := child
      have advance : (program R).Steps 1 (.consume (.read z o)) (Tape.input (b :: bs))
          (.consume chosen) (Tape.pointRight [.blank] (bs.map Symbol.ofBit)) := by
        apply Program.Steps.one (a := .blank) (d := .right)
        cases b <;> rfl
      have same : (program R).Steps 0 (.consume chosen) (Tape.pointRight [.blank] (bs.map Symbol.ofBit))
          (.consume chosen) (Tape.input bs) := .represent (by simpa using Tape.pointRight_blanks bs 1 0)
      have maxBound : chosen.steps ≤ max z.steps o.steps := by
        cases b
        · exact Nat.le_max_left ..
        · exact Nat.le_max_right ..
      have result : chosen.apply bs = (.read z o : PrefixRewrite).apply (b :: bs) := by cases b <;> rfl
      refine ⟨1 + (0 + k), q, t, ?_, advance.trans (same.trans run), ?_, ?_⟩
      · have limit := Nat.le_trans bound maxBound
        simp only [steps]
        omega
      · rwa [← result]
      · rwa [← result]

/-- Successful lookup rewrites the prefix and leaves a clean output word. Rejection halts
with a false result, so a caller can stop before attempting a following stage. -/
theorem machine_run (R : PrefixRewrite) (w : Word) :
    ∃ t, R.machine.run (R.steps + 1) w = some ((R.apply w).isSome, t) ∧
      ∀ out, R.apply w = some out → t.SameContents (Tape.input out) := by
  obtain ⟨k, q, t, bound, executed, halted, checked⟩ := trace R R w
  obtain ⟨out, run, contents⟩ := (control R).run_steps executed halted
  refine ⟨out, R.machine.run_mono (Nat.add_le_add_right bound 1) run, fun expected eq => ?_⟩
  rw [eq] at checked
  exact contents.symm.trans checked

/-- Select a replacement for an exact word and reject all other prefixes. -/
def forWord : Word → Word → PrefixRewrite
  | [], out => .replace out
  | false :: rest, out => .read (forWord rest out) .reject
  | true :: rest, out => .read .reject (forWord rest out)

@[simp] theorem forWord_apply (source out tail : Word) :
    (forWord source out).apply (source ++ tail) = some (out ++ tail) := by
  induction source with
  | nil => rfl
  | cons b rest ih => cases b <;> exact ih

private def merge : PrefixRewrite → PrefixRewrite → PrefixRewrite
  | .reject, right => right
  | .read z o, .read z' o' => .read (merge z z') (merge o o')
  | left, _ => left

/-- Build one trie for a table of prefix-free patterns. When patterns overlap,
the first matching branch retained by the trie determines the replacement. -/
def ofTable (rows : List (Word × Word)) : PrefixRewrite :=
  rows.foldr (fun (input, out) later => merge (forWord input out) later) .reject

/-- Look up a whole pattern in the trie without applying it to a suffix. -/
def exactMatch : PrefixRewrite → Word → Option Word
  | .replace out, [] => some out
  | .read z _, false :: rest => exactMatch z rest
  | .read _ o, true :: rest => exactMatch o rest
  | _, _ => none

theorem apply_exactMatch {R : PrefixRewrite} {input out : Word} (hasMatch : R.exactMatch input = some out)
    (tail : Word) : R.apply (input ++ tail) = some (out ++ tail) := by
  induction R generalizing input with
  | reject => cases input <;> simp [exactMatch] at hasMatch
  | replace replacement =>
    cases input with
    | nil =>
      have equal : replacement = out := by simpa [exactMatch] using hasMatch
      subst replacement
      rfl
    | cons b bs => simp [exactMatch] at hasMatch
  | read z o iz io =>
    cases input with
    | nil => simp [exactMatch] at hasMatch
    | cons b bs => cases b; exact iz hasMatch; exact io hasMatch

private theorem consumeFramed {R S : PrefixRewrite} {input out : Word}
    (hasMatch : S.exactMatch input = some out) (left right : List Symbol) :
    (program R).Steps input.length (.consume S) (Tape.pointRight left (input.map Symbol.ofBit ++ right))
      (.consume (.replace out)) (Tape.pointRight (List.replicate input.length .blank ++ left) right) := by
  induction S generalizing input left with
  | reject => cases input <;> simp [exactMatch] at hasMatch
  | replace w =>
    cases input with
    | nil =>
      have equal : w = out := by simpa [exactMatch] using hasMatch
      subst w
      exact .refl _ _
    | cons b bs => simp [exactMatch] at hasMatch
  | read z o iz io =>
    cases input with
    | nil => simp [exactMatch] at hasMatch
    | cons b bs =>
      change (program R).Steps (bs.length + 1) (.consume (.read z o))
        (Tape.pointRight left (Symbol.ofBit b :: (bs.map Symbol.ofBit ++ right)))
        (.consume (.replace out)) (Tape.pointRight (List.replicate (bs.length + 1) .blank ++ left) right)
      rw [List.replicate_succ', List.append_assoc]
      cases b
      · exact .step (write := .blank) (direction := .right) rfl (iz hasMatch (.blank :: left))
      · exact .step (write := .blank) (direction := .right) rfl (io hasMatch (.blank :: left))

private theorem writeFramed (R : PrefixRewrite) (pending : Word) (gap : Nat) (left right : List Symbol) :
    (program R).Steps pending.length (.write pending)
      (Tape.pointLeft (List.replicate (pending.length + gap + 1) .blank ++ left) right)
      (.write []) (Tape.pointLeft (List.replicate (gap + 1) .blank ++ left) (pending.reverse.map Symbol.ofBit ++ right)) := by
  induction pending generalizing right with
  | nil =>
    simpa using (Program.Steps.refl (P := program R) (.write [])
      (Tape.pointLeft (List.replicate (gap + 1) .blank ++ left) right))
  | cons b bs ih =>
    have count : (b :: bs).length + gap + 1 = (bs.length + gap + 1) + 1 := by simp <;> omega
    have trace := Program.Steps.step (P := program R)
      (t := Tape.pointLeft (.blank :: (List.replicate (bs.length + gap + 1) .blank ++ left)) right)
      (show (program R).command (.write (b :: bs)) .blank = .step (.write bs) (Symbol.ofBit b) .left from rfl)
      (ih (Symbol.ofBit b :: right))
    rw [count, List.replicate_succ, List.cons_append]
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using trace

/-- A successful replacement can also run inside a larger tape. The unread
right-hand cells and the left-hand contents beyond the blank gap are preserved. -/
theorem machine_run_framed {R : PrefixRewrite} {input replacement : Word} (gap : Nat)
    (left : List Symbol) (next : Symbol) (right : List Symbol)
    (hasMatch : R.exactMatch input = some replacement) (room : replacement.length < gap + input.length) :
    ∃ actual, R.machine.runFrom (input.length + replacement.length + 3) R.machine.start
      (Tape.pointRight (List.replicate gap .blank ++ left) (input.map Symbol.ofBit ++ next :: right)) =
      some (true, actual) ∧ actual.SameContents (Tape.pointRight
        (List.replicate (gap + input.length - replacement.length) .blank ++ left)
        (replacement.map Symbol.ofBit ++ next :: right)) := by
  let remains := gap + input.length - (replacement.length + 1)
  have gapSize : replacement.length + remains + 1 = gap + input.length := by dsimp [remains]; omega
  have unused : remains + 1 = gap + input.length - replacement.length := by dsimp [remains]; omega
  let blankCells := List.replicate (gap + input.length) Symbol.blank ++ left
  have consumed : (program R).Steps input.length (.consume R)
      (Tape.pointRight (List.replicate gap .blank ++ left) (input.map Symbol.ofBit ++ next :: right))
      (.consume (.replace replacement)) (Tape.pointRight blankCells (next :: right)) := by
    have grouped : List.replicate input.length .blank ++ (List.replicate gap .blank ++ left) = blankCells := by
      rw [← List.append_assoc, List.replicate_append_replicate, Nat.add_comm input.length gap]
    have raw := consumeFramed (R := R) hasMatch (List.replicate gap .blank ++ left) (next :: right)
    rwa [grouped] at raw
  have begin : (program R).Steps 1 (.consume (.replace replacement)) (Tape.pointRight blankCells (next :: right))
      (.write replacement.reverse) (Tape.pointLeft blankCells (next :: right)) := .one (a := next) (d := .left) rfl
  have writingStep : (program R).Steps replacement.length (.write replacement.reverse)
      (Tape.pointLeft blankCells (next :: right)) (.write [])
      (Tape.pointLeft (List.replicate (remains + 1) .blank ++ left) (replacement.map Symbol.ofBit ++ next :: right)) := by
    simpa [blankCells, List.length_reverse, List.reverse_reverse, gapSize] using
      writeFramed R replacement.reverse remains left (next :: right)
  have finish : (program R).Steps 1 (.write [])
      (Tape.pointLeft (List.replicate (remains + 1) .blank ++ left) (replacement.map Symbol.ofBit ++ next :: right))
      .done (Tape.pointRight (List.replicate (remains + 1) .blank ++ left) (replacement.map Symbol.ofBit ++ next :: right)) :=
    .one (a := .blank) (d := .right) rfl
  have executed := consumed.trans (begin.trans (writingStep.trans finish))
  obtain ⟨actual, run, result⟩ := (control R).runTape_steps executed (show (program R).command .done _ = .halt true from rfl)
  have count : input.length + (1 + (replacement.length + 1)) + 1 = input.length + replacement.length + 3 := by omega
  refine ⟨actual, count ▸ run, ?_⟩
  rw [unused] at result
  exact result.symm

end PrefixRewrite
end FO2PO.Statements
