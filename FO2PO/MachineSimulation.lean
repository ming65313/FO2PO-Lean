import FO2PO.Statements

/-! Sequential runs of the deterministic single-tape machines used in
the complexity statements. -/
namespace FO2PO.Statements

namespace Tape

@[simp] theorem stay_head (t : Tape) : t.move t.head .stay = t := by cases t; rfl

def size (t : Tape) : Nat := t.left.length + 1 + t.right.length

theorem size_move_le (t : Tape) (symbol : Symbol) (direction : Direction) :
    (t.move symbol direction).size ≤ t.size + 1 := by
  cases t with
  | mk left head right =>
    cases direction
    · cases left <;> simp [move, readSide, size] <;> omega
    · cases right <;> simp [move, readSide, size] <;> omega
    · simp [move, size]

theorem input_size_le (w : Word) : (input w).size ≤ w.length + 1 := by
  cases w <;> simp [input, readSide, size] <;> omega

private theorem readBits_length_le (xs : List Symbol) : (readBits xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons s rest ih => cases s <;> simp [readBits, ih]

theorem output_length_le (t : Tape) : t.output.length ≤ t.size := by
  exact Nat.le_trans (readBits_length_le (t.head :: t.right)) (by unfold size; simp; omega)

@[simp] theorem input_output (w : Word) : (input w).output = w := by
  have mapped (xs : Word) : readBits (xs.map Symbol.ofBit) = xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih => cases b <;> simp [Symbol.ofBit, readBits, ih]
  cases w with
  | nil => rfl
  | cons b w => exact mapped (b :: w)

/-- Tape contents agree when missing cells on either side are read as blanks. -/
def SameContents (s t : Tape) : Prop :=
  s.head = t.head ∧
  (∀ i, s.left.getD i .blank = t.left.getD i .blank) ∧
  (∀ i, s.right.getD i .blank = t.right.getD i .blank)

theorem SameContents.refl (t : Tape) : t.SameContents t := ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem SameContents.symm {s t : Tape} (h : s.SameContents t) : t.SameContents s :=
  ⟨h.1.symm, fun i => (h.2.1 i).symm, fun i => (h.2.2 i).symm⟩

theorem SameContents.trans {s t u : Tape} (h : s.SameContents t) (h' : t.SameContents u) :
    s.SameContents u := ⟨h.1.trans h'.1, fun i => (h.2.1 i).trans (h'.2.1 i),
      fun i => (h.2.2 i).trans (h'.2.2 i)⟩

private theorem getD_cons_agrees {as bs : List Symbol} (s : Symbol)
    (h : ∀ i, as.getD i .blank = bs.getD i .blank) :
    ∀ i, (s :: as).getD i .blank = (s :: bs).getD i .blank
  | 0 => rfl
  | i + 1 => by simpa only [List.getD_cons_succ] using h i

private theorem readSide_agrees {as bs : List Symbol}
    (h : ∀ i, as.getD i .blank = bs.getD i .blank) :
    (readSide as).1 = (readSide bs).1 ∧
      ∀ i, (readSide as).2.getD i .blank = (readSide bs).2.getD i .blank := by
  constructor
  · cases as <;> cases bs <;> first | rfl | simpa [readSide] using h 0
  · intro i
    cases as <;> cases bs <;> first | rfl | simpa [readSide] using h (i + 1)

theorem SameContents.move {s t : Tape} (h : s.SameContents t) (a : Symbol) (dir : Direction) :
    (s.move a dir).SameContents (t.move a dir) := by
  cases dir
  · have left := readSide_agrees h.2.1
    exact ⟨left.1, left.2, getD_cons_agrees a h.2.2⟩
  · have right := readSide_agrees h.2.2
    exact ⟨right.1, getD_cons_agrees a h.2.1, right.2⟩
  · exact ⟨rfl, h.2⟩

private theorem readBits_agrees {as bs : List Symbol}
    (h : ∀ i, as.getD i .blank = bs.getD i .blank) : readBits as = readBits bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have blank : b = .blank := (readSide_agrees h).1.symm
      subst b
      rfl
  | cons a as ih =>
    have agree := readSide_agrees h
    cases bs with
    | nil =>
      have blank : a = .blank := agree.1
      subst a
      rfl
    | cons b bs =>
      have head : a = b := agree.1
      subst b
      have rest : readBits as = readBits bs := ih agree.2
      cases a <;> simp [readBits, rest]

theorem SameContents.output_eq {s t : Tape} (h : s.SameContents t) : s.output = t.output := by
  unfold output
  rw [h.1]
  exact readBits_agrees (getD_cons_agrees t.head h.2.2)

theorem SameContents.input_left {t : Tape} {w : Word} (h : t.SameContents (input w)) :
    t.left = List.replicate t.left.length .blank := by
  have blank : ∀ i, t.left.getD i .blank = .blank := by
    intro i
    have empty : (input w).left = [] := by cases w <;> rfl
    simpa only [empty, List.getD_nil] using h.2.1 i
  generalize t.left = xs at blank ⊢
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have head : a = .blank := blank 0
    have tail := ih (fun i => blank (i + 1))
    rw [head]
    exact congrArg (List.cons .blank) tail

private theorem bits_append_blanks (w : Word) (xs : List Symbol)
    (agrees : ∀ i, xs.getD i .blank = (w.map Symbol.ofBit).getD i .blank) :
    ∃ pad, xs = w.map Symbol.ofBit ++ List.replicate pad .blank := by
  induction w generalizing xs with
  | nil =>
    have same : (⟨xs, .blank, []⟩ : Tape).SameContents (input []) := ⟨rfl, agrees, fun _ => rfl⟩
    exact ⟨xs.length, same.input_left⟩
  | cons b rest ih =>
    cases xs with
    | nil =>
      have head := agrees 0
      cases b <;> contradiction
    | cons a tail =>
      have head : a = Symbol.ofBit b := agrees 0
      obtain ⟨pad, shape⟩ := ih tail (fun i => agrees (i + 1))
      exact ⟨pad, by simp only [head, shape, List.map_cons, List.cons_append]⟩

/-- At the start of a nonempty binary word, an equivalent tape may explicitly
store a finite number of otherwise implicit blanks after the word. -/
theorem SameContents.input_cells {t : Tape} {w : Word} (h : t.SameContents (input w))
    (nonempty : 0 < w.length) : ∃ pad, t.head :: t.right = w.map Symbol.ofBit ++ List.replicate pad .blank := by
  cases w with
  | nil => simp at nonempty
  | cons b rest =>
    have head : t.head = Symbol.ofBit b := h.1
    exact bits_append_blanks (b :: rest) (t.head :: t.right) (by
      rw [head]
      exact getD_cons_agrees (Symbol.ofBit b) h.2.2)

private theorem getD_pad (xs : List Symbol) (extra : Nat) (i : Nat) :
    (xs ++ List.replicate extra Symbol.blank).getD i .blank = xs.getD i .blank := by
  induction xs generalizing i with
  | nil =>
    simp only [List.nil_append, List.getD, List.getElem?_nil, Option.getD_none, List.getElem?_replicate]
    split <;> rfl
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa only [List.cons_append, List.getD_cons_succ] using ih i

theorem sameContents_pad (t : Tape) (left right : Nat) :
    SameContents ⟨t.left ++ List.replicate left .blank, t.head, t.right ++ List.replicate right .blank⟩ t :=
  ⟨rfl, getD_pad t.left left, getD_pad t.right right⟩

end Tape

namespace Machine

theorem runFrom_add (M : Machine) {fuel : Nat} {q : Fin M.states} {t out : Tape} {a : Bool}
    (h : M.runFrom fuel q t = some (a, out)) (extra : Nat) :
    M.runFrom (fuel + extra) q t = some (a, out) := by
  induction fuel generalizing q t with
  | zero => simp [runFrom] at h
  | succ fuel ih =>
    rw [Nat.succ_add, runFrom]
    simp only [runFrom] at h
    cases step : M.transition q t.head with
    | halt answer => simpa only [step] using h
    | step q' write direction =>
      exact ih (by simpa only [step] using h)

theorem run_mono (M : Machine) {w : Word} {small large : Nat} {out : Tape} {a : Bool}
    (fuel : small ≤ large) (h : M.run small w = some (a, out)) : M.run large w = some (a, out) := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le fuel
  exact M.runFrom_add h extra

theorem runFrom_sameContents (M : Machine) {fuel : Nat} {q : Fin M.states} {s t out : Tape} {a : Bool}
    (same : s.SameContents t) (run : M.runFrom fuel q s = some (a, out)) :
    ∃ result, M.runFrom fuel q t = some (a, result) ∧ out.SameContents result := by
  induction fuel generalizing q s t with
  | zero => simp [runFrom] at run
  | succ k ih =>
    rw [runFrom] at run ⊢
    rw [← same.1]
    cases step : M.transition q s.head with
    | halt answer =>
      simp only [step, Option.some.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨t, rfl, same⟩
    | step next write dir => exact ih (same.move write dir) (by simpa only [step] using run)

theorem output_length_le (M : Machine) {fuel : Nat} {w : Word} {a : Bool} {out : Tape}
    (h : M.run fuel w = some (a, out)) : out.output.length ≤ w.length + fuel + 1 := by
  have sizeBound {f : Nat} {q : Fin M.states} {t : Tape} (run : M.runFrom f q t = some (a, out)) :
      out.size ≤ t.size + f := by
    induction f generalizing q t with
    | zero => simp [runFrom] at run
    | succ f ih =>
      simp only [runFrom] at run
      cases step : M.transition q t.head with
      | halt answer =>
        rw [step] at run
        cases run
        omega
      | step q' write direction =>
        rw [step] at run
        have bound := ih run
        have sz := t.size_move_le write direction
        omega
  have size := sizeBound h
  have input := Tape.input_size_le w
  have output := out.output_length_le
  omega

/-- Start the second machine with the current tape if the first result passes the test. -/
def seqWhen (M N : Machine) (go : Bool → Bool) : Machine where
  states := M.states + N.states
  start := M.start.castAdd N.states
  transition := Fin.addCases
    (fun q symbol => match M.transition q symbol with
      | .halt answer => if go answer then .step (N.start.natAdd M.states) symbol .stay else .halt answer
      | .step q' write direction => .step (q'.castAdd N.states) write direction)
    (fun q symbol => match N.transition q symbol with
      | .halt a => .halt a
      | .step q' write direction => .step (q'.natAdd M.states) write direction)

private theorem seqWhen_runFrom_right (M N : Machine) (go : Bool → Bool)
    (fuel : Nat) (q : Fin N.states) (t : Tape) :
    (M.seqWhen N go).runFrom fuel (q.natAdd M.states) t = N.runFrom fuel q t := by
  induction fuel generalizing q t with
  | zero => rfl
  | succ fuel ih =>
    simp only [runFrom, seqWhen, Fin.addCases_right]
    cases step : N.transition q t.head
    · rfl
    · exact ih _ _

theorem seqWhen_continue (M N : Machine) (go : Bool → Bool) {q : Fin M.states} {t middle out : Tape}
    {before after : Nat} {a b : Bool}
    (first : M.runFrom before q t = some (a, middle))
    (check : go a = true)
    (second : N.runFrom after N.start middle = some (b, out)) :
    (M.seqWhen N go).runFrom (before + after) (q.castAdd N.states) t = some (b, out) := by
  induction before generalizing q t with
  | zero => simp [runFrom] at first
  | succ fuel ih =>
    rw [Nat.succ_add]
    refine (Machine.runFrom.eq_2 (M.seqWhen N go) (q.castAdd N.states) t (fuel + after)).trans ?_
    simp only [seqWhen, Fin.addCases_left]
    simp only [runFrom] at first
    cases step : M.transition q t.head with
    | halt answer =>
      have result := Option.some.inj (show some (answer, t) = some (a, middle) by simpa only [step] using first)
      have tape : t = middle := congrArg Prod.snd result
      have decision : answer = a := congrArg Prod.fst result
      subst middle
      subst answer
      simp only [check, ite_true, Tape.stay_head]
      change (M.seqWhen N go).runFrom (fuel + after) (N.start.natAdd M.states) t = _
      rw [seqWhen_runFrom_right, Nat.add_comm fuel after]
      exact N.runFrom_add second fuel
    | step next write direction =>
      exact ih (by simpa only [step] using first)

theorem seqWhen_stop (M N : Machine) (go : Bool → Bool) {q : Fin M.states} {t out : Tape}
    {fuel : Nat} {a : Bool} (first : M.runFrom fuel q t = some (a, out)) (check : go a = false) :
    (M.seqWhen N go).runFrom fuel (q.castAdd N.states) t = some (a, out) := by
  induction fuel generalizing q t with
  | zero => simp [runFrom] at first
  | succ fuel ih =>
    refine (Machine.runFrom.eq_2 (M.seqWhen N go) (q.castAdd N.states) t fuel).trans ?_
    simp only [seqWhen, Fin.addCases_left]
    simp only [runFrom] at first
    cases step : M.transition q t.head with
    | halt answer =>
      have result : some (answer, t) = some (a, out) := by simpa only [step] using first
      have decision : answer = a := congrArg Prod.fst (Option.some.inj result)
      subst answer
      simpa only [check, Bool.false_eq_true, ite_false] using result
    | step next write direction => exact ih (by simpa only [step] using first)

/-- Pass the entire tape to the second machine when the first machine halts. -/
def seq (M N : Machine) : Machine := M.seqWhen N fun _ => true

theorem seq_runFrom (M N : Machine) {q : Fin M.states} {t middle out : Tape}
    {before after : Nat} {a b : Bool}
    (first : M.runFrom before q t = some (a, middle))
    (second : N.runFrom after N.start middle = some (b, out)) :
    (M.seq N).runFrom (before + after) (q.castAdd N.states) t = some (b, out) :=
  M.seqWhen_continue N (fun _ => true) first rfl second

theorem seq_run (M N : Machine) {w : Word} {middle out : Tape} {before after : Nat} {a b : Bool}
    (first : M.run before w = some (a, middle))
    (second : N.run after middle.output = some (b, out))
    (ready : middle = Tape.input middle.output) :
    (M.seq N).run (before + after) w = some (b, out) := by
  apply seq_runFrom M N first
  rw [ready]
  exact second

theorem seq_run_on_word (M N : Machine) {w v : Word} {middle out : Tape} {before after : Nat} {a b : Bool}
    (first : M.run before w = some (a, middle)) (ready : middle.SameContents (Tape.input v))
    (second : N.run after v = some (b, out)) :
    ∃ result, (M.seq N).run (before + after) w = some (b, result) ∧ result.SameContents out := by
  obtain ⟨result, secondRun, same⟩ := N.runFrom_sameContents ready.symm second
  exact ⟨result, M.seq_runFrom N first secondRun, same.symm⟩

/-- Write one bit just before the input and leave the head on the new first cell. -/
def prependBit (bit : Bool) : Machine where
  states := 3
  start := 0
  transition q s :=
    if q.val = 0 then .step 1 s .left
    else if q.val = 1 then .step 2 (Symbol.ofBit bit) .stay
    else .halt true

theorem prependBit_run (bit : Bool) (w : Word) :
    ∃ out, (prependBit bit).run 3 w = some (true, out) ∧ out.SameContents (Tape.input (bit :: w)) := by
  cases w with
  | nil => exact ⟨⟨[], Symbol.ofBit bit, [.blank]⟩, rfl, Tape.sameContents_pad (Tape.input [bit]) 0 1⟩
  | cons first rest => exact ⟨Tape.input (bit :: first :: rest), rfl, Tape.SameContents.refl _⟩

/-- Prepend a fixed word by writing its bits from right to left. -/
def prependWord : Word → Machine
  | [] => ⟨1, 0, fun _ _ => .halt true⟩
  | bit :: rest => (prependWord rest).seq (prependBit bit)

theorem prependWord_run (fixed w : Word) :
    ∃ out, (prependWord fixed).run (fixed.length * 3 + 1) w = some (true, out) ∧
      out.SameContents (Tape.input (fixed ++ w)) := by
  induction fixed with
  | nil => exact ⟨Tape.input w, rfl, Tape.SameContents.refl _⟩
  | cons bit fixed ih =>
    obtain ⟨middle, first, ready⟩ := ih
    obtain ⟨out, second, endWord⟩ := prependBit_run bit (fixed ++ w)
    obtain ⟨result, run, same⟩ := (prependWord fixed).seq_run_on_word (prependBit bit) first ready second
    have time : fixed.length * 3 + 1 + 3 = (bit :: fixed).length * 3 + 1 := by simp [Nat.add_mul]
    exact ⟨result, time ▸ run, same.trans endWord⟩

end Machine

theorem DTime.mono {limit bound : Nat → Nat} {L : Language}
    (h : DTime limit L) (fuel : ∀ n, limit n ≤ bound n) : DTime bound L := by
  obtain ⟨M, correct⟩ := h
  refine ⟨M, fun w => ?_⟩
  obtain ⟨a, out, halted, iff⟩ := correct w
  exact ⟨a, out, M.run_mono (fuel _) halted, iff⟩

/-- First run a word-producing stage, then the decider for its output.
The tape can include explicit blank cells around the output word. -/
theorem DTime.preimage {time produce bound : Nat → Nat} {A B : Language}
    (decides : DTime time B) (translator : Machine)
    (translate : ∀ w, ∃ a result,
      translator.run (produce w.length) w = some (a, result) ∧
      result.SameContents (Tape.input result.output) ∧ (A w ↔ B result.output))
    (budget : ∀ n k, k ≤ n + produce n + 1 → produce n + time k ≤ bound n) :
    DTime bound A := by
  obtain ⟨check, correct⟩ := decides
  refine ⟨translator.seq check, fun w => ?_⟩
  obtain ⟨a, result, translated, ready, language⟩ := translate w
  obtain ⟨b, finished, halted, accepts⟩ := correct result.output
  obtain ⟨actual, composed, _⟩ := translator.seq_run_on_word check translated ready halted
  have fuel := budget w.length result.output.length (translator.output_length_le translated)
  exact ⟨b, actual, (translator.seq check).run_mono fuel composed, accepts.trans language.symm⟩

theorem EXPTIME.twoEXPTIME {L : Language} (h : EXPTIME L) : TwoEXPTIME L := by
  obtain ⟨degree, h⟩ := h
  exact ⟨degree, h.mono (fun _ => Nat.le_of_lt (Nat.lt_two_pow_self ..))⟩

end FO2PO.Statements
