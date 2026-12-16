import FO2PO.AlphabetMachine

/-! Execution traces and tape sweeps for finite-alphabet machine programs. -/
namespace FO2PO.Statements

namespace AlphabetTape

def pointRight (left right : List (Cell k)) : AlphabetTape k :=
  ⟨left, (readSide right).1, (readSide right).2⟩

def pointLeft (left right : List (Cell k)) : AlphabetTape k :=
  ⟨(readSide left).2, (readSide left).1, right⟩

/-- Number of cells in the represented interval, including the head cell. -/
def span (t : AlphabetTape k) : Nat := t.left.length + 1 + t.right.length

theorem span_le_move (t : AlphabetTape k) (a : Cell k) (d : Direction) :
    t.span ≤ (t.move a d).span := by
  obtain ⟨left, head, right⟩ := t
  cases d with
  | stay => exact Nat.le_refl _
  | left => cases left <;> simp [span, move, readSide] <;> omega
  | right => cases right <;> simp [span, move, readSide] <;> omega

end AlphabetTape

namespace AlphabetMachine

inductive Steps (M : AlphabetMachine k) : Nat → Fin M.states → AlphabetTape k → Fin M.states → AlphabetTape k → Prop where
  | refl (q t) : Steps M 0 q t q t
  | step {j q t q' r u write direction} (command : M.transition q t.head = .step q' write direction)
      (rest : Steps M j q' (t.move write direction) r u) : Steps M (j + 1) q t r u

theorem Steps.one {M : AlphabetMachine k} {q q' : Fin M.states} {t : AlphabetTape k} {a : Cell k} {d : Direction}
    (command : M.transition q t.head = .step q' a d) : M.Steps 1 q t q' (t.move a d) :=
  .step command (.refl _ _)

theorem Steps.trans {M : AlphabetMachine k} {m n : Nat} {q r s : Fin M.states} {t u v : AlphabetTape k}
    (first : M.Steps m q t r u) (second : M.Steps n r u s v) : M.Steps (m + n) q t s v := by
  induction first with
  | refl => simpa using second
  | @step j q t q' r u write direction command rest ih =>
    rw [Nat.succ_add]
    exact .step command (ih second)

theorem runFrom_add (M : AlphabetMachine k) {fuel : Nat} {q : Fin M.states} {t out : AlphabetTape k} {answer : Bool}
    (run : M.runFrom fuel q t = some (answer, out)) (more : Nat) :
    M.runFrom (fuel + more) q t = some (answer, out) := by
  induction fuel generalizing q t with
  | zero => simp [runFrom] at run
  | succ f ih =>
    simp only [runFrom] at run
    rw [Nat.succ_add, runFrom.eq_2]
    cases e : M.transition q t.head
    · simpa only [e] using run
    · exact ih (by simpa only [e] using run)

theorem runFrom_le (M : AlphabetMachine k) {fuel larger : Nat} {q : Fin M.states}
    {t out : AlphabetTape k} {answer : Bool} (ran : M.runFrom fuel q t = some (answer, out))
    (bound : fuel ≤ larger) : M.runFrom larger q t = some (answer, out) := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le bound
  exact M.runFrom_add ran extra

private theorem move_right_padding (t : AlphabetTape k) (a : Cell k) (d : Direction) (r : Nat) :
    ∃ rest, (t.pad 0 r).move a d = (t.move a d).pad 0 rest := by
  cases t with
  | mk left head right =>
    cases d with
    | stay => exact ⟨r, by simp [AlphabetTape.pad, AlphabetTape.move]⟩
    | left =>
      cases left <;> exact ⟨r, by simp [AlphabetTape.pad, AlphabetTape.move, AlphabetTape.readSide]⟩
    | right =>
      cases right with
      | cons b tail => exact ⟨r, by simp [AlphabetTape.pad, AlphabetTape.move, AlphabetTape.readSide]⟩
      | nil =>
        cases r with
        | zero => exact ⟨0, by simp [AlphabetTape.pad, AlphabetTape.move, AlphabetTape.readSide]⟩
        | succ r => exact ⟨r, by simp [AlphabetTape.pad, AlphabetTape.move, AlphabetTape.readSide, List.replicate_succ]⟩

/-- Explicit blank padding at the right edge has no effect on the steps
or the head position. The unpadded run may omit untouched trailing blanks. -/
theorem runFrom_unpad_right (M : AlphabetMachine k) {fuel : Nat} {q : Fin M.states} {t out : AlphabetTape k}
    {answer : Bool} (r : Nat) (ran : M.runFrom fuel q (t.pad 0 r) = some (answer, out)) :
    ∃ raw rest, M.runFrom fuel q t = some (answer, raw) ∧ out = raw.pad 0 rest := by
  induction fuel generalizing q t r with
  | zero => simp [runFrom] at ran
  | succ fuel ih =>
    rw [runFrom.eq_2] at ran ⊢
    change (match M.transition q t.head with
      | .halt b => some (b, t.pad 0 r)
      | .step next a d => M.runFrom fuel next ((t.pad 0 r).move a d)) = some (answer, out) at ran
    cases edge : M.transition q t.head with
    | halt b =>
      rw [edge] at ran
      obtain ⟨eqAnswer, eqTape⟩ := Prod.mk.inj (Option.some.inj ran)
      exact ⟨t, r, by simp [eqAnswer], eqTape.symm⟩
    | step next a d =>
      rw [edge] at ran
      obtain ⟨nextPad, moved⟩ := move_right_padding t a d r
      change M.runFrom fuel next ((t.pad 0 r).move a d) = _ at ran
      rw [moved] at ran
      exact ih nextPad ran

/-- The run also works on a tape carrying explicit trailing blank cells. -/
theorem runFrom_pad_right (M : AlphabetMachine k) {fuel : Nat} {q : Fin M.states} {t out : AlphabetTape k}
    {answer : Bool} (padding : Nat) (ran : M.runFrom fuel q t = some (answer, out)) :
    ∃ rest, M.runFrom fuel q (t.pad 0 padding) = some (answer, out.pad 0 rest) := by
  induction fuel generalizing q t padding with
  | zero => simp [runFrom] at ran
  | succ fuel ih =>
    rw [runFrom.eq_2] at ran
    have head : (t.pad 0 padding).head = t.head := rfl
    rw [runFrom.eq_2, head]
    cases edge : M.transition q t.head with
    | halt b =>
      rw [edge] at ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ran)
      exact ⟨padding, rfl⟩
    | step next a direction =>
      rw [edge] at ran
      change ∃ rest, M.runFrom fuel next ((t.pad 0 padding).move a direction) = some (answer, out.pad 0 rest)
      obtain ⟨nextPad, moved⟩ := move_right_padding t a direction padding
      rw [moved]
      exact ih nextPad ran

/-- The same computation is valid if one explicit blank is attached on the left. -/
theorem runFrom_leftBlank (M : AlphabetMachine k) {fuel : Nat} {q : Fin M.states} {t out : AlphabetTape k} {answer : Bool}
    (run : M.runFrom fuel q t = some (answer, out)) :
    ∃ padding, padding ≤ 1 ∧ M.runFrom fuel q (t.pad 1 0) = some (answer, out.pad padding 0) := by
  have move (t : AlphabetTape k) (a : Cell k) (d : Direction) :
      (t.pad 1 0).move a d = (t.move a d).pad 1 0 ∨ (t.pad 1 0).move a d = t.move a d := by
    cases d with
    | stay => exact Or.inl (by cases t; rfl)
    | right => exact Or.inl (by cases t with | mk left head right => cases right <;> rfl)
    | left =>
      cases t with
      | mk left head right => cases left with
        | nil => exact Or.inr (by simp [AlphabetTape.pad, AlphabetTape.move, AlphabetTape.readSide])
        | cons x rest => exact Or.inl (by rfl)
  induction fuel generalizing q t with
  | zero => simp [runFrom] at run
  | succ fuel ih =>
    rw [runFrom.eq_2] at run ⊢
    have head : (t.pad 1 0).head = t.head := rfl
    rw [head]
    cases e : M.transition q t.head with
    | halt b =>
      rw [e] at run
      cases Option.some.inj run
      exact ⟨1, Nat.le_refl _, rfl⟩
    | step next write direction =>
      rw [e] at run
      change M.runFrom fuel next (t.move write direction) = _ at run
      change ∃ padding, padding ≤ 1 ∧ M.runFrom fuel next ((t.pad 1 0).move write direction) =
        some (answer, out.pad padding 0)
      rcases move t write direction with padded | same
      · rw [padded]
        exact ih run
      · rw [same]
        exact ⟨0, Nat.zero_le _, by simpa [AlphabetTape.pad] using run⟩

theorem runFrom_left_length_le (M : AlphabetMachine k) {fuel : Nat} {q : Fin M.states} {t out : AlphabetTape k}
    {answer : Bool} (run : M.runFrom fuel q t = some (answer, out)) : out.left.length ≤ t.left.length + fuel := by
  induction fuel generalizing q t with
  | zero => simp [runFrom] at run
  | succ fuel ih =>
    rw [runFrom.eq_2] at run
    cases edge : M.transition q t.head with
    | halt b =>
      rw [edge] at run
      have same := congrArg Prod.snd (Option.some.inj run)
      change t = out at same
      subst out
      omega
    | step next write direction =>
      rw [edge] at run
      have final := ih run
      have growth : (t.move write direction).left.length ≤ t.left.length + 1 := by
        cases direction with
        | stay => exact Nat.le_succ _
        | right => exact Nat.le_refl _
        | left => cases t with
          | mk left head right => cases left <;> simp [AlphabetTape.move, AlphabetTape.readSide] <;> omega
      omega

theorem runFrom_side_lengths_le (M : AlphabetMachine k) {fuel : Nat} {q : Fin M.states} {t out : AlphabetTape k}
    {answer : Bool} (run : M.runFrom fuel q t = some (answer, out)) :
    out.left.length + out.right.length ≤ t.left.length + t.right.length + fuel := by
  induction fuel generalizing q t with
  | zero => simp [runFrom] at run
  | succ fuel ih =>
    rw [runFrom.eq_2] at run
    cases edge : M.transition q t.head with
    | halt b =>
      rw [edge] at run
      have same : t = out := congrArg Prod.snd (Option.some.inj run)
      subst out
      omega
    | step next write direction =>
      rw [edge] at run
      have final := ih run
      have growth : (t.move write direction).left.length + (t.move write direction).right.length ≤
          t.left.length + t.right.length + 1 := by
        cases t with
        | mk left head right =>
          cases direction with
          | stay => simp [AlphabetTape.move]
          | left => cases left <;> simp [AlphabetTape.move, AlphabetTape.readSide] <;> omega
          | right => cases right <;> simp [AlphabetTape.move, AlphabetTape.readSide] <;> omega
      omega

theorem Steps.runFrom {M : AlphabetMachine k} {m fuel : Nat} {q r : Fin M.states} {t u : AlphabetTape k} {answer : Bool}
    (trace : M.Steps m q t r u) (halted : M.transition r u.head = .halt answer) (bound : m + 1 ≤ fuel) :
    M.runFrom fuel q t = some (answer, u) := by
  have exactRun : M.runFrom (m + 1) q t = some (answer, u) := by
    clear bound
    induction trace with
    | refl => simp [AlphabetMachine.runFrom, halted]
    | @step j q t q' r u write direction e rest ih =>
      rw [AlphabetMachine.runFrom.eq_2, e]
      exact ih halted
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le bound
  exact M.runFrom_add exactRun more

theorem Steps.runFrom_then {M : AlphabetMachine k} {m fuel : Nat} {q r : Fin M.states}
    {t u out : AlphabetTape k} {answer : Bool}
    (trace : M.Steps m q t r u) (ran : M.runFrom fuel r u = some (answer, out)) :
    M.runFrom (m + fuel) q t = some (answer, out) := by
  induction trace with
  | refl => simpa using ran
  | @step j q t q' r u write direction command rest ih =>
    rw [Nat.succ_add, runFrom.eq_2, command]
    exact ih ran

/-- A successful run bounds the represented interval at every reachable configuration. -/
theorem Steps.span_le_of_runFrom {M : AlphabetMachine k} {m fuel : Nat} {q r : Fin M.states}
    {t u out : AlphabetTape k} {answer : Bool}
    (trace : M.Steps m q t r u) (ran : M.runFrom fuel q t = some (answer, out)) :
    u.span ≤ out.span := by
  have remaining : ∃ f, M.runFrom f r u = some (answer, out) := by
    induction trace generalizing fuel with
    | refl => exact ⟨fuel, ran⟩
    | step command rest ih =>
      cases fuel with
      | zero =>
        change none = some _ at ran
        contradiction
      | succ f =>
        rw [runFrom.eq_2, command] at ran
        exact ih ran
  obtain ⟨f, run⟩ := remaining
  clear trace ran
  induction f generalizing r u with
  | zero =>
    change none = some _ at run
    contradiction
  | succ f ih =>
    rw [runFrom.eq_2] at run
    cases edge : M.transition r u.head with
    | halt b =>
      rw [edge] at run
      have same := congrArg Prod.snd (Option.some.inj run)
      change u = out at same
      exact same ▸ Nat.le_refl _
    | step next write direction =>
      rw [edge] at run
      exact Nat.le_trans (u.span_le_move write direction) (ih run)

theorem sweepRight (M : AlphabetMachine k) (q : Fin M.states) (write : Cell k → Cell k)
    (xs left right : List (Cell k)) (command : ∀ a ∈ xs, M.transition q a = .step q (write a) .right) :
    M.Steps xs.length q (AlphabetTape.pointRight left (xs ++ right))
      q (AlphabetTape.pointRight (xs.reverse.map write ++ left) right) := by
  induction xs generalizing left with
  | nil => exact .refl _ _
  | cons a xs ih =>
    simpa [List.reverse_cons, List.append_assoc] using
      (Steps.step (M := M) (t := AlphabetTape.pointRight left (a :: (xs ++ right)))
        (command a (List.mem_cons_self ..)) (ih (write a :: left) (fun b hb => command b (List.mem_cons_of_mem _ hb))))

theorem sweepLeft (M : AlphabetMachine k) (q : Fin M.states) (write : Cell k → Cell k)
    (xs left right : List (Cell k)) (command : ∀ a ∈ xs, M.transition q a = .step q (write a) .left) :
    M.Steps xs.length q (AlphabetTape.pointLeft (xs ++ left) right)
      q (AlphabetTape.pointLeft left (xs.reverse.map write ++ right)) := by
  induction xs generalizing right with
  | nil => exact .refl _ _
  | cons a xs ih =>
    simpa [List.reverse_cons, List.append_assoc] using
      (Steps.step (M := M) (t := AlphabetTape.pointLeft (a :: (xs ++ left)) right)
        (command a (List.mem_cons_self ..)) (ih (write a :: right) (fun b hb => command b (List.mem_cons_of_mem _ hb))))

end AlphabetMachine
end FO2PO.Statements
