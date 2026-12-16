import FO2PO.MachineSimulation

/-! Finite runs can be embedded between arbitrary tape contents using blank padding. -/
namespace FO2PO.Statements

namespace Tape

def withFrame (t : Tape) (leftGap rightGap : Nat) (leftFrame rightFrame : List Symbol) : Tape :=
  ⟨t.left ++ List.replicate leftGap .blank ++ leftFrame, t.head,
    t.right ++ List.replicate rightGap .blank ++ rightFrame⟩

private theorem readBits_until_blank (before after : List Symbol) :
    readBits (before ++ .blank :: after) = readBits before := by
  induction before with
  | nil => rfl
  | cons s rest ih => cases s <;> simp [readBits, ih]

theorem output_withFrame (t : Tape) (a b : Nat) (left right : List Symbol) (positive : 0 < b) :
    (t.withFrame a b left right).output = t.output := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  simpa only [output, withFrame, List.replicate_succ, List.cons_append, List.append_assoc] using
    readBits_until_blank (t.head :: t.right) (List.replicate k .blank ++ right)

/-- A move consumes at most one blank from each gap and preserves both external lists. -/
theorem move_withFrame (t : Tape) (a b : Nat) (l r : List Symbol) (ha : 0 < a) (hb : 0 < b)
    (symbol : Symbol) (direction : Direction) :
    ∃ a' b', a ≤ a' + 1 ∧ b ≤ b' + 1 ∧
      (t.withFrame a b l r).move symbol direction = (t.move symbol direction).withFrame a' b' l r := by
  cases direction with
  | stay => exact ⟨a, b, by omega, by omega, rfl⟩
  | left =>
    cases t with
    | mk left head right =>
      cases left with
      | nil =>
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        exact ⟨k, b, Nat.le_refl _, by omega, rfl⟩
      | cons first rest => exact ⟨a, b, by omega, by omega, rfl⟩
  | right =>
    cases t with
    | mk left head right =>
      cases right with
      | nil =>
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        exact ⟨a, k, by omega, Nat.le_refl _, rfl⟩
      | cons first rest => exact ⟨a, b, by omega, by omega, rfl⟩

end Tape

namespace Machine

/-- Run the same finite computation with extra tape contents beyond two blank gaps.
The blank gaps each shrink by at most the run's fuel. -/
theorem runFrom_framed (M : Machine) {fuel : Nat} {q : Fin M.states} {t out : Tape} {answer : Bool}
    (run : M.runFrom fuel q t = some (answer, out)) (leftGap rightGap : Nat) (leftFrame rightFrame : List Symbol)
    (leftRoom : fuel ≤ leftGap) (rightRoom : fuel ≤ rightGap) :
    ∃ left' right', leftGap ≤ left' + fuel ∧ rightGap ≤ right' + fuel ∧
      M.runFrom fuel q (t.withFrame leftGap rightGap leftFrame rightFrame) =
        some (answer, out.withFrame left' right' leftFrame rightFrame) := by
  induction fuel generalizing q t leftGap rightGap with
  | zero => simp [runFrom] at run
  | succ k ih =>
    simp only [runFrom] at run
    cases action : M.transition q t.head with
    | halt result =>
      have equal : (result, t) = (answer, out) := Option.some.inj (by simpa only [action] using run)
      cases equal
      refine ⟨leftGap, rightGap, by omega, by omega, ?_⟩
      simp [runFrom, Tape.withFrame, action]
    | step next write direction =>
      have tailRun : M.runFrom k next (t.move write direction) = some (answer, out) := by simpa only [action] using run
      obtain ⟨a, b, leftBound, rightBound, move⟩ :=
        t.move_withFrame leftGap rightGap leftFrame rightFrame (by omega) (by omega) write direction
      obtain ⟨left', right', leftRemains, rightRemains, executed⟩ := ih tailRun a b (by omega) (by omega)
      refine ⟨left', right', by omega, by omega, ?_⟩
      rw [runFrom.eq_2]
      have same : (t.withFrame leftGap rightGap leftFrame rightFrame).head = t.head := rfl
      rw [same, action]
      change M.runFrom k next ((t.withFrame leftGap rightGap leftFrame rightFrame).move write direction) = _
      rw [move]
      exact executed

theorem run_framed (M : Machine) {fuel : Nat} {w : Word} {out : Tape} {answer : Bool}
    (run : M.run fuel w = some (answer, out)) (leftGap rightGap : Nat) (leftFrame rightFrame : List Symbol)
    (leftRoom : fuel ≤ leftGap) (rightRoom : fuel ≤ rightGap) :
    ∃ left' right', leftGap ≤ left' + fuel ∧ rightGap ≤ right' + fuel ∧
      M.runFrom fuel M.start ((Tape.input w).withFrame leftGap rightGap leftFrame rightFrame) =
        some (answer, out.withFrame left' right' leftFrame rightFrame) :=
  M.runFrom_framed run leftGap rightGap leftFrame rightFrame leftRoom rightRoom

end Machine
end FO2PO.Statements
