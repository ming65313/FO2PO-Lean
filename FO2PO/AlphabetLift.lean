import FO2PO.AlphabetCodec

/-! Run a work-tape routine in a larger alphabet while preserving the
numbers of its existing symbols, including the implicit blank. -/
namespace FO2PO.Statements

namespace AlphabetTape

def liftCell (size : k ≤ m) (a : Cell k) : Cell m :=
  a.castLE (Nat.succ_le_succ size)

@[simp] theorem liftCell_zero (size : k ≤ m) : liftCell size (0 : Cell k) = 0 :=
  Fin.ext rfl

def lift (size : k ≤ m) (t : AlphabetTape k) : AlphabetTape m :=
  ⟨t.left.map (liftCell size), liftCell size t.head, t.right.map (liftCell size)⟩

theorem lift_pointRight (size : k ≤ m) (left right : List (Cell k)) :
    (pointRight left right).lift size = pointRight (left.map (liftCell size)) (right.map (liftCell size)) := by
  cases right <;> simp [pointRight, readSide, lift]

private theorem lift_move (size : k ≤ m) (t : AlphabetTape k) (a : Cell k) (d : Direction) :
    (t.move a d).lift size = (t.lift size).move (liftCell size a) d := by
  cases t with
  | mk left head right =>
    cases d with
    | left => cases left <;> simp [move, readSide, lift]
    | right => cases right <;> simp [move, readSide, lift]
    | stay => rfl

theorem lift_pad (size : k ≤ m) (t : AlphabetTape k) (left right : Nat) :
    (t.pad left right).lift size = (t.lift size).pad left right := by
  simp [pad, lift, List.map_append, List.map_replicate]

theorem lift_binaryInput (size : k + 2 ≤ m + 2) (input : Word) :
    (binaryInput k input).lift size = binaryInput m input := by
  have bits (b : Bool) : liftCell size (binaryCell k b) = binaryCell m b := by
    cases b <;> exact Fin.ext rfl
  rw [binaryInput_pointRight, lift_pointRight, binaryInput_pointRight, List.map_nil, List.map_map]
  rw [show liftCell size ∘ binaryCell k = binaryCell m from funext bits]

end AlphabetTape

namespace AlphabetMachine

open AlphabetTape (liftCell)

abbrev liftAlphabet (M : AlphabetMachine k) (size : k ≤ m) : AlphabetMachine m where
  states := M.states
  start := M.start
  transition q a :=
    if h : a.val < k + 1 then
      match M.transition q ⟨a.val, h⟩ with
      | .halt b => .halt b
      | .step next a d => .step next (liftCell size a) d
    else .halt false

private theorem lift_action (M : AlphabetMachine k) (size : k ≤ m) (q : Fin M.states) (a : Cell k) :
    (M.liftAlphabet size).transition q (liftCell size a) =
      match M.transition q a with
      | .halt b => .halt b
      | .step next write d => .step next (liftCell size write) d := by
  have h : (liftCell size a).val < k + 1 := a.isLt
  simp only [liftAlphabet, dite_eq_left h]
  rfl

theorem liftAlphabet_run (M : AlphabetMachine k) (size : k ≤ m) {fuel : Nat}
    {q : Fin M.states} {t out : AlphabetTape k} {answer : Bool}
    (ran : M.runFrom fuel q t = some (answer, out)) :
    (M.liftAlphabet size).runFrom fuel q (t.lift size) = some (answer, out.lift size) := by
  induction fuel generalizing q t with
  | zero => simp [runFrom] at ran
  | succ fuel ih =>
    rw [runFrom.eq_2 M q t fuel] at ran
    rw [runFrom.eq_2 (M.liftAlphabet size) q (t.lift size) fuel]
    have read : (t.lift size).head = liftCell size t.head := rfl
    rw [read, lift_action]
    cases edge : M.transition q t.head with
    | halt b =>
      simp only [edge, Option.some.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      rfl
    | step next a d =>
      rw [edge] at ran
      change (M.liftAlphabet size).runFrom fuel next ((t.lift size).move (liftCell size a) d) = _
      rw [← AlphabetTape.lift_move]
      exact ih ran

end AlphabetMachine
end FO2PO.Statements
