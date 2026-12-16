import FO2PO.AlphabetCodec

/-! Run an existing three-symbol subroutine inside a larger logical alphabet.
An explicit blank gap keeps surrounding work symbols outside its reach. -/
namespace FO2PO.Statements

namespace AlphabetTape

def symbolCell (k : Nat) : Symbol → Cell (k + 2)
  | .blank => 0
  | .zero => binaryCell k false
  | .one => binaryCell k true

def cellSymbol (a : Cell (k + 2)) : Symbol :=
  if a.val = 1 then .zero else if a.val = 2 then .one else .blank

@[simp] theorem cellSymbol_symbolCell (k : Nat) (s : Symbol) : cellSymbol (symbolCell k s) = s := by
  cases s <;> simp [cellSymbol, symbolCell, binaryCell]

def fromTape (k : Nat) (t : Tape) : AlphabetTape (k + 2) :=
  ⟨t.left.map (symbolCell k), symbolCell k t.head, t.right.map (symbolCell k)⟩

@[simp] theorem fromTape_input (k : Nat) (w : Word) : fromTape k (Tape.input w) = binaryInput k w := by
  have sides : (w.map Symbol.ofBit).map (symbolCell k) = w.map (binaryCell k) := by
    rw [List.map_map]
    congr 1
    funext b
    cases b <;> rfl
  cases w with
  | nil => rfl
  | cons b bs =>
    cases b <;> simp [fromTape, symbolCell, Tape.input, Tape.readSide, binaryInput, Symbol.ofBit] at sides ⊢ <;>
      assumption

def withFrame (t : AlphabetTape k) (leftGap rightGap : Nat) (leftFrame rightFrame : List (Cell k)) : AlphabetTape k :=
  ⟨t.left ++ List.replicate leftGap 0 ++ leftFrame, t.head, t.right ++ List.replicate rightGap 0 ++ rightFrame⟩

private theorem move_withFrame_or_empty (t : AlphabetTape k) (a : Cell k) (d : Direction) (l r : Nat)
    (ls rs : List (Cell k)) (leftPositive : 0 < l) (rightRoom : 0 < r ∨ rs = []) :
    ∃ l' r', l ≤ l' + 1 ∧ r ≤ r' + 1 ∧ (t.withFrame l r ls rs).move a d = (t.move a d).withFrame l' r' ls rs := by
  cases d with
  | stay => exact ⟨l, r, by omega, by omega, rfl⟩
  | left =>
    cases t with
    | mk left head right =>
      cases left with
      | nil =>
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
        exact ⟨i, r, Nat.le_refl _, by omega, rfl⟩
      | cons _ _ => exact ⟨l, r, by omega, by omega, rfl⟩
  | right =>
    cases t with
    | mk left head right =>
      cases right with
      | nil =>
        cases r with
        | zero =>
          have empty : rs = [] := rightRoom.resolve_left (by omega)
          subst rs
          exact ⟨l, 0, by omega, by omega, rfl⟩
        | succ i => exact ⟨l, i, by omega, by omega, rfl⟩
      | cons _ _ => exact ⟨l, r, by omega, by omega, rfl⟩

theorem move_withFrame (t : AlphabetTape k) (a : Cell k) (d : Direction) (l r : Nat) (ls rs : List (Cell k))
    (leftPositive : 0 < l) (rightPositive : 0 < r) :
    ∃ l' r', l ≤ l' + 1 ∧ r ≤ r' + 1 ∧ (t.withFrame l r ls rs).move a d = (t.move a d).withFrame l' r' ls rs :=
  t.move_withFrame_or_empty a d l r ls rs leftPositive (.inl rightPositive)

theorem fromTape_move (k : Nat) (t : Tape) (s : Symbol) (d : Direction) :
    (fromTape k t).move (symbolCell k s) d = fromTape k (t.move s d) := by
  cases t with
  | mk left head right =>
    cases d
    · cases left <;> rfl
    · cases right <;> rfl
    · rfl

end AlphabetTape

namespace Machine

/-- Add unused logical symbols while keeping the transition table of a binary subroutine. -/
def withAlphabet (M : Machine) (k : Nat) : AlphabetMachine (k + 2) where
  states := M.states
  start := M.start
  transition q a := match M.transition q (AlphabetTape.cellSymbol a) with
    | .halt b => .halt b
    | .step next write d => .step next (AlphabetTape.symbolCell k write) d

/-- A lifted binary subroutine retains its external frames verbatim. With no
right frame it can use the infinite blank tape on that side. -/
theorem withAlphabet_run_framed_or_empty (M : Machine) (k : Nat) {fuel : Nat} {q : Fin M.states} {t out : Tape}
    {answer : Bool} (run : M.runFrom fuel q t = some (answer, out)) (l r : Nat) (ls rs : List (Cell (k + 2)))
    (leftRoom : fuel ≤ l) (rightRoom : fuel ≤ r ∨ rs = []) :
    ∃ l' r', l ≤ l' + fuel ∧ r ≤ r' + fuel ∧
      (M.withAlphabet k).runFrom fuel q ((AlphabetTape.fromTape k t).withFrame l r ls rs) =
        some (answer, (AlphabetTape.fromTape k out).withFrame l' r' ls rs) := by
  induction fuel generalizing q t l r with
  | zero => simp [runFrom] at run
  | succ f ih =>
    simp only [runFrom] at run
    cases action : M.transition q t.head with
    | halt b =>
      have equal : (b, t) = (answer, out) := Option.some.inj (by simpa only [action] using run)
      cases equal
      refine ⟨l, r, by omega, by omega, ?_⟩
      refine (AlphabetMachine.runFrom.eq_2 (M.withAlphabet k) q _ f).trans ?_
      simp [withAlphabet, AlphabetTape.withFrame, AlphabetTape.fromTape, action]
    | step next write direction =>
      have rest : M.runFrom f next (t.move write direction) = some (answer, out) := by simpa only [action] using run
      obtain ⟨i, j, leftGap, rightGap, movement⟩ := (AlphabetTape.fromTape k t).move_withFrame_or_empty
        (AlphabetTape.symbolCell k write) direction l r ls rs (by omega) (rightRoom.imp (by omega) id)
      rw [AlphabetTape.fromTape_move] at movement
      obtain ⟨l', r', leftLeft, rightLeft, finished⟩ := ih rest i j (by omega) (rightRoom.imp (by omega) id)
      refine ⟨l', r', by omega, by omega, ?_⟩
      refine (AlphabetMachine.runFrom.eq_2 (M.withAlphabet k) q _ f).trans ?_
      have edge : (M.withAlphabet k).transition q ((AlphabetTape.fromTape k t).withFrame l r ls rs).head =
          .step next (AlphabetTape.symbolCell k write) direction := by
        simp [withAlphabet, AlphabetTape.withFrame, AlphabetTape.fromTape, action]
      rw [edge]
      change (M.withAlphabet k).runFrom f next
        (((AlphabetTape.fromTape k t).withFrame l r ls rs).move (AlphabetTape.symbolCell k write) direction) = _
      rwa [movement]

/-- A lifted binary subroutine runs in the allotted blank gaps and preserves
both external frames. -/
theorem withAlphabet_run_framed (M : Machine) (k : Nat) {fuel : Nat} {q : Fin M.states} {t out : Tape}
    {answer : Bool} (run : M.runFrom fuel q t = some (answer, out)) (l r : Nat) (ls rs : List (Cell (k + 2)))
    (leftRoom : fuel ≤ l) (rightRoom : fuel ≤ r) :
    ∃ l' r', l ≤ l' + fuel ∧ r ≤ r' + fuel ∧
      (M.withAlphabet k).runFrom fuel q ((AlphabetTape.fromTape k t).withFrame l r ls rs) =
        some (answer, (AlphabetTape.fromTape k out).withFrame l' r' ls rs) :=
  M.withAlphabet_run_framed_or_empty k run l r ls rs leftRoom (.inl rightRoom)

end Machine
end FO2PO.Statements
