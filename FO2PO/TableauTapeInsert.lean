import FO2PO.AlphabetControl

/-! Insert a cell before a nonblank block using one blank at its right.
The head returns to the insertion point, and the tape outside the block
and the consumed blank is preserved. -/
namespace FO2PO.Statements.TableauTapeInsert

private def carryState (a : Cell 4) : Fin 7 := a.castAdd 2
private def rewindState : Fin 7 := (0 : Fin 2).natAdd 5
private def doneState : Fin 7 := (1 : Fin 2).natAdd 5

def insert (write : Cell 4) : AlphabetMachine 4 where
  states := 7
  start := carryState 0
  transition q a := Fin.addCases (fun (carry : Cell 4) =>
    if carry = 0 then
      if a = 0 then .step doneState write .stay else .step (carryState a) 0 .right
    else if a = 0 then .step rewindState carry .stay else .step (carryState a) carry .right)
    (fun (state : Fin 2) =>
      if state = 0 then
        if a = 0 then .step doneState write .stay else .step rewindState a .left
      else .halt true) q

private theorem carry (write previous : Cell 4) (notBlank : previous ≠ 0)
    (rest left right : List (Cell 4)) (nonblank : ∀ a ∈ rest, a ≠ 0) :
    (insert write).Steps (rest.length + 1) (carryState previous)
      (AlphabetTape.pointRight left (rest ++ 0 :: right))
      rewindState (AlphabetTape.pointLeft (rest.reverse ++ previous :: left) right) := by
  induction rest generalizing left previous with
  | nil =>
    have action : (insert write).transition (carryState previous) 0 = .step rewindState previous .stay := by
      simp [insert, carryState, notBlank]
    exact AlphabetMachine.Steps.one (M := insert write) (t := AlphabetTape.pointRight left (0 :: right)) action
  | cons a rest ih =>
    have next : a ≠ 0 := nonblank a (List.mem_cons_self ..)
    have action : (insert write).transition (carryState previous) a = .step (carryState a) previous .right := by
      simp [insert, carryState, notBlank, next]
    have moves := AlphabetMachine.Steps.step (M := insert write)
      (t := AlphabetTape.pointRight left (a :: (rest ++ 0 :: right))) action
      (ih a next (previous :: left) (fun d hd => nonblank d (List.mem_cons_of_mem _ hd)))
    simpa only [List.cons_append, List.reverse_cons, List.append_assoc, List.nil_append,
      List.length_cons] using moves

theorem insert_run (write : Cell 4) (payload left right : List (Cell 4))
    (nonblank : ∀ a ∈ payload, a ≠ 0) :
    (insert write).runFrom (2 * payload.length + 3) (insert write).start
      (AlphabetTape.pointRight left (payload ++ 0 :: right)) =
      some (true, AlphabetTape.pointRight left (write :: (payload ++ right))) := by
  cases payload with
  | nil =>
    have start : (insert write).transition (insert write).start 0 = .step doneState write .stay := rfl
    exact (AlphabetMachine.Steps.one (M := insert write)
      (t := AlphabetTape.pointRight left (0 :: right)) start).runFrom (by rfl) (by decide)
  | cons a rest =>
    let source := AlphabetTape.pointRight left (a :: (rest ++ 0 :: right))
    let hole := 0 :: left
    let rewritten := (a :: rest).reverse
    have original : a ≠ 0 := nonblank a (List.mem_cons_self ..)
    have enter : (insert write).transition (insert write).start a = .step (carryState a) 0 .right := by
      change (insert write).transition (carryState 0) a = _
      simp only [insert, carryState, Fin.addCases_left, ↓reduceIte, ite_eq_right original]
    have record := AlphabetMachine.Steps.step (M := insert write) (t := source) enter
      (carry write a original rest hole right (fun d hd => nonblank d (List.mem_cons_of_mem _ hd)))
    have record' : (insert write).Steps (rest.length + 1 + 1) (insert write).start source rewindState
        (AlphabetTape.pointLeft (rewritten ++ hole) right) := by
      simpa only [rewritten, List.reverse_cons, List.append_assoc, List.singleton_append] using record
    have back := (insert write).sweepLeft rewindState id rewritten hole right (by
      intro d hd
      have nonzero : d ≠ 0 := nonblank d (List.mem_reverse.mp hd)
      simp only [insert, rewindState, Fin.addCases_right, ↓reduceIte, ite_eq_right nonzero, id_eq])
    have back' : (insert write).Steps (a :: rest).length rewindState
        (AlphabetTape.pointLeft (rewritten ++ hole) right) rewindState
        (AlphabetTape.pointLeft hole (a :: (rest ++ right))) := by
      simpa only [rewritten, List.length_reverse, List.reverse_reverse, List.map_id_fun, id_eq, List.cons_append] using back
    have leave : (insert write).transition rewindState 0 = .step doneState write .stay := rfl
    have finish := AlphabetMachine.Steps.one (M := insert write)
      (t := AlphabetTape.pointLeft hole (a :: (rest ++ right))) leave
    exact ((record'.trans back').trans finish).runFrom
      (show (insert write).transition doneState write = .halt true from rfl) (by simp; omega)

def insertMany : List (Cell 4) → AlphabetMachine 4
  | [] => ⟨1, 0, fun _ _ => .halt true⟩
  | a :: rest => (insertMany rest).link (insert a) (fun _ => some (insert a).start)

def insertManyFuel (added payload : Nat) : Nat :=
  1 + added * (2 * (added + payload) + 3)

theorem insertMany_run_bounded (added payload left right : List (Cell 4))
    (addedNonblank : ∀ a ∈ added, a ≠ 0) (payloadNonblank : ∀ a ∈ payload, a ≠ 0) :
    ∃ fuel, fuel ≤ insertManyFuel added.length payload.length ∧
      (insertMany added).runFrom fuel (insertMany added).start
        (AlphabetTape.pointRight left (payload ++ List.replicate added.length 0 ++ right)) =
      some (true, AlphabetTape.pointRight left (added ++ payload ++ right)) := by
  induction added generalizing right with
  | nil => exact ⟨1, by simp [insertManyFuel], by simp [insertMany, AlphabetMachine.runFrom]⟩
  | cons a rest ih =>
    obtain ⟨fuel, bound, first⟩ := ih (0 :: right) (fun d hd => addedNonblank d (List.mem_cons_of_mem _ hd))
    have part (d : Cell 4) (hd : d ∈ rest ++ payload) : d ≠ 0 :=
      (List.mem_append.mp hd).elim (fun mem => addedNonblank d (List.mem_cons_of_mem _ mem)) (payloadNonblank d)
    have first' : (insertMany rest).runFrom fuel (insertMany rest).start
        (AlphabetTape.pointRight left (payload ++ List.replicate (a :: rest).length 0 ++ right)) =
        some (true, AlphabetTape.pointRight left ((rest ++ payload) ++ 0 :: right)) := by
      simpa only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append] using first
    have again := insert_run a (rest ++ payload) left right part
    refine ⟨fuel + (2 * (rest ++ payload).length + 3), ?_, ?_⟩
    · have larger := Nat.mul_le_mul_left rest.length
        (show 2 * (rest.length + payload.length) + 3 ≤ 2 * (rest.length + 1 + payload.length) + 3 by omega)
      simp only [insertManyFuel, List.length_cons, List.length_append] at bound ⊢
      rw [Nat.succ_mul rest.length]
      omega
    · exact (insertMany rest).link_continue (insert a) (fun _ => some (insert a).start) first' rfl again

theorem insertMany_run (added payload left right : List (Cell 4))
    (addedNonblank : ∀ a ∈ added, a ≠ 0) (payloadNonblank : ∀ a ∈ payload, a ≠ 0) :
    ∃ fuel, (insertMany added).runFrom fuel (insertMany added).start
        (AlphabetTape.pointRight left (payload ++ List.replicate added.length 0 ++ right)) =
      some (true, AlphabetTape.pointRight left (added ++ payload ++ right)) := by
  obtain ⟨fuel, _, ran⟩ := insertMany_run_bounded added payload left right addedNonblank payloadNonblank
  exact ⟨fuel, ran⟩

end FO2PO.Statements.TableauTapeInsert
