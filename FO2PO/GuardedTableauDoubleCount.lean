import FO2PO.GuardedTableauGrow

/-! Double a delimited unary count in place. Mark each original digit
once, append one marked digit, and finally restore all digits. Any
nonblank block following the count is shifted intact. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open TableauTapeInsert (insert_run)

private abbrev C := Cell 4
private abbrev R := @AlphabetTape.pointRight 4
private abbrev L := @AlphabetTape.pointLeft 4

private def markedWord (done pending copies : Nat) : Word :=
  List.replicate done true ++ List.replicate pending false ++ List.replicate copies true

private def findOriginal : AlphabetMachine 4 where
  states := 4
  start := 0
  transition q a := match q.val with
    | 0 => if a = 2 then .step 0 a .right else
      if a = 1 then .step 1 2 .right else .step 2 a .left
    | 1 => if a = 4 then .halt true else .step 1 a .right
    | 2 => if a = 3 then .step 3 a .right else .step 2 1 .left
    | _ => .halt false

private theorem find_original (left right : List C) (done pending copies : Nat) :
    ∃ fuel, findOriginal.runFrom fuel findOriginal.start (layout left (markedWord done (pending + 1) copies) right) =
      some (true, R (cells (markedWord (done + 1) pending copies).reverse ++ 3 :: left) (4 :: right)) := by
  let previous := List.replicate done true
  let tail := List.replicate pending false ++ List.replicate copies true
  let visited := cells previous.reverse ++ 3 :: left
  have before := findOriginal.sweepRight findOriginal.start id (cells previous) (3 :: left)
    (1 :: (cells tail ++ 4 :: right)) (by
      intro a mem
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
      obtain rfl := List.eq_of_mem_replicate hb
      rfl)
  have first : findOriginal.Steps done findOriginal.start (layout left (markedWord done (pending + 1) copies) right)
      findOriginal.start (R visited (1 :: (cells tail ++ 4 :: right))) := by
    simpa only [markedWord, layout, previous, visited, tail, cells, List.replicate_succ (n := pending),
      List.map_append, List.map_cons, List.append_assoc, List.length_map, List.length_replicate,
      List.map_reverse, List.map_id_fun, id_eq, List.cons_append, bitCell, Bool.false_eq_true, ↓reduceIte] using before
  have mark := AlphabetMachine.Steps.one (M := findOriginal) (t := R visited (1 :: (cells tail ++ 4 :: right)))
    (show findOriginal.transition (0 : Fin 4) 1 = .step (1 : Fin 4) 2 .right from rfl)
  have after := findOriginal.sweepRight (1 : Fin 4) id (cells tail) (2 :: visited) (4 :: right) (by
    intro a mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl)
  have recorded : findOriginal.Steps tail.length (1 : Fin 4) (R (2 :: visited) (cells tail ++ 4 :: right))
      (1 : Fin 4) (R (cells (markedWord (done + 1) pending copies).reverse ++ 3 :: left) (4 :: right)) := by
    have reverseWord : (markedWord (done + 1) pending copies).reverse = tail.reverse ++ true :: previous.reverse := by
      simp only [markedWord, previous, tail, List.replicate_succ' (n := done), List.reverse_append,
        List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [reverseWord]
    simpa only [visited, cells, List.length_map, List.map_reverse, List.map_append, List.map_cons,
      List.append_assoc, List.cons_append, List.map_id_fun, id_eq, bitCell, ↓reduceIte] using after
  exact ⟨_, ((first.trans mark).trans recorded).runFrom
    (show findOriginal.transition (1 : Fin 4) _ = .halt true from rfl) (Nat.le_refl _)⟩

private theorem find_finished (left right : List C) (done copies : Nat) :
    ∃ fuel, findOriginal.runFrom fuel findOriginal.start (layout left (markedWord done 0 copies) right) =
      some (false, layout left (List.replicate (done + copies) false) right) := by
  let marked := List.replicate (done + copies) (2 : C)
  have original : cells (markedWord done 0 copies) = marked := by
    simp only [markedWord, marked, List.replicate_zero, List.append_nil, List.replicate_append_replicate,
      cells, List.map_replicate]
    rfl
  have before := findOriginal.sweepRight findOriginal.start id marked (3 :: left) (4 :: right) (by
    intro a mem
    obtain rfl := List.eq_of_mem_replicate mem
    rfl)
  have first : findOriginal.Steps (done + copies) findOriginal.start (layout left (markedWord done 0 copies) right)
      findOriginal.start (R (marked ++ 3 :: left) (4 :: right)) := by
    simpa only [layout, original, marked, List.reverse_replicate, List.length_replicate,
      List.map_id_fun, id_eq] using before
  have turn := AlphabetMachine.Steps.one (M := findOriginal) (t := R (marked ++ 3 :: left) (4 :: right))
    (show findOriginal.transition (0 : Fin 4) 4 = .step (2 : Fin 4) 4 .left from rfl)
  have back := findOriginal.sweepLeft (2 : Fin 4) (fun _ => 1) marked (3 :: left) (4 :: right) (by
    intro a mem
    obtain rfl := List.eq_of_mem_replicate mem
    rfl)
  have restored : findOriginal.Steps (done + copies) (2 : Fin 4) (L (marked ++ 3 :: left) (4 :: right))
      (2 : Fin 4) (L (3 :: left) (cells (List.replicate (done + copies) false) ++ 4 :: right)) := by
    simpa only [marked, cells, List.length_replicate, List.reverse_replicate, List.map_replicate,
      bitCell, Bool.false_eq_true, ↓reduceIte] using back
  have finish := AlphabetMachine.Steps.one (M := findOriginal)
    (t := L (3 :: left) (cells (List.replicate (done + copies) false) ++ 4 :: right))
    (show findOriginal.transition (2 : Fin 4) 3 = .step (3 : Fin 4) 3 .right from rfl)
  exact ⟨_, (((first.trans turn).trans restored).trans finish).runFrom
    (show findOriginal.transition (3 : Fin 4) _ = .halt false from rfl) (Nat.le_refl _)⟩

private def makeCopy : AlphabetMachine 4 :=
  (TableauTapeInsert.insert 2).link returnFront (fun _ => some returnFront.start)

private def afterFind (more : Bool) : Option (Fin makeCopy.states) :=
  if more then some makeCopy.start else none

private def copyRound : AlphabetMachine 4 := findOriginal.link makeCopy afterFind
private def repeatCopy (more : Bool) (_ : C) : Bool := more

def doubleCount : AlphabetMachine 4 := copyRound.repeatWhen repeatCopy

private theorem double_start : (copyRound.repeatWhen repeatCopy).start = findOriginal.start.castAdd makeCopy.states :=
  rfl

private theorem double_marked (left trailer padding : List C) (done pending copies : Nat)
    (occupied : ∀ a ∈ trailer, a ≠ 0) :
    ∃ fuel, doubleCount.runFrom fuel doubleCount.start
        (layout left (markedWord done pending copies) (trailer ++ List.replicate pending 0 ++ padding)) =
      some (false, layout left (List.replicate (done + 2 * pending + copies) false) (trailer ++ padding)) := by
  induction pending generalizing done copies with
  | zero =>
    obtain ⟨n, stop⟩ := find_finished left (trailer ++ padding) done copies
    have found := findOriginal.link_stop makeCopy afterFind stop rfl
    have ran := copyRound.repeat_stop repeatCopy found rfl
    exact ⟨n, by simpa only [doubleCount, double_start, List.replicate_zero, List.append_nil,
      Nat.mul_zero, Nat.add_zero] using ran⟩
  | succ pending ih =>
    let spare := List.replicate pending (0 : C) ++ padding
    have pad : trailer ++ List.replicate (pending + 1) 0 ++ padding = trailer ++ 0 :: spare := by
      simp only [spare, List.replicate_succ, List.append_assoc, List.cons_append]
    obtain ⟨n, first⟩ := find_original left (trailer ++ 0 :: spare) done pending copies
    let w := markedWord (done + 1) pending copies
    have nonblank (a : C) (mem : a ∈ 4 :: trailer) : a ≠ 0 := by
      rcases List.mem_cons.mp mem with rfl | rest
      · decide
      · exact occupied a rest
    have insertOne := insert_run 2 (4 :: trailer) (cells w.reverse ++ 3 :: left) spare nonblank
    have copied := (TableauTapeInsert.insert 2).link_continue returnFront (fun _ => some returnFront.start)
      insertOne rfl (run_returnFront w true left (trailer ++ spare))
    have round := findOriginal.link_continue makeCopy afterFind first rfl copied
    have extension : w ++ [true] = markedWord (done + 1) pending (copies + 1) := by
      simp only [w, markedWord, List.replicate_succ' (n := copies), List.append_assoc]
    rw [extension] at round
    obtain ⟨fuel, rest⟩ := ih (done + 1) (copies + 1)
    have again : doubleCount.runFrom fuel doubleCount.start
        (layout left (markedWord (done + 1) pending (copies + 1)) (trailer ++ spare)) =
        some (false, layout left (List.replicate (done + 1 + 2 * pending + (copies + 1)) false) (trailer ++ padding)) := by
      simpa only [spare, List.append_assoc] using rest
    have ran := copyRound.repeat_continue repeatCopy round rfl again
    have count : done + 1 + 2 * pending + (copies + 1) = done + 2 * (pending + 1) + copies := by omega
    refine ⟨n + (2 * (4 :: trailer).length + 3 + (w.length + 3)) + fuel, ?_⟩
    simpa only [doubleCount, double_start, count, pad] using ran

theorem double_count_run (left trailer padding : List (Cell 4)) (n : Nat) (occupied : ∀ a ∈ trailer, a ≠ 0) :
    ∃ fuel, doubleCount.runFrom fuel doubleCount.start
        (layout left (List.replicate n false) (trailer ++ List.replicate n 0 ++ padding)) =
      some (false, layout left (List.replicate (2 * n) false) (trailer ++ padding)) := by
  simpa only [markedWord, List.replicate_zero, List.nil_append, List.append_nil, Nat.zero_add, Nat.add_zero]
    using double_marked left trailer padding 0 n 0 occupied

end FO2PO.Guarded.Alternation.TableauMachine
