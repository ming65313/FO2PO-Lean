import FO2PO.GuardedTableauDoubleCount
import FO2PO.GuardedTableauGrowthLoop

/-! A second delimited unary count controls repeated doubling. Each
round marks one unit of that count and doubles the first register. The
second count is erased when all of its units have been used. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape

private def timedDouble : AlphabetMachine 4 := doubleCount.withAnswer true

private def afterRead (more : Bool) : Option (Fin timedDouble.states) :=
  if more then some timedDouble.start else none

private def doublingRound : AlphabetMachine 4 := takeAfterRegister.link timedDouble afterRead
private def repeatDoubling (more : Bool) (_ : Cell 4) : Bool := more

def powerCount : AlphabetMachine 4 := doublingRound.repeatWhen repeatDoubling

private theorem power_start : (doublingRound.repeatWhen repeatDoubling).start =
    takeAfterRegister.start.castAdd timedDouble.states := rfl

theorem power_count_run (left padding : List (Cell 4)) (n used pending : Nat) :
    let space := List.replicate (n * 2 ^ pending - n) (0 : Cell 4) ++ padding
    ∃ fuel, powerCount.runFrom fuel powerCount.start
      (layout left (List.replicate n false) (workCount 0 used pending space)) =
      some (false, layout left (List.replicate (n * 2 ^ pending) false)
        (List.replicate (used + pending + 2) 0 ++ padding)) := by
  induction pending generalizing n used with
  | zero =>
    obtain ⟨fuel, checked⟩ := take_after_register_run left padding (List.replicate n false) used 0
    have stopped := takeAfterRegister.link_stop timedDouble afterRead checked rfl
    have ran := doublingRound.repeat_stop repeatDoubling stopped rfl
    exact ⟨fuel, by simpa only [powerCount, power_start, Nat.pow_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero,
      List.replicate_zero, List.nil_append, Nat.lt_irrefl, decide_false] using ran⟩
  | succ p ih =>
    let later := List.replicate (2 * n * 2 ^ p - 2 * n) (0 : Cell 4) ++ padding
    let blanks := List.replicate n (0 : Cell 4) ++ later
    have finalValue : n * 2 ^ (p + 1) = 2 * n * 2 ^ p := by
      rw [Nat.pow_succ]
      ac_rfl
    have below : 2 * n ≤ 2 * n * 2 ^ p := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have space : n * 2 ^ (p + 1) - n = n + (2 * n * 2 ^ p - 2 * n) := by omega
    obtain ⟨usedFuel, read⟩ := take_after_register_run left blanks (List.replicate n false) used (p + 1)
    let work := workCount 0 (used + 1) p []
    have shift : workCount 0 (used + 1) p blanks = work ++ List.replicate n 0 ++ later := by
      rw [count_append (used + 1) p blanks]
      exact (List.append_assoc ..).symm
    have read' : takeAfterRegister.runFrom usedFuel takeAfterRegister.start
        (layout left (List.replicate n false) (workCount 0 used (p + 1) blanks)) =
      some (true, layout left (List.replicate n false) (work ++ List.replicate n 0 ++ later)) := by
      simpa only [Nat.zero_lt_succ, decide_true, shift] using read
    obtain ⟨doubleFuel, doubled⟩ := double_count_run left work later n (count_nonblank _ _)
    have ranDouble := doubleCount.withAnswer_run true doubled
    have round := takeAfterRegister.link_continue timedDouble afterRead read' rfl ranDouble
    have next : work ++ later = workCount 0 (used + 1) p later := (count_append ..).symm
    rw [next] at round
    obtain ⟨remainingFuel, rest⟩ := ih (2 * n) (used + 1)
    have rest' : powerCount.runFrom remainingFuel powerCount.start
        (layout left (List.replicate (2 * n) false) (workCount 0 (used + 1) p later)) =
        some (false, layout left (List.replicate (2 * n * 2 ^ p) false)
          (List.replicate (used + 1 + p + 2) 0 ++ padding)) := rest
    have ran := doublingRound.repeat_continue repeatDoubling round rfl rest'
    have merged : blanks = List.replicate (2 * n * 2 ^ p - n) (0 : Cell 4) ++ padding := by
      rw [← finalValue]
      simp only [blanks, later, space, ← List.append_assoc, List.replicate_append_replicate]
    have spent : used + 1 + p + 2 = used + (p + 1) + 2 := by omega
    exact ⟨usedFuel + doubleFuel + remainingFuel,
      by simpa only [powerCount, power_start, finalValue, spent, merged] using ran⟩

end FO2PO.Guarded.Alternation.TableauMachine
