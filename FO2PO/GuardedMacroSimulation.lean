import FO2PO.GuardedProgramComposition
import FO2PO.BinaryTableauVerifier

/-! Lift local correctness of an alternating instruction followed by
deterministic subroutines to acceptance and a bound on all execution
paths. The source rank counts only complete simulated instructions. -/
namespace FO2PO.Guarded.Alternation.MacroSimulation

open FO2PO.Statements.AlternatingTableau.Binary (Instruction)
open Subroutine

def Route (P : Program states symbols) (rep : σ → Config width states symbols → Prop) (cap : Nat)
    (c : Config width states symbols) (branch : Bool) (next : σ) : Prop :=
  ∃ entry out count, count + 1 ≤ cap ∧ Step c (P.action c branch) entry ∧
    Segment P count entry out ∧ rep next out

def Unfolds (P : Program states symbols) (rep : σ → Config width states symbols → Prop) (cap : Nat)
    (c : Config width states symbols) : Instruction σ → Prop
  | .halt answer => ∃ out count, count ≤ cap ∧ Segment P count c out ∧
    P.kind out.state = if answer then .accept else .reject
  | .choose left right => P.kind c.state = .existential ∧ Route P rep cap c false left ∧ Route P rep cap c true right
  | .check left right => P.kind c.state = .universal ∧ Route P rep cap c false left ∧ Route P rep cap c true right

private theorem accepts_choose {P : Program states symbols} {c l r : Config width states symbols}
    (kind : P.kind c.state = .existential) (left : Step c (P.action c false) l) (right : Step c (P.action c true) r) :
    Accepts P c ↔ Accepts P l ∨ Accepts P r := by
  constructor
  · intro accept
    cases accept with
    | accept h => rw [kind] at h; cases h
    | existential b _ move rest =>
      cases b
      · exact Or.inl (step_unique move left ▸ rest)
      · exact Or.inr (step_unique move right ▸ rest)
    | universal h _ _ _ _ => rw [kind] at h; cases h
  · rintro (h | h)
    · exact .existential false kind left h
    · exact .existential true kind right h

private theorem accepts_check {P : Program states symbols} {c l r : Config width states symbols}
    (kind : P.kind c.state = .universal) (left : Step c (P.action c false) l) (right : Step c (P.action c true) r) :
    Accepts P c ↔ Accepts P l ∧ Accepts P r := by
  constructor
  · intro accept
    cases accept with
    | accept h => rw [kind] at h; cases h
    | existential _ h _ _ => rw [kind] at h; cases h
    | universal _ lm lrest rm rrest =>
      exact ⟨step_unique lm left ▸ lrest, step_unique rm right ▸ rrest⟩
  · exact fun ⟨h, k⟩ => .universal kind left h right k

structure Simulation (P : Program states symbols) (rep : σ → Config width states symbols → Prop)
    (execute : σ → Instruction σ) (safe : σ → Prop) (rank : σ → Nat) (cap : Nat) : Prop where
  local_step : ∀ {s c}, safe s → rep s c → Unfolds P rep cap c (execute s)
  safe_next : ∀ {s next b}, safe s → (execute s).successor b = some next → safe next
  rank_next : ∀ {s next b}, (execute s).successor b = some next → rank next < rank s

theorem Simulation.accepts_iff {P : Program states symbols} {rep : σ → Config width states symbols → Prop}
    {execute : σ → Instruction σ} {safe : σ → Prop} {rank : σ → Nat} {cap}
    (simulation : Simulation P rep execute safe rank cap)
    {s : σ} {c : Config width states symbols} (allowed : safe s) (related : rep s c) :
    Accepts P c ↔ Statements.AlternatingTableau.Binary.Accepts execute s := by
  generalize size : rank s = n
  induction n using Nat.strongRecOn generalizing s c with
  | ind n ih =>
    have localStep := simulation.local_step allowed related
    have recur {b next out} (step : (execute s).successor b = some next) (related : rep next out) :
        Accepts P out ↔ Statements.AlternatingTableau.Binary.Accepts execute next := by
      have less := simulation.rank_next step
      exact ih (rank next) (by omega) (simulation.safe_next allowed step) related rfl
    rw [Statements.AlternatingTableau.Binary.accepts_iff]
    cases code : execute s with
    | halt answer =>
      rw [code] at localStep
      obtain ⟨out, count, bound, path, terminal⟩ := localStep
      exact (path.correct terminal).1
    | choose left right =>
      rw [code] at localStep
      obtain ⟨kind, ⟨l, lout, _, _, ls, lp, lr⟩, ⟨r, rout, _, _, rs, rp, rr⟩⟩ := localStep
      have lrec := recur (b := false) (by rw [code]; rfl) lr
      have rrec := recur (b := true) (by rw [code]; rfl) rr
      exact (accepts_choose kind ls rs).trans (or_congr (lp.accepts_iff.trans lrec) (rp.accepts_iff.trans rrec))
    | check left right =>
      rw [code] at localStep
      obtain ⟨kind, ⟨l, lout, _, _, ls, lp, lr⟩, ⟨r, rout, _, _, rs, rp, rr⟩⟩ := localStep
      have lrec := recur (b := false) (by rw [code]; rfl) lr
      have rrec := recur (b := true) (by rw [code]; rfl) rr
      exact (accepts_check kind ls rs).trans (and_congr (lp.accepts_iff.trans lrec) (rp.accepts_iff.trans rrec))

theorem Simulation.path_bound {P : Program states symbols} {rep : σ → Config width states symbols → Prop}
    {execute : σ → Instruction σ} {safe : σ → Prop} {rank : σ → Nat} {cap}
    (simulation : Simulation P rep execute safe rank cap)
    {s : σ} {c d : Config width states symbols} {length} (allowed : safe s) (related : rep s c)
    (path : ReachableIn P c length d) : length ≤ cap * (rank s + 1) := by
  generalize size : rank s = n
  induction n using Nat.strongRecOn generalizing s c d length with
  | ind n ih =>
    have localStep := simulation.local_step allowed related
    have cover : cap ≤ cap * (n + 1) := by rw [Nat.mul_succ]; omega
    by_cases short : length ≤ cap
    · exact Nat.le_trans short cover
    have follow {b next} (step : (execute s).successor b = some next) (route : Route P rep cap c b next)
        {first} (moved : Step c (P.action c b) first) (suffix : ReachableIn P first (length - 1) d) :
        length ≤ cap * (n + 1) := by
      obtain ⟨entry, out, count, bound, initial, segment, downstream⟩ := route
      cases step_unique moved initial
      have tail := segment.after_return suffix (by omega)
      have decreases := simulation.rank_next step
      have rest := ih (rank next) (by omega) (simulation.safe_next allowed step) downstream tail rfl
      have smaller := Nat.mul_le_mul_left cap (show rank next + 1 ≤ n by omega)
      rw [Nat.mul_succ]
      omega
    obtain ⟨first, b, moved, suffix⟩ := first_edge path (by omega)
    cases code : execute s with
    | halt answer =>
      rw [code] at localStep
      obtain ⟨out, count, bound, segment, terminal⟩ := localStep
      exact Nat.le_trans (Nat.le_trans ((segment.correct terminal).2 _ _ path) bound) cover
    | choose left right | check left right =>
      rw [code] at localStep
      cases b
      · exact follow (next := left) (by rw [code]; rfl) localStep.2.1 moved suffix
      · exact follow (next := right) (by rw [code]; rfl) localStep.2.2 moved suffix

end FO2PO.Guarded.Alternation.MacroSimulation
