import Std

namespace FO2PO.OrbitPruning

/-- Finite quotient of free profiles. `edge o e d` means that a joint
orbit witnesses obligation `e` from `o` to `d`. -/
structure Table (n m : Nat) where
  obligation : Fin n → Fin m → Bool
  protectedWitness : Fin n → Fin m → Bool
  edge : Fin n → Fin m → Fin n → Bool

namespace Table

def usable (A : Table n m) (current : List (Fin n)) (o : Fin n) : Bool :=
  (List.finRange m).all fun e =>
    !A.obligation o e || A.protectedWitness o e || current.any (A.edge o e)

def step (A : Table n m) (current : List (Fin n)) : List (Fin n) :=
  current.filter (A.usable current)

def run (A : Table n m) : Nat → List (Fin n) → List (Fin n)
  | 0, current => current
  | k + 1, current => run A k (A.step current)

def greatest (A : Table n m) : List (Fin n) := A.run n (List.finRange n)

def Admissible (A : Table n m) (C : Fin n → Prop) : Prop :=
  ∀ o, C o → ∀ e, A.obligation o e = true →
    A.protectedWitness o e = true ∨ ∃ d, C d ∧ A.edge o e d = true

theorem usable_iff (A : Table n m) (current : List (Fin n)) (o : Fin n) :
    A.usable current o = true ↔ ∀ e, A.obligation o e = true →
      A.protectedWitness o e = true ∨ ∃ d ∈ current, A.edge o e d = true := by
  simp only [usable, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_true]
  constructor
  · intro h e he
    rcases h e with (no | guard) | free
    · simp [he] at no
    · exact Or.inl guard
    · exact Or.inr free
  · intro h e
    cases he : A.obligation o e
    · exact Or.inl (Or.inl rfl)
    · exact (h e he).elim (fun hg => Or.inl (Or.inr hg)) Or.inr

theorem admissible_step (A : Table n m) {C : Fin n → Prop} (hC : A.Admissible C)
    {xs : List (Fin n)} (hxs : ∀ d, C d → d ∈ xs) :
    ∀ o, C o → o ∈ A.step xs := by
  intro o ho
  apply List.mem_filter.mpr
  refine ⟨hxs o ho, (A.usable_iff xs o).mpr ?_⟩
  intro e he
  rcases hC o ho e he with guard | ⟨d, hd, hde⟩
  · exact Or.inl guard
  · exact Or.inr ⟨d, hxs d hd, hde⟩

theorem admissible_run (A : Table n m) {C : Fin n → Prop} (hC : A.Admissible C)
    (rounds : Nat) {xs : List (Fin n)} (hxs : ∀ d, C d → d ∈ xs) :
    ∀ o, C o → o ∈ A.run rounds xs := by
  induction rounds generalizing xs with
  | zero => exact hxs
  | succ k ih => exact ih (A.admissible_step hC hxs)

theorem run_of_fixed (A : Table n m) {xs : List (Fin n)} (h : A.step xs = xs) :
    ∀ k, A.run k xs = xs
  | 0 => rfl
  | k + 1 => by
    simp only [run, h]
    exact run_of_fixed A h k

private theorem filter_eq_or_shorter (p : α → Bool) (xs : List α) :
    xs.filter p = xs ∨ (xs.filter p).length < xs.length := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    cases ha : p a
    · right
      simpa [List.filter_cons, ha] using Nat.lt_succ_of_le (List.length_filter_le p xs)
    · rcases ih with heq | hlt
      · left
        simp [ha, heq]
      · right
        simpa [List.filter_cons, ha] using Nat.succ_lt_succ hlt

theorem run_stable (A : Table n m) (k : Nat) (xs : List (Fin n))
    (hlen : xs.length ≤ k) : A.step (A.run k xs) = A.run k xs := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs => simp at hlen
  | succ k ih =>
    rcases filter_eq_or_shorter (A.usable xs) xs with hf | hs
    · change A.step xs = xs at hf
      rw [A.run_of_fixed hf]
      exact hf
    · change (A.step xs).length < xs.length at hs
      exact ih (A.step xs) (by omega)

theorem greatest_fixed (A : Table n m) : A.step A.greatest = A.greatest := by
  apply A.run_stable
  simp

theorem greatest_admissible (A : Table n m) : A.Admissible (· ∈ A.greatest) := by
  intro o ho
  have hs : o ∈ A.step A.greatest := A.greatest_fixed.symm ▸ ho
  exact (A.usable_iff A.greatest o).mp (List.mem_filter.mp hs).2

theorem contained_in_greatest (A : Table n m) {C : Fin n → Prop} (h : A.Admissible C) :
    ∀ o, C o → o ∈ A.greatest :=
  A.admissible_run h n (fun d _ => List.mem_finRange d)

/-- The filter restricted to its final list agrees with the unrestricted
operator on the full orbit universe. -/
theorem greatest_unrestricted_fixed (A : Table n m) (o : Fin n) :
    o ∈ A.greatest ↔ A.usable A.greatest o = true := by
  constructor
  · intro ho
    have hs : o ∈ A.step A.greatest := A.greatest_fixed.symm ▸ ho
    exact (List.mem_filter.mp hs).2
  · intro hu
    apply A.contained_in_greatest (C := fun d => d ∈ A.greatest ∨ d = o)
    · rintro d (hd | rfl) e he
      · exact (A.greatest_admissible d hd e he).elim Or.inl
          (fun ⟨w, hw, hew⟩ => Or.inr ⟨w, Or.inl hw, hew⟩)
      · exact ((A.usable_iff _ _).mp hu e he).elim Or.inl
          (fun ⟨w, hw, hew⟩ => Or.inr ⟨w, Or.inl hw, hew⟩)
    · exact Or.inr rfl

/-- Maximum count of candidate inspections in one complete pass, including
the protected-candidate query for each obligation. -/
def candidateBudget (m : Nat) (current : List α) : Nat :=
  current.length * m * (current.length + 1)

theorem candidateBudget_le (hlen : xs.length ≤ n) :
    candidateBudget m xs ≤ n * m * (n + 1) := by
  exact Nat.mul_le_mul (Nat.mul_le_mul_right m hlen) (Nat.add_le_add_right hlen 1)

/-- Count the full scans for each round, even when a Boolean check could
short circuit. -/
def runBudget (A : Table n m) : Nat → List (Fin n) → Nat
  | 0, _ => 0
  | k + 1, xs => candidateBudget m xs + A.runBudget k (A.step xs)

theorem runBudget_le (A : Table n m) (k : Nat) (xs : List (Fin n)) (hlen : xs.length ≤ n) :
    A.runBudget k xs ≤ k * (n * m * (n + 1)) := by
  induction k generalizing xs with
  | zero => simp [runBudget]
  | succ k ih =>
    have hs : (A.step xs).length ≤ n :=
      Nat.le_trans (List.length_filter_le _ _) hlen
    simpa [runBudget, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (candidateBudget_le (m := m) hlen) (ih (A.step xs) hs)

theorem greatestBudget_le (A : Table n m) :
    A.runBudget n (List.finRange n) ≤ n * (n * m * (n + 1)) :=
  A.runBudget_le n _ (by simp)

theorem run_length_le (A : Table n m) (fuel : Nat) (xs : List (Fin n)) :
    (A.run fuel xs).length ≤ xs.length := by
  induction fuel generalizing xs with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    exact Nat.le_trans (ih (A.step xs)) (List.length_filter_le ..)

theorem greatest_length_le (A : Table n m) : A.greatest.length ≤ n := by
  simpa only [greatest, List.length_finRange] using A.run_length_le n (List.finRange n)

end Table

end FO2PO.OrbitPruning
