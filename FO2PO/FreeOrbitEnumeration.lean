import FO2PO.FreeOrbitBounds

/-! Enumerate the finite descriptions for free profiles and filter them
with a certified realizability predicate. -/
namespace FO2PO.FreeOrbitEnumeration

open CutOrbits

def assignments (alphabet : List A) : (n : Nat) → List (Fin n → A)
  | 0 => [Fin.elim0]
  | n + 1 => alphabet.flatMap fun a => (assignments alphabet n).map fun f => Fin.cases a f

private theorem flat_length (xs : List A) (f : A → List B) (n : Nat)
    (h : ∀ a, (f a).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, h, ih, Nat.add_mul, Nat.add_comm]

theorem flatMap_length_le (xs : List A) (f : A → List B) (bound : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ bound) : (xs.flatMap f).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

theorem assignments_length (alphabet : List A) (n : Nat) :
    (assignments alphabet n).length = alphabet.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (alphabet.flatMap (fun a => (assignments alphabet n).map fun f => Fin.cases (motive := fun _ => A) a f)).length = _
    rw [flat_length _ _ _ (fun _ => (List.length_map _).trans ih), Nat.pow_succ, Nat.mul_comm]

theorem mem_assignments (alphabet : List A) (n : Nat) (f : Fin n → A)
    (h : ∀ i, f i ∈ alphabet) : f ∈ assignments alphabet n := by
  induction n with
  | zero =>
    have he : f = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [assignments, he]
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0, h 0, List.mem_map.mpr ⟨fun i => f i.succ, ih _ (fun i => h i.succ), ?_⟩⟩
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp

/-- All syntactic descriptions. Their realizability can subsequently be
checked against the restrictions of a particular branch. -/
def candidates (k q c : Nat) : List (FreeOrbit k q c) :=
  (List.finRange k).flatMap fun col =>
    (assignments [false, true] k).flatMap fun above =>
      (assignments [false, true] k).flatMap fun below =>
        (assignments (PairOrbit.all c) q).flatMap fun axes =>
          (List.finRange (2 * c + 1)).map fun prec => ⟨col, above, below, axes, prec⟩

theorem mem_candidates (o : FreeOrbit k q c) : o ∈ candidates k q c := by
  rcases o with ⟨col, a, b, axes, prec⟩
  simp only [candidates, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  have bool_mem (f : Fin k → Bool) : f ∈ assignments [false, true] k :=
    mem_assignments _ _ _ (fun i => by cases f i <;> simp)
  exact ⟨col, a, bool_mem a, b, bool_mem b, axes, mem_assignments _ _ _ (fun i => PairOrbit.mem_all (axes i)),
    prec, rfl⟩

theorem candidates_length (k q c : Nat) :
    (candidates k q c).length = k * (2 ^ k * (2 ^ k * ((PairOrbit.all c).length ^ q * (2 * c + 1)))) := by
  have hconst : ∀ {α : Type} (xs : List α) (n : Nat),
      (xs.map fun _ => n).sum = xs.length * n := by
    intro α xs n
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  simp only [candidates, List.length_flatMap, List.length_map, List.length_finRange, hconst,
    assignments_length, List.length_cons, List.length_nil]
private def equalOrbit (x y : FreeOrbit k q c) : Bool :=
  (x.color == y.color) && (x.precSlot == y.precSlot) &&
    ((List.finRange k).all fun i => (x.above i == y.above i) && (x.below i == y.below i)) &&
    ((List.finRange q).all fun i => x.axisOrbit i == y.axisOrbit i)

private theorem equalOrbit_iff (x y : FreeOrbit k q c) : equalOrbit x y = true ↔ x = y := by
  simp only [equalOrbit, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨hc, hp⟩, hb⟩, ha⟩
    have hAbove := funext (fun i => (hb i).1)
    have hBelow := funext (fun i => (hb i).2)
    have hAxes := funext ha
    cases x
    cases y
    cases hc
    cases hp
    cases hAbove
    cases hBelow
    cases hAxes
    rfl
  · intro he
    subst y
    exact ⟨⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩

private instance : DecidableEq (FreeOrbit k q c) :=
  fun x y => decidable_of_bool (equalOrbit x y) (equalOrbit_iff x y)

private def distinct [DecidableEq A] : List A → List A
  | [] => []
  | a :: xs => if a ∈ xs then distinct xs else a :: distinct xs

private theorem mem_distinct [DecidableEq A] (x : A) (xs : List A) :
    x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · simp only [distinct, ha, ite_true, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun he => he.symm ▸ ha) id⟩
    · simp [distinct, ha, ih]

private theorem distinct_sublist [DecidableEq A] (xs : List A) : (distinct xs).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons a xs ih =>
    by_cases h : a ∈ xs
    · simpa [distinct, h] using ih.cons a
    · simpa [distinct, h] using ih.cons_cons a

private theorem distinct_nodup [DecidableEq A] (xs : List A) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · simpa [distinct, ha] using ih
    · simp [distinct, ha, ih, mem_distinct]

/-- The finite list passed to orbit pruning after validation. -/
def enumerate (valid : FreeOrbit k q c → Bool) : List (FreeOrbit k q c) :=
  distinct ((candidates k q c).filter valid)

theorem enumerate_nodup (valid : FreeOrbit k q c → Bool) : (enumerate valid).Nodup :=
  distinct_nodup _

theorem mem_enumerate (valid : FreeOrbit k q c → Bool) (o : FreeOrbit k q c) :
    o ∈ enumerate valid ↔ valid o = true := by
  simp only [enumerate, mem_distinct, List.mem_filter, mem_candidates, true_and]

theorem enumerate_length_le (valid : FreeOrbit k q c → Bool) :
    (enumerate valid).length ≤ (candidates k q c).length :=
  Nat.le_trans (distinct_sublist _).length_le (List.length_filter_le ..)

/-- The executable enumeration meets the semantic cover and inhabitation
requirements when the supplied checker recognizes the realized orbits. -/
theorem enumerate_correct (K : AxisConstants q c) (P : FreeProfile k q → Prop)
    (valid : FreeOrbit k q c → Bool)
    (correct : ∀ o, valid o = true ↔ ∃ x, P x ∧ freeOrbitOf K x = o) :
    ((enumerate valid).Nodup) ∧
      (∀ x, P x → freeOrbitOf K x ∈ enumerate valid) ∧
      (∀ o ∈ enumerate valid, ∃ x, P x ∧ freeOrbitOf K x = o) := by
  refine ⟨enumerate_nodup valid, ?_, ?_⟩
  · intro x hx
    exact (mem_enumerate valid _).mpr ((correct _).mpr ⟨x, hx, rfl⟩)
  · intro o ho
    exact (correct _).mp ((mem_enumerate valid _).mp ho)

end FO2PO.FreeOrbitEnumeration
