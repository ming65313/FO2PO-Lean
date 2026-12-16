import FO2PO.NormalForm

/-! A countable witness-closed submodel for the B1--B10 normal form. -/

namespace FO2PO.NormalForm

universe u

/-- A surjective enumeration permits repetition, including on finite models. -/
structure Enumeration (X : Type u) where
  get : Nat → X
  covers : ∀ x, ∃ n, get n = x

/-- The only existential responses needed in a submodel, for a fixed
clause and source. B10 obtains a witness independently of the source. -/
private def Response (M : ColoredOrder k) (c : Clause k) (x y : M.Domain) : Prop :=
  match c with
  | .b6 t targets => M.color x = t → M.color y ∈ targets ∧ M.lt x y
  | .b7 t targets => M.color x = t → M.color y ∈ targets ∧ M.lt y x
  | .b8 t targets => M.color x = t → M.color y ∈ targets ∧ Incomparable M x y
  | .b10 targets => M.color y ∈ targets
  | _ => True

private theorem response_exists {M : ColoredOrder k} {c : Clause k} (hc : Holds M c) (x : M.Domain) :
    ∃ y, Response M c x y := by
  classical
  cases c with
  | b6 t targets =>
    by_cases hx : M.color x = t
    · obtain ⟨y, hy⟩ := hc x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  | b7 t targets =>
    by_cases hx : M.color x = t
    · obtain ⟨y, hy⟩ := hc x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  | b8 t targets =>
    by_cases hx : M.color x = t
    · obtain ⟨y, hy⟩ := hc x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  | b10 targets => exact hc
  | _ => exact ⟨x, trivial⟩

private noncomputable def witness {I : Input} {M : ColoredOrder.{u} I.colors} (hM : Models I M)
    (i : Fin I.clauses.length) (x : M.Domain) : M.Domain :=
  Classical.choose (response_exists (hM I.clauses[i] (List.getElem_mem i.isLt)) x)

private theorem witness_is_response {I : Input} {M : ColoredOrder.{u} I.colors}
    (hM : Models I M) (i : Fin I.clauses.length) (x : M.Domain) :
    Response M I.clauses[i] x (witness hM i x) :=
  Classical.choose_spec (response_exists (hM I.clauses[i] (List.getElem_mem i.isLt)) x)

private def alphabet (I : Input) : Nat := I.clauses.length + 2

private theorem alphabet_pos (I : Input) : 0 < alphabet I := by
  simp [alphabet]

/-- A positive code chooses a clause and applies its witness function to the
element represented by the smaller quotient code. -/
private noncomputable def value {I : Input} {M : ColoredOrder.{u} I.colors} (hM : Models I M)
    (seed : M.Domain) : Nat → M.Domain
  | 0 => seed
  | n + 1 =>
    let x := value hM seed (n / alphabet I)
    if hi : n % alphabet I < I.clauses.length then
      witness hM ⟨n % alphabet I, hi⟩ x
    else x
termination_by n => n
decreasing_by
  exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

private theorem value_step {I : Input} {M : ColoredOrder.{u} I.colors} (hM : Models I M)
    (seed : M.Domain) (n : Nat) (i : Fin I.clauses.length) :
    value hM seed (alphabet I * n + i.val + 1) = witness hM i (value hM seed n) := by
  have hi : i.val < alphabet I := by
    unfold alphabet
    have := i.isLt
    omega
  have hrem : (alphabet I * n + i.val) % alphabet I = i.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hdiv : (alphabet I * n + i.val) / alphabet I = n := by
    rw [Nat.mul_add_div (alphabet_pos I), Nat.div_eq_of_lt hi, Nat.add_zero]
  rw [value]
  simp only [hdiv, hrem, dite_eq_left i.isLt]

/-- Restrict the domain of a colored order. Colors and the comparison
relation are inherited from the original model. -/
private def restrict (M : ColoredOrder.{u} k) (P : M.Domain → Prop)
    (hP : ∃ x, P x) : ColoredOrder.{u} k where
  Domain := {x : M.Domain // P x}
  nonempty := by
    obtain ⟨x, hx⟩ := hP
    exact ⟨⟨x, hx⟩⟩
  color x := M.color x.1
  lt x y := M.lt x.1 y.1
  irrefl x := M.irrefl x.1
  trans h h' := M.trans h h'

private theorem incomparable_restrict {M : ColoredOrder.{u} k} {P : M.Domain → Prop}
    {hP : ∃ x, P x} {x y : (restrict M P hP).Domain}
    (h : Incomparable M x.1 y.1) : Incomparable (restrict M P hP) x y :=
  ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩

private theorem models_restrict {I : Input} {M : ColoredOrder.{u} I.colors}
    (hM : Models I M) (P : M.Domain → Prop) (hP : ∃ x, P x)
    (closed : ∀ c ∈ I.clauses, ∀ x, P x → ∃ y, P y ∧ Response M c x y) :
    Models I (restrict M P hP) := by
  intro c hc
  have h := hM c hc
  have hw : ∀ x, P x → ∃ y, P y ∧ Response M c x y := closed c hc
  cases c with
  | b1 t =>
    intro x y hx hy
    exact Subtype.ext (h x.1 y.1 hx hy)
  | b2a t =>
    intro x y hx hy hne
    exact incomparable_restrict (h x.1 y.1 hx hy (fun e => hne (Subtype.ext e)))
  | b2b t s =>
    intro x y hx hy
    exact incomparable_restrict (h x.1 y.1 hx hy)
  | b3 t s => exact fun x y hx hy => h x.1 y.1 hx hy
  | b4 t s => exact fun x y hx hy => h x.1 y.1 hx hy
  | b5a t =>
    intro x y hx hy hne
    exact h x.1 y.1 hx hy (fun e => hne (Subtype.ext e))
  | b5b t s => exact fun x y hx hy => h x.1 y.1 hx hy
  | b6 t ts =>
    intro x hx
    obtain ⟨y, hy, hr⟩ := hw x.1 x.2
    exact ⟨⟨y, hy⟩, hr hx⟩
  | b7 t ts =>
    intro x hx
    obtain ⟨y, hy, hr⟩ := hw x.1 x.2
    exact ⟨⟨y, hy⟩, hr hx⟩
  | b8 t ts =>
    intro x hx
    obtain ⟨y, hy, hr⟩ := hw x.1 x.2
    have hxy := hr hx
    exact ⟨⟨y, hy⟩, hxy.1, incomparable_restrict hxy.2⟩
  | b9 xs => exact fun x => h x.1
  | b10 xs =>
    obtain ⟨x, hx⟩ := hP
    obtain ⟨y, hy, hr⟩ := hw x hx
    exact ⟨⟨y, hy⟩, hr⟩

/-- Satisfiability of a normal form is equivalent to satisfiability on a
countable model. Every existential clause is kept true by witness closure. -/
theorem satisfiable_iff_enumerated (I : Input) :
    Satisfiable.{u} I ↔
      ∃ M : ColoredOrder.{u} I.colors, Models I M ∧ Nonempty (Enumeration M.Domain) := by
  constructor
  · rintro ⟨M, hM⟩
    classical
    let seed := Classical.choice M.nonempty
    let P := fun x => ∃ n, value hM seed n = x
    have hP : ∃ x, P x := ⟨value hM seed 0, 0, rfl⟩
    refine ⟨restrict M P hP, models_restrict hM P hP ?_, ⟨?_⟩⟩
    · rintro c hc x ⟨n, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      let idx : Fin I.clauses.length := ⟨j, hj⟩
      refine ⟨witness hM idx (value hM seed n), ⟨alphabet I * n + idx.val + 1, value_step hM seed n idx⟩,
        witness_is_response hM idx _⟩
    · refine ⟨fun n => ⟨value hM seed n, n, rfl⟩, ?_⟩
      rintro ⟨x, n, hx⟩
      exact ⟨n, Subtype.ext hx⟩
  · rintro ⟨M, hM, _⟩
    exact ⟨M, hM⟩

end FO2PO.NormalForm
