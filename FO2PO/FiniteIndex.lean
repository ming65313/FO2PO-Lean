import Init.Omega

/-! Index finite products directly, using quotient and remainder to select
components. Looking up an index does not construct any preceding entries. -/
namespace FO2PO

structure FiniteIndex (α : Type u) where
  count : Nat
  read : Fin count → α

namespace FiniteIndex

def Covers (f : FiniteIndex α) (x : α) : Prop := ∃ i, f.read i = x

def ofList (xs : List α) : FiniteIndex α := ⟨xs.length, xs.get⟩

theorem ofList_covers : (ofList xs).Covers x ↔ x ∈ xs := by
  constructor
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem i.isLt
  · intro h
    obtain ⟨i, bound, eq⟩ := List.getElem_of_mem h
    exact ⟨⟨i, bound⟩, eq⟩

def map (f : FiniteIndex α) (body : α → β) : FiniteIndex β :=
  ⟨f.count, fun i => body (f.read i)⟩

theorem map_covers {f : FiniteIndex α} {body : α → β} {y : β} : (f.map body).Covers y ↔ ∃ x, f.Covers x ∧ body x = y := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨f.read i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, eq⟩
    exact ⟨i, eq⟩

def append (f g : FiniteIndex α) : FiniteIndex α :=
  ⟨f.count + g.count, Fin.addCases f.read g.read⟩

theorem append_covers {f g : FiniteIndex α} {x : α} : (f.append g).Covers x ↔ f.Covers x ∨ g.Covers x := by
  constructor
  · rintro ⟨i, eq⟩
    have side (j : Fin (f.count + g.count)) :
        Fin.addCases f.read g.read j = x → f.Covers x ∨ g.Covers x := by
      refine Fin.addCases ?_ ?_ j
      · intro a h
        exact .inl ⟨a, by simpa only [Fin.addCases_left] using h⟩
      · intro a h
        exact .inr ⟨a, by simpa only [Fin.addCases_right] using h⟩
    exact side i eq
  · rintro (⟨i, eq⟩ | ⟨i, eq⟩)
    · exact ⟨i.castAdd g.count, by simpa [append] using eq⟩
    · exact ⟨i.natAdd f.count, by simpa [append] using eq⟩

private theorem positiveRight (i : Fin (a * b)) : 0 < b := by
  cases b with
  | zero => exact Fin.elim0 i
  | succ b => exact Nat.zero_lt_succ _

def prod (f : FiniteIndex α) (g : FiniteIndex β) : FiniteIndex (α × β) :=
  ⟨f.count * g.count, fun i =>
    let pos := positiveRight i
    (f.read ⟨i.val / g.count, (Nat.div_lt_iff_lt_mul pos).mpr i.isLt⟩,
      g.read ⟨i.val % g.count, Nat.mod_lt _ pos⟩)⟩

theorem prod_covers {f : FiniteIndex α} {g : FiniteIndex β} {x : α} {y : β} : (f.prod g).Covers (x, y) ↔ f.Covers x ∧ g.Covers y := by
  constructor
  · rintro ⟨i, eq⟩
    exact ⟨⟨_, congrArg Prod.fst eq⟩, ⟨_, congrArg Prod.snd eq⟩⟩
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    have pos : 0 < g.count := by have h := j.isLt; omega
    have bound : j.val + g.count * i.val < f.count * g.count := by
      calc
        j.val + g.count * i.val < g.count + g.count * i.val := Nat.add_lt_add_right j.isLt _
        _ = (i.val + 1) * g.count := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i.val]; omega
        _ ≤ f.count * g.count := Nat.mul_le_mul_right _ i.isLt
    refine ⟨⟨j.val + g.count * i.val, bound⟩, ?_⟩
    simp only [prod]
    apply Prod.ext
    · apply congrArg f.read
      apply Fin.ext
      exact (Nat.add_mul_div_left j.val i.val pos).trans (by simp [Nat.div_eq_of_lt j.isLt])
    · apply congrArg g.read
      apply Fin.ext
      exact (Nat.add_mul_mod_self_left j.val g.count i.val).trans (Nat.mod_eq_of_lt j.isLt)

theorem prod_covers_components {f : FiniteIndex α} {g : FiniteIndex β} {p : α × β} :
    (f.prod g).Covers p ↔ f.Covers p.1 ∧ g.Covers p.2 := by
  cases p
  exact prod_covers

def vectors (f : FiniteIndex α) : (n : Nat) → FiniteIndex (Fin n → α)
  | 0 => ⟨1, fun _ => Fin.elim0⟩
  | n + 1 => (f.prod (vectors f n)).map fun p => Fin.cases p.1 p.2

theorem vectors_covers (f : FiniteIndex α) (v : Fin n → α) :
    (f.vectors n).Covers v ↔ ∀ i, f.Covers (v i) := by
  induction n with
  | zero =>
    exact ⟨fun _ i => Fin.elim0 i, fun _ => ⟨⟨0, Nat.zero_lt_succ 0⟩, funext fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    simp only [vectors, map_covers]
    constructor
    · rintro ⟨⟨a, rest⟩, range, rfl⟩
      obtain ⟨head, tail⟩ := prod_covers.mp range
      exact Fin.cases (by simpa using head) (fun i => by simpa using (ih rest).mp tail i)
    · intro h
      refine ⟨(v 0, fun i => v i.succ), prod_covers.mpr ⟨h 0, (ih _).mpr (fun i => h i.succ)⟩, ?_⟩
      funext i
      exact Fin.cases (by simp) (fun j => by simp) i

@[simp] theorem vectors_count (f : FiniteIndex α) (n : Nat) : (f.vectors n).count = f.count ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [vectors, map, prod, ih, Nat.pow_succ, Nat.mul_comm]

/-- Finite records with sparse keys, updated in list order. -/
def assign [DecidableEq α] (choices : FiniteIndex β) (fallback : β) : List α → FiniteIndex (α → β)
  | [] => ofList [fun _ => fallback]
  | key :: rest => ((assign choices fallback rest).prod choices).map
      fun (tail, entry) query => if query = key then entry else tail query

theorem assign_cons_covers [DecidableEq α] {choices : FiniteIndex β} {fallback : β}
    {key : α} {rest : List α} {f : α → β} :
    (assign choices fallback (key :: rest)).Covers f ↔
      ∃ tail entry, (assign choices fallback rest).Covers tail ∧ choices.Covers entry ∧
        (fun query => if query = key then entry else tail query) = f := by
  simp only [assign, map_covers]
  constructor
  · rintro ⟨⟨tail, entry⟩, belongs, eq⟩
    obtain ⟨ht, he⟩ := prod_covers.mp belongs
    exact ⟨tail, entry, ht, he, eq⟩
  · rintro ⟨tail, entry, ht, he, eq⟩
    exact ⟨(tail, entry), prod_covers.mpr ⟨ht, he⟩, eq⟩

@[simp] theorem assign_count [DecidableEq α] (choices : FiniteIndex β) (fallback : β) (keys : List α) :
    (assign choices fallback keys).count = choices.count ^ keys.length := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    simp only [assign, map, prod, ih, List.length_cons, Nat.pow_succ]

end FiniteIndex

end FO2PO
