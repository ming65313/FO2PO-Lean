import FO2PO.FiniteIndex
import FO2PO.FreeOrbitEnumeration

/-! Exact enumeration order of the mixed-radix index, including empty
factors. Coverage alone does not determine the order of emitted blocks. -/
namespace FO2PO.FiniteIndex

variable {α β : Type}

def rows (f : FiniteIndex α) := List.ofFn f.read

theorem rows_length (f : FiniteIndex α) : f.rows.length = f.count := List.length_ofFn

theorem rows_list (xs : List α) : (ofList xs).rows = xs := by
  apply List.ext_getElem (rows_length _)
  intro i h _
  simp only [rows, List.getElem_ofFn]
  rfl

theorem rows_map (f : FiniteIndex α) (g : α → β) :
    (f.map g).rows = f.rows.map g := by
  rw [rows, rows, List.map_ofFn]
  rfl

theorem rows_append (f g : FiniteIndex α) :
    (f.append g).rows = f.rows ++ g.rows := by
  change List.ofFn (Fin.addCases f.read g.read) = _
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    exact Fin.addCases_left ..
  · apply congrArg List.ofFn
    funext i
    exact Fin.addCases_right ..

private theorem grid (xs : List α) (ys : List β) (i j : Nat)
    (hi : i < xs.length) (hj : j < ys.length) :
    (xs.flatMap fun x => ys.map (Prod.mk x))[ys.length * i + j]? =
      some (xs[i], ys[j]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by simpa using hj),
        List.getElem?_map, List.getElem?_eq_getElem hj]
      rfl
    | succ i =>
      rw [Nat.mul_succ, List.getElem?_append_right (by rw [List.length_map]; omega),
        List.length_map, show ys.length*i+ys.length+j-ys.length = ys.length*i+j by omega]
      exact ih i (by simpa using hi)

theorem rows_prod (f : FiniteIndex α) (g : FiniteIndex β) :
    (f.prod g).rows = f.rows.flatMap fun x => g.rows.map (Prod.mk x) := by
  apply List.ext_getElem
  · simp [List.length_flatMap, List.map_const', List.sum_replicate_nat, rows_length, prod]
  intro i hi hj
  have h : i < f.count * g.count := by rwa [rows_length] at hi
  have pos : 0 < g.count := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, Nat.mul_zero] at h
    omega
  have a := (Nat.div_lt_iff_lt_mul pos).mpr h
  have b := Nat.mod_lt i pos
  have hit := grid f.rows g.rows (i / g.count) (i % g.count)
    (by rwa [rows_length]) (by rwa [rows_length])
  rw [show g.rows.length * (i / g.count) + i % g.count = i by rw [rows_length, Nat.div_add_mod], List.getElem?_eq_getElem hj] at hit
  rw [Option.some.inj hit]
  simp only [rows, List.getElem_ofFn]
  rfl

theorem rows_vectors (f : FiniteIndex α) (n : Nat) :
    (f.vectors n).rows = FreeOrbitEnumeration.assignments f.rows n := by
  induction n with
  | zero => simp [vectors, rows, List.ofFn_succ, FreeOrbitEnumeration.assignments]
  | succ n ih =>
    simp only [vectors, rows_map, rows_prod, ih, List.map_flatMap, List.map_map,
      Function.comp_def, FreeOrbitEnumeration.assignments]

end FO2PO.FiniteIndex
