import FO2PO.NormalForm

namespace FO2PO.Sparse

/-- Three phases for ordinary points and one reserved slot per obligation. -/
def next (p : Fin 3) : Fin 3 :=
  ⟨(p.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

theorem phase_no_loop (p : Fin 3) : next p ≠ p := by
  intro h
  have hp := congrArg Fin.val h
  change (p.val + 1) % 3 = p.val at hp
  omega

theorem phase_no_two_cycle (p : Fin 3) : next (next p) ≠ p := by
  intro h
  have hp := congrArg Fin.val h
  change (((p.val + 1) % 3) + 1) % 3 = p.val at hp
  omega

def Uses (phase : D → Fin 3) (slot : D → Nat) (x : D) (obligation : Nat) (y : D) : Prop :=
  phase y = next (phase x) ∧ slot y = obligation

theorem same_pair_same_direction (phase : D → Fin 3) (slot : D → Nat)
    (h₁ : Uses phase slot x i y) (h₂ : Uses phase slot x j y) : i = j :=
  h₁.2.symm.trans h₂.2

theorem same_pair_no_reverse (phase : D → Fin 3) (slot : D → Nat)
    (h₁ : Uses phase slot x i y) (h₂ : Uses phase slot y j x) : False :=
  phase_no_two_cycle (phase x) (h₁.1 ▸ h₂.1.symm)

theorem same_point_no_request (phase : D → Fin 3) (slot : D → Nat)
    (h : Uses phase slot x i x) : False :=
  phase_no_loop (phase x) h.1.symm

/-- An unordered pair of ordinary points can serve at most one selected
off-diagonal request. -/
theorem unordered_pair_unique (phase : D → Fin 3) (slot : D → Nat)
    (h₁ : Uses phase slot x i y) (h₂ : Uses phase slot a j b)
    (hp : (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    x = a ∧ i = j ∧ y = b := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, same_pair_same_direction phase slot h₁ h₂, rfl⟩
  · exact (same_pair_no_reverse phase slot h₁ h₂).elim

end FO2PO.Sparse
