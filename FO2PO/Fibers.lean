import FO2PO.NormalForm

namespace FO2PO.NormalForm

universe u v

structure Fibers {k : Nat} (M : ColoredOrder.{u} k) where
  Point : M.Domain → Type v
  nonempty : ∀ a, Nonempty (Point a)
  lt : ∀ a, Point a → Point a → Prop
  irrefl : ∀ a p, ¬ lt a p p
  trans : ∀ a {p q r}, lt a p q → lt a q r → lt a p r

namespace Fibers

variable {M : ColoredOrder k} (F : Fibers M)

def sumLt (p q : Sigma F.Point) : Prop :=
  M.lt p.1 q.1 ∨ ∃ h : p.1 = q.1, F.lt q.1 (h ▸ p.2) q.2

theorem sumLt_irrefl (p : Sigma F.Point) : ¬ F.sumLt p p := by
  rintro (h | ⟨h, h'⟩)
  · exact M.irrefl _ h
  · exact F.irrefl _ _ h'

theorem sumLt_trans {p q r : Sigma F.Point}
    (hp : F.sumLt p q) (hq : F.sumLt q r) : F.sumLt p r := by
  rcases p with ⟨a, p⟩
  rcases q with ⟨b, q⟩
  rcases r with ⟨c, r⟩
  rcases hp with h | ⟨h, h'⟩ <;> rcases hq with g | ⟨g, g'⟩
  · exact Or.inl (M.trans h g)
  · change b = c at g
    subst c
    exact Or.inl h
  · change a = b at h
    subst b
    exact Or.inl g
  · change a = b at h
    change b = c at g
    subst b
    subst c
    exact Or.inr ⟨rfl, F.trans _ h' g'⟩

def sum : ColoredOrder k where
  Domain := Sigma F.Point
  nonempty := by
    obtain ⟨a⟩ := M.nonempty
    obtain ⟨p⟩ := F.nonempty a
    exact ⟨⟨a, p⟩⟩
  color p := M.color p.1
  lt := F.sumLt
  irrefl := F.sumLt_irrefl
  trans := F.sumLt_trans

theorem between_fibers {p q : F.sum.Domain} (h : p.1 ≠ q.1) :
    F.sum.lt p q ↔ M.lt p.1 q.1 := by
  constructor
  · rintro (lt | ⟨heq, _⟩)
    · exact lt
    · exact False.elim (h heq)
  · exact Or.inl

theorem incomparable_lifts {p q : F.sum.Domain} (h : Incomparable M p.1 q.1) :
    Incomparable F.sum p q := by
  refine ⟨fun heq => h.1 (congrArg Sigma.fst heq), ?_, ?_⟩
  · exact fun hl => h.2.1 ((F.between_fibers h.1).mp hl)
  · exact fun hl => h.2.2 ((F.between_fibers h.1.symm).mp hl)

end Fibers

end FO2PO.NormalForm
