import Std

namespace FO2PO.OrbitPairs

universe u

structure AxisOrder (X : Type u) where
  lt : X → X → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  total : ∀ x y, x = y ∨ lt x y ∨ lt y x

namespace AxisOrder

variable {X : Type u} (O : AxisOrder X)

def le (a b : X) : Prop := a = b ∨ O.lt a b

theorem le_total (a b : X) : O.le a b ∨ O.le b a := by
  rcases O.total a b with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

theorem le_antisymm {a b : X} (ha : O.le a b) (hb : O.le b a) : a = b := by
  rcases ha with h | h
  · exact h
  rcases hb with h' | h'
  · exact h'.symm
  · exact False.elim (O.irrefl _ (O.trans h h'))

theorem lt_of_le_lt {a b c : X} (h : O.le a b) (h' : O.lt b c) : O.lt a c :=
  h.elim (fun heq => heq ▸ h') (fun hl => O.trans hl h')

theorem lt_of_lt_le {a b c : X} (h : O.lt a b) (h' : O.le b c) : O.lt a c :=
  h'.elim (fun heq => heq ▸ h) (O.trans h)

noncomputable def low (a b : X) : X :=
  by classical exact if O.le a b then a else b

noncomputable def high (a b : X) : X :=
  by classical exact if O.le a b then b else a

theorem low_left {a b : X} (h : O.le a b) : O.low a b = a := by
  simp [low, h]

theorem high_right {a b : X} (h : O.le a b) : O.high a b = b := by
  simp [high, h]

theorem low_right {a b : X} (h : O.le b a) : O.low a b = b := by
  classical
  by_cases h' : O.le a b
  · exact (O.low_left h').trans (O.le_antisymm h' h)
  · simp [low, h']

theorem high_left {a b : X} (h : O.le b a) : O.high a b = a := by
  classical
  by_cases h' : O.le a b
  · exact (O.high_right h').trans (O.le_antisymm h h')
  · simp [high, h']

theorem low_le_left (a b : X) : O.le (O.low a b) a := by
  rcases O.le_total a b with h | h
  · exact Or.inl (O.low_left h)
  · rw [O.low_right h]
    exact h

theorem low_le_right (a b : X) : O.le (O.low a b) b := by
  rcases O.le_total a b with h | h
  · rw [O.low_left h]
    exact h
  · exact Or.inl (O.low_right h)

theorem left_le_high (a b : X) : O.le a (O.high a b) := by
  rcases O.le_total a b with h | h
  · rw [O.high_right h]
    exact h
  · exact Or.inl (O.high_left h).symm

theorem right_le_high (a b : X) : O.le b (O.high a b) := by
  rcases O.le_total a b with h | h
  · exact Or.inl (O.high_right h).symm
  · rw [O.high_left h]
    exact h

theorem low_select {P : X → Prop} {a b : X} (ha : P a) (hb : P b) : P (O.low a b) := by
  rcases O.le_total a b with h | h
  · simpa only [O.low_left h] using ha
  · simpa only [O.low_right h] using hb

theorem high_select {P : X → Prop} {a b : X} (ha : P a) (hb : P b) : P (O.high a b) := by
  rcases O.le_total a b with h | h
  · simpa only [O.high_right h] using hb
  · simpa only [O.high_left h] using ha

def Between (a b : X) : Prop := ∃ c, O.lt a c ∧ O.lt c b

inductive GapKind where
  | equal | adjacent | withInterior
  deriving DecidableEq, Repr

def Gap (k : GapKind) (a b : X) : Prop :=
  match k with
  | .equal => a = b
  | .adjacent => O.lt a b ∧ ¬ O.Between a b
  | .withInterior => O.Between a b

private theorem adjacent_monotone {a b c d : X}
    (hab : O.Gap .adjacent a b) (hcd : O.Gap .adjacent c d) (hac : O.le a c) :
    O.le b d := by
  rcases O.total b d with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hab.2 ⟨d, O.lt_of_le_lt hac hcd.1, h⟩)

theorem gap_low {k : GapKind} {a b c d : X} (hab : O.Gap k a b) (hcd : O.Gap k c d) :
    O.Gap k (O.low a c) (O.low b d) := by
  cases k
  · change a = b at hab
    change c = d at hcd
    subst b
    subst d
    rfl
  · rcases O.le_total a c with h | h
    · simpa only [O.low_left h, O.low_left (O.adjacent_monotone hab hcd h)] using hab
    · simpa only [O.low_right h, O.low_right (O.adjacent_monotone hcd hab h)] using hcd
  · rcases O.le_total b d with h | h
    · obtain ⟨p, hl, hr⟩ := hab
      exact ⟨p, O.lt_of_le_lt (O.low_le_left a c) hl, (O.low_left h).symm ▸ hr⟩
    · obtain ⟨p, hl, hr⟩ := hcd
      exact ⟨p, O.lt_of_le_lt (O.low_le_right a c) hl, (O.low_right h).symm ▸ hr⟩

theorem gap_high {k : GapKind} {a b c d : X} (hab : O.Gap k a b) (hcd : O.Gap k c d) :
    O.Gap k (O.high a c) (O.high b d) := by
  cases k
  · change a = b at hab
    change c = d at hcd
    subst b
    subst d
    rfl
  · rcases O.le_total a c with h | h
    · simpa only [O.high_right h, O.high_right (O.adjacent_monotone hab hcd h)] using hcd
    · simpa only [O.high_left h, O.high_left (O.adjacent_monotone hcd hab h)] using hab
  · rcases O.le_total a c with h | h
    · obtain ⟨p, hl, hr⟩ := hcd
      exact ⟨p, (O.high_right h).symm ▸ hl, O.lt_of_lt_le hr (O.right_le_high b d)⟩
    · obtain ⟨p, hl, hr⟩ := hab
      exact ⟨p, (O.high_left h).symm ▸ hl, O.lt_of_lt_le hr (O.left_le_high b d)⟩

/-- The projected classes of two cuts and their equality/adjacency/interior
description stay fixed when the endpoints are minimized separately. -/
theorem coordinate_min {L U : X → Prop} {k : GapKind} {a b c d : X}
    (h₁ : L a ∧ U b ∧ O.Gap k a b) (h₂ : L c ∧ U d ∧ O.Gap k c d) :
    L (O.low a c) ∧ U (O.low b d) ∧ O.Gap k (O.low a c) (O.low b d) :=
  ⟨O.low_select h₁.1 h₂.1, O.low_select h₁.2.1 h₂.2.1, O.gap_low h₁.2.2 h₂.2.2⟩

theorem coordinate_max {L U : X → Prop} {k : GapKind} {a b c d : X}
    (h₁ : L a ∧ U b ∧ O.Gap k a b) (h₂ : L c ∧ U d ∧ O.Gap k c d) :
    L (O.high a c) ∧ U (O.high b d) ∧ O.Gap k (O.high a c) (O.high b d) :=
  ⟨O.high_select h₁.1 h₂.1, O.high_select h₁.2.1 h₂.2.1, O.gap_high h₁.2.2 h₂.2.2⟩

/-- Two lower bounds met separately by pairs in one description have a
common pair. The upper-bound version uses coordinatewise minimum. -/
theorem pair_lower_bounds {L U : X → Prop} {k : GapKind} {p q : X}
    (left : ∃ a b, L a ∧ U b ∧ O.Gap k a b ∧ O.le p a)
    (right : ∃ a b, L a ∧ U b ∧ O.Gap k a b ∧ O.le q b) :
    ∃ a b, L a ∧ U b ∧ O.Gap k a b ∧ O.le p a ∧ O.le q b := by
  obtain ⟨a, b, ha, hb, h₁, hp⟩ := left
  obtain ⟨c, d, hc, hd, h₂, hq⟩ := right
  obtain ⟨hl, hu, hg⟩ := O.coordinate_max ⟨ha, hb, h₁⟩ ⟨hc, hd, h₂⟩
  refine ⟨O.high a c, O.high b d, hl, hu, hg, ?_, ?_⟩
  · exact hp.elim (fun h => h ▸ O.left_le_high a c)
      (fun h => Or.inr (O.lt_of_lt_le h (O.left_le_high a c)))
  · exact hq.elim (fun h => h ▸ O.right_le_high b d)
      (fun h => Or.inr (O.lt_of_lt_le h (O.right_le_high b d)))

theorem pair_upper_bounds {L U : X → Prop} {k : GapKind} {p q : X}
    (left : ∃ a b, L a ∧ U b ∧ O.Gap k a b ∧ O.le a p)
    (right : ∃ a b, L a ∧ U b ∧ O.Gap k a b ∧ O.le b q) :
    ∃ a b, L a ∧ U b ∧ O.Gap k a b ∧ O.le a p ∧ O.le b q := by
  obtain ⟨a, b, ha, hb, h₁, hp⟩ := left
  obtain ⟨c, d, hc, hd, h₂, hq⟩ := right
  obtain ⟨hl, hu, hg⟩ := O.coordinate_min ⟨ha, hb, h₁⟩ ⟨hc, hd, h₂⟩
  refine ⟨O.low a c, O.low b d, hl, hu, hg, ?_, ?_⟩
  · exact hp.elim (fun h => h ▸ O.low_le_left a c)
      (fun h => Or.inr (O.lt_of_le_lt (O.low_le_left a c) h))
  · exact hq.elim (fun h => h ▸ O.low_le_right b d)
      (fun h => Or.inr (O.lt_of_le_lt (O.low_le_right b d) h))

end AxisOrder

end FO2PO.OrbitPairs
