import FO2PO.Reconstruction
import FO2PO.OrbitPairs

namespace FO2PO.Cuts

universe v w

open Reconstruction NormalForm

structure Chain (M : ColoredOrder k) where
  mem : M.Domain → Prop
  total : ∀ {s t}, mem s → mem t → s = t ∨ M.lt s t ∨ M.lt t s

namespace Chain

variable {M : ColoredOrder k} (S : Chain M)

abbrev Point := {s : M.Domain // S.mem s}

def Initial (C : S.Point → Prop) : Prop :=
  ∀ ⦃s t⦄, M.lt s.1 t.1 → C t → C s

def lo (x : M.Domain) (s : S.Point) : Prop := M.lt s.1 x
def hi (x : M.Domain) (s : S.Point) : Prop := ¬ M.lt x s.1
def before (s t : S.Point) : Prop := M.lt t.1 s.1
def through (s t : S.Point) : Prop := t.1 = s.1 ∨ M.lt t.1 s.1

theorem lo_initial (x : M.Domain) : S.Initial (S.lo x) :=
  fun {_ _} h h' => M.trans h h'

theorem hi_initial (x : M.Domain) : S.Initial (S.hi x) :=
  fun {_ _} h h' h'' => h' (M.trans h'' h)

theorem lo_le_hi (x : M.Domain) : Included (S.lo x) (S.hi x) :=
  fun {_} h h' => M.irrefl _ (M.trans h h')

theorem lo_mono {x y : M.Domain} (h : M.lt x y) : Included (S.lo x) (S.lo y) :=
  fun {_} h' => M.trans h' h

theorem hi_mono {x y : M.Domain} (h : M.lt x y) : Included (S.hi x) (S.hi y) :=
  fun {_} h' h'' => h' (M.trans h h'')

theorem hi_at_member (s t : S.Point) : S.hi s.1 t ↔ S.through s t := by
  rcases S.total t.2 s.2 with h | h | h
  · exact ⟨fun _ => Or.inl h, fun _ => h ▸ M.irrefl _⟩
  · exact ⟨fun _ => Or.inr h, fun _ h' => M.irrefl _ (M.trans h h')⟩
  · constructor
    · intro hn
      exact False.elim (hn h)
    · rintro (heq | h')
      · exact False.elim (M.irrefl _ (heq ▸ h))
      · exact False.elim (M.irrefl _ (M.trans h h'))

theorem adjacent_gap (s : S.Point) : Below (S.before s) (S.through s) :=
  ⟨fun {_} h => Or.inr h, s, Or.inl rfl, M.irrefl _⟩

theorem to_member (x : M.Domain) (s : S.Point) :
    M.lt x s.1 ↔ Included (S.hi x) (S.before s) := by
  classical
  constructor
  · intro h t ht
    rcases S.total t.2 s.2 with hts | hts | hst
    · exact False.elim (ht (hts ▸ h))
    · exact hts
    · exact False.elim (ht (M.trans h hst))
  · intro h
    by_cases hlt : M.lt x s.1
    · exact hlt
    · exact False.elim (M.irrefl _ (h hlt))

theorem from_member (x : M.Domain) (s : S.Point) :
    M.lt s.1 x ↔ Included (S.through s) (S.lo x) := by
  constructor
  · intro h t ht
    rcases ht with heq | hlt
    · change M.lt t.1 x
      rw [heq]
      exact h
    · exact M.trans hlt h
  · intro h
    exact h (x := s) (Or.inl rfl)

theorem incomparable_witness_iff (x : M.Domain) (outside : ¬ S.mem x) :
    (∃ s : S.Point, Incomparable M x s.1) ↔ Below (S.lo x) (S.hi x) := by
  constructor
  · rintro ⟨s, _, hxs, hsx⟩
    exact ⟨S.lo_le_hi x, s, hxs, hsx⟩
  · rintro ⟨_, s, hxs, hsx⟩
    exact ⟨s, fun heq => outside (heq ▸ s.2), hxs, hsx⟩

/-- The exact guard for an incomparable protected target, expressed through its
two adjacent cuts. -/
theorem incomparable_at_point (x : M.Domain) (s : S.Point) (hne : x ≠ s.1) :
    Incomparable M x s.1 ↔
      Included (S.lo x) (S.before s) ∧ Included (S.through s) (S.hi x) := by
  constructor
  · rintro ⟨_, hxs, hsx⟩
    constructor
    · intro t ht
      rcases S.total t.2 s.2 with h | h | h
      · exact False.elim (hsx (h ▸ ht))
      · exact h
      · exact False.elim (hsx (M.trans h ht))
    · intro t ht hxt
      rcases ht with h | h
      · exact hxs (h ▸ hxt)
      · exact hxs (M.trans hxt h)
  · rintro ⟨hl, hu⟩
    exact ⟨hne, hu (x := s) (Or.inl rfl), fun hsx => M.irrefl _ (hl (x := s) hsx)⟩

/-- Initial segments of an actual chain are linearly ordered by inclusion. -/
theorem initial_total {A B : S.Point → Prop} (hA : S.Initial A) (hB : S.Initial B) :
    Included A B ∨ Included B A := by
  classical
  by_cases h : Included A B
  · exact Or.inl h
  right
  have hex : ∃ t, A t ∧ ¬ B t := by
    by_cases hex : ∃ t, A t ∧ ¬ B t
    · exact hex
    · exact False.elim (h (fun {t} ht => by
        by_cases hb : B t
        · exact hb
        · exact False.elim (hex ⟨t, ht, hb⟩)))
  obtain ⟨t, hat, hbt⟩ := hex
  intro s hbs
  rcases S.total s.2 t.2 with heq | hst | hts
  · have e : s = t := Subtype.ext heq
    exact e.symm ▸ hat
  · exact hA hst hat
  · exact False.elim (hbt (hB hts hbs))

theorem union_initial {I : Type v} {C : I → S.Point → Prop} (h : ∀ i, S.Initial (C i)) :
    S.Initial (fun s => ∃ i, C i s) := by
  rintro s t hst ⟨i, hi⟩
  exact ⟨i, h i hst hi⟩

theorem inter_initial {I : Type v} {C : I → S.Point → Prop} (h : ∀ i, S.Initial (C i)) :
    S.Initial (fun s => ∀ i, C i s) := by
  intro s t hst ht i
  exact h i hst (ht i)

/-- A rectangle of inclusion requirements admits one common separator.
The union works even when the left family has no maximal cut. -/
theorem separator {I : Type v} {J : Type w} (A : I → S.Point → Prop) (B : J → S.Point → Prop)
    (hA : ∀ i, S.Initial (A i)) (h : ∀ i j, Included (A i) (B j)) :
    ∃ C : S.Point → Prop, S.Initial C ∧
      (∀ i, Included (A i) C) ∧ (∀ j, Included C (B j)) := by
  refine ⟨fun s => ∃ i, A i s, S.union_initial hA, ?_, ?_⟩
  · exact fun i {_} hi => ⟨i, hi⟩
  · rintro j s ⟨i, hi⟩
    exact h i j hi

abbrev Cut := {P : S.Point → Prop // S.Initial P}

private theorem same_cut {a b : S.Cut} (h₁ : Included a.1 b.1) (h₂ : Included b.1 a.1) :
    a = b := by
  apply Subtype.ext
  funext t
  exact propext ⟨fun h => h₁ (x := t) h, fun h => h₂ (x := t) h⟩

private theorem cut_lt_or_equal {a b : S.Cut} (h : Included a.1 b.1) :
    a = b ∨ Below a.1 b.1 := by
  classical
  by_cases hh : ∃ t : S.Point, b.1 t ∧ ¬ a.1 t
  · exact Or.inr ⟨h, hh⟩
  · left
    apply S.same_cut h
    intro t ht
    by_cases ht' : a.1 t
    · exact ht'
    · exact False.elim (hh ⟨t, ht, ht'⟩)

def cutOrder : OrbitPairs.AxisOrder S.Cut where
  lt a b := Below a.1 b.1
  irrefl _ := fun ⟨_, _, hp, hn⟩ => hn hp
  trans := fun {_ _ _} h h' => Below.of_right h h'.1
  total a b := by
    rcases S.initial_total a.2 b.2 with h | h
    · exact (S.cut_lt_or_equal h).elim Or.inl (fun hs => Or.inr (Or.inl hs))
    · exact (S.cut_lt_or_equal h).elim (fun heq => Or.inl heq.symm) (fun hs => Or.inr (Or.inr hs))

def pointBefore (s : S.Point) : S.Cut :=
  ⟨S.before s, S.lo_initial s.1⟩

def pointThrough (s : S.Point) : S.Cut :=
  ⟨S.through s, fun {a b} hab h => (S.hi_at_member s a).mp
    (S.hi_initial s.1 hab ((S.hi_at_member s b).mpr h))⟩

theorem point_cuts_adjacent (s : S.Point) :
    S.cutOrder.Gap .adjacent (S.pointBefore s) (S.pointThrough s) := by
  refine ⟨S.adjacent_gap s, ?_⟩
  rintro ⟨c, ⟨hbefore, t, ht, hnot⟩, ⟨hthrough, p, hp, hnotp⟩⟩
  have heq : t = s := by
    rcases hthrough ht with h | h
    · exact Subtype.ext h
    · exact False.elim (hnot h)
  apply hnotp
  rcases hp with h | h
  · have heq' : p = s := Subtype.ext h
    exact heq' ▸ heq ▸ ht
  · exact hbefore h

end Chain

end FO2PO.Cuts
