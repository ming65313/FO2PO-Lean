import FO2PO.ModelPrep
import FO2PO.Separators
import FO2PO.OrbitSemantics

namespace FO2PO.CutOrbits

open FO2PO.ModelPrep FO2PO.Reconstruction FO2PO.OrbitPairs FO2PO.OrbitPruning

/-! ### 1. Cuts of `(List Bool, treeLt)` and the 5-kind classification -/

/-- An initial segment (Dedekind cut) of the countable dense linear order `(List Bool, treeLt)`. -/
def TreeInitial (C : List Bool → Prop) : Prop :=
  ∀ ⦃x y : List Bool⦄, treeLt x y → C y → C x

/-- A cut of `(List Bool, treeLt)`. -/
abbrev TreeCut := { C : List Bool → Prop // TreeInitial C }

namespace TreeCut

def empty : TreeCut := ⟨fun _ => False, fun _ _ _ h => h⟩
def full : TreeCut := ⟨fun _ => True, fun _ _ _ _ => trivial⟩
def before (p : List Bool) : TreeCut := ⟨fun x => treeLt x p, fun _ _ h1 h2 => treeLt_trans h1 h2⟩
def through (p : List Bool) : TreeCut :=
  ⟨fun x => x = p ∨ treeLt x p, fun _ _ h1 h2 =>
    h2.elim (fun heq => Or.inr (heq ▸ h1)) (fun h => Or.inr (treeLt_trans h1 h))⟩

theorem ext {A B : TreeCut} (h : ∀ x, A.1 x ↔ B.1 x) : A = B := by
  apply Subtype.ext
  funext x
  exact propext (h x)

theorem included_total (A B : TreeCut) : Included A.1 B.1 ∨ Included B.1 A.1 := by
  classical
  by_cases h : Included A.1 B.1
  · exact Or.inl h
  · right
    have hex : ∃ t, A.1 t ∧ ¬ B.1 t := Classical.byContradiction fun hno =>
      h (fun {t} ht => Classical.byContradiction fun hnb => hno ⟨t, ht, hnb⟩)
    obtain ⟨t, hat, hbt⟩ := hex
    intro s hbs
    rcases treeLt_total s t with rfl | hst | hts
    · exact hat
    · exact A.2 hst hat
    · exact False.elim (hbt (B.2 hts hbs))

theorem eq_or_below {A B : TreeCut} (h : Included A.1 B.1) : A = B ∨ Below A.1 B.1 := by
  classical
  by_cases hh : ∃ t, B.1 t ∧ ¬ A.1 t
  · exact Or.inr ⟨h, hh⟩
  · left
    exact ext fun t => ⟨fun ha => h ha, fun hb => Classical.byContradiction fun hna => hh ⟨t, hb, hna⟩⟩

end TreeCut

/-- Strict linear order on `TreeCut` given by strict inclusion `Below`. -/
def treeCutOrder : AxisOrder TreeCut where
  lt A B := Below A.1 B.1
  irrefl _ := fun ⟨_, _, hp, hn⟩ => hn hp
  trans := fun {_ _ _} h1 h2 => Below.of_right h1 h2.1
  total A B := by
    rcases TreeCut.included_total A B with h | h
    · exact (TreeCut.eq_or_below h).elim Or.inl (fun hs => Or.inr (Or.inl hs))
    · exact (TreeCut.eq_or_below h).elim (fun heq => Or.inl heq.symm) (fun hs => Or.inr (Or.inr hs))

theorem treeCutOrder_le_iff {A B : TreeCut} : treeCutOrder.le A B ↔ Included A.1 B.1 := by
  constructor
  · rintro (rfl | h)
    · exact fun {_} ha => ha
    · exact h.1
  · intro h
    rcases TreeCut.eq_or_below h with rfl | hb
    · exact Or.inl rfl
    · exact Or.inr hb

theorem treeCut_empty_le (A : TreeCut) : treeCutOrder.le TreeCut.empty A :=
  treeCutOrder_le_iff.mpr (fun {_} h => False.elim h)

theorem treeCut_le_full (A : TreeCut) : treeCutOrder.le A TreeCut.full :=
  treeCutOrder_le_iff.mpr (fun {_} _ => trivial)

theorem treeCut_before_lt_through (p : List Bool) :
    treeCutOrder.lt (TreeCut.before p) (TreeCut.through p) :=
  ⟨fun {_} h => Or.inr h, p, Or.inl rfl, treeLt_irrefl p⟩

theorem treeCut_before_lt_before_iff {p q : List Bool} :
    treeCutOrder.lt (TreeCut.before p) (TreeCut.before q) ↔ treeLt p q := by
  constructor
  · rintro ⟨hinc, x, hxq, hnxp⟩
    rcases treeLt_total p q with rfl | hpq | hqp
    · exact False.elim (hnxp hxq)
    · exact hpq
    · exact False.elim (treeLt_irrefl q (hinc hqp))
  · intro hpq
    exact ⟨fun {_} h => treeLt_trans h hpq, p, hpq, treeLt_irrefl p⟩

theorem treeCut_through_lt_through_iff {p q : List Bool} :
    treeCutOrder.lt (TreeCut.through p) (TreeCut.through q) ↔ treeLt p q := by
  constructor
  · rintro ⟨hinc, x, hxq, hnxp⟩
    rcases treeLt_total p q with rfl | hpq | hqp
    · exact False.elim (hnxp hxq)
    · exact hpq
    · rcases hinc (Or.inl rfl) with rfl | hpq
      · exact False.elim (treeLt_irrefl p hqp)
      · exact False.elim (treeLt_irrefl p (treeLt_trans hpq hqp))
  · intro hpq
    refine ⟨fun {x} hx => hx.elim (fun heq => Or.inr (heq ▸ hpq)) (fun h => Or.inr (treeLt_trans h hpq)),
      q, Or.inl rfl, fun h => ?_⟩
    rcases h with rfl | hqp
    · exact treeLt_irrefl q hpq
    · exact treeLt_irrefl p (treeLt_trans hpq hqp)

theorem treeCut_before_inj {p q : List Bool} (h : TreeCut.before p = TreeCut.before q) : p = q := by
  rcases treeLt_total p q with rfl | hpq | hqp
  · rfl
  · exact False.elim (treeCutOrder.irrefl _ (h ▸ treeCut_before_lt_before_iff.mpr hpq))
  · exact False.elim (treeCutOrder.irrefl _ (h ▸ treeCut_before_lt_before_iff.mpr hqp))

theorem treeCut_through_inj {p q : List Bool} (h : TreeCut.through p = TreeCut.through q) : p = q := by
  rcases treeLt_total p q with rfl | hpq | hqp
  · rfl
  · exact False.elim (treeCutOrder.irrefl _ (h ▸ treeCut_through_lt_through_iff.mpr hpq))
  · exact False.elim (treeCutOrder.irrefl _ (h ▸ treeCut_through_lt_through_iff.mpr hqp))

theorem treeCut_before_ne_through (p q : List Bool) : TreeCut.before p ≠ TreeCut.through q := by
  intro h
  have hmem : (TreeCut.before p).1 q := by rw [h]; exact Or.inl rfl
  obtain ⟨r, hqr, hrp⟩ := treeLt_dense hmem
  have hr : (TreeCut.through q).1 r := by rw [← h]; exact hrp
  rcases hr with rfl | hrq
  · exact treeLt_irrefl r hqr
  · exact treeLt_irrefl q (treeLt_trans hqr hrq)

theorem treeCut_through_lt_before_iff {p q : List Bool} :
    treeCutOrder.lt (TreeCut.through p) (TreeCut.before q) ↔ treeLt p q := by
  constructor
  · rintro ⟨hinc, _⟩
    exact hinc (Or.inl rfl)
  · intro hpq
    obtain ⟨r, hpr, hrq⟩ := treeLt_dense hpq
    refine ⟨fun {x} hx => hx.elim (fun heq => heq ▸ hpq) (fun h => treeLt_trans h hpq),
      r, hrq, fun h => ?_⟩
    rcases h with rfl | hrp
    · exact treeLt_irrefl r hpr
    · exact treeLt_irrefl p (treeLt_trans hpr hrp)

theorem treeCut_before_lt_through_iff {p q : List Bool} :
    treeCutOrder.lt (TreeCut.before p) (TreeCut.through q) ↔ p = q ∨ treeLt p q := by
  constructor
  · rintro ⟨hinc, x, hxq, hnxp⟩
    rcases treeLt_total p q with rfl | hpq | hqp
    · exact Or.inl rfl
    · exact Or.inr hpq
    · obtain ⟨r, hqr, hrp⟩ := treeLt_dense hqp
      have hr : (TreeCut.through q).1 r := hinc hrp
      rcases hr with rfl | hrq
      · exact False.elim (treeLt_irrefl r hqr)
      · exact False.elim (treeLt_irrefl q (treeLt_trans hqr hrq))
  · rintro (rfl | hpq)
    · exact treeCut_before_lt_through p
    · exact treeCutOrder.trans (treeCut_before_lt_through p) (treeCut_through_lt_through_iff.mpr hpq)

theorem treeCut_mem_iff_through_le (C : TreeCut) (p : List Bool) :
    C.1 p ↔ treeCutOrder.le (TreeCut.through p) C := by
  rw [treeCutOrder_le_iff]
  constructor
  · intro hp x hx
    rcases hx with rfl | hxp
    · exact hp
    · exact C.2 hxp hp
  · intro h; exact h (Or.inl rfl)

theorem treeCut_not_mem_iff_le_before (C : TreeCut) (p : List Bool) :
    ¬ C.1 p ↔ treeCutOrder.le C (TreeCut.before p) := by
  rw [treeCutOrder_le_iff]
  constructor
  · intro hnp x hx
    rcases treeLt_total x p with rfl | hxp | hpx
    · exact False.elim (hnp hx)
    · exact hxp
    · exact False.elim (hnp (C.2 hpx hx))
  · intro h hp; exact treeLt_irrefl p (h hp)

/-- Exact characterization of adjacent cuts on `(List Bool, treeLt)`:
two cuts are adjacent if and only if they are `(before p, through p)` for some point `p`. -/
theorem treeCut_adjacent_iff {A B : TreeCut} :
    treeCutOrder.Gap .adjacent A B ↔ ∃ p : List Bool, A = TreeCut.before p ∧ B = TreeCut.through p := by
  constructor
  · rintro ⟨⟨hinc, p, hBp, hnAp⟩, hno⟩
    have hAle : treeCutOrder.le A (TreeCut.before p) := (treeCut_not_mem_iff_le_before A p).mp hnAp
    have hTle : treeCutOrder.le (TreeCut.through p) B := (treeCut_mem_iff_through_le B p).mp hBp
    have hBT : treeCutOrder.lt (TreeCut.before p) (TreeCut.through p) := treeCut_before_lt_through p
    have hAeq : A = TreeCut.before p := by
      rcases hAle with rfl | hlt
      · rfl
      · exact False.elim (hno ⟨TreeCut.before p, hlt, treeCutOrder.lt_of_lt_le hBT hTle⟩)
    have hBeq : B = TreeCut.through p := by
      rcases hTle with rfl | hlt
      · rfl
      · exact False.elim (hno ⟨TreeCut.through p, treeCutOrder.lt_of_le_lt hAle hBT, hlt⟩)
    exact ⟨p, hAeq, hBeq⟩
  · rintro ⟨p, rfl, rfl⟩
    refine ⟨treeCut_before_lt_through p, ?_⟩
    rintro ⟨C, ⟨_, x, hCx, hnxp⟩, ⟨_, y, hyt, hnCy⟩⟩
    have hpx : p = x ∨ treeLt p x := by
      rcases treeLt_total x p with rfl | hxp | hpx
      · exact Or.inl rfl
      · exact False.elim (hnxp hxp)
      · exact Or.inr hpx
    have hCp : C.1 p := hpx.elim (fun heq => heq ▸ hCx) (fun h => C.2 h hCx)
    rcases hyt with rfl | hyp
    · exact hnCy hCp
    · exact hnCy (C.2 hyp hCp)

/-- The five kinds of Dedekind cuts of a dense linear order without endpoints. -/
inductive CutKind where
  | empty | full | beforePoint | throughPoint | irrational
  deriving DecidableEq, Repr

def CutKind.all : List CutKind := [.empty, .full, .beforePoint, .throughPoint, .irrational]

theorem CutKind.mem_all (k : CutKind) : k ∈ CutKind.all := by
  cases k <;> simp [CutKind.all]

def CutKind.matches (k : CutKind) (C : TreeCut) : Prop :=
  match k with
  | .empty => C = TreeCut.empty
  | .full => C = TreeCut.full
  | .beforePoint => ∃ p, C = TreeCut.before p
  | .throughPoint => ∃ p, C = TreeCut.through p
  | .irrational =>
      (∃ x, C.1 x) ∧ (∃ y, ¬ C.1 y) ∧
      (∀ p, C ≠ TreeCut.before p) ∧ (∀ p, C ≠ TreeCut.through p)

noncomputable def cutKindOf (C : TreeCut) : CutKind := by
  classical
  exact if C = TreeCut.empty then .empty
    else if C = TreeCut.full then .full
    else if ∃ p, C = TreeCut.before p then .beforePoint
    else if ∃ p, C = TreeCut.through p then .throughPoint
    else .irrational

theorem cutKindOf_matches (C : TreeCut) : (cutKindOf C).matches C := by
  classical
  unfold cutKindOf
  by_cases h1 : C = TreeCut.empty
  · simp [h1, CutKind.matches]
  · simp only [h1, ite_false]
    by_cases h2 : C = TreeCut.full
    · simp [h2, CutKind.matches]
    · simp only [h2, ite_false]
      by_cases h3 : ∃ p, C = TreeCut.before p
      · simp [h3, CutKind.matches]
      · simp only [h3, ite_false]
        by_cases h4 : ∃ p, C = TreeCut.through p
        · simp [h4, CutKind.matches]
        · simp only [h4, ite_false, CutKind.matches]
          refine ⟨?_, ?_, fun p hp => h3 ⟨p, hp⟩, fun p hp => h4 ⟨p, hp⟩⟩
          · exact Classical.byContradiction fun hno =>
              h1 (TreeCut.ext fun x => ⟨fun hx => False.elim (hno ⟨x, hx⟩), False.elim⟩)
          · exact Classical.byContradiction fun hno =>
              h2 (TreeCut.ext fun x => ⟨fun _ => trivial, fun _ =>
                Classical.byContradiction fun hnx => hno ⟨x, hnx⟩⟩)

theorem treeCut_before_ne_empty (p : List Bool) : TreeCut.before p ≠ TreeCut.empty := by
  intro h
  obtain ⟨q, hqp⟩ := treeLt_no_min p
  have : (TreeCut.empty).1 q := h ▸ hqp
  exact this

theorem treeCut_before_ne_full (p : List Bool) : TreeCut.before p ≠ TreeCut.full := by
  intro h
  have : (TreeCut.before p).1 p := by rw [h]; trivial
  exact treeLt_irrefl p this

theorem treeCut_through_ne_empty (p : List Bool) : TreeCut.through p ≠ TreeCut.empty := by
  intro h
  have : (TreeCut.empty).1 p := h ▸ (Or.inl rfl : (TreeCut.through p).1 p)
  exact this

theorem treeCut_through_ne_full (p : List Bool) : TreeCut.through p ≠ TreeCut.full := by
  intro h
  obtain ⟨q, hpq⟩ := treeLt_no_max p
  have hq : (TreeCut.through p).1 q := by rw [h]; trivial
  rcases hq with rfl | hqp
  · exact treeLt_irrefl q hpq
  · exact treeLt_irrefl p (treeLt_trans hpq hqp)

theorem treeCut_empty_ne_full : TreeCut.empty ≠ TreeCut.full := by
  intro h
  have : (TreeCut.empty).1 [] := by rw [h]; trivial
  exact this

theorem cutKind_unique {k₁ k₂ : CutKind} {C : TreeCut}
    (h1 : k₁.matches C) (h2 : k₂.matches C) : k₁ = k₂ := by
  cases k₁ <;> cases k₂ <;> simp only [CutKind.matches] at h1 h2
  all_goals try rfl
  · exact False.elim (treeCut_empty_ne_full (h1.symm.trans h2))
  · obtain ⟨p, hp⟩ := h2; exact False.elim (treeCut_before_ne_empty p (hp.symm.trans h1))
  · obtain ⟨p, hp⟩ := h2; exact False.elim (treeCut_through_ne_empty p (hp.symm.trans h1))
  · obtain ⟨⟨x, hx⟩, _⟩ := h2; rw [h1] at hx; exact False.elim hx
  · exact False.elim (treeCut_empty_ne_full (h2.symm.trans h1))
  · obtain ⟨p, hp⟩ := h2; exact False.elim (treeCut_before_ne_full p (hp.symm.trans h1))
  · obtain ⟨p, hp⟩ := h2; exact False.elim (treeCut_through_ne_full p (hp.symm.trans h1))
  · obtain ⟨_, ⟨y, hny⟩, _⟩ := h2; rw [h1] at hny; exact False.elim (hny trivial)
  · obtain ⟨p, hp⟩ := h1; exact False.elim (treeCut_before_ne_empty p (hp.symm.trans h2))
  · obtain ⟨p, hp⟩ := h1; exact False.elim (treeCut_before_ne_full p (hp.symm.trans h2))
  · obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2
    exact False.elim (treeCut_before_ne_through p q (hp.symm.trans hq))
  · obtain ⟨p, hp⟩ := h1; exact False.elim (h2.2.2.1 p hp)
  · obtain ⟨p, hp⟩ := h1; exact False.elim (treeCut_through_ne_empty p (hp.symm.trans h2))
  · obtain ⟨p, hp⟩ := h1; exact False.elim (treeCut_through_ne_full p (hp.symm.trans h2))
  · obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2
    exact False.elim (treeCut_before_ne_through q p (hq.symm.trans hp))
  · obtain ⟨p, hp⟩ := h1; exact False.elim (h2.2.2.2 p hp)
  · obtain ⟨⟨x, hx⟩, _⟩ := h1; rw [h2] at hx; exact False.elim hx
  · obtain ⟨_, ⟨y, hny⟩, _⟩ := h1; rw [h2] at hny; exact False.elim (hny trivial)
  · obtain ⟨p, hp⟩ := h2; exact False.elim (h1.2.2.1 p hp)
  · obtain ⟨p, hp⟩ := h2; exact False.elim (h1.2.2.2 p hp)

theorem cutKindOf_eq_iff {k : CutKind} {C : TreeCut} :
    cutKindOf C = k ↔ k.matches C :=
  ⟨fun h => h ▸ cutKindOf_matches C, fun h => cutKind_unique (cutKindOf_matches C) h⟩

/-! ### 2. Order automorphisms of `(List Bool, treeLt)` and Cut-Tuple Homogeneity -/

/-- An order automorphism of the countable dense linear order `(List Bool, treeLt)`. -/
structure OrderAuto where
  toFun : List Bool → List Bool
  invFun : List Bool → List Bool
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_lt : ∀ x y, treeLt x y ↔ treeLt (toFun x) (toFun y)

namespace OrderAuto

def id : OrderAuto where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_lt _ _ := Iff.rfl

def symm (φ : OrderAuto) : OrderAuto where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_lt x y := by
    have := φ.map_lt (φ.invFun x) (φ.invFun y)
    rw [φ.right_inv, φ.right_inv] at this
    exact this.symm

theorem inv_map_lt (φ : OrderAuto) (x y : List Bool) :
    treeLt x y ↔ treeLt (φ.invFun x) (φ.invFun y) :=
  φ.symm.map_lt x y

/-- Induced action of an order automorphism on Dedekind cuts. -/
def actCut (φ : OrderAuto) (C : TreeCut) : TreeCut :=
  ⟨fun y => C.1 (φ.invFun y), fun _ _ hxy hy => C.2 ((φ.inv_map_lt _ _).mp hxy) hy⟩

theorem actCut_included (φ : OrderAuto) (A B : TreeCut) :
    Included (φ.actCut A).1 (φ.actCut B).1 ↔ Included A.1 B.1 := by
  constructor
  · intro h x hx
    have : (φ.actCut A).1 (φ.toFun x) := by simp [actCut, φ.left_inv, hx]
    have hb := h this
    simpa [actCut, φ.left_inv] using hb
  · intro h y hy
    exact h hy

theorem actCut_below (φ : OrderAuto) (A B : TreeCut) :
    Below (φ.actCut A).1 (φ.actCut B).1 ↔ Below A.1 B.1 := by
  constructor
  · rintro ⟨hinc, y, hBy, hnAy⟩
    exact ⟨(φ.actCut_included A B).mp hinc, φ.invFun y, hBy, hnAy⟩
  · rintro ⟨hinc, x, hBx, hnAx⟩
    refine ⟨(φ.actCut_included A B).mpr hinc, φ.toFun x, ?_, ?_⟩
    · simpa [actCut, φ.left_inv] using hBx
    · simpa [actCut, φ.left_inv] using hnAx

theorem actCut_before (φ : OrderAuto) (p : List Bool) :
    φ.actCut (TreeCut.before p) = TreeCut.before (φ.toFun p) := by
  apply TreeCut.ext; intro y
  change treeLt (φ.invFun y) p ↔ treeLt y (φ.toFun p)
  have := φ.map_lt (φ.invFun y) p
  rwa [φ.right_inv] at this

theorem actCut_through (φ : OrderAuto) (p : List Bool) :
    φ.actCut (TreeCut.through p) = TreeCut.through (φ.toFun p) := by
  apply TreeCut.ext; intro y
  change φ.invFun y = p ∨ treeLt (φ.invFun y) p ↔ y = φ.toFun p ∨ treeLt y (φ.toFun p)
  have h1 : φ.invFun y = p ↔ y = φ.toFun p :=
    ⟨fun h => by rw [← h, φ.right_inv], fun h => by rw [h, φ.left_inv]⟩
  have h2 : treeLt (φ.invFun y) p ↔ treeLt y (φ.toFun p) := by
    have := φ.map_lt (φ.invFun y) p; rwa [φ.right_inv] at this
  exact or_congr h1 h2

end OrderAuto

/-- Two finite tuples of cuts have the same relative order, 5-kind classification, and
adjacency pairing. -/
structure SameCutTuple {m : Nat} (C D : Fin m → TreeCut) : Prop where
  le_iff : ∀ i j, Included (C i).1 (C j).1 ↔ Included (D i).1 (D j).1
  kind_eq : ∀ i, cutKindOf (C i) = cutKindOf (D i)
  adj_iff : ∀ i j, treeCutOrder.Gap .adjacent (C i) (C j) ↔ treeCutOrder.Gap .adjacent (D i) (D j)

theorem SameCutTuple.symm {m : Nat} {C D : Fin m → TreeCut} (h : SameCutTuple C D) :
    SameCutTuple D C where
  le_iff i j := (h.le_iff i j).symm
  kind_eq i := (h.kind_eq i).symm
  adj_iff i j := (h.adj_iff i j).symm

theorem SameCutTuple.lt_iff {m : Nat} {C D : Fin m → TreeCut} (h : SameCutTuple C D) (i j : Fin m) :
    treeCutOrder.lt (C i) (C j) ↔ treeCutOrder.lt (D i) (D j) := by
  have hle := h.le_iff i j
  have hge := h.le_iff j i
  constructor
  · intro hlt
    rcases treeCutOrder.total (D i) (D j) with heq | hlt' | hgt'
    · exfalso
      have : Included (C j).1 (C i).1 := hge.mpr (heq ▸ fun {_} x => x)
      exact hlt.2.elim fun x ⟨hxj, hnxi⟩ => hnxi (this hxj)
    · exact hlt'
    · exfalso
      have : Included (C j).1 (C i).1 := hge.mpr hgt'.1
      exact hlt.2.elim fun x ⟨hxj, hnxi⟩ => hnxi (this hxj)
  · intro hlt
    rcases treeCutOrder.total (C i) (C j) with heq | hlt' | hgt'
    · exfalso
      have : Included (D j).1 (D i).1 := hge.mp (heq ▸ fun {_} x => x)
      exact hlt.2.elim fun x ⟨hxj, hnxi⟩ => hnxi (this hxj)
    · exact hlt'
    · exfalso
      have : Included (D j).1 (D i).1 := hge.mp hgt'.1
      exact hlt.2.elim fun x ⟨hxj, hnxi⟩ => hnxi (this hxj)

theorem SameCutTuple.eq_iff {m : Nat} {C D : Fin m → TreeCut} (h : SameCutTuple C D) (i j : Fin m) :
    C i = C j ↔ D i = D j := by
  constructor
  · intro heq
    apply TreeCut.ext; intro x
    exact ⟨fun hi => (h.le_iff i j).mp (heq ▸ fun {_} z => z) hi,
           fun hj => (h.le_iff j i).mp (heq ▸ fun {_} z => z) hj⟩
  · intro heq
    apply TreeCut.ext; intro x
    exact ⟨fun hi => (h.le_iff i j).mpr (heq ▸ fun {_} z => z) hi,
           fun hj => (h.le_iff j i).mpr (heq ▸ fun {_} z => z) hj⟩

/-- Finite partial isomorphism respecting two cut tuples `C, D : Fin m → TreeCut` and
already containing all point witnesses of `beforePoint`/`throughPoint` cuts. -/
structure PartialIso {m : Nat} (C D : Fin m → TreeCut) (π : List (List Bool × List Bool)) : Prop where
  order_ok : ∀ p ∈ π, ∀ q ∈ π, (p.1 = q.1 ↔ p.2 = q.2) ∧ (treeLt p.1 q.1 ↔ treeLt p.2 q.2)
  cuts_ok : ∀ p ∈ π, ∀ i, (C i).1 p.1 ↔ (D i).1 p.2
  before_pinned : ∀ i p, C i = TreeCut.before p → ∃ q, D i = TreeCut.before q ∧ (p, q) ∈ π
  through_pinned : ∀ i p, C i = TreeCut.through p → ∃ q, D i = TreeCut.through q ∧ (p, q) ∈ π

private theorem partialIso_swap {m : Nat} {C D : Fin m → TreeCut}
    {π : List (List Bool × List Bool)} (hS : SameCutTuple C D) (hπ : PartialIso C D π) :
    PartialIso D C (π.map Prod.swap) where
  order_ok := by
    intro p hp q hq
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    have ho := hπ.order_ok p' hp' q' hq'
    exact ⟨ho.1.symm, ho.2.symm⟩
  cuts_ok := by
    intro p hp i
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact (hπ.cuts_ok p' hp' i).symm
  before_pinned := by
    intro i q hq
    have hkC : cutKindOf (C i) = .beforePoint :=
      (hS.kind_eq i).trans (cutKindOf_eq_iff.mpr ⟨q, hq⟩)
    obtain ⟨p, hp⟩ := cutKindOf_eq_iff.mp hkC
    obtain ⟨q', hq', hmem⟩ := hπ.before_pinned i p hp
    have hqq : q' = q := treeCut_before_inj (hq'.symm.trans hq)
    subst hqq
    exact ⟨p, hp, List.mem_map.mpr ⟨(p, q'), hmem, rfl⟩⟩
  through_pinned := by
    intro i q hq
    have hkC : cutKindOf (C i) = .throughPoint :=
      (hS.kind_eq i).trans (cutKindOf_eq_iff.mpr ⟨q, hq⟩)
    obtain ⟨p, hp⟩ := cutKindOf_eq_iff.mp hkC
    obtain ⟨q', hq', hmem⟩ := hπ.through_pinned i p hp
    have hqq : q' = q := treeCut_through_inj (hq'.symm.trans hq)
    subst hqq
    exact ⟨p, hp, List.mem_map.mpr ⟨(p, q'), hmem, rfl⟩⟩

/-- Initial partial isomorphism pinning the witness points of all `beforePoint` and
`throughPoint` cuts in `(C, D)`. -/
private theorem init_partialIso {m : Nat} {C D : Fin m → TreeCut} (hS : SameCutTuple C D) :
    ∃ π : List (List Bool × List Bool), PartialIso C D π := by
  classical
  let witnessPair (i : Fin m) : Option (List Bool × List Bool) :=
    if h1 : ∃ p, C i = TreeCut.before p then
      have h1' : ∃ q, D i = TreeCut.before q :=
        (cutKindOf_eq_iff (k := .beforePoint)).mp ((hS.kind_eq i).symm.trans ((cutKindOf_eq_iff (k := .beforePoint)).mpr h1))
      some (Classical.choose h1, Classical.choose h1')
    else if h2 : ∃ p, C i = TreeCut.through p then
      have h2' : ∃ q, D i = TreeCut.through q :=
        (cutKindOf_eq_iff (k := .throughPoint)).mp ((hS.kind_eq i).symm.trans ((cutKindOf_eq_iff (k := .throughPoint)).mpr h2))
      some (Classical.choose h2, Classical.choose h2')
    else none
  let π := (List.finRange m).filterMap witnessPair
  -- Characterization of each pair in `π`.
  have hmem_char : ∀ p ∈ π, ∃ i : Fin m,
      (C i = TreeCut.before p.1 ∧ D i = TreeCut.before p.2) ∨
      (C i = TreeCut.through p.1 ∧ D i = TreeCut.through p.2) := by
    intro p hp
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hp
    dsimp only [witnessPair] at hi
    by_cases h1 : ∃ a, C i = TreeCut.before a
    · simp only [h1, dite_true, Option.some.injEq] at hi
      subst hi
      have h1' : ∃ q, D i = TreeCut.before q :=
        (cutKindOf_eq_iff (k := .beforePoint)).mp ((hS.kind_eq i).symm.trans ((cutKindOf_eq_iff (k := .beforePoint)).mpr h1))
      exact ⟨i, Or.inl ⟨Classical.choose_spec h1, Classical.choose_spec h1'⟩⟩
    · simp only [h1, dite_false] at hi
      by_cases h2 : ∃ a, C i = TreeCut.through a
      · simp only [h2, dite_true, Option.some.injEq] at hi
        subst hi
        have h2' : ∃ q, D i = TreeCut.through q :=
          (cutKindOf_eq_iff (k := .throughPoint)).mp ((hS.kind_eq i).symm.trans ((cutKindOf_eq_iff (k := .throughPoint)).mpr h2))
        exact ⟨i, Or.inr ⟨Classical.choose_spec h2, Classical.choose_spec h2'⟩⟩
      · simp [h2] at hi
  -- Helper comparing two witness pairs `(p₁, q₁)` and `(p₂, q₂)` via their cuts.
  have hpair_lt : ∀ {i j : Fin m} {p₁ q₁ p₂ q₂ : List Bool},
      ((C i = TreeCut.before p₁ ∧ D i = TreeCut.before q₁) ∨
       (C i = TreeCut.through p₁ ∧ D i = TreeCut.through q₁)) →
      ((C j = TreeCut.before p₂ ∧ D j = TreeCut.before q₂) ∨
       (C j = TreeCut.through p₂ ∧ D j = TreeCut.through q₂)) →
      (p₁ = p₂ ↔ q₁ = q₂) ∧ (treeLt p₁ p₂ ↔ treeLt q₁ q₂) := by
    intro i j p₁ q₁ p₂ q₂ hi hj
    rcases hi with ⟨hCi, hDi⟩ | ⟨hCi, hDi⟩ <;> rcases hj with ⟨hCj, hDj⟩ | ⟨hCj, hDj⟩
    · constructor
      · constructor
        · intro heq; exact treeCut_before_inj (hDi.symm.trans (((hS.eq_iff i j).mp (hCi.trans (heq ▸ hCj.symm))).trans hDj))
        · intro heq; exact treeCut_before_inj (hCi.symm.trans (((hS.eq_iff i j).mpr (hDi.trans (heq ▸ hDj.symm))).trans hCj))
      · rw [← treeCut_before_lt_before_iff, ← treeCut_before_lt_before_iff, ← hCi, ← hCj, ← hDi, ← hDj]
        exact hS.lt_iff i j
    · have heq_iff : p₁ = p₂ ↔ q₁ = q₂ := by
        constructor
        · intro rfl
          have hadj : treeCutOrder.Gap .adjacent (D i) (D j) :=
            (hS.adj_iff i j).mp (by rw [hCi, hCj]; exact treeCut_adjacent_iff.mpr ⟨p₁, rfl, rfl⟩)
          obtain ⟨r, hr1, hr2⟩ := treeCut_adjacent_iff.mp hadj
          exact (treeCut_before_inj (hDi.symm.trans hr1)).trans (treeCut_through_inj (hr2.symm.trans hDj))
        · intro rfl
          have hadj : treeCutOrder.Gap .adjacent (C i) (C j) :=
            (hS.adj_iff i j).mpr (by rw [hDi, hDj]; exact treeCut_adjacent_iff.mpr ⟨q₁, rfl, rfl⟩)
          obtain ⟨r, hr1, hr2⟩ := treeCut_adjacent_iff.mp hadj
          exact (treeCut_before_inj (hCi.symm.trans hr1)).trans (treeCut_through_inj (hr2.symm.trans hCj))
      refine ⟨heq_iff, ?_⟩
      have hle : (p₁ = p₂ ∨ treeLt p₁ p₂) ↔ (q₁ = q₂ ∨ treeLt q₁ q₂) := by
        rw [← treeCut_before_lt_through_iff, ← treeCut_before_lt_through_iff, ← hCi, ← hCj, ← hDi, ← hDj]
        exact hS.lt_iff i j
      constructor
      · intro hlt
        rcases hle.mp (Or.inr hlt) with heq | hlt'
        · exact False.elim (treeLt_irrefl p₁ ((heq_iff.mpr heq) ▸ hlt))
        · exact hlt'
      · intro hlt
        rcases hle.mpr (Or.inr hlt) with heq | hlt'
        · exact False.elim (treeLt_irrefl q₁ ((heq_iff.mp heq) ▸ hlt))
        · exact hlt'
    · have heq_iff : p₁ = p₂ ↔ q₁ = q₂ := by
        constructor
        · intro rfl
          have hadj : treeCutOrder.Gap .adjacent (D j) (D i) :=
            (hS.adj_iff j i).mp (by rw [hCj, hCi]; exact treeCut_adjacent_iff.mpr ⟨p₁, rfl, rfl⟩)
          obtain ⟨r, hr1, hr2⟩ := treeCut_adjacent_iff.mp hadj
          exact (treeCut_through_inj (hDi.symm.trans hr2)).trans (treeCut_before_inj (hr1.symm.trans hDj))
        · intro rfl
          have hadj : treeCutOrder.Gap .adjacent (C j) (C i) :=
            (hS.adj_iff j i).mpr (by rw [hDj, hDi]; exact treeCut_adjacent_iff.mpr ⟨q₁, rfl, rfl⟩)
          obtain ⟨r, hr1, hr2⟩ := treeCut_adjacent_iff.mp hadj
          exact (treeCut_through_inj (hCi.symm.trans hr2)).trans (treeCut_before_inj (hr1.symm.trans hCj))
      refine ⟨heq_iff, ?_⟩
      rw [← treeCut_through_lt_before_iff, ← treeCut_through_lt_before_iff, ← hCi, ← hCj, ← hDi, ← hDj]
      exact hS.lt_iff i j
    · constructor
      · constructor
        · intro heq; exact treeCut_through_inj (hDi.symm.trans (((hS.eq_iff i j).mp (hCi.trans (heq ▸ hCj.symm))).trans hDj))
        · intro heq; exact treeCut_through_inj (hCi.symm.trans (((hS.eq_iff i j).mpr (hDi.trans (heq ▸ hDj.symm))).trans hCj))
      · rw [← treeCut_through_lt_through_iff, ← treeCut_through_lt_through_iff, ← hCi, ← hCj, ← hDi, ← hDj]
        exact hS.lt_iff i j
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq
    obtain ⟨i, hi⟩ := hmem_char p hp
    obtain ⟨j, hj⟩ := hmem_char q hq
    exact hpair_lt hi hj
  · intro p hp k
    obtain ⟨i, ⟨hCi, hDi⟩ | ⟨hCi, hDi⟩⟩ := hmem_char p hp
    · -- `¬ (C k).1 p.1 ↔ C k ≤ before p.1 = C i ↔ D k ≤ D i = before p.2 ↔ ¬ (D k).1 p.2`
      have hnot : ¬ (C k).1 p.1 ↔ ¬ (D k).1 p.2 := by
        rw [treeCut_not_mem_iff_le_before, treeCut_not_mem_iff_le_before,
            ← hCi, ← hDi, treeCutOrder_le_iff, treeCutOrder_le_iff]
        exact hS.le_iff k i
      exact ⟨fun hc => Classical.byContradiction fun hnd => hnot.mpr hnd hc,
             fun hd => Classical.byContradiction fun hnc => hnot.mp hnc hd⟩
    · -- `(C k).1 p.1 ↔ through p.1 = C i ≤ C k ↔ D i ≤ D k ↔ (D k).1 p.2`
      rw [treeCut_mem_iff_through_le, treeCut_mem_iff_through_le,
          ← hCi, ← hDi, treeCutOrder_le_iff, treeCutOrder_le_iff]
      exact hS.le_iff i k
  · intro i p hp
    have h1 : ∃ a, C i = TreeCut.before a := ⟨p, hp⟩
    have h1' : ∃ q, D i = TreeCut.before q :=
      (cutKindOf_eq_iff (k := .beforePoint)).mp ((hS.kind_eq i).symm.trans ((cutKindOf_eq_iff (k := .beforePoint)).mpr h1))
    have hpeq : Classical.choose h1 = p := treeCut_before_inj ((Classical.choose_spec h1).symm.trans hp)
    refine ⟨Classical.choose h1', Classical.choose_spec h1', List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩⟩
    dsimp only [witnessPair]
    simp only [h1, dite_true, hpeq]
  · intro i p hp
    have hnb : ¬ ∃ a, C i = TreeCut.before a := fun ⟨a, ha⟩ =>
      treeCut_before_ne_through a p (ha.symm.trans hp)
    have h2 : ∃ a, C i = TreeCut.through a := ⟨p, hp⟩
    have h2' : ∃ q, D i = TreeCut.through q :=
      (cutKindOf_eq_iff (k := .throughPoint)).mp ((hS.kind_eq i).symm.trans ((cutKindOf_eq_iff (k := .throughPoint)).mpr h2))
    have hpeq : Classical.choose h2 = p := treeCut_through_inj ((Classical.choose_spec h2).symm.trans hp)
    refine ⟨Classical.choose h2', Classical.choose_spec h2', List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩⟩
    dsimp only [witnessPair]
    simp only [hnb, dite_false, h2, dite_true, hpeq]

/-- Maximum of a list of cuts (defaulting to `TreeCut.empty`). -/
private noncomputable def maxTreeCut : List TreeCut → TreeCut
  | [] => TreeCut.empty
  | A :: xs => treeCutOrder.high A (maxTreeCut xs)

/-- Minimum of a list of cuts (defaulting to `TreeCut.full`). -/
private noncomputable def minTreeCut : List TreeCut → TreeCut
  | [] => TreeCut.full
  | A :: xs => treeCutOrder.low A (minTreeCut xs)

private theorem le_maxTreeCut {A : TreeCut} {xs : List TreeCut} (h : A ∈ xs) :
    treeCutOrder.le A (maxTreeCut xs) := by
  induction xs with
  | nil => cases h
  | cons B xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact treeCutOrder.left_le_high _ _
    · have h1 := ih hm
      have h2 := treeCutOrder.right_le_high B (maxTreeCut xs)
      rcases h1 with rfl | h1
      · exact h2
      · exact Or.inr (treeCutOrder.lt_of_lt_le h1 h2)

private theorem minTreeCut_le {A : TreeCut} {xs : List TreeCut} (h : A ∈ xs) :
    treeCutOrder.le (minTreeCut xs) A := by
  induction xs with
  | nil => cases h
  | cons B xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact treeCutOrder.low_le_left _ _
    · have h1 := ih hm
      have h2 := treeCutOrder.low_le_right B (minTreeCut xs)
      dsimp only [minTreeCut]
      rcases h2 with heq | h2
      · rw [heq]; exact h1
      · exact Or.inr (treeCutOrder.lt_of_lt_le h2 h1)

private theorem maxTreeCut_mem_or_empty (xs : List TreeCut) :
    maxTreeCut xs = TreeCut.empty ∨ maxTreeCut xs ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons B xs ih =>
    rcases treeCutOrder.le_total B (maxTreeCut xs) with h | h
    · rw [maxTreeCut, treeCutOrder.high_right h]
      exact ih.elim Or.inl (fun hm => Or.inr (List.mem_cons_of_mem _ hm))
    · rw [maxTreeCut, treeCutOrder.high_left h]
      exact Or.inr (List.mem_cons_self ..)

private theorem minTreeCut_mem_or_full (xs : List TreeCut) :
    minTreeCut xs = TreeCut.full ∨ minTreeCut xs ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons B xs ih =>
    rcases treeCutOrder.le_total B (minTreeCut xs) with h | h
    · rw [minTreeCut, treeCutOrder.low_left h]
      exact Or.inr (List.mem_cons_self ..)
    · rw [minTreeCut, treeCutOrder.low_right h]
      exact ih.elim Or.inl (fun hm => Or.inr (List.mem_cons_of_mem _ hm))

/-- One-step forward extension of a `PartialIso`: any point `a : List Bool` can be added
to the domain while preserving all order relations and all `m` cuts. -/
private theorem extend_forward {m : Nat} {C D : Fin m → TreeCut}
    (hS : SameCutTuple C D) {π : List (List Bool × List Bool)} (hπ : PartialIso C D π)
    (a : List Bool) :
    ∃ b : List Bool, PartialIso C D ((a, b) :: π) := by
  classical
  by_cases hex : ∃ p ∈ π, p.1 = a
  · obtain ⟨⟨a', b⟩, hp, rfl⟩ := hex
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      have hx' : x ∈ π := by rcases List.mem_cons.mp hx with rfl | hx'; exact hp; exact hx'
      have hy' : y ∈ π := by rcases List.mem_cons.mp hy with rfl | hy'; exact hp; exact hy'
      exact hπ.order_ok x hx' y hy'
    · intro x hx i
      have hx' : x ∈ π := by rcases List.mem_cons.mp hx with rfl | hx'; exact hp; exact hx'
      exact hπ.cuts_ok x hx' i
    · intro i p hpi
      obtain ⟨q, hqi, hm⟩ := hπ.before_pinned i p hpi
      exact ⟨q, hqi, List.mem_cons_of_mem _ hm⟩
    · intro i p hpi
      obtain ⟨q, hqi, hm⟩ := hπ.through_pinned i p hpi
      exact ⟨q, hqi, List.mem_cons_of_mem _ hm⟩
  · have hfresh : ∀ p ∈ π, p.1 ≠ a := fun p hp heq => hex ⟨p, hp, heq⟩
    let Ls : List TreeCut :=
      (π.filterMap fun p => if treeLt p.1 a then some (TreeCut.through p.2) else none) ++
      ((List.finRange m).filterMap fun i => if ¬ (C i).1 a then some (D i) else none)
    let Rs : List TreeCut :=
      (π.filterMap fun p => if treeLt a p.1 then some (TreeCut.before p.2) else none) ++
      ((List.finRange m).filterMap fun i => if (C i).1 a then some (D i) else none)
    have hL_ne_full : ∀ L ∈ Ls, L ≠ TreeCut.full := by
      intro L hL
      rcases List.mem_append.mp hL with h1 | h2
      · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp h1
        split at hp
        · cases hp; exact treeCut_through_ne_full p.2
        · cases hp
      · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h2
        split at hi
        · rename_i hna
          cases hi
          intro hfull
          have hkC : cutKindOf (C i) = .full := (hS.kind_eq i).trans (cutKindOf_eq_iff.mpr hfull)
          have hCfull : C i = TreeCut.full := cutKindOf_eq_iff.mp hkC
          exact hna (by rw [hCfull]; trivial)
        · cases hi
    have hR_ne_empty : ∀ R ∈ Rs, R ≠ TreeCut.empty := by
      intro R hR
      rcases List.mem_append.mp hR with h1 | h2
      · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp h1
        split at hp
        · cases hp; exact treeCut_before_ne_empty p.2
        · cases hp
      · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h2
        split at hi
        · rename_i ha
          cases hi
          intro hemp
          have hkC : cutKindOf (C i) = .empty := (hS.kind_eq i).trans (cutKindOf_eq_iff.mpr hemp)
          have hCemp : C i = TreeCut.empty := cutKindOf_eq_iff.mp hkC
          rw [hCemp] at ha; exact ha
        · cases hi
    have hLR : ∀ L ∈ Ls, ∀ R ∈ Rs, treeCutOrder.lt L R := by
      intro L hL R hR
      rcases List.mem_append.mp hL with hL1 | hL2 <;> rcases List.mem_append.mp hR with hR1 | hR2
      · obtain ⟨p, hp, hLp⟩ := List.mem_filterMap.mp hL1
        obtain ⟨q, hq, hRq⟩ := List.mem_filterMap.mp hR1
        split at hLp
        · rename_i hpa; cases hLp
          split at hRq
          · rename_i haq; cases hRq
            exact treeCut_through_lt_before_iff.mpr ((hπ.order_ok p hp q hq).2.mp (treeLt_trans hpa haq))
          · cases hRq
        · cases hLp
      · obtain ⟨p, hp, hLp⟩ := List.mem_filterMap.mp hL1
        obtain ⟨j, _, hRj⟩ := List.mem_filterMap.mp hR2
        split at hLp
        · rename_i hpa; cases hLp
          split at hRj
          · rename_i hCa; cases hRj
            have hCp : (C j).1 p.1 := (C j).2 hpa hCa
            have hDp : (D j).1 p.2 := (hπ.cuts_ok p hp j).mp hCp
            rcases (treeCut_mem_iff_through_le (D j) p.2).mp hDp with heq | hlt
            · exfalso
              have hkC : cutKindOf (C j) = .throughPoint :=
                (hS.kind_eq j).trans ((cutKindOf_eq_iff (k := .throughPoint)).mpr ⟨p.2, heq.symm⟩)
              obtain ⟨x, hx⟩ := (cutKindOf_eq_iff (k := .throughPoint)).mp hkC
              obtain ⟨y, hy, hxy⟩ := hπ.through_pinned j x hx
              have hy_eq : y = p.2 := treeCut_through_inj (hy.symm.trans heq.symm)
              have hx_eq : x = p.1 := (hπ.order_ok (x, y) hxy p hp).1.mpr hy_eq
              rw [hx, hx_eq] at hCa
              rcases hCa with rfl | hap
              · exact treeLt_irrefl p.1 hpa
              · exact treeLt_irrefl p.1 (treeLt_trans hpa hap)
            · exact hlt
          · cases hRj
        · cases hLp
      · obtain ⟨i, _, hLi⟩ := List.mem_filterMap.mp hL2
        obtain ⟨q, hq, hRq⟩ := List.mem_filterMap.mp hR1
        split at hLi
        · rename_i hnCa; cases hLi
          split at hRq
          · rename_i haq; cases hRq
            have hnCq : ¬ (C i).1 q.1 := fun hCq => hnCa ((C i).2 haq hCq)
            have hnDq : ¬ (D i).1 q.2 := fun hDq => hnCq ((hπ.cuts_ok q hq i).mpr hDq)
            rcases (treeCut_not_mem_iff_le_before (D i) q.2).mp hnDq with heq | hlt
            · exfalso
              have hkC : cutKindOf (C i) = .beforePoint :=
                (hS.kind_eq i).trans ((cutKindOf_eq_iff (k := .beforePoint)).mpr ⟨q.2, heq⟩)
              obtain ⟨x, hx⟩ := (cutKindOf_eq_iff (k := .beforePoint)).mp hkC
              obtain ⟨y, hy, hxy⟩ := hπ.before_pinned i x hx
              have hy_eq : y = q.2 := treeCut_before_inj (hy.symm.trans heq)
              have hx_eq : x = q.1 := (hπ.order_ok (x, y) hxy q hq).1.mpr hy_eq
              exact hnCa (by rw [hx, hx_eq]; exact haq)
            · exact hlt
          · cases hRq
        · cases hLi
      · obtain ⟨i, _, hLi⟩ := List.mem_filterMap.mp hL2
        obtain ⟨j, _, hRj⟩ := List.mem_filterMap.mp hR2
        split at hLi
        · rename_i hnCa; cases hLi
          split at hRj
          · rename_i hCa; cases hRj
            have hltC : treeCutOrder.lt (C i) (C j) := by
              rcases treeCutOrder.total (C i) (C j) with heq | hlt | hgt
              · exact False.elim (hnCa (heq ▸ hCa))
              · exact hlt
              · exact False.elim (hnCa (hgt.1 hCa))
            exact (hS.lt_iff i j).mp hltC
          · cases hRj
        · cases hLi
    have hgap : treeCutOrder.lt (maxTreeCut Ls) (minTreeCut Rs) := by
      rcases maxTreeCut_mem_or_empty Ls with hL | hL <;>
        rcases minTreeCut_mem_or_full Rs with hR | hR
      · rw [hL, hR]
        exact ⟨fun {_} h => False.elim h, [], trivial, id⟩
      · rw [hL]
        rcases treeCut_empty_le (minTreeCut Rs) with heq | hlt
        · exact False.elim (hR_ne_empty _ hR heq.symm)
        · exact hlt
      · rw [hR]
        rcases treeCut_le_full (maxTreeCut Ls) with heq | hlt
        · exact False.elim (hL_ne_full _ hL heq)
        · exact hlt
      · exact hLR _ hL _ hR
    obtain ⟨_, b, hRb, hnLb⟩ := hgap
    have hb_gt : ∀ p ∈ π, treeLt p.1 a → treeLt p.2 b := by
      intro p hp hpa
      have hmem : TreeCut.through p.2 ∈ Ls := List.mem_append_left _
        (List.mem_filterMap.mpr ⟨p, hp, by simp [hpa]⟩)
      have hnb : ¬ (TreeCut.through p.2).1 b := fun h =>
        hnLb ((treeCutOrder_le_iff.mp (le_maxTreeCut hmem)) h)
      rcases treeLt_total p.2 b with rfl | hpb | hbp
      · exact False.elim (hnb (Or.inl rfl))
      · exact hpb
      · exact False.elim (hnb (Or.inr hbp))
    have hb_lt : ∀ p ∈ π, treeLt a p.1 → treeLt b p.2 := by
      intro p hp hap
      have hmem : TreeCut.before p.2 ∈ Rs := List.mem_append_left _
        (List.mem_filterMap.mpr ⟨p, hp, by simp [hap]⟩)
      exact (treeCutOrder_le_iff.mp (minTreeCut_le hmem)) hRb
    have hb_cuts : ∀ i, (C i).1 a ↔ (D i).1 b := by
      intro i
      constructor
      · intro hCa
        have hmem : D i ∈ Rs := List.mem_append_right _
          (List.mem_filterMap.mpr ⟨i, List.mem_finRange i, by simp [hCa]⟩)
        exact (treeCutOrder_le_iff.mp (minTreeCut_le hmem)) hRb
      · intro hDb
        exact Classical.byContradiction fun hnCa => by
          have hmem : D i ∈ Ls := List.mem_append_right _
            (List.mem_filterMap.mpr ⟨i, List.mem_finRange i, by simp [hnCa]⟩)
          exact hnLb ((treeCutOrder_le_iff.mp (le_maxTreeCut hmem)) hDb)
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · intro p hp q hq
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun h => False.elim (treeLt_irrefl a h), fun h => False.elim (treeLt_irrefl b h)⟩⟩
      · have hne1 : a ≠ q.1 := Ne.symm (hfresh q hq')
        rcases treeLt_total a q.1 with heq | haq | hqa
        · exact False.elim (hne1 heq)
        · have hbq : treeLt b q.2 := hb_lt q hq' haq
          exact ⟨⟨fun h => False.elim (hne1 h), fun h => False.elim (by dsimp at h; exact treeLt_irrefl b (h ▸ hbq))⟩,
                 ⟨fun _ => hbq, fun _ => haq⟩⟩
        · have hqb : treeLt q.2 b := hb_gt q hq' hqa
          exact ⟨⟨fun h => False.elim (hne1 h), fun h => False.elim (by dsimp at h; exact treeLt_irrefl b (h ▸ hqb))⟩,
                 ⟨fun h => False.elim (treeLt_irrefl a (treeLt_trans h hqa)),
                  fun h => False.elim (treeLt_irrefl b (treeLt_trans h hqb))⟩⟩
      · have hne1 : p.1 ≠ a := hfresh p hp'
        rcases treeLt_total p.1 a with heq | hpa | hap
        · exact False.elim (hne1 heq)
        · have hpb : treeLt p.2 b := hb_gt p hp' hpa
          exact ⟨⟨fun h => False.elim (hne1 h), fun h => False.elim (by dsimp at h; exact treeLt_irrefl b (h ▸ hpb))⟩,
                 ⟨fun _ => hpb, fun _ => hpa⟩⟩
        · have hbp : treeLt b p.2 := hb_lt p hp' hap
          exact ⟨⟨fun h => False.elim (hne1 h), fun h => False.elim (by dsimp at h; exact treeLt_irrefl b (h ▸ hbp))⟩,
                 ⟨fun h => False.elim (treeLt_irrefl a (treeLt_trans hap h)),
                  fun h => False.elim (treeLt_irrefl b (treeLt_trans hbp h))⟩⟩
      · exact hπ.order_ok p hp' q hq'
    · intro p hp i
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hb_cuts i
      · exact hπ.cuts_ok p hp' i
    · intro i p hpi
      obtain ⟨q, hqi, hm⟩ := hπ.before_pinned i p hpi
      exact ⟨q, hqi, List.mem_cons_of_mem _ hm⟩
    · intro i p hpi
      obtain ⟨q, hqi, hm⟩ := hπ.through_pinned i p hpi
      exact ⟨q, hqi, List.mem_cons_of_mem _ hm⟩

private theorem extend_backward {m : Nat} {C D : Fin m → TreeCut}
    (hS : SameCutTuple C D) {π : List (List Bool × List Bool)} (hπ : PartialIso C D π)
    (b : List Bool) :
    ∃ a : List Bool, PartialIso C D ((a, b) :: π) := by
  obtain ⟨a, hpi'⟩ := extend_forward hS.symm (partialIso_swap hS hπ) b
  have hpi'' := partialIso_swap hS.symm hpi'
  have hswap : ((b, a) :: π.map Prod.swap).map Prod.swap = (a, b) :: π := by
    simp only [List.map_cons, Prod.swap]
    congr 1
    clear hπ hpi' hpi''
    induction π with
    | nil => rfl
    | cons p xs ih => simp only [List.map_cons, Prod.swap, ih]
  rw [hswap] at hpi''
  exact ⟨a, hpi''⟩

private noncomputable def bfChain {m : Nat} {C D : Fin m → TreeCut}
    (hS : SameCutTuple C D) : Nat → { π : List (List Bool × List Bool) // PartialIso C D π }
  | 0 => ⟨Classical.choose (init_partialIso hS), Classical.choose_spec (init_partialIso hS)⟩
  | n + 1 =>
    let prev := bfChain hS n
    if n % 2 = 0 then
      let a := treeDecode (n / 2)
      let h := extend_forward hS prev.2 a
      ⟨(a, Classical.choose h) :: prev.1, Classical.choose_spec h⟩
    else
      let b := treeDecode (n / 2)
      let h := extend_backward hS prev.2 b
      ⟨(Classical.choose h, b) :: prev.1, Classical.choose_spec h⟩

/-- **Cut-Tuple Homogeneity Theorem**:
Any two finite tuples of cuts `(C_0, …, C_{m-1})` and `(D_0, …, D_{m-1})` on `(List Bool, treeLt)`
having the same relative order, 5-kind classification, and adjacency pairing are related by
an order automorphism `φ : OrderAuto` of `(List Bool, treeLt)`. -/
theorem exists_aut_of_sameCutTuple {m : Nat} {C D : Fin m → TreeCut}
    (hS : SameCutTuple C D) :
    ∃ φ : OrderAuto, ∀ i : Fin m, φ.actCut (C i) = D i := by
  classical
  have hmono_succ : ∀ n p, p ∈ (bfChain hS n).1 → p ∈ (bfChain hS (n + 1)).1 := by
    intro n p hp
    unfold bfChain
    dsimp only
    split <;> exact List.mem_cons_of_mem _ hp
  have hmono : ∀ {n₁ n₂}, n₁ ≤ n₂ → ∀ p, p ∈ (bfChain hS n₁).1 → p ∈ (bfChain hS n₂).1 := by
    intro n₁ n₂ hle
    induction hle with
    | refl => exact fun _ h => h
    | step _ ih => exact fun p hp => hmono_succ _ p (ih p hp)
  have hfwd_ex : ∀ a : List Bool, ∃ b, (a, b) ∈ (bfChain hS (2 * treeCode a + 1)).1 := by
    intro a
    have hmod : (2 * treeCode a) % 2 = 0 := by omega
    have hdiv : (2 * treeCode a) / 2 = treeCode a := by omega
    unfold bfChain
    simp only [hmod, ite_true, hdiv, treeDecode_treeCode]
    exact ⟨_, List.mem_cons_self ..⟩
  have hbwd_ex : ∀ b : List Bool, ∃ a, (a, b) ∈ (bfChain hS (2 * treeCode b + 2)).1 := by
    intro b
    have hmod : (2 * treeCode b + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * treeCode b + 1) / 2 = treeCode b := by omega
    unfold bfChain
    simp only [hmod, ite_false, hdiv, treeDecode_treeCode]
    exact ⟨_, List.mem_cons_self ..⟩
  let f (a : List Bool) : List Bool := Classical.choose (hfwd_ex a)
  let g (b : List Bool) : List Bool := Classical.choose (hbwd_ex b)
  have hf_mem : ∀ a, (a, f a) ∈ (bfChain hS (2 * treeCode a + 1)).1 :=
    fun a => Classical.choose_spec (hfwd_ex a)
  have hg_mem : ∀ b, (g b, b) ∈ (bfChain hS (2 * treeCode b + 2)).1 :=
    fun b => Classical.choose_spec (hbwd_ex b)
  let φ : OrderAuto := {
    toFun := f
    invFun := g
    left_inv := fun a => by
      let N := max (2 * treeCode a + 1) (2 * treeCode (f a) + 2)
      have h1 : (a, f a) ∈ (bfChain hS N).1 := hmono (Nat.le_max_left ..) _ (hf_mem a)
      have h2 : (g (f a), f a) ∈ (bfChain hS N).1 := hmono (Nat.le_max_right ..) _ (hg_mem (f a))
      exact ((bfChain hS N).2.order_ok _ h2 _ h1).1.mpr rfl
    right_inv := fun b => by
      let N := max (2 * treeCode (g b) + 1) (2 * treeCode b + 2)
      have h1 : (g b, f (g b)) ∈ (bfChain hS N).1 := hmono (Nat.le_max_left ..) _ (hf_mem (g b))
      have h2 : (g b, b) ∈ (bfChain hS N).1 := hmono (Nat.le_max_right ..) _ (hg_mem b)
      exact ((bfChain hS N).2.order_ok _ h1 _ h2).1.mp rfl
    map_lt := fun x y => by
      let N := max (2 * treeCode x + 1) (2 * treeCode y + 1)
      have h1 : (x, f x) ∈ (bfChain hS N).1 := hmono (Nat.le_max_left ..) _ (hf_mem x)
      have h2 : (y, f y) ∈ (bfChain hS N).1 := hmono (Nat.le_max_right ..) _ (hf_mem y)
      exact ((bfChain hS N).2.order_ok _ h1 _ h2).2
  }
  refine ⟨φ, fun i => TreeCut.ext fun y => ?_⟩
  exact (bfChain hS (2 * treeCode y + 2)).2.cuts_ok (g y, y) (hg_mem y) i

/-! ### 3. Polynomial-size orbit classification for cut pairs relative to `c` sorted constants -/

/-- Position of a single cut relative to `c` sorted constant cuts `consts : Fin c → TreeCut`:
- `slot = 2 * j` (`0 ≤ j < c`): strictly below `consts j` and strictly above all `consts j'` with `j' < j`
- `slot = 2 * j + 1` (`0 ≤ j < c`): equal to `consts j`
- `slot = 2 * c`: strictly above all `consts j`
together with its `CutKind` and adjacency flags to the nearest lower/upper constant cuts. -/
structure CutSlot (c : Nat) where
  slot : Fin (2 * c + 1)
  kind : CutKind
  adjBelow : Bool
  adjAbove : Bool
  deriving DecidableEq, Repr

def CutSlot.all (c : Nat) : List (CutSlot c) :=
  (List.finRange (2 * c + 1)).flatMap fun sl =>
    CutKind.all.flatMap fun k =>
      [false, true].flatMap fun ab =>
        [false, true].map fun aa => ⟨sl, k, ab, aa⟩

theorem CutSlot.mem_all {c : Nat} (s : CutSlot c) : s ∈ CutSlot.all c := by
  rcases s with ⟨sl, k, ab, aa⟩
  simp only [CutSlot.all, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨sl, k, CutKind.mem_all k, ab, by cases ab <;> simp, aa, by cases aa <;> simp, rfl⟩

theorem CutSlot.all_length (c : Nat) : (CutSlot.all c).length = 20 * (2 * c + 1) := by
  unfold CutSlot.all CutKind.all
  have hconst : ∀ {α : Type} (ys : List α) (m : Nat), (ys.map fun _ => m).sum = ys.length * m := by
    intro α ys m; induction ys with
    | nil => simp
    | cons _ ys ih => simp [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  simp only [List.length_flatMap, List.length_map, List.length_cons, List.length_nil,
    hconst, List.length_finRange]
  omega

/-- Finite orbit description of an ordered cut pair `(lo, hi)` (`lo ≤ hi`) on a single
dense axis relative to `c` sorted constant cuts. -/
structure PairOrbit (c : Nat) where
  loSlot : CutSlot c
  hiSlot : CutSlot c
  gap : AxisOrder.GapKind
  deriving DecidableEq, Repr

def PairOrbit.all (c : Nat) : List (PairOrbit c) :=
  (CutSlot.all c).flatMap fun ls =>
    (CutSlot.all c).flatMap fun hs =>
      [AxisOrder.GapKind.equal, .adjacent, .withInterior].map fun g => ⟨ls, hs, g⟩

theorem PairOrbit.mem_all {c : Nat} (o : PairOrbit c) : o ∈ PairOrbit.all c := by
  rcases o with ⟨ls, hs, g⟩
  simp only [PairOrbit.all, List.mem_flatMap, List.mem_map]
  exact ⟨ls, CutSlot.mem_all ls, hs, CutSlot.mem_all hs, g, by cases g <;> simp, rfl⟩

/-- Exact quadratic cardinality bound on cut-pair orbits over one dense axis with `c` constants. -/
theorem PairOrbit.all_length (c : Nat) :
    (PairOrbit.all c).length = 3 * (20 * (2 * c + 1)) * (20 * (2 * c + 1)) := by
  unfold PairOrbit.all
  have hconst : ∀ {α : Type} (ys : List α) (m : Nat), (ys.map fun _ => m).sum = ys.length * m := by
    intro α ys m; induction ys with
    | nil => simp
    | cons _ ys ih => simp [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  simp only [List.length_flatMap, List.length_map, List.length_cons, List.length_nil,
    hconst, CutSlot.all_length]
  rw [Nat.mul_comm (20 * (2 * c + 1)) 3, Nat.mul_comm (20 * (2 * c + 1)) (3 * (20 * (2 * c + 1)))]

/-- Strictly increasing sequence of `c` constant cuts on `(List Bool, treeLt)`. -/
def StrictSorted {c : Nat} (consts : Fin c → TreeCut) : Prop :=
  ∀ i j : Fin c, i.val < j.val → treeCutOrder.lt (consts i) (consts j)

/-- Compute the `CutSlot c` of a cut `A` relative to a strictly increasing sequence `consts`. -/
noncomputable def cutSlotOf {c : Nat} (consts : Fin c → TreeCut) (A : TreeCut) : CutSlot c := by
  classical
  let belowCount := ((List.finRange c).filter (fun i => decide (treeCutOrder.lt (consts i) A))).length
  let eqHit := (List.finRange c).any (fun i => decide (consts i = A))
  have hbc : belowCount ≤ c := Nat.le_trans (List.length_filter_le ..) (by simp)
  let sl : Fin (2 * c + 1) :=
    if h : eqHit = true then
      ⟨2 * belowCount + 1, by
        have hlt : belowCount < c := by
          obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
          have hj_eq : consts j = A := of_decide_eq_true hj
          have hnot : decide (treeCutOrder.lt (consts j) A) = false :=
            decide_eq_false (by rw [hj_eq]; exact treeCutOrder.irrefl _)
          have hsub : belowCount < (List.finRange c).length := by
            have hmem : j ∈ List.finRange c := List.mem_finRange j
            have hgen : ∀ (xs : List (Fin c)), j ∈ xs →
                (xs.filter (fun i => decide (treeCutOrder.lt (consts i) A))).length < xs.length := by
              intro xs hxm
              induction xs with
              | nil => cases hxm
              | cons x xs ih =>
                simp only [List.filter_cons, List.length_cons]
                rcases List.mem_cons.mp hxm with rfl | hm
                · simp only [hnot, Bool.false_eq_true, ite_false]
                  have := List.length_filter_le (p := fun i => decide (treeCutOrder.lt (consts i) A)) (l := xs)
                  omega
                · have hlt := ih hm
                  cases decide (treeCutOrder.lt (consts x) A)
                  · simp only [Bool.false_eq_true, ite_false]; omega
                  · simp only [ite_true, List.length_cons]; omega
            exact hgen (List.finRange c) hmem
          simpa using hsub
        omega⟩
    else ⟨2 * belowCount, by omega⟩
  let ab : Bool := (List.finRange c).any (fun i => decide (treeCutOrder.Gap .adjacent (consts i) A))
  let aa : Bool := (List.finRange c).any (fun i => decide (treeCutOrder.Gap .adjacent A (consts i)))
  exact ⟨sl, cutKindOf A, ab, aa⟩

theorem filter_finRange_downward (c : Nat) (p : Fin c → Bool)
    (hdown : ∀ a b : Fin c, a.val < b.val → p b = true → p a = true) :
    ∀ i : Fin c, p i = true ↔ i.val < ((List.finRange c).filter p).length := by
  induction c with
  | zero => intro i; exact Fin.elim0 i
  | succ c ih =>
    have hsplit : ((List.finRange (c + 1)).filter p).length =
        (if p ⟨0, Nat.succ_pos c⟩ then 1 else 0) +
        ((List.finRange c).filter (fun j => p j.succ)).length := by
      rw [List.finRange_succ, List.filter_cons, List.filter_map]
      change (if p ⟨0, Nat.succ_pos c⟩ = true then
          0 :: List.map Fin.succ (List.filter (p ∘ Fin.succ) (List.finRange c))
        else List.map Fin.succ (List.filter (p ∘ Fin.succ) (List.finRange c))).length = _
      cases hp0 : p ⟨0, Nat.succ_pos c⟩
      · simp [Function.comp_def]
      · simp [Function.comp_def]; omega
    intro i
    rw [hsplit]
    cases hp0 : p ⟨0, Nat.succ_pos c⟩
    · have hall_false : ∀ j : Fin c, p j.succ = false := by
        intro j
        cases hj : p j.succ
        · rfl
        · exfalso
          have := hdown ⟨0, Nat.succ_pos c⟩ j.succ (by simp) hj
          rw [hp0] at this; cases this
      have hzero : ((List.finRange c).filter (fun j => p j.succ)).length = 0 := by
        have hnil : (List.finRange c).filter (fun j => p j.succ) = [] := by
          rw [List.filter_eq_nil_iff]
          intro j _; simp [hall_false j]
        rw [hnil]; rfl
      rw [hzero]
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      cases hi : i.val with
      | zero =>
        have : i = ⟨0, Nat.succ_pos c⟩ := Fin.ext hi
        rw [this, hp0]; simp
      | succ m =>
        have hm : m < c := by omega
        have : i = (⟨m, hm⟩ : Fin c).succ := Fin.ext (by simp [hi])
        rw [this, hall_false ⟨m, hm⟩]; simp
    · simp only [ite_true]
      cases hi : i.val with
      | zero =>
        have : i = ⟨0, Nat.succ_pos c⟩ := Fin.ext hi
        rw [this, hp0]; simp; omega
      | succ m =>
        have hm : m < c := by omega
        have his : i = (⟨m, hm⟩ : Fin c).succ := Fin.ext (by simp [hi])
        rw [his]
        have ih' := ih (fun j => p j.succ) (fun a b hab hb => hdown a.succ b.succ (by simp [hab]) hb) ⟨m, hm⟩
        simp only [ih']
        dsimp only [Fin.succ]
        omega

private theorem filter_strict_prefix_eq {c : Nat} {consts : Fin c → TreeCut}
    (hsort : StrictSorted consts) (A : TreeCut)
    (p : Fin c → Bool) (hp : ∀ i, p i = true ↔ treeCutOrder.lt (consts i) A) :
    ∀ i : Fin c, treeCutOrder.lt (consts i) A ↔ i.val < ((List.finRange c).filter p).length := by
  intro i
  have hdown : ∀ a b : Fin c, a.val < b.val → p b = true → p a = true :=
    fun a b hab hb => (hp a).mpr (treeCutOrder.trans (hsort a b hab) ((hp b).mp hb))
  rw [← hp i]
  exact filter_finRange_downward c p hdown i

/-- Auxiliary: on a strictly sorted sequence `consts`, two cuts with the same `CutSlot`
have identical order and adjacency relations with every `consts i`, and the same `CutKind`. -/
theorem cutSlot_determines_rel {c : Nat} {consts : Fin c → TreeCut}
    (hsort : StrictSorted consts) {A B : TreeCut}
    (hslot : cutSlotOf consts A = cutSlotOf consts B) :
    cutKindOf A = cutKindOf B ∧
    (∀ i : Fin c, Included (consts i).1 A.1 ↔ Included (consts i).1 B.1) ∧
    (∀ i : Fin c, Included A.1 (consts i).1 ↔ Included B.1 (consts i).1) ∧
    (∀ i : Fin c, treeCutOrder.Gap .adjacent (consts i) A ↔ treeCutOrder.Gap .adjacent (consts i) B) ∧
    (∀ i : Fin c, treeCutOrder.Gap .adjacent A (consts i) ↔ treeCutOrder.Gap .adjacent B (consts i)) := by
  classical
  have hkind : cutKindOf A = cutKindOf B := congrArg CutSlot.kind hslot
  have hsl : (cutSlotOf consts A).slot.val = (cutSlotOf consts B).slot.val :=
    congrArg (fun s => s.slot.val) hslot
  have hab : (cutSlotOf consts A).adjBelow = (cutSlotOf consts B).adjBelow :=
    congrArg CutSlot.adjBelow hslot
  have haa : (cutSlotOf consts A).adjAbove = (cutSlotOf consts B).adjAbove :=
    congrArg CutSlot.adjAbove hslot
  -- From `hsl`, deduce equal `belowCount` and equal `eqHit`.
  let nA := ((List.finRange c).filter (fun i => decide (treeCutOrder.lt (consts i) A))).length
  let nB := ((List.finRange c).filter (fun i => decide (treeCutOrder.lt (consts i) B))).length
  let eA := (List.finRange c).any (fun i => decide (consts i = A))
  let eB := (List.finRange c).any (fun i => decide (consts i = B))
  have hpref : ∀ (X : TreeCut) (i : Fin c),
      treeCutOrder.lt (consts i) X ↔
      i.val < ((List.finRange c).filter (fun k => decide (treeCutOrder.lt (consts k) X))).length :=
    fun X => filter_strict_prefix_eq hsort X _ (fun _ => decide_eq_true_iff)
  have hne : nA = nB ∧ eA = eB := by
    dsimp only [cutSlotOf] at hsl
    change (if h : eA = true then (⟨2 * nA + 1, _⟩ : Fin (2 * c + 1)) else ⟨2 * nA, _⟩).val =
           (if h : eB = true then (⟨2 * nB + 1, _⟩ : Fin (2 * c + 1)) else ⟨2 * nB, _⟩).val at hsl
    cases heA : eA <;> cases heB : eB
    · simp only [heA, heB, Bool.false_eq_true, dite_false] at hsl; exact ⟨by omega, rfl⟩
    · simp only [heA, heB, Bool.false_eq_true, dite_false, dite_true] at hsl; omega
    · simp only [heA, heB, Bool.false_eq_true, dite_false, dite_true] at hsl; omega
    · simp only [heA, heB, dite_true] at hsl; exact ⟨by omega, rfl⟩
  have hlt_iff : ∀ i : Fin c, treeCutOrder.lt (consts i) A ↔ treeCutOrder.lt (consts i) B := by
    intro i
    rw [hpref A i, hpref B i]
    have h1 : ((List.finRange c).filter (fun k => decide (treeCutOrder.lt (consts k) A))).length =
              ((List.finRange c).filter (fun k => decide (treeCutOrder.lt (consts k) B))).length := hne.1
    rw [h1]
  have heq_iff : ∀ i : Fin c, consts i = A ↔ consts i = B := by
    intro i
    have huniq : ∀ (X : TreeCut) (j : Fin c), consts j = X →
        j.val = ((List.finRange c).filter (fun k => decide (treeCutOrder.lt (consts k) X))).length := by
      intro X j hj
      have hnot : ¬ j.val < ((List.finRange c).filter (fun k => decide (treeCutOrder.lt (consts k) X))).length := by
        rw [← hpref X j, hj]; exact treeCutOrder.irrefl _
      have hbelow : ∀ k : Fin c, k.val < j.val →
          k.val < ((List.finRange c).filter (fun k => decide (treeCutOrder.lt (consts k) X))).length := by
        intro k hkj
        rw [← hpref X k, ← hj]
        exact hsort k j hkj
      by_cases hj0 : j.val = 0
      · omega
      · have hpred := hbelow ⟨j.val - 1, by omega⟩ (by simp; omega)
        dsimp at hpred; omega
    constructor
    · intro hA
      have heB_true : eB = true := hne.2.symm.trans (List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true hA⟩)
      obtain ⟨j, _, hj⟩ := List.any_eq_true.mp heB_true
      have hjB : consts j = B := of_decide_eq_true hj
      have hij : i = j := Fin.ext ((huniq A i hA).trans (hne.1.trans (huniq B j hjB).symm))
      exact hij ▸ hjB
    · intro hB
      have heA_true : eA = true := hne.2.trans (List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true hB⟩)
      obtain ⟨j, _, hj⟩ := List.any_eq_true.mp heA_true
      have hjA : consts j = A := of_decide_eq_true hj
      have hij : i = j := Fin.ext ((huniq B i hB).trans (hne.1.symm.trans (huniq A j hjA).symm))
      exact hij ▸ hjA
  have hinc1 : ∀ i : Fin c, Included (consts i).1 A.1 ↔ Included (consts i).1 B.1 := by
    intro i
    rw [← treeCutOrder_le_iff, ← treeCutOrder_le_iff]
    exact or_congr (heq_iff i) (hlt_iff i)
  have hinc2 : ∀ i : Fin c, Included A.1 (consts i).1 ↔ Included B.1 (consts i).1 := by
    intro i
    rw [← treeCutOrder_le_iff, ← treeCutOrder_le_iff]
    have hgt : treeCutOrder.lt A (consts i) ↔ treeCutOrder.lt B (consts i) := by
      constructor
      · intro h
        rcases treeCutOrder.total (consts i) B with heq | hlt | hgt'
        · exact False.elim (treeCutOrder.irrefl A ((heq_iff i).mpr heq ▸ h))
        · exact False.elim (treeCutOrder.irrefl A (treeCutOrder.trans h ((hlt_iff i).mpr hlt)))
        · exact hgt'
      · intro h
        rcases treeCutOrder.total (consts i) A with heq | hlt | hgt'
        · exact False.elim (treeCutOrder.irrefl B ((heq_iff i).mp heq ▸ h))
        · exact False.elim (treeCutOrder.irrefl B (treeCutOrder.trans h ((hlt_iff i).mp hlt)))
        · exact hgt'
    exact or_congr ⟨fun h => ((heq_iff i).mp h.symm).symm, fun h => ((heq_iff i).mpr h.symm).symm⟩ hgt
  -- For adjacency: in a strictly sorted sequence `consts`, at most one `consts i` can be adjacent
  -- immediately below `A` (namely `i.val + 1 = nA`), and at most one immediately above `A`.
  have hadj_below_idx : ∀ (X : TreeCut) (i : Fin c),
      treeCutOrder.Gap .adjacent (consts i) X →
      i.val + 1 = ((List.finRange c).filter (fun k => decide (treeCutOrder.lt (consts k) X))).length := by
    intro X i hi
    have hlt : i.val < ((List.finRange c).filter (fun k => decide (treeCutOrder.lt (consts k) X))).length :=
      (hpref X i).mp hi.1
    by_cases hnext : i.val + 1 < c
    · have hnot : ¬ treeCutOrder.lt (consts ⟨i.val + 1, hnext⟩) X := fun h =>
        hi.2 ⟨consts ⟨i.val + 1, hnext⟩, hsort i ⟨i.val + 1, hnext⟩ (by simp), h⟩
      rw [hpref X ⟨i.val + 1, hnext⟩] at hnot
      dsimp at hnot; omega
    · have hle : ((List.finRange c).filter (fun k => decide (treeCutOrder.lt (consts k) X))).length ≤ c :=
        Nat.le_trans (List.length_filter_le ..) (by simp)
      omega
  have hadj_above_idx : ∀ (X : TreeCut) (i : Fin c),
      treeCutOrder.Gap .adjacent X (consts i) →
      i.val = (if (List.finRange c).any (fun k => decide (consts k = X)) then 1 else 0) +
              ((List.finRange c).filter (fun k => decide (treeCutOrder.lt (consts k) X))).length := by
    intro X i hi
    have hnot : ¬ treeCutOrder.lt (consts i) X := fun h =>
      treeCutOrder.irrefl X (treeCutOrder.trans hi.1 h)
    rw [hpref X i] at hnot
    cases heX : (List.finRange c).any (fun k => decide (consts k = X))
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      by_cases hi0 : i.val = 0
      · omega
      · have hne_prev : consts ⟨i.val - 1, by omega⟩ ≠ X := by
          intro heq
          have : (List.finRange c).any (fun k => decide (consts k = X)) = true :=
            List.any_eq_true.mpr ⟨⟨i.val - 1, by omega⟩, List.mem_finRange _, decide_eq_true heq⟩
          rw [heX] at this; cases this
        have hprev : treeCutOrder.lt (consts ⟨i.val - 1, by omega⟩) X := by
          rcases treeCutOrder.total (consts ⟨i.val - 1, by omega⟩) X with heq | hlt | hgt
          · exact False.elim (hne_prev heq)
          · exact hlt
          · exact False.elim (hi.2 ⟨consts ⟨i.val - 1, by omega⟩, hgt, hsort ⟨i.val - 1, by omega⟩ i (by simp; omega)⟩)
        rw [hpref X ⟨i.val - 1, by omega⟩] at hprev
        dsimp at hprev; omega
    · simp only [ite_true]
      obtain ⟨k, _, hk⟩ := List.any_eq_true.mp heX
      have hk_eq : consts k = X := of_decide_eq_true hk
      have hk_lt : k.val < i.val := by
        rcases Nat.lt_trichotomy k.val i.val with hlt | heq | hgt
        · exact hlt
        · have hki : k = i := Fin.ext heq
          exact False.elim (treeCutOrder.irrefl X (by rw [← hk_eq, hki] at hi; exact hk_eq ▸ hki ▸ hi.1))
        · exact False.elim (treeCutOrder.irrefl X (treeCutOrder.trans hi.1 (hk_eq ▸ hsort i k hgt)))
      have hk_idx : k.val = ((List.finRange c).filter (fun j => decide (treeCutOrder.lt (consts j) X))).length := by
        have hkn : ¬ k.val < ((List.finRange c).filter (fun j => decide (treeCutOrder.lt (consts j) X))).length := by
          rw [← hpref X k, hk_eq]; exact treeCutOrder.irrefl _
        by_cases hk0 : k.val = 0
        · omega
        · have hp : treeCutOrder.lt (consts ⟨k.val - 1, by omega⟩) X :=
            hk_eq ▸ hsort ⟨k.val - 1, by omega⟩ k (by simp; omega)
          rw [hpref X ⟨k.val - 1, by omega⟩] at hp
          dsimp at hp; omega
      by_cases hgt : k.val + 1 < i.val
      · exfalso
        have hmid : k.val + 1 < c := by omega
        exact hi.2 ⟨consts ⟨k.val + 1, hmid⟩,
          hk_eq ▸ hsort k ⟨k.val + 1, hmid⟩ (by simp),
          hsort ⟨k.val + 1, hmid⟩ i (by simp [hgt])⟩
      · omega
  refine ⟨hkind, hinc1, hinc2, ?_, ?_⟩
  · intro i
    constructor
    · intro hAi
      have hab_t : (cutSlotOf consts B).adjBelow = true :=
        hab.symm.trans (List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true hAi⟩)
      obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hab_t
      have hBj : treeCutOrder.Gap .adjacent (consts j) B := of_decide_eq_true hj
      have hij : i = j := Fin.ext (by
        have h1 := hadj_below_idx A i hAi
        have h2 := hadj_below_idx B j hBj
        omega)
      exact hij ▸ hBj
    · intro hBi
      have hab_t : (cutSlotOf consts A).adjBelow = true :=
        hab.trans (List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true hBi⟩)
      obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hab_t
      have hAj : treeCutOrder.Gap .adjacent (consts j) A := of_decide_eq_true hj
      have hij : i = j := Fin.ext (by
        have h1 := hadj_below_idx A j hAj
        have h2 := hadj_below_idx B i hBi
        omega)
      exact hij ▸ hAj
  · intro i
    constructor
    · intro hAi
      have haa_t : (cutSlotOf consts B).adjAbove = true :=
        haa.symm.trans (List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true hAi⟩)
      obtain ⟨j, _, hj⟩ := List.any_eq_true.mp haa_t
      have hBj : treeCutOrder.Gap .adjacent B (consts j) := of_decide_eq_true hj
      have hij : i = j := Fin.ext (by
        have h1 := hadj_above_idx A i hAi
        have h2 := hadj_above_idx B j hBj
        have h1' : i.val = (if eA then 1 else 0) + nA := h1
        have h2' : j.val = (if eB then 1 else 0) + nB := h2
        rw [hne.1, hne.2] at h1'; omega)
      exact hij ▸ hBj
    · intro hBi
      have haa_t : (cutSlotOf consts A).adjAbove = true :=
        haa.trans (List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true hBi⟩)
      obtain ⟨j, _, hj⟩ := List.any_eq_true.mp haa_t
      have hAj : treeCutOrder.Gap .adjacent A (consts j) := of_decide_eq_true hj
      have hij : i = j := Fin.ext (by
        have h1 := hadj_above_idx A j hAj
        have h2 := hadj_above_idx B i hBi
        have h1' : j.val = (if eA then 1 else 0) + nA := h1
        have h2' : i.val = (if eB then 1 else 0) + nB := h2
        rw [hne.1, hne.2] at h1'; omega)
      exact hij ▸ hAj

/-- Compute the `PairOrbit c` of an ordered cut pair `(lo, hi)` (`lo ≤ hi`) relative to `consts`. -/
noncomputable def pairOrbitOf {c : Nat} (consts : Fin c → TreeCut) (lo hi : TreeCut) :
    PairOrbit c := by
  classical
  let g : AxisOrder.GapKind :=
    if lo = hi then .equal
    else if treeCutOrder.Gap .adjacent lo hi then .adjacent
    else .withInterior
  exact ⟨cutSlotOf consts lo, cutSlotOf consts hi, g⟩

/-- **Single-Axis Pair Orbit Transport Theorem**:
If two valid cut pairs `(lo₁, hi₁)` and `(lo₂, hi₂)` (with `lo ≤ hi`) have the same
`PairOrbit c` relative to a strictly sorted sequence `consts : Fin c → TreeCut`, then
there is an order automorphism `φ : OrderAuto` fixing every `consts i` and sending
`(lo₁, hi₁)` to `(lo₂, hi₂)`. -/
theorem exists_aut_of_samePairOrbit {c : Nat} {consts : Fin c → TreeCut}
    (hsort : StrictSorted consts)
    {lo₁ hi₁ lo₂ hi₂ : TreeCut}
    (hle₁ : treeCutOrder.le lo₁ hi₁) (hle₂ : treeCutOrder.le lo₂ hi₂)
    (horb : pairOrbitOf consts lo₁ hi₁ = pairOrbitOf consts lo₂ hi₂) :
    ∃ φ : OrderAuto,
      (∀ i : Fin c, φ.actCut (consts i) = consts i) ∧
      φ.actCut lo₁ = lo₂ ∧ φ.actCut hi₁ = hi₂ := by
  classical
  let tuple (lo hi : TreeCut) : Fin (c + 2) → TreeCut := fun idx =>
    if h : idx.val < c then consts ⟨idx.val, h⟩
    else if idx.val = c then lo
    else hi
  have hlo_rel := cutSlot_determines_rel hsort (congrArg PairOrbit.loSlot horb)
  have hhi_rel := cutSlot_determines_rel hsort (congrArg PairOrbit.hiSlot horb)
  have hgap_eq : (pairOrbitOf consts lo₁ hi₁).gap = (pairOrbitOf consts lo₂ hi₂).gap :=
    congrArg PairOrbit.gap horb
  have hgap_of : ∀ {lo hi : TreeCut}, treeCutOrder.le lo hi →
      ((pairOrbitOf consts lo hi).gap = .equal ↔ lo = hi) ∧
      ((pairOrbitOf consts lo hi).gap = .adjacent ↔ treeCutOrder.Gap .adjacent lo hi) := by
    intro lo hi _
    dsimp only [pairOrbitOf]
    by_cases heq : lo = hi
    · constructor
      · simp [heq]
      · simp only [heq, ite_true, reduceCtorEq, false_iff]
        intro hadj; exact treeCutOrder.irrefl hi hadj.1
    · simp only [heq, ite_false]
      by_cases hadj : treeCutOrder.Gap .adjacent lo hi
      · simp [hadj]
      · simp [hadj]
  have hlo_hi_eq : lo₁ = hi₁ ↔ lo₂ = hi₂ := by
    rw [← (hgap_of hle₁).1, ← (hgap_of hle₂).1, hgap_eq]
  have hlo_hi_adj : treeCutOrder.Gap .adjacent lo₁ hi₁ ↔ treeCutOrder.Gap .adjacent lo₂ hi₂ := by
    rw [← (hgap_of hle₁).2, ← (hgap_of hle₂).2, hgap_eq]
  have hsame : SameCutTuple (tuple lo₁ hi₁) (tuple lo₂ hi₂) := {
    le_iff := by
      intro i j
      dsimp only [tuple]
      by_cases hi : i.val < c <;> by_cases hj : j.val < c
      · simp only [hi, hj, dite_true]
      · simp only [hi, hj, dite_true, dite_false]
        by_cases hjc : j.val = c
        · simp only [hjc, ite_true]; exact hlo_rel.2.1 ⟨i.val, hi⟩
        · simp only [hjc, ite_false]; exact hhi_rel.2.1 ⟨i.val, hi⟩
      · simp only [hi, hj, dite_true, dite_false]
        by_cases hic : i.val = c
        · simp only [hic, ite_true]; exact hlo_rel.2.2.1 ⟨j.val, hj⟩
        · simp only [hic, ite_false]; exact hhi_rel.2.2.1 ⟨j.val, hj⟩
      · simp only [hi, hj, dite_false]
        by_cases hic : i.val = c <;> by_cases hjc : j.val = c
        · simp only [hic, hjc, ite_true]
          exact ⟨fun _ {_} x => x, fun _ {_} x => x⟩
        · simp only [hic, hjc, ite_true, ite_false]
          exact ⟨fun _ => treeCutOrder_le_iff.mp hle₂, fun _ => treeCutOrder_le_iff.mp hle₁⟩
        · simp only [hic, hjc, ite_true, ite_false]
          rw [← treeCutOrder_le_iff, ← treeCutOrder_le_iff]
          constructor
          · intro h; exact Or.inl (hlo_hi_eq.mp (treeCutOrder.le_antisymm hle₁ h)).symm
          · intro h; exact Or.inl (hlo_hi_eq.mpr (treeCutOrder.le_antisymm hle₂ h)).symm
        · simp only [hic, hjc, ite_false]
          exact ⟨fun _ {_} x => x, fun _ {_} x => x⟩
    kind_eq := by
      intro i
      dsimp only [tuple]
      by_cases hi : i.val < c
      · simp only [hi, dite_true]
      · simp only [hi, dite_false]
        by_cases hic : i.val = c
        · simp only [hic, ite_true]; exact hlo_rel.1
        · simp only [hic, ite_false]; exact hhi_rel.1
    adj_iff := by
      intro i j
      dsimp only [tuple]
      by_cases hi : i.val < c <;> by_cases hj : j.val < c
      · simp only [hi, hj, dite_true]
      · simp only [hi, hj, dite_true, dite_false]
        by_cases hjc : j.val = c
        · simp only [hjc, ite_true]; exact hlo_rel.2.2.2.1 ⟨i.val, hi⟩
        · simp only [hjc, ite_false]; exact hhi_rel.2.2.2.1 ⟨i.val, hi⟩
      · simp only [hi, hj, dite_true, dite_false]
        by_cases hic : i.val = c
        · simp only [hic, ite_true]; exact hlo_rel.2.2.2.2 ⟨j.val, hj⟩
        · simp only [hic, ite_false]; exact hhi_rel.2.2.2.2 ⟨j.val, hj⟩
      · simp only [hi, hj, dite_false]
        by_cases hic : i.val = c <;> by_cases hjc : j.val = c
        · simp only [hic, hjc, ite_true]
          exact ⟨fun h => False.elim (treeCutOrder.irrefl _ h.1),
                 fun h => False.elim (treeCutOrder.irrefl _ h.1)⟩
        · simp only [hic, hjc, ite_true, ite_false]; exact hlo_hi_adj
        · simp only [hic, hjc, ite_true, ite_false]
          exact ⟨fun h => False.elim (treeCutOrder.irrefl _ (treeCutOrder.lt_of_le_lt hle₁ h.1)),
                 fun h => False.elim (treeCutOrder.irrefl _ (treeCutOrder.lt_of_le_lt hle₂ h.1))⟩
        · simp only [hic, hjc, ite_false]
          exact ⟨fun h => False.elim (treeCutOrder.irrefl _ h.1),
                 fun h => False.elim (treeCutOrder.irrefl _ h.1)⟩
  }
  obtain ⟨φ, hφ⟩ := exists_aut_of_sameCutTuple hsame
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro i
    have := hφ ⟨i.val, by omega⟩
    simpa [tuple, i.isLt] using this
  · have := hφ ⟨c, by omega⟩
    simpa [tuple] using this
  · have := hφ ⟨c + 1, by omega⟩
    simpa [tuple, show ¬ c + 1 < c by omega, show c + 1 ≠ c by omega] using this

/-! ### 4. Multi-axis free profile space and instantiation of `OrbitPruning.Quotient` -/

/-- A concrete free profile over `k` colors, `q` dense protected chains `(List Bool, treeLt)`,
and a dense linear-extension axis `(List Bool, treeLt)`. -/
structure FreeProfile (k q : Nat) where
  color : Fin k
  above : Fin k → Bool
  below : Fin k → Bool
  lo : Fin q → TreeCut
  hi : Fin q → TreeCut
  lo_le_hi : ∀ i : Fin q, treeCutOrder.le (lo i) (hi i)
  prec : List Bool

/-- Product of `q` axis automorphisms plus one precedence-axis automorphism. -/
structure MultiAuto (q : Nat) where
  axis : Fin q → OrderAuto
  precAuto : OrderAuto

/-- Componentwise action of `MultiAuto q` on `FreeProfile k q`. -/
def MultiAuto.act {k q : Nat} (Φ : MultiAuto q) (x : FreeProfile k q) : FreeProfile k q where
  color := x.color
  above := x.above
  below := x.below
  lo i := (Φ.axis i).actCut (x.lo i)
  hi i := (Φ.axis i).actCut (x.hi i)
  lo_le_hi i := treeCutOrder_le_iff.mpr
    (((Φ.axis i).actCut_included (x.lo i) (x.hi i)).mpr (treeCutOrder_le_iff.mp (x.lo_le_hi i)))
  prec := Φ.precAuto.toFun x.prec

/-- Fixed named constants on each of the `q` dense protected axes and on the precedence axis. -/
structure AxisConstants (q c : Nat) where
  axisConsts : Fin q → Fin c → TreeCut
  axisSorted : ∀ i, StrictSorted (axisConsts i)
  precConsts : Fin c → List Bool
  precSorted : ∀ j₁ j₂ : Fin c, j₁.val < j₂.val → treeLt (precConsts j₁) (precConsts j₂)

/-- A `MultiAuto` fixes all constants in `K`. -/
def MultiAuto.Fixes {q c : Nat} (Φ : MultiAuto q) (K : AxisConstants q c) : Prop :=
  (∀ i j, (Φ.axis i).actCut (K.axisConsts i j) = K.axisConsts i j) ∧
  (∀ j, Φ.precAuto.toFun (K.precConsts j) = K.precConsts j)

/-- Relative slot of a precedence point `p : List Bool` with respect to `c` sorted
precedence constants (`0, 2, …, 2c` = open intervals; `1, 3, …, 2c-1` = equal to constant). -/
noncomputable def precSlotOf {c : Nat} (pc : Fin c → List Bool) (p : List Bool) :
    Fin (2 * c + 1) :=
  (cutSlotOf (fun j => TreeCut.before (pc j)) (TreeCut.before p)).slot

/-- Finite orbit of a `FreeProfile k q` relative to `K : AxisConstants q c`. -/
structure FreeOrbit (k q c : Nat) where
  color : Fin k
  above : Fin k → Bool
  below : Fin k → Bool
  axisOrbit : Fin q → PairOrbit c
  precSlot : Fin (2 * c + 1)

noncomputable def freeOrbitOf {k q c : Nat} (K : AxisConstants q c) (x : FreeProfile k q) :
    FreeOrbit k q c where
  color := x.color
  above := x.above
  below := x.below
  axisOrbit i := pairOrbitOf (K.axisConsts i) (x.lo i) (x.hi i)
  precSlot := precSlotOf K.precConsts x.prec

/-- **Multi-Axis Free Profile Homogeneity Theorem**:
Any two free profiles `x, x' : FreeProfile k q` in the same finite `FreeOrbit` relative to
`K : AxisConstants q c` are mapped to each other by a `MultiAuto q` fixing all constants in `K`. -/
theorem exists_multiAuto_of_sameOrbit {k q c : Nat} (K : AxisConstants q c)
    {x x' : FreeProfile k q}
    (horb : freeOrbitOf K x = freeOrbitOf K x') :
    ∃ Φ : MultiAuto q, Φ.Fixes K ∧ Φ.act x = x' := by
  classical
  have hcol : x.color = x'.color := congrArg FreeOrbit.color horb
  have hab : x.above = x'.above := congrArg FreeOrbit.above horb
  have hbl : x.below = x'.below := congrArg FreeOrbit.below horb
  have hax : ∀ i : Fin q,
      ∃ φ : OrderAuto, (∀ j, φ.actCut (K.axisConsts i j) = K.axisConsts i j) ∧
        φ.actCut (x.lo i) = x'.lo i ∧ φ.actCut (x.hi i) = x'.hi i := by
    intro i
    have hi : pairOrbitOf (K.axisConsts i) (x.lo i) (x.hi i) =
              pairOrbitOf (K.axisConsts i) (x'.lo i) (x'.hi i) :=
      congrFun (congrArg FreeOrbit.axisOrbit horb) i
    exact exists_aut_of_samePairOrbit (K.axisSorted i) (x.lo_le_hi i) (x'.lo_le_hi i) hi
  -- On the precedence axis, apply `exists_aut_of_samePairOrbit` to `(before x.prec, before x.prec)`.
  have hprec_sort : StrictSorted (fun j => TreeCut.before (K.precConsts j)) :=
    fun j₁ j₂ h => treeCut_before_lt_before_iff.mpr (K.precSorted j₁ j₂ h)
  have hprec_slot : cutSlotOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x.prec) =
                    cutSlotOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x'.prec) := by
    have hsl : (cutSlotOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x.prec)).slot =
               (cutSlotOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x'.prec)).slot :=
      congrArg FreeOrbit.precSlot horb
    have hk1 : cutKindOf (TreeCut.before x.prec) = .beforePoint :=
      cutKindOf_eq_iff.mpr ⟨x.prec, rfl⟩
    have hk2 : cutKindOf (TreeCut.before x'.prec) = .beforePoint :=
      cutKindOf_eq_iff.mpr ⟨x'.prec, rfl⟩
    -- No two `before` cuts can ever be adjacent (`before p` is only adjacent to `through p`).
    have hno_adj : ∀ p q : List Bool, ¬ treeCutOrder.Gap .adjacent (TreeCut.before p) (TreeCut.before q) := by
      intro p q hadj
      obtain ⟨r, _, h2⟩ := treeCut_adjacent_iff.mp hadj
      exact treeCut_before_ne_through q r h2
    have hab1 : (cutSlotOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x.prec)).adjBelow = false := by
      dsimp only [cutSlotOf]
      cases h : (List.finRange c).any (fun j => decide (treeCutOrder.Gap .adjacent (TreeCut.before (K.precConsts j)) (TreeCut.before x.prec)))
      · rfl
      · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
        exact False.elim (hno_adj _ _ (of_decide_eq_true hj))
    have hab2 : (cutSlotOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x'.prec)).adjBelow = false := by
      dsimp only [cutSlotOf]
      cases h : (List.finRange c).any (fun j => decide (treeCutOrder.Gap .adjacent (TreeCut.before (K.precConsts j)) (TreeCut.before x'.prec)))
      · rfl
      · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
        exact False.elim (hno_adj _ _ (of_decide_eq_true hj))
    have haa1 : (cutSlotOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x.prec)).adjAbove = false := by
      dsimp only [cutSlotOf]
      cases h : (List.finRange c).any (fun j => decide (treeCutOrder.Gap .adjacent (TreeCut.before x.prec) (TreeCut.before (K.precConsts j))))
      · rfl
      · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
        exact False.elim (hno_adj _ _ (of_decide_eq_true hj))
    have haa2 : (cutSlotOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x'.prec)).adjAbove = false := by
      dsimp only [cutSlotOf]
      cases h : (List.finRange c).any (fun j => decide (treeCutOrder.Gap .adjacent (TreeCut.before x'.prec) (TreeCut.before (K.precConsts j))))
      · rfl
      · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
        exact False.elim (hno_adj _ _ (of_decide_eq_true hj))
    cases h1 : cutSlotOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x.prec)
    cases h2 : cutSlotOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x'.prec)
    rw [h1] at hsl hab1 haa1; rw [h2] at hsl hab2 haa2
    have hkind1 : cutKindOf (TreeCut.before x.prec) = _ := rfl
    have h1k : (cutSlotOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x.prec)).kind = .beforePoint := by
      dsimp only [cutSlotOf]; exact hk1
    have h2k : (cutSlotOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x'.prec)).kind = .beforePoint := by
      dsimp only [cutSlotOf]; exact hk2
    rw [h1] at h1k; rw [h2] at h2k
    congr 1
    · exact h1k.trans h2k.symm
    · exact hab1.trans hab2.symm
    · exact haa1.trans haa2.symm
  have hprec_pair : pairOrbitOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x.prec) (TreeCut.before x.prec) =
                    pairOrbitOf (fun j => TreeCut.before (K.precConsts j)) (TreeCut.before x'.prec) (TreeCut.before x'.prec) := by
    dsimp only [pairOrbitOf]
    simp only [ite_true, hprec_slot]
  obtain ⟨ψ, hψ_fix, hψ_map, _⟩ :=
    exists_aut_of_samePairOrbit hprec_sort (Or.inl rfl) (Or.inl rfl) hprec_pair
  let Φ : MultiAuto q := {
    axis := fun i => Classical.choose (hax i)
    precAuto := ψ
  }
  refine ⟨Φ, ⟨fun i j => (Classical.choose_spec (hax i)).1 j, fun j => ?_⟩, ?_⟩
  · have := hψ_fix j
    rw [ψ.actCut_before] at this
    exact treeCut_before_inj this
  · cases x; cases x'
    dsimp only [MultiAuto.act] at *
    subst hcol; subst hab; subst hbl
    congr 1
    · funext i; exact (Classical.choose_spec (hax i)).2.1
    · funext i; exact (Classical.choose_spec (hax i)).2.2
    · rw [ψ.actCut_before] at hψ_map
      exact treeCut_before_inj hψ_map

/-- Action by a `MultiAuto` fixing `K` preserves the `FreeOrbit` of every `FreeProfile`. -/
theorem freeOrbit_act_of_fixes {k q c : Nat} {K : AxisConstants q c}
    {Φ : MultiAuto q} (hfix : Φ.Fixes K) (y : FreeProfile k q) :
    freeOrbitOf K (Φ.act y) = freeOrbitOf K y := by
  classical
  have hslot_inv : ∀ {c : Nat} (φ : OrderAuto) (consts : Fin c → TreeCut)
      (hf : ∀ j, φ.actCut (consts j) = consts j) (A : TreeCut),
      cutSlotOf consts (φ.actCut A) = cutSlotOf consts A := by
    intro c φ consts hf A
    have hlt_eq : ∀ j : Fin c,
        treeCutOrder.lt (consts j) (φ.actCut A) ↔ treeCutOrder.lt (consts j) A := by
      intro j
      have h := φ.actCut_below (consts j) A
      change treeCutOrder.lt (φ.actCut (consts j)) (φ.actCut A) ↔ treeCutOrder.lt (consts j) A at h
      rwa [hf j] at h
    have heq_eq : ∀ j : Fin c, consts j = φ.actCut A ↔ consts j = A := by
      intro j
      constructor
      · intro h
        apply TreeCut.ext; intro z
        have : (φ.actCut (consts j)).1 (φ.toFun z) ↔ (φ.actCut A).1 (φ.toFun z) := by
          rw [hf j, h]
        simpa [OrderAuto.actCut, φ.left_inv] using this
      · intro h; rw [← h, hf j]
    have hadj_eq : ∀ X Y : TreeCut,
        treeCutOrder.Gap .adjacent (φ.actCut X) (φ.actCut Y) ↔ treeCutOrder.Gap .adjacent X Y := by
      intro X Y
      rw [treeCut_adjacent_iff, treeCut_adjacent_iff]
      constructor
      · rintro ⟨p, h1, h2⟩
        refine ⟨φ.invFun p, ?_, ?_⟩
        · have h1' : φ.actCut X = φ.actCut (TreeCut.before (φ.invFun p)) := by
            rw [φ.actCut_before, φ.right_inv]; exact h1
          apply TreeCut.ext; intro z
          have : (φ.actCut X).1 (φ.toFun z) ↔ (φ.actCut (TreeCut.before (φ.invFun p))).1 (φ.toFun z) := by rw [h1']
          simpa [OrderAuto.actCut, φ.left_inv] using this
        · have h2' : φ.actCut Y = φ.actCut (TreeCut.through (φ.invFun p)) := by
            rw [φ.actCut_through, φ.right_inv]; exact h2
          apply TreeCut.ext; intro z
          have : (φ.actCut Y).1 (φ.toFun z) ↔ (φ.actCut (TreeCut.through (φ.invFun p))).1 (φ.toFun z) := by rw [h2']
          simpa [OrderAuto.actCut, φ.left_inv] using this
      · rintro ⟨p, rfl, rfl⟩
        exact ⟨φ.toFun p, φ.actCut_before p, φ.actCut_through p⟩
    have hkind_eq : cutKindOf (φ.actCut A) = cutKindOf A := by
      apply cutKind_unique (cutKindOf_matches _)
      cases hk : cutKindOf A
      · have hA : A = TreeCut.empty := cutKindOf_eq_iff.mp hk
        rw [hA]; apply TreeCut.ext; intro z; rfl
      · have hA : A = TreeCut.full := cutKindOf_eq_iff.mp hk
        rw [hA]; apply TreeCut.ext; intro z; rfl
      · obtain ⟨p, hA⟩ := cutKindOf_eq_iff.mp hk
        exact ⟨φ.toFun p, hA ▸ φ.actCut_before p⟩
      · obtain ⟨p, hA⟩ := cutKindOf_eq_iff.mp hk
        exact ⟨φ.toFun p, hA ▸ φ.actCut_through p⟩
      · obtain ⟨⟨x, hx⟩, ⟨z, hnz⟩, hnb, hnt⟩ := cutKindOf_eq_iff.mp hk
        refine ⟨⟨φ.toFun x, by simpa [OrderAuto.actCut, φ.left_inv] using hx⟩,
          ⟨φ.toFun z, by simpa [OrderAuto.actCut, φ.left_inv] using hnz⟩,
          fun p hp => hnb (φ.invFun p) (by
            apply TreeCut.ext; intro w
            have : (φ.actCut A).1 (φ.toFun w) ↔ (TreeCut.before p).1 (φ.toFun w) := by rw [hp]
            have hlt' : treeLt (φ.toFun w) p ↔ treeLt w (φ.invFun p) := by
              have := φ.inv_map_lt (φ.toFun w) p; rwa [φ.left_inv] at this
            simpa [OrderAuto.actCut, TreeCut.before, φ.left_inv, hlt'] using this),
          fun p hp => hnt (φ.invFun p) (by
            apply TreeCut.ext; intro w
            have : (φ.actCut A).1 (φ.toFun w) ↔ (TreeCut.through p).1 (φ.toFun w) := by rw [hp]
            have hlt' : (φ.toFun w = p ∨ treeLt (φ.toFun w) p) ↔ (w = φ.invFun p ∨ treeLt w (φ.invFun p)) := by
              have h1 : φ.toFun w = p ↔ w = φ.invFun p :=
                ⟨fun h => by rw [← h, φ.left_inv], fun h => by rw [h, φ.right_inv]⟩
              have h2 : treeLt (φ.toFun w) p ↔ treeLt w (φ.invFun p) := by
                have := φ.inv_map_lt (φ.toFun w) p; rwa [φ.left_inv] at this
              exact or_congr h1 h2
            simpa [OrderAuto.actCut, TreeCut.through, φ.left_inv, hlt'] using this)⟩
    -- Now every field of `cutSlotOf` agrees by `hlt_eq`, `heq_eq`, `hadj_eq`, `hkind_eq`!
    have hdec_iff : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) → decide P = decide Q := by
      intro P Q _ _ h
      by_cases hp : P
      · simp [hp, h.mp hp]
      · have hnq : ¬ Q := fun hq => hp (h.mpr hq)
        simp [hp, hnq]
    have hfilt : (List.finRange c).filter (fun i => decide (treeCutOrder.lt (consts i) (φ.actCut A))) =
                 (List.finRange c).filter (fun i => decide (treeCutOrder.lt (consts i) A)) := by
      congr 1; funext i; exact hdec_iff _ _ (hlt_eq i)
    have hany_eq : (List.finRange c).any (fun i => decide (consts i = φ.actCut A)) =
                   (List.finRange c).any (fun i => decide (consts i = A)) := by
      congr 1; funext i; exact hdec_iff _ _ (heq_eq i)
    have hany_ab : (List.finRange c).any (fun i => decide (treeCutOrder.Gap .adjacent (consts i) (φ.actCut A))) =
                   (List.finRange c).any (fun i => decide (treeCutOrder.Gap .adjacent (consts i) A)) := by
      congr 1; funext i
      have h1 := hadj_eq (consts i) A
      rw [hf i] at h1
      exact hdec_iff _ _ h1
    have hany_aa : (List.finRange c).any (fun i => decide (treeCutOrder.Gap .adjacent (φ.actCut A) (consts i))) =
                   (List.finRange c).any (fun i => decide (treeCutOrder.Gap .adjacent A (consts i))) := by
      congr 1; funext i
      have h1 := hadj_eq A (consts i)
      rw [hf i] at h1
      exact hdec_iff _ _ h1
    dsimp only [cutSlotOf]
    congr 1
    apply Fin.ext
    by_cases h1 : ((List.finRange c).any fun i => decide (consts i = A)) = true
    · have h2 : ((List.finRange c).any fun i => decide (consts i = φ.actCut A)) = true :=
        hany_eq.trans h1
      simp only [h1, h2, dite_true, hfilt]
    · have h2 : ¬ ((List.finRange c).any fun i => decide (consts i = φ.actCut A)) = true :=
        fun h => h1 (hany_eq.symm.trans h)
      simp only [h1, h2, hfilt]
  -- Combine all axes + precedence axis!
  dsimp only [freeOrbitOf, MultiAuto.act]
  congr 1
  · funext i
    dsimp only [pairOrbitOf]
    congr 1
    · exact hslot_inv (Φ.axis i) (K.axisConsts i) (hfix.1 i) (y.lo i)
    · exact hslot_inv (Φ.axis i) (K.axisConsts i) (hfix.1 i) (y.hi i)
    · have heq : (Φ.axis i).actCut (y.lo i) = (Φ.axis i).actCut (y.hi i) ↔ y.lo i = y.hi i := by
        constructor
        · intro h; apply TreeCut.ext; intro z
          have : ((Φ.axis i).actCut (y.lo i)).1 ((Φ.axis i).toFun z) ↔
                 ((Φ.axis i).actCut (y.hi i)).1 ((Φ.axis i).toFun z) := by rw [h]
          simpa [OrderAuto.actCut, (Φ.axis i).left_inv] using this
        · intro h; rw [h]
      have hadj : treeCutOrder.Gap .adjacent ((Φ.axis i).actCut (y.lo i)) ((Φ.axis i).actCut (y.hi i)) ↔
                  treeCutOrder.Gap .adjacent (y.lo i) (y.hi i) := by
        rw [treeCut_adjacent_iff, treeCut_adjacent_iff]
        constructor
        · rintro ⟨p, h1, h2⟩
          refine ⟨(Φ.axis i).invFun p, ?_, ?_⟩
          · apply TreeCut.ext; intro z
            have : ((Φ.axis i).actCut (y.lo i)).1 ((Φ.axis i).toFun z) ↔ (TreeCut.before p).1 ((Φ.axis i).toFun z) := by rw [h1]
            have hlt' : treeLt ((Φ.axis i).toFun z) p ↔ treeLt z ((Φ.axis i).invFun p) := by
              have := (Φ.axis i).inv_map_lt ((Φ.axis i).toFun z) p; rwa [(Φ.axis i).left_inv] at this
            simpa [OrderAuto.actCut, TreeCut.before, (Φ.axis i).left_inv, hlt'] using this
          · apply TreeCut.ext; intro z
            have : ((Φ.axis i).actCut (y.hi i)).1 ((Φ.axis i).toFun z) ↔ (TreeCut.through p).1 ((Φ.axis i).toFun z) := by rw [h2]
            have hlt' : ((Φ.axis i).toFun z = p ∨ treeLt ((Φ.axis i).toFun z) p) ↔
                        (z = (Φ.axis i).invFun p ∨ treeLt z ((Φ.axis i).invFun p)) := by
              have h1' : (Φ.axis i).toFun z = p ↔ z = (Φ.axis i).invFun p :=
                ⟨fun h => by rw [← h, (Φ.axis i).left_inv], fun h => by rw [h, (Φ.axis i).right_inv]⟩
              have h2' : treeLt ((Φ.axis i).toFun z) p ↔ treeLt z ((Φ.axis i).invFun p) := by
                have := (Φ.axis i).inv_map_lt ((Φ.axis i).toFun z) p; rwa [(Φ.axis i).left_inv] at this
              exact or_congr h1' h2'
            simpa [OrderAuto.actCut, TreeCut.through, (Φ.axis i).left_inv, hlt'] using this
        · rintro ⟨p, h1, h2⟩
          exact ⟨(Φ.axis i).toFun p, h1 ▸ (Φ.axis i).actCut_before p, h2 ▸ (Φ.axis i).actCut_through p⟩
      by_cases h1 : y.lo i = y.hi i
      · simp [h1]
      · simp only [h1, show ¬ (Φ.axis i).actCut (y.lo i) = (Φ.axis i).actCut (y.hi i) from fun h => h1 (heq.mp h), ite_false]
        by_cases h2 : treeCutOrder.Gap .adjacent (y.lo i) (y.hi i)
        · simp [hadj.mpr h2, h2]
        · simp [h2, show ¬ treeCutOrder.Gap .adjacent ((Φ.axis i).actCut (y.lo i)) ((Φ.axis i).actCut (y.hi i)) from fun h => h2 (hadj.mp h)]
  · dsimp only [precSlotOf]
    rw [← Φ.precAuto.actCut_before]
    exact congrArg CutSlot.slot (hslot_inv Φ.precAuto (fun j => TreeCut.before (K.precConsts j))
      (fun j => by rw [Φ.precAuto.actCut_before, hfix.2 j]) (TreeCut.before y.prec))

private theorem nodup_getElem_inj {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (heq : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons a xs ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ m =>
        have hm : m < xs.length := by simp at hj; omega
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hna (heq ▸ List.getElem_mem hm))
    | succ n =>
      cases j with
      | zero =>
        have hn : n < xs.length := by simp at hi; omega
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hna (heq.symm ▸ List.getElem_mem hn))
      | succ m =>
        have hn : n < xs.length := by simp at hi; omega
        have hm : m < xs.length := by simp at hj; omega
        exact congrArg Nat.succ (ih hnd' hn hm heq)

/-- **Direct Instantiation of `OrbitPruning.Quotient`** (`OrbitSemantics.lean`):
Given any subset `Valid` of `FreeProfile k q` closed under `K`-fixing automorphisms,
a duplicate-free finite orbit list `orbs : List (FreeOrbit k q c)` enumerating the
realized orbits of `Valid`, and any `K`-automorphism-invariant protected/free witness
relations (such as `b6`/`b7`/`b8` from `Certificate.lean`), the resulting
`OrbitPruning.Table` satisfies all axioms of `OrbitPruning.Quotient`, so
`OrbitPruning.Quotient.greatest_expansion` applies immediately. -/
noncomputable def buildQuotient {k q c m : Nat}
    (K : AxisConstants q c)
    (Valid : FreeProfile k q → Prop)
    (hValid_inv : ∀ (Φ : MultiAuto q), Φ.Fixes K → ∀ x, Valid x → Valid (Φ.act x))
    (orbs : List (FreeOrbit k q c))
    (horbs_nd : orbs.Nodup)
    (horbs_cover : ∀ x, Valid x → freeOrbitOf K x ∈ orbs)
    (horbs_inhab : ∀ o ∈ orbs, ∃ x, Valid x ∧ freeOrbitOf K x = o)
    (obligation : Fin orbs.length → Fin m → Bool)
    (witnessProt : { x : FreeProfile k q // Valid x } → Fin m → Prop)
    (hProt_inv : ∀ (Φ : MultiAuto q) (hf : Φ.Fixes K) (x : { x // Valid x }) (e : Fin m),
      witnessProt x e → witnessProt ⟨Φ.act x.1, hValid_inv Φ hf x.1 x.2⟩ e)
    (witnessFree : { x : FreeProfile k q // Valid x } → Fin m → { x : FreeProfile k q // Valid x } → Prop)
    (hFree_inv : ∀ (Φ : MultiAuto q) (hf : Φ.Fixes K) (x y : { x // Valid x }) (e : Fin m),
      witnessFree x e y →
      witnessFree ⟨Φ.act x.1, hValid_inv Φ hf x.1 x.2⟩ e ⟨Φ.act y.1, hValid_inv Φ hf y.1 y.2⟩) :
    Σ' (A : OrbitPruning.Table orbs.length m),
      OrbitPruning.Quotient { x : FreeProfile k q // Valid x } A := by
  classical
  let orbIdx (x : { x : FreeProfile k q // Valid x }) : Fin orbs.length :=
    ⟨Classical.choose (List.mem_iff_getElem.mp (horbs_cover x.1 x.2)),
     (Classical.choose_spec (List.mem_iff_getElem.mp (horbs_cover x.1 x.2))).1⟩
  have horbIdx_get : ∀ x, orbs[(orbIdx x).val] = freeOrbitOf K x.1 :=
    fun x => (Classical.choose_spec (List.mem_iff_getElem.mp (horbs_cover x.1 x.2))).2
  let A : OrbitPruning.Table orbs.length m := {
    obligation := obligation
    protectedWitness := fun o e =>
      decide (∃ x : { x // Valid x }, orbIdx x = o ∧ witnessProt x e)
    edge := fun o e d =>
      decide (∃ x y : { x // Valid x }, orbIdx x = o ∧ orbIdx y = d ∧ witnessFree x e y)
  }
  refine ⟨A, {
    orbit := orbIdx
    witnessProtected := witnessProt
    witnessFree := witnessFree
    inhabitedOrbit := by
      intro o
      obtain ⟨x, hx, hfx⟩ := horbs_inhab orbs[o.val] (List.getElem_mem o.isLt)
      refine ⟨⟨x, hx⟩, Fin.ext (nodup_getElem_inj horbs_nd (orbIdx ⟨x, hx⟩).isLt o.isLt ?_)⟩
      exact (horbIdx_get ⟨x, hx⟩).trans hfx
    protectedCorrect := by
      intro x e
      dsimp only [A]
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨x', hx', hp'⟩
        have hfo : freeOrbitOf K x'.1 = freeOrbitOf K x.1 := by
          rw [← horbIdx_get x', ← horbIdx_get x, hx']
        obtain ⟨Φ, hfix, hact⟩ := exists_multiAuto_of_sameOrbit K hfo
        have hsub : (⟨Φ.act x'.1, hValid_inv Φ hfix x'.1 x'.2⟩ : { z // Valid z }) = x :=
          Subtype.ext hact
        exact hsub ▸ hProt_inv Φ hfix x' e hp'
      · intro hp; exact ⟨x, rfl, hp⟩
    edgeCorrect := by
      intro o e d
      dsimp only [A]
      exact decide_eq_true_iff
    transport := by
      intro x x' e y hox hwf
      have hfo : freeOrbitOf K x.1 = freeOrbitOf K x'.1 := by
        rw [← horbIdx_get x, ← horbIdx_get x', hox]
      obtain ⟨Φ, hfix, hact⟩ := exists_multiAuto_of_sameOrbit K hfo
      let y' : { z // Valid z } := ⟨Φ.act y.1, hValid_inv Φ hfix y.1 y.2⟩
      have hsub : (⟨Φ.act x.1, hValid_inv Φ hfix x.1 x.2⟩ : { z // Valid z }) = x' :=
        Subtype.ext hact
      have hwf' : witnessFree x' e y' := hsub ▸ hFree_inv Φ hfix x y e hwf
      refine ⟨y', Fin.ext (nodup_getElem_inj horbs_nd (orbIdx y').isLt (orbIdx y).isLt ?_), hwf'⟩
      rw [horbIdx_get y', horbIdx_get y]
      exact freeOrbit_act_of_fixes hfix y.1
  }⟩

/-! ### 5. Automorphism invariance of `Reconstruction.Data` relations on free profiles -/

/-- Canonical `Reconstruction.Data` view of `FreeProfile k q` (for free points, `anchor = none`). -/
def freeData {k q : Nat} (forced : Fin k → Fin k → Prop) :
    Data (FreeProfile k q) (Fin k) (Fin q) (fun _ => List Bool) where
  color x := x.color
  above x t := x.above t = true
  below x t := x.below t = true
  lo x i := (x.lo i).1
  hi x i := (x.hi i).1
  anchor _ := none
  anchorGap := fun {_ _} h => by cases h
  precedes x y := treeLt x.prec y.prec
  precedes_irrefl x := treeLt_irrefl x.prec
  precedes_trans := fun {_ _ _} => treeLt_trans
  forced := forced

theorem freeData_Q_inv {k q : Nat} (forced : Fin k → Fin k → Prop) (Φ : MultiAuto q)
    (x y : FreeProfile k q) :
    (freeData forced).Q (Φ.act x) (Φ.act y) ↔ (freeData forced).Q x y := by
  have hW : (freeData forced).W (Φ.act x) (Φ.act y) ↔ (freeData forced).W x y :=
    ⟨fun _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩,
     fun _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
  refine and_congr Iff.rfl (and_congr ?_ (and_congr hW (Φ.precAuto.map_lt x.prec y.prec).symm))
  constructor
  · intro hM i
    exact ⟨((Φ.axis i).actCut_included (x.lo i) (y.lo i)).mp (hM i).1,
           ((Φ.axis i).actCut_included (x.hi i) (y.hi i)).mp (hM i).2⟩
  · intro hM i
    exact ⟨((Φ.axis i).actCut_included (x.lo i) (y.lo i)).mpr (hM i).1,
           ((Φ.axis i).actCut_included (x.hi i) (y.hi i)).mpr (hM i).2⟩

theorem freeData_F_inv {k q : Nat} (forced : Fin k → Fin k → Prop) (Φ : MultiAuto q)
    (x y : FreeProfile k q) :
    (freeData forced).F (Φ.act x) (Φ.act y) ↔ (freeData forced).F x y :=
  Iff.rfl

theorem freeData_Separated_inv {k q : Nat} (forced : Fin k → Fin k → Prop) (Φ : MultiAuto q)
    (x y : FreeProfile k q) :
    (freeData forced).Separated (Φ.act x) (Φ.act y) ↔ (freeData forced).Separated x y := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, ((Φ.axis i).actCut_below (x.hi i) (y.lo i)).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, ((Φ.axis i).actCut_below (x.hi i) (y.lo i)).mpr hi⟩

/-- Direct corollary of `buildQuotient` and `OrbitPruning.Quotient.greatest_expansion`:
expanding the greatest fixed point `A.greatest` yields the unique largest witness-closed
subset of valid free profiles. -/
theorem buildQuotient_greatest_expansion {k q c m : Nat}
    (K : AxisConstants q c)
    (Valid : FreeProfile k q → Prop)
    (hValid_inv : ∀ (Φ : MultiAuto q), Φ.Fixes K → ∀ x, Valid x → Valid (Φ.act x))
    (orbs : List (FreeOrbit k q c))
    (horbs_nd : orbs.Nodup)
    (horbs_cover : ∀ x, Valid x → freeOrbitOf K x ∈ orbs)
    (horbs_inhab : ∀ o ∈ orbs, ∃ x, Valid x ∧ freeOrbitOf K x = o)
    (obligation : Fin orbs.length → Fin m → Bool)
    (witnessProt : { x : FreeProfile k q // Valid x } → Fin m → Prop)
    (hProt_inv : ∀ (Φ : MultiAuto q) (hf : Φ.Fixes K) (x : { x // Valid x }) (e : Fin m),
      witnessProt x e → witnessProt ⟨Φ.act x.1, hValid_inv Φ hf x.1 x.2⟩ e)
    (witnessFree : { x : FreeProfile k q // Valid x } → Fin m → { x : FreeProfile k q // Valid x } → Prop)
    (hFree_inv : ∀ (Φ : MultiAuto q) (hf : Φ.Fixes K) (x y : { x // Valid x }) (e : Fin m),
      witnessFree x e y →
      witnessFree ⟨Φ.act x.1, hValid_inv Φ hf x.1 x.2⟩ e ⟨Φ.act y.1, hValid_inv Φ hf y.1 y.2⟩) :
    let res := buildQuotient K Valid hValid_inv orbs horbs_nd horbs_cover horbs_inhab
      obligation witnessProt hProt_inv witnessFree hFree_inv
    res.2.Closed (res.2.Expand (· ∈ res.1.greatest)) ∧
      ∀ S, res.2.Closed S → ∀ x, S x → res.2.orbit x ∈ res.1.greatest :=
  (buildQuotient K Valid hValid_inv orbs horbs_nd horbs_cover horbs_inhab
    obligation witnessProt hProt_inv witnessFree hFree_inv).2.greatest_expansion

end FO2PO.CutOrbits
