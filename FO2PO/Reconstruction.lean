import FO2PO.NormalForm

namespace FO2PO.Reconstruction

universe u v w z

def Included (A B : D → Prop) : Prop := ∀ ⦃x⦄, A x → B x
def Below (A B : D → Prop) : Prop := Included A B ∧ ∃ x, B x ∧ ¬ A x

theorem Included.trans {A B C : D → Prop}
    (hab : Included A B) (hbc : Included B C) : Included A C :=
  fun {_} h => hbc (hab h)

theorem Below.of_left {A B C : D → Prop}
    (hab : Included A B) (hbc : Below B C) : Below A C := by
  rcases hbc with ⟨hbc, p, hpc, hpb⟩
  exact ⟨hab.trans hbc, p, hpc, fun hpa => hpb (hab hpa)⟩

theorem Below.of_right {A B C : D → Prop}
    (hab : Below A B) (hbc : Included B C) : Below A C := by
  rcases hab with ⟨hab, p, hpb, hpa⟩
  exact ⟨hab.trans hbc, p, hbc hpb, hpa⟩

structure Data (D : Type u) (C : Type v) (I : Type w) (Axis : I → Type z) where
  color : D → C
  above : D → C → Prop
  below : D → C → Prop
  lo : D → (i : I) → Axis i → Prop
  hi : D → (i : I) → Axis i → Prop
  anchor : D → Option I
  anchorGap : ∀ ⦃x i⦄, anchor x = some i → Below (lo x i) (hi x i)
  precedes : D → D → Prop
  precedes_irrefl : ∀ x, ¬ precedes x x
  precedes_trans : ∀ ⦃x y z⦄, precedes x y → precedes y z → precedes x z
  forced : C → C → Prop

namespace Data

variable {D : Type u} {C : Type v} {I : Type w} {Axis : I → Type z} (B : Data D C I Axis)

def afterTypes (x : D) (c : C) : Prop := B.color x = c ∨ B.above x c
def beforeTypes (x : D) (c : C) : Prop := B.color x = c ∨ B.below x c

def P (x y : D) : Prop :=
  Included (B.afterTypes y) (B.above x) ∧ Included (B.beforeTypes x) (B.below y)

def M (x y : D) : Prop :=
  ∀ i, Included (B.lo x i) (B.lo y i) ∧ Included (B.hi x i) (B.hi y i)

def W (x y : D) : Prop :=
  (∀ i, B.anchor x = some i → Included (B.hi x i) (B.lo y i)) ∧
  (∀ i, B.anchor y = some i → Included (B.hi x i) (B.lo y i))

def Q (x y : D) : Prop := B.P x y ∧ B.M x y ∧ B.W x y ∧ B.precedes x y

def F (x y : D) : Prop :=
  ∃ p q, B.afterTypes x p ∧ B.beforeTypes y q ∧ B.forced p q

def Protected (x : D) : Prop := ∃ i, B.anchor x = some i

def Separated (x y : D) : Prop := ∃ i, Below (B.hi x i) (B.lo y i)

def G (x y : D) : Prop := B.Q x y ∧ (B.Protected x ∨ B.Protected y)

def H (x y : D) : Prop := B.Q x y ∧ ¬ B.Protected x ∧ ¬ B.Protected y ∧ B.Separated x y

def T (level : D → Int) (x y : D) : Prop :=
  B.Q x y ∧ ¬ B.Protected x ∧ ¬ B.Protected y ∧ level x < level y

def R (level : D → Int) (x y : D) : Prop :=
  B.F x y ∨ B.G x y ∨ B.H x y ∨ B.T level x y

variable {B}

theorem Q.trans {x y z : D} (hxy : B.Q x y) (hyz : B.Q y z) : B.Q x z := by
  rcases hxy with ⟨hp, hm, hw, ha⟩
  rcases hyz with ⟨hp', hm', hw', ha'⟩
  refine ⟨⟨fun {_} h => hp.1 (Or.inr (hp'.1 h)), fun {_} h => hp'.2 (Or.inr (hp.2 h))⟩,
    fun i => ⟨(hm i).1.trans (hm' i).1, (hm i).2.trans (hm' i).2⟩,
    ⟨fun i hx => (hw.1 i hx).trans (hm' i).1, fun i hz => (hm i).2.trans (hw'.2 i hz)⟩,
    B.precedes_trans ha ha'⟩

theorem Q.irrefl (x : D) : ¬ B.Q x x := fun h => B.precedes_irrefl x h.2.2.2

theorem F.after {x y z : D} (hxy : B.F x y) (hyz : B.P y z) : B.F x z := by
  rcases hxy with ⟨p, q, hp, hq, hf⟩
  exact ⟨p, q, hp, Or.inr (hyz.2 hq), hf⟩

theorem F.before {x y z : D} (hxy : B.P x y) (hyz : B.F y z) : B.F x z := by
  rcases hyz with ⟨p, q, hp, hq, hf⟩
  exact ⟨p, q, Or.inr (hxy.1 hp), hq, hf⟩

theorem R.subQ {level : D → Int} (forcedSound : ∀ {x y}, B.F x y → B.Q x y)
    {x y : D} (h : B.R level x y) : B.Q x y := by
  rcases h with hf | hg | hh | ht
  · exact forcedSound hf
  · exact hg.1
  · exact hh.1
  · exact ht.1

theorem R.irrefl {level : D → Int} (forcedSound : ∀ {x y}, B.F x y → B.Q x y)
    (x : D) : ¬ B.R level x x :=
  fun h => Q.irrefl x (R.subQ forcedSound h)

theorem R.trans {level : D → Int} (forcedSound : ∀ {x y}, B.F x y → B.Q x y)
    {x y z : D} (hxy : B.R level x y) (hyz : B.R level y z) : B.R level x z := by
  classical
  have qxy := R.subQ forcedSound hxy
  have qyz := R.subQ forcedSound hyz
  have qxz := qxy.trans qyz
  by_cases hf : B.F x y
  · exact Or.inl (hf.after qyz.1)
  by_cases hf' : B.F y z
  · exact Or.inl (hf'.before qxy.1)
  by_cases hx : B.Protected x
  · exact Or.inr (Or.inl ⟨qxz, Or.inl hx⟩)
  by_cases hz : B.Protected z
  · exact Or.inr (Or.inl ⟨qxz, Or.inr hz⟩)
  have ofGap (gap : B.Separated x z) : B.R level x z :=
    Or.inr (Or.inr (Or.inl ⟨qxz, hx, hz, gap⟩))
  by_cases hy : B.Protected y
  · obtain ⟨i, hi⟩ := hy
    exact ofGap ⟨i, Below.of_right (Below.of_left (qxy.2.2.1.2 i hi) (B.anchorGap hi))
      (qyz.2.2.1.1 i hi)⟩
  have hleft : B.H x y ∨ B.T level x y := by
    rcases hxy with f | g | hh | tt
    · exact False.elim (hf f)
    · exact False.elim (g.2.elim hx hy)
    · exact Or.inl hh
    · exact Or.inr tt
  have hright : B.H y z ∨ B.T level y z := by
    rcases hyz with f | g | hh | tt
    · exact False.elim (hf' f)
    · exact False.elim (g.2.elim hy hz)
    · exact Or.inl hh
    · exact Or.inr tt
  rcases hleft with hh | ht
  · obtain ⟨i, hi⟩ := hh.2.2.2
    exact ofGap ⟨i, Below.of_right hi (qyz.2.1 i).1⟩
  rcases hright with hh | ht'
  · obtain ⟨i, hi⟩ := hh.2.2.2
    exact ofGap ⟨i, Below.of_left (qxy.2.1 i).2 hi⟩
  exact Or.inr (Or.inr (Or.inr ⟨qxz, hx, hz, Int.lt_trans ht.2.2.2 ht'.2.2.2⟩))

theorem forced_colors {x y : D} (h : B.forced (B.color x) (B.color y)) :
    B.R level x y :=
  Or.inl ⟨B.color x, B.color y, Or.inl rfl, Or.inl rfl, h⟩

theorem comparison_of_protected {x y : D} (q : B.Q x y)
    (h : B.Protected x ∨ B.Protected y) : B.R level x y :=
  Or.inr (Or.inl ⟨q, h⟩)

theorem no_comparison_of_same_level {level : D → Int} {x y : D}
    (hx : ¬ B.Protected x) (hy : ¬ B.Protected y)
    (hF : ¬ B.F x y) (hS : ¬ B.Separated x y) (hl : level x = level y) :
    ¬ B.R level x y := by
  rintro (f | g | h | t)
  · exact hF f
  · exact g.2.elim hx hy
  · exact hS h.2.2.2
  · exact Int.lt_irrefl _ (hl ▸ t.2.2.2)

theorem no_comparison_of_endpoint_failure {x y : D} {level : D → Int}
    (forcedSound : ∀ {x y}, B.F x y → B.Q x y) (h : ¬ B.W x y) :
    ¬ B.R level x y := fun hr => h (R.subQ forcedSound hr).2.2.1

/-- There is one copy of a protected point, and two copies at each integer
level for every free point. -/
abbrev Copies (B : Data D C I Axis) :=
  {v : D × Int × Bool // B.Protected v.1 → v.2 = (0, false)}

def canonical (B : Data D C I Axis) (x : D) : B.Copies :=
  ⟨(x, 0, false), fun _ => rfl⟩

def freeCopy (B : Data D C I Axis) (x : D) (h : ¬ B.Protected x)
    (k : Int) (lane : Bool) : B.Copies :=
  ⟨(x, k, lane), fun hp => (h hp).elim⟩

def lift (B : Data D C I Axis) : Data B.Copies C I Axis where
  color x := B.color x.1.1
  above x := B.above x.1.1
  below x := B.below x.1.1
  lo x := B.lo x.1.1
  hi x := B.hi x.1.1
  anchor x := B.anchor x.1.1
  anchorGap := fun {_ _} h => B.anchorGap h
  precedes x y := B.precedes x.1.1 y.1.1
  precedes_irrefl x := B.precedes_irrefl x.1.1
  precedes_trans := fun {_ _ _} h h' => B.precedes_trans h h'
  forced := B.forced

def copyLt (B : Data D C I Axis) : B.Copies → B.Copies → Prop :=
  B.lift.R (fun x => x.1.2.1)

theorem copy_forced_sound (B : Data D C I Axis)
    (h : ∀ {x y}, B.F x y → B.Q x y) :
    ∀ {x y}, B.lift.F x y → B.lift.Q x y := fun {_ _} hf => h hf

theorem copyLt_trans (B : Data D C I Axis)
    (h : ∀ {x y}, B.F x y → B.Q x y) :
    ∀ {x y z}, B.copyLt x y → B.copyLt y z → B.copyLt x z :=
  R.trans (B.copy_forced_sound h)

theorem copyLt_irrefl (B : Data D C I Axis)
    (h : ∀ {x y}, B.F x y → B.Q x y) (x : B.Copies) : ¬ B.copyLt x x :=
  R.irrefl (B.copy_forced_sound h) x

theorem upper_witness (B : Data D C I Axis) (x : B.Copies) (y : D)
    (hq : B.Q x.1.1 y) : ∃ z : B.Copies, z.1.1 = y ∧ B.copyLt x z := by
  classical
  by_cases hx : B.Protected x.1.1
  · exact ⟨B.canonical y, rfl, comparison_of_protected hq (Or.inl hx)⟩
  by_cases hy : B.Protected y
  · exact ⟨B.canonical y, rfl, comparison_of_protected hq (Or.inr hy)⟩
  exact ⟨B.freeCopy y hy (x.1.2.1 + 1) false, rfl,
    Or.inr (Or.inr (Or.inr ⟨hq, hx, hy, show x.1.2.1 < x.1.2.1 + 1 by omega⟩))⟩

theorem lower_witness (B : Data D C I Axis) (x : B.Copies) (y : D)
    (hq : B.Q y x.1.1) : ∃ z : B.Copies, z.1.1 = y ∧ B.copyLt z x := by
  classical
  by_cases hx : B.Protected x.1.1
  · exact ⟨B.canonical y, rfl, comparison_of_protected hq (Or.inr hx)⟩
  by_cases hy : B.Protected y
  · exact ⟨B.canonical y, rfl, comparison_of_protected hq (Or.inl hy)⟩
  exact ⟨B.freeCopy y hy (x.1.2.1 - 1) false, rfl,
    Or.inr (Or.inr (Or.inr ⟨hq, hy, hx, show x.1.2.1 - 1 < x.1.2.1 by omega⟩))⟩

theorem free_incomparable_witness (B : Data D C I Axis) (x : B.Copies) (y : D)
    (hx : ¬ B.Protected x.1.1) (hy : ¬ B.Protected y)
    (hxy : ¬ B.F x.1.1 y) (hyx : ¬ B.F y x.1.1)
    (hsxy : ¬ B.Separated x.1.1 y) (hsyx : ¬ B.Separated y x.1.1) :
    ∃ z : B.Copies, z.1.1 = y ∧ x ≠ z ∧ ¬ B.copyLt x z ∧ ¬ B.copyLt z x := by
  let z := B.freeCopy y hy x.1.2.1 (!x.1.2.2)
  refine ⟨z, rfl, ?_, no_comparison_of_same_level hx hy hxy hsxy rfl,
    no_comparison_of_same_level hy hx hyx hsyx rfl⟩
  intro heq
  have hh := congrArg (fun w : B.Copies => w.1.2.2) heq
  change x.1.2.2 = !x.1.2.2 at hh
  cases lane : x.1.2.2 <;> simp [lane] at hh

end Data

end FO2PO.Reconstruction
