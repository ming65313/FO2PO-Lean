import FO2PO.Reconstruction

namespace FO2PO.NormalForm

open Reconstruction

universe u v w

/-- Semantic profile data before discretization into orbit tables and a
protected data tree. The clause checks are on profiles, prior to copying. -/
structure ProfileCertificate (J : Input) (D : Type u) (I : Type v) (Axis : I → Type w) where
  data : Data D (Fin J.colors) I Axis
  inhabited : Nonempty D
  forcedSound : ∀ {a b}, data.F a b → data.Q a b
  check : ∀ c ∈ J.clauses,
    match c with
    | .b1 t => (∀ a, data.color a = t → data.Protected a) ∧
        ∀ a b, data.color a = t → data.color b = t → a = b
    | .b2a t => ∀ a b, data.color a = t → data.color b = t → ¬ data.Q a b
    | .b2b t s => (∀ a, data.color a = t → data.color a ≠ s) ∧
        ∀ a b, data.color a = t → data.color b = s → ¬ data.Q a b ∧ ¬ data.Q b a
    | .b3 t s => data.forced t s
    | .b4 t s => ∀ a b, data.color a = t → data.color b = s → ¬ data.Q a b
    | .b5a t => (∀ a, data.color a = t → data.Protected a) ∧
        ∀ a b, data.color a = t → data.color b = t → a ≠ b → data.Q a b ∨ data.Q b a
    | .b5b t s => ∀ a b, data.color a = t → data.color b = s →
        (data.Protected a ∨ data.Protected b) ∧ (data.Q a b ∨ data.Q b a)
    | .b6 t target => ∀ a, data.color a = t → ∃ b, data.color b ∈ target ∧ data.Q a b
    | .b7 t target => ∀ a, data.color a = t → ∃ b, data.color b ∈ target ∧ data.Q b a
    | .b8 t target => ∀ a, data.color a = t → ∃ b, data.color b ∈ target ∧
        ((¬ data.Protected a ∧ ¬ data.Protected b ∧ ¬ data.F a b ∧ ¬ data.F b a ∧
          ¬ data.Separated a b ∧ ¬ data.Separated b a) ∨
        (a ≠ b ∧ ¬ data.Q a b ∧ ¬ data.Q b a))
    | .b9 allowed => ∀ a, data.color a ∈ allowed
    | .b10 target => ∃ a, data.color a ∈ target

namespace ProfileCertificate

variable {J : Input} {D : Type u} {I : Type v} {Axis : I → Type w}
  (K : ProfileCertificate J D I Axis)

def model : ColoredOrder J.colors where
  Domain := K.data.Copies
  nonempty := let ⟨a⟩ := K.inhabited; ⟨K.data.canonical a⟩
  color a := K.data.color a.1.1
  lt := K.data.copyLt
  irrefl := K.data.copyLt_irrefl K.forcedSound
  trans := K.data.copyLt_trans K.forcedSound

private theorem lt_implies_Q {a b : K.data.Copies} (h : K.data.copyLt a b) :
    K.data.Q a.1.1 b.1.1 :=
  Data.R.subQ (K.data.copy_forced_sound K.forcedSound) h

private theorem protected_unique {a b : K.data.Copies}
    (h : a.1.1 = b.1.1) (hp : K.data.Protected a.1.1) : a = b := by
  apply Subtype.ext
  exact Prod.ext h ((a.2 hp).trans (b.2 (h ▸ hp)).symm)

private theorem model_comparable {a b : K.data.Copies}
    (hp : K.data.Protected a.1.1 ∨ K.data.Protected b.1.1)
    (h : K.data.Q a.1.1 b.1.1 ∨ K.data.Q b.1.1 a.1.1) :
    K.data.copyLt a b ∨ K.data.copyLt b a :=
  h.elim (fun q => Or.inl (Data.comparison_of_protected q hp))
    (fun q => Or.inr (Data.comparison_of_protected q hp.symm))

theorem model_satisfies : Models J K.model := by
  intro clause hc
  have checked := K.check clause hc
  cases clause with
  | b1 t =>
    intro a b ha hb
    exact K.protected_unique (checked.2 _ _ ha hb) (checked.1 _ ha)
  | b2a t =>
    intro a b ha hb hn
    exact ⟨hn, fun h => checked _ _ ha hb (K.lt_implies_Q h),
      fun h => checked _ _ hb ha (K.lt_implies_Q h)⟩
  | b2b t s =>
    intro a b ha hb
    have pair := checked.2 _ _ ha hb
    refine ⟨?_, fun h => pair.1 (K.lt_implies_Q h), fun h => pair.2 (K.lt_implies_Q h)⟩
    intro heq
    subst b
    exact checked.1 _ ha hb
  | b3 t s =>
    intro a b ha hb
    apply Data.forced_colors (B := K.data.lift)
    change K.data.color a.1.1 = t at ha
    change K.data.color b.1.1 = s at hb
    change K.data.forced (K.data.color a.1.1) (K.data.color b.1.1)
    simpa only [ha, hb] using checked
  | b4 t s =>
    intro a b ha hb h
    exact checked _ _ ha hb (K.lt_implies_Q h)
  | b5a t =>
    intro a b ha hb hn
    have hp := checked.1 _ ha
    have distinct : a.1.1 ≠ b.1.1 := fun h => hn (K.protected_unique h hp)
    exact K.model_comparable (Or.inl hp) (checked.2 _ _ ha hb distinct)
  | b5b t s =>
    intro a b ha hb
    have pair := checked _ _ ha hb
    exact K.model_comparable pair.1 pair.2
  | b6 t target =>
    intro a ha
    obtain ⟨b, hb, hq⟩ := checked _ ha
    obtain ⟨z, hz, hlt⟩ := K.data.upper_witness a b hq
    refine ⟨z, ?_, hlt⟩
    change K.data.color z.1.1 ∈ target
    simpa only [hz] using hb
  | b7 t target =>
    intro a ha
    obtain ⟨b, hb, hq⟩ := checked _ ha
    obtain ⟨z, hz, hlt⟩ := K.data.lower_witness a b hq
    refine ⟨z, ?_, hlt⟩
    change K.data.color z.1.1 ∈ target
    simpa only [hz] using hb
  | b8 t target =>
    intro a ha
    obtain ⟨b, hb, free | separated⟩ := checked _ ha
    · obtain ⟨z, hz, hne, hlt₁, hlt₂⟩ :=
        K.data.free_incomparable_witness a b free.1 free.2.1 free.2.2.1
          free.2.2.2.1 free.2.2.2.2.1 free.2.2.2.2.2
      refine ⟨z, ?_, hne, hlt₁, hlt₂⟩
      change K.data.color z.1.1 ∈ target
      simpa only [hz] using hb
    · exact ⟨K.data.canonical b, hb,
        fun h => separated.1 (congrArg (fun z : K.data.Copies => z.1.1) h),
        fun h => separated.2.1 (K.lt_implies_Q h), fun h => separated.2.2 (K.lt_implies_Q h)⟩
  | b9 allowed =>
    intro a
    exact checked _
  | b10 target =>
    obtain ⟨a, ha⟩ := checked
    exact ⟨K.data.canonical a, ha⟩

theorem satisfiable (K : ProfileCertificate J D I Axis) : NormalForm.Satisfiable.{u} J := ⟨K.model, K.model_satisfies⟩

end ProfileCertificate

end FO2PO.NormalForm
