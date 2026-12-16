import FO2PO.Certificate
import FO2PO.Cuts

namespace FO2PO.NormalForm

open Reconstruction

structure LinearExtension (M : ColoredOrder k) where
  lt : M.Domain → M.Domain → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  total : ∀ {x y}, x ≠ y → lt x y ∨ lt y x
  extendsOrder : ∀ {x y}, M.lt x y → lt x y

namespace LinearExtension

variable {J : Input} {M : ColoredOrder J.colors} (E : LinearExtension M) (hM : Models J M)

def protectedChain (t : Fin J.colors) : Cuts.Chain M where
  mem a := chainSpecified J t ∧ M.color a = t
  total := by
    intro s t hs ht
    classical
    by_cases heq : s = t
    · exact Or.inl heq
    · rcases hs.1 with hc | hc
      · exact Or.inr (hM _ hc s t hs.2 ht.2 heq)
      · exact False.elim (heq (hM _ hc s t hs.2 ht.2))

noncomputable def data : Data M.Domain (Fin J.colors) (Fin J.colors)
    (fun t => (protectedChain hM t).Point) := by
  classical
  exact {
    color := M.color
    above a t := ∃ b, M.color b = t ∧ M.lt a b
    below a t := ∃ b, M.color b = t ∧ M.lt b a
    lo a t := (protectedChain hM t).lo a
    hi a t := (protectedChain hM t).hi a
    anchor a := if chainSpecified J (M.color a) then some (M.color a) else none
    anchorGap := by
      intro a t h
      by_cases hc : chainSpecified J (M.color a)
      · have ht : M.color a = t := by simpa [hc] using h
        subst t
        exact ⟨(protectedChain hM _).lo_le_hi a, ⟨a, hc, rfl⟩, M.irrefl a, M.irrefl a⟩
      · simp [hc] at h
    precedes := E.lt
    precedes_irrefl := E.irrefl
    precedes_trans := fun {_ _ _} => E.trans
    forced := fun t s => .b3 t s ∈ J.clauses
  }

theorem anchor_iff (a : M.Domain) (t : Fin J.colors) :
    (E.data hM).anchor a = some t ↔ chainSpecified J t ∧ M.color a = t := by
  classical
  change (if chainSpecified J (M.color a) then some (M.color a) else none) = some t ↔ _
  by_cases hc : chainSpecified J (M.color a)
  · simp only [hc, ite_true, Option.some.injEq]
    exact ⟨fun ht => ⟨ht ▸ hc, ht⟩, And.right⟩
  · simp only [hc, ite_false, reduceCtorEq, false_iff]
    exact fun h => hc (h.2.symm ▸ h.1)

theorem is_protected (a : M.Domain) :
    (E.data hM).Protected a ↔ chainSpecified J (M.color a) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hc, heq⟩ := (E.anchor_iff hM a t).mp ht
    exact heq.symm ▸ hc
  · intro hc
    exact ⟨M.color a, (E.anchor_iff hM a _).mpr ⟨hc, rfl⟩⟩

theorem actual_Q {a b : M.Domain} (h : M.lt a b) : (E.data hM).Q a b := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, E.extendsOrder h⟩
  · intro t ht
    rcases ht with ht | ⟨c, hc, hl⟩
    · exact ⟨b, ht, h⟩
    · exact ⟨c, hc, M.trans h hl⟩
  · intro t ht
    rcases ht with ht | ⟨c, hc, hl⟩
    · exact ⟨a, ht, h⟩
    · exact ⟨c, hc, M.trans hl h⟩
  · intro t
    exact ⟨(protectedChain hM t).lo_mono h, (protectedChain hM t).hi_mono h⟩
  · intro t ht
    let s : (protectedChain hM t).Point := ⟨a, (E.anchor_iff hM a t).mp ht⟩
    intro c hc
    exact ((protectedChain hM t).from_member b s).mp h
      (((protectedChain hM t).hi_at_member s c).mp hc)
  · intro t ht
    let s : (protectedChain hM t).Point := ⟨b, (E.anchor_iff hM b t).mp ht⟩
    exact ((protectedChain hM t).to_member a s).mp h

theorem Q_actual_of_protected {a b : M.Domain}
    (hp : (E.data hM).Protected a ∨ (E.data hM).Protected b)
    (h : (E.data hM).Q a b) : M.lt a b := by
  rcases hp with ⟨t, ht⟩ | ⟨t, ht⟩
  · let s : (protectedChain hM t).Point := ⟨a, (E.anchor_iff hM a t).mp ht⟩
    exact h.2.2.1.1 t ht (x := s) (M.irrefl a)
  · let s : (protectedChain hM t).Point := ⟨b, (E.anchor_iff hM b t).mp ht⟩
    exact ((protectedChain hM t).to_member a s).mpr (h.2.2.1.2 t ht)

theorem forced_actual {a b : M.Domain} (h : (E.data hM).F a b) : M.lt a b := by
  obtain ⟨p, q, hp, hq, hdir⟩ := h
  rcases hp with hp | ⟨a', hp, ha⟩ <;> rcases hq with hq | ⟨b', hq, hb⟩
  · exact hM _ hdir a b hp hq
  · exact M.trans (hM _ hdir a b' hp hq) hb
  · exact M.trans ha (hM _ hdir a' b hp hq)
  · exact M.trans (M.trans ha (hM _ hdir a' b' hp hq)) hb

theorem separated_actual {a b : M.Domain} (h : (E.data hM).Separated a b) : M.lt a b := by
  classical
  obtain ⟨t, _, s, hsb, has⟩ := h
  change ¬ ¬ M.lt a s.1 at has
  exact M.trans (Classical.not_not.mp has) hsb

private theorem q_respects_forbidden {a b : M.Domain}
    (f : ∀ p q, M.color p = M.color a → M.color q = M.color b → ¬ M.lt p q)
    (h : (E.data hM).Q a b) : False := by
  obtain ⟨q, hq, hlt⟩ := h.1.1 (x := M.color b) (Or.inl rfl)
  exact f a q rfl hq hlt

/-- Extract a reconstruction certificate from a model of the protected
normal form and a linear extension of its order. -/
noncomputable def extract (entangled : ProtectedEntanglement J) :
    ProfileCertificate J M.Domain (Fin J.colors) (fun t => (protectedChain hM t).Point) where
  data := E.data hM
  inhabited := M.nonempty
  forcedSound := fun {a b} h => E.actual_Q hM (E.forced_actual hM (a := a) (b := b) h)
  check := by
    intro clause hc
    have hclause := hM clause hc
    cases clause with
    | b1 t =>
      refine ⟨fun a ha => (E.is_protected hM a).mpr ?_, hclause⟩
      change M.color a = t at ha
      exact ha.symm ▸ Or.inr hc
    | b2a t =>
      intro a b ha hb
      apply E.q_respects_forbidden hM
      intro p q hp hq hlt
      have hne : p ≠ q := fun heq => M.irrefl _ (heq ▸ hlt)
      exact (hclause p q (hp.trans ha) (hq.trans hb) hne).2.1 hlt
    | b2b t s =>
      refine ⟨fun a ha hb => (hclause a a ha hb).1 rfl, ?_⟩
      intro a b ha hb
      constructor
      · apply E.q_respects_forbidden hM
        intro p q hp hq
        exact (hclause p q (hp.trans ha) (hq.trans hb)).2.1
      · apply E.q_respects_forbidden hM
        intro p q hp hq
        exact (hclause q p (hq.trans ha) (hp.trans hb)).2.2
    | b3 t s => exact hc
    | b4 t s =>
      intro a b ha hb
      apply E.q_respects_forbidden hM
      exact fun p q hp hq => hclause p q (hp.trans ha) (hq.trans hb)
    | b5a t =>
      refine ⟨fun a ha => (E.is_protected hM a).mpr ?_, ?_⟩
      · change M.color a = t at ha
        exact ha.symm ▸ Or.inl hc
      · intro a b ha hb hn
        exact (hclause a b ha hb hn).elim (fun h => Or.inl (E.actual_Q hM h))
          (fun h => Or.inr (E.actual_Q hM h))
    | b5b t s =>
      intro a b ha hb
      have hp := (entangled t s hc).2.1
      change M.color a = t at ha
      exact ⟨Or.inl ((E.is_protected hM a).mpr (ha.symm ▸ hp)),
        (hclause a b ha hb).elim (fun h => Or.inl (E.actual_Q hM h))
          (fun h => Or.inr (E.actual_Q hM h))⟩
    | b6 t target =>
      intro a ha
      obtain ⟨b, hb, hl⟩ := hclause a ha
      exact ⟨b, hb, E.actual_Q hM hl⟩
    | b7 t target =>
      intro a ha
      obtain ⟨b, hb, hl⟩ := hclause a ha
      exact ⟨b, hb, E.actual_Q hM hl⟩
    | b8 t target =>
      intro a ha
      obtain ⟨b, hb, hn, h₁, h₂⟩ := hclause a ha
      refine ⟨b, hb, ?_⟩
      classical
      by_cases hp : (E.data hM).Protected a ∨ (E.data hM).Protected b
      · exact Or.inr ⟨hn, fun h => h₁ (E.Q_actual_of_protected hM hp h),
          fun h => h₂ (E.Q_actual_of_protected hM hp.symm h)⟩
      · exact Or.inl ⟨fun h => hp (Or.inl h), fun h => hp (Or.inr h),
          fun h => h₁ (E.forced_actual hM h), fun h => h₂ (E.forced_actual hM h),
          fun h => h₁ (E.separated_actual hM h), fun h => h₂ (E.separated_actual hM h)⟩
    | b9 allowed => exact hclause
    | b10 target => exact hclause

end LinearExtension

end FO2PO.NormalForm
