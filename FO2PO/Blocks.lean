import FO2PO.NormalForm

namespace FO2PO.NormalForm

namespace ColoredOrder

variable (M : ColoredOrder k)

def IncompStep (x y : M.Domain) : Prop :=
  M.color x = M.color y ∧ Incomparable M x y

inductive Block : M.Domain → M.Domain → Prop
  | refl (x) : Block x x
  | cons {x y z} : M.IncompStep x y → Block y z → Block x z

variable {M} {x y z : M.Domain}

theorem IncompStep.symm (h : M.IncompStep x y) : M.IncompStep y x :=
  ⟨h.1.symm, Ne.symm h.2.1, h.2.2.2, h.2.2.1⟩

theorem Block.trans (hxy : M.Block x y) (hyz : M.Block y z) : M.Block x z := by
  induction hxy with
  | refl => exact hyz
  | cons h _ ih => exact .cons h (ih hyz)

theorem Block.symm (hxy : M.Block x y) : M.Block y x := by
  induction hxy with
  | refl => exact .refl _
  | cons h _ ih => exact ih.trans (.cons h.symm (.refl _))

theorem Block.color_eq (hxy : M.Block x y) : M.color x = M.color y := by
  induction hxy with
  | refl => rfl
  | cons h _ ih => exact h.1.trans ih

theorem comparable_of_other_block (heq : M.color x = M.color y) (h : ¬ M.Block x y) :
    M.lt x y ∨ M.lt y x := by
  classical
  by_cases hxy : M.lt x y
  · exact Or.inl hxy
  by_cases hyx : M.lt y x
  · exact Or.inr hyx
  have hne : x ≠ y := fun e => h (e ▸ Block.refl x)
  exact False.elim (h (.cons ⟨heq, hne, hxy, hyx⟩ (.refl _)))

/-- If the whole block is comparable with an exterior point, its orientation
towards that point cannot change along an incomparability path. -/
theorem Block.uniform (hxy : M.Block x y)
    (total : ∀ p, M.Block x p → M.lt p z ∨ M.lt z p) :
    (M.lt x z ↔ M.lt y z) ∧ (M.lt z x ↔ M.lt z y) := by
  induction hxy with
  | refl => exact ⟨Iff.rfl, Iff.rfl⟩
  | @cons a b c hab hbc ih =>
    have ab : M.Block a b := .cons hab (.refl _)
    have ta := total a (.refl _)
    have tb := total b ab
    have rest := ih (fun p hbp => total p (ab.trans hbp))
    have forward : M.lt a z ↔ M.lt b z := by
      constructor
      · intro h
        exact tb.elim id (fun h' => (hab.2.2.1 (M.trans h h')).elim)
      · intro h
        exact ta.elim id (fun h' => (hab.2.2.2 (M.trans h h')).elim)
    have backward : M.lt z a ↔ M.lt z b := by
      constructor
      · intro h
        exact tb.elim (fun h' => (hab.2.2.2 (M.trans h' h)).elim) id
      · intro h
        exact ta.elim (fun h' => (hab.2.2.1 (M.trans h' h)).elim) id
    exact ⟨forward.trans rest.1, backward.trans rest.2⟩

theorem Block.uniform_same_color (hxy : M.Block x y)
    (heq : M.color x = M.color z) (hsep : ¬ M.Block x z) :
    (M.lt x z ↔ M.lt y z) ∧ (M.lt z x ↔ M.lt z y) :=
  hxy.uniform (fun _ hp =>
    comparable_of_other_block (hp.color_eq.symm.trans heq) (fun hz => hsep (hp.trans hz)))

theorem entangled_orientation (hxy : M.Block x y)
    (total : ∀ p, M.color p = M.color x → M.lt p z ∨ M.lt z p) :
    (M.lt x z ↔ M.lt y z) ∧ (M.lt z x ↔ M.lt z y) :=
  hxy.uniform (fun p h => total p h.color_eq.symm)

/-- An ordinary block is eligible for whole-block retention at either endpoint. -/
structure Pruning (M : ColoredOrder k) where
  ordinary : M.Domain → Prop
  invariant : ∀ {x y}, M.Block x y → (ordinary x ↔ ordinary y)

namespace Pruning

variable (S : Pruning M)

def Choice (x y : M.Domain) : Prop :=
  (S.ordinary x → M.Block x y) ∧ (¬ S.ordinary x → x = y)

theorem choice_self (x : M.Domain) : S.Choice x x :=
  ⟨fun _ => .refl _, fun _ => rfl⟩

def Retained (x y : M.Domain) : Prop :=
  M.lt x y ∧ (M.color x = M.color y ∨
    ∀ a b, S.Choice x a → S.Choice y b → M.lt a b)

theorem retained_of_same (h : M.lt x y) (hc : M.color x = M.color y) :
    S.Retained x y := ⟨h, Or.inl hc⟩

theorem retained_left (h : S.Retained x z) (hxy : M.Block x y)
    (ho : S.ordinary x) (hs : ¬ M.Block x z) : S.Retained y z := by
  rcases h with ⟨hlt, hc | hall⟩
  · exact S.retained_of_same ((hxy.uniform_same_color hc hs).1.mp hlt)
      (hxy.color_eq.symm.trans hc)
  · have hy := (S.invariant hxy).mp ho
    have transfer : ∀ a, S.Choice y a → S.Choice x a :=
      fun _ h => ⟨fun _ => hxy.trans (h.1 hy), fun hn => (hn ho).elim⟩
    exact ⟨hall y z (transfer y (S.choice_self y)) (S.choice_self z),
      Or.inr (fun a b ha hb => hall a b (transfer a ha) hb)⟩

theorem retained_right (h : S.Retained z x) (hxy : M.Block x y)
    (ho : S.ordinary x) (hs : ¬ M.Block x z) : S.Retained z y := by
  rcases h with ⟨hlt, hc | hall⟩
  · exact S.retained_of_same ((hxy.uniform_same_color hc.symm hs).2.mp hlt)
      (hc.trans hxy.color_eq)
  · have hy := (S.invariant hxy).mp ho
    have transfer : ∀ a, S.Choice y a → S.Choice x a :=
      fun _ h => ⟨fun _ => hxy.trans (h.1 hy), fun hn => (hn ho).elim⟩
    exact ⟨hall z y (S.choice_self z) (transfer y (S.choice_self y)),
      Or.inr (fun a b ha hb => hall a b ha (transfer b hb))⟩

inductive Closed : M.Domain → M.Domain → Prop
  | single {a b : M.Domain} : S.Retained a b → Closed a b
  | trans {a b c : M.Domain} : Closed a b → Closed b c → Closed a c

theorem closed_suborder (h : S.Closed x y) : M.lt x y := by
  induction h with
  | single h => exact h.1
  | trans _ _ ha hb => exact M.trans ha hb

theorem closed_left (h : S.Closed x z) (hxy : M.Block x y)
    (ho : S.ordinary x) (hs : ¬ M.Block x z) : S.Closed y z := by
  classical
  induction h generalizing y with
  | single h => exact .single (S.retained_left h hxy ho hs)
  | @trans a b c _ h₂ ih₁ ih₂ =>
    by_cases hab : M.Block a b
    · exact ih₂ (hab.symm.trans hxy) ((S.invariant hab).mp ho)
        (fun hbc => hs (hab.trans hbc))
    · exact .trans (ih₁ hxy ho hab) h₂

theorem closed_right (h : S.Closed z x) (hxy : M.Block x y)
    (ho : S.ordinary x) (hs : ¬ M.Block x z) : S.Closed z y := by
  classical
  induction h generalizing y with
  | single h => exact .single (S.retained_right h hxy ho hs)
  | @trans a b c h₁ h₂ ih₁ ih₂ =>
    by_cases hcb : M.Block c b
    · exact ih₁ (hcb.symm.trans hxy) ((S.invariant hcb).mp ho)
        (fun hba => hs (hcb.trans hba))
    · exact .trans h₁ (ih₂ hxy ho hcb)

private theorem lessOfLeftWeak {a b c : M.Domain} (h : a = b ∨ M.lt a b)
    (h' : M.lt b c) : M.lt a c :=
  h.elim (fun heq => heq ▸ h') (fun hlt => M.trans hlt h')

private theorem lessOfRightWeak {a b c : M.Domain} (h : M.lt a b)
    (h' : b = c ∨ M.lt b c) : M.lt a c :=
  h'.elim (fun heq => heq ▸ h) (M.trans h)

theorem upper_shift
    (later : ∀ a, S.ordinary a → ∃ b, M.color a = M.color b ∧ ¬ M.Block a b ∧ M.lt a b)
    (a : M.Domain) :
    ∃ b, M.color a = M.color b ∧
      (∀ a', S.Choice a a' → a' = b ∨ M.lt a' b) ∧
      (∀ b', S.Choice b b' → a = b' ∨ M.lt a b') := by
  classical
  by_cases ho : S.ordinary a
  · obtain ⟨b, hc, hs, hl⟩ := later a ho
    refine ⟨b, hc, (fun a' ha => Or.inr (((ha.1 ho).uniform_same_color hc hs).1.mp hl)), ?_⟩
    intro b' hb
    by_cases hob : S.ordinary b
    · exact Or.inr (((hb.1 hob).uniform_same_color hc.symm (fun h => hs h.symm)).2.mp hl)
    · exact Or.inr ((hb.2 hob) ▸ hl)
  · exact ⟨a, rfl, (fun _ h => Or.inl (h.2 ho).symm), fun _ h => Or.inl (h.2 ho)⟩

theorem lower_shift
    (earlier : ∀ a, S.ordinary a → ∃ b, M.color a = M.color b ∧ ¬ M.Block a b ∧ M.lt b a)
    (a : M.Domain) :
    ∃ b, M.color a = M.color b ∧
      (∀ a', S.Choice a a' → b = a' ∨ M.lt b a') ∧
      (∀ b', S.Choice b b' → b' = a ∨ M.lt b' a) := by
  classical
  by_cases ho : S.ordinary a
  · obtain ⟨b, hc, hs, hl⟩ := earlier a ho
    refine ⟨b, hc, (fun a' ha => Or.inr (((ha.1 ho).uniform_same_color hc hs).2.mp hl)), ?_⟩
    intro b' hb
    by_cases hob : S.ordinary b
    · exact Or.inr (((hb.1 hob).uniform_same_color hc.symm (fun h => hs h.symm)).1.mp hl)
    · exact Or.inr ((hb.2 hob) ▸ hl)
  · exact ⟨a, rfl, (fun _ h => Or.inl (h.2 ho)), fun _ h => Or.inl (h.2 ho).symm⟩

theorem preserves_upper
    (later : ∀ a, S.ordinary a → ∃ b, M.color a = M.color b ∧ ¬ M.Block a b ∧ M.lt a b)
    (x : M.Domain) (target : Fin k → Prop)
    (witness : ∀ a, M.color a = M.color x → ∃ b, target (M.color b) ∧ M.lt a b) :
    ∃ b, target (M.color b) ∧ S.Closed x b := by
  obtain ⟨a, hx, hsrc, _⟩ := S.upper_shift later x
  obtain ⟨b, hb, hl⟩ := witness a hx.symm
  obtain ⟨c, hc, _, htgt⟩ := S.upper_shift later b
  have hall (x' c' : M.Domain) (hx' : S.Choice x x') (hc' : S.Choice c c') : M.lt x' c' :=
    lessOfRightWeak (lessOfLeftWeak (hsrc x' hx') hl) (htgt c' hc')
  exact ⟨c, hc ▸ hb, .single ⟨hall x c (S.choice_self x) (S.choice_self c), Or.inr hall⟩⟩

theorem preserves_lower
    (earlier : ∀ a, S.ordinary a → ∃ b, M.color a = M.color b ∧ ¬ M.Block a b ∧ M.lt b a)
    (x : M.Domain) (target : Fin k → Prop)
    (witness : ∀ a, M.color a = M.color x → ∃ b, target (M.color b) ∧ M.lt b a) :
    ∃ b, target (M.color b) ∧ S.Closed b x := by
  obtain ⟨a, hx, hsrc, _⟩ := S.lower_shift earlier x
  obtain ⟨b, hb, hl⟩ := witness a hx.symm
  obtain ⟨c, hc, _, htgt⟩ := S.lower_shift earlier b
  have hall (c' x' : M.Domain) (hc' : S.Choice c c') (hx' : S.Choice x x') : M.lt c' x' :=
    lessOfRightWeak (lessOfLeftWeak (htgt c' hc') hl) (hsrc x' hx')
  exact ⟨c, hc ▸ hb, .single ⟨hall c x (S.choice_self c) (S.choice_self x), Or.inr hall⟩⟩

/-- Pruning followed by transitive closure preserves every original
incomparability witness. -/
theorem closed_incomparable (h : Incomparable M x y) :
    x ≠ y ∧ ¬ S.Closed x y ∧ ¬ S.Closed y x :=
  ⟨h.1, fun h' => h.2.1 (S.closed_suborder h'), fun h' => h.2.2 (S.closed_suborder h')⟩

end Pruning
end ColoredOrder

end FO2PO.NormalForm
