import Std

namespace FO2PO.Targets

universe u

variable {X : Type u}

/-- If each of finitely many upward requirements can be met in one chain,
one chain point meets all of them. The chain can be infinite and need not
have a greatest element. -/
theorem common_target (P : X → Prop) (order : X → X → Prop)
    (total : ∀ {a b}, P a → P b → order a b ∨ order b a)
    (nonempty : ∃ a, P a)
    (checks : List (X → Prop))
    (monotone : ∀ c ∈ checks, ∀ {a b}, P a → P b → order a b → c a → c b)
    (individual : ∀ c ∈ checks, ∃ a, P a ∧ c a) :
    ∃ a, P a ∧ ∀ c ∈ checks, c a := by
  induction checks with
  | nil =>
    obtain ⟨a, ha⟩ := nonempty
    exact ⟨a, ha, by simp⟩
  | cons first rest ih =>
    have tailMono : ∀ c ∈ rest, ∀ {a b}, P a → P b → order a b → c a → c b :=
      fun c h _ _ ha hb ho hc => monotone c (List.mem_cons_of_mem _ h) ha hb ho hc
    have tailIndividual : ∀ c ∈ rest, ∃ a, P a ∧ c a :=
      fun c h => individual c (List.mem_cons_of_mem _ h)
    obtain ⟨a, ha, hcheck⟩ := ih tailMono tailIndividual
    obtain ⟨b, hb, hfirst⟩ := individual first (by simp)
    rcases total ha hb with ho | ho
    · refine ⟨b, hb, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hfirst
      · exact tailMono c hc ha hb ho (hcheck c hc)
    · refine ⟨a, ha, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact monotone c hc hb ha ho hfirst
      · exact hcheck c hc

/-- Common lower targets follow from the same chain argument in the reverse
order. -/
theorem common_lower_target (P : X → Prop) (order : X → X → Prop)
    (total : ∀ {a b}, P a → P b → order a b ∨ order b a)
    (nonempty : ∃ a, P a)
    (checks : List (X → Prop))
    (downward : ∀ c ∈ checks, ∀ {a b}, P a → P b → order a b → c b → c a)
    (individual : ∀ c ∈ checks, ∃ a, P a ∧ c a) :
    ∃ a, P a ∧ ∀ c ∈ checks, c a :=
  common_target P (fun a b => order b a) (fun {_ _} ha hb => (total ha hb).symm)
    nonempty checks (fun c hc {_ _} ha hb h hc' => downward c hc hb ha h hc') individual

end FO2PO.Targets
