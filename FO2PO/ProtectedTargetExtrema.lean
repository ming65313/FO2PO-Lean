import FO2PO.MixedProtectedWitnesses

/-! Turn verified tree summaries into exact bounds for protected targets. -/
namespace FO2PO.ProtectedTargetExtrema

open ModelPrep OrbitPairs TreeQueries TreeQueryCompiler ProtectedCutPlan MixedFreeOrbits
open MixedProtectedBounds MixedProtectedWitnesses
open Reconstruction (Included)
open FreeOrbitBounds (ExactBound)

variable {s r m c : Nat} {axes : Fin m → Axis s r c} {q : Node → Fin s}

/-- Union and intersection give exact bounds of actual initial segments. -/
theorem exactCut {X : Type} {L : NamedCutPlan.Labels s c} {P : X → Prop}
    (f : X → Cut L q) (upper : Bool) (b : Summary (Cut L q))
    (members : ∀ t, b.bound.val t ↔
      if upper then ∃ p, P p ∧ (f p).val t else ∀ p, P p → (f p).val t)
    (attained : b.attained = true ↔ ∃ p, P p ∧ f p = b.bound) :
    ExactBound (direction upper (cutOrder L q)) (image P f) b := by
  refine ⟨?_, ?_, attained⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [direction_le]
    cases upper
    · exact cutOrder_le_iff.mpr fun {t} ht => (members t).mp ht p hp
    · exact cutOrder_le_iff.mpr fun {t} ht => (members t).mpr ⟨p, hp, ht⟩
  · intro y h
    rw [direction_le]
    cases upper
    · apply cutOrder_le_iff.mpr
      intro t ht
      apply (members t).mpr
      intro p hp
      exact (cutOrder_le_iff.mp ((direction_le false _ _).mp (h (f p) ⟨p, hp, rfl⟩))) ht
    · apply cutOrder_le_iff.mpr
      intro t ht
      obtain ⟨p, hp, ht⟩ := (members t).mp ht
      exact (cutOrder_le_iff.mp (h (f p) ⟨p, hp, rfl⟩)) ht


/-- Every family of cut coordinates has bounds in the actual initial-segment
order. The construction also applies to empty and singleton axes. -/
theorem existsCut {X : Type} {L : NamedCutPlan.Labels s c} (P : X → Prop)
    (f : X → Cut L q) (upper : Bool) :
    ∃ b, ExactBound (direction upper (cutOrder L q)) (image P f) b := by
  classical
  let C : Cut L q :=
    ⟨(fun u => if upper then ∃ p, P p ∧ (f p).val u else ∀ p, P p → (f p).val u), by
      intro u v huv hv
      cases upper
      · exact fun p hp => (f p).property huv (hv p hp)
      · obtain ⟨p, hp, hv⟩ := hv
        exact ⟨p, hp, (f p).property huv hv⟩⟩
  exact ⟨⟨C, decide (image P f C)⟩, exactCut f upper _ (fun _ => Iff.rfl) decide_eq_true_iff⟩

/-- A verified cut-extremum constraint supplies the named bound for the
actual marked chain. The mask and code hypotheses identify its source class
and the requested profile coordinate. -/
theorem cutFromConstraint {V : Node → Fin r → Node} (I : Interpretation axes q)
    (D : Constraint s r m c) {i : Fin m} {P : Point axes q i → Prop}
    (f : Point axes q i → Cut (axes D.axis).labels q)
    (upper attained : Bool) (check : D.check = .extremum upper attained)
    (H : D.Holds axes q V)
    (mask : ∀ u, D.sources (q u) = true ↔ ∃ p, P p ∧ p.val = u)
    (code : ∀ p, P p → ∀ t,
      (f p).val t ↔ ProtectedCutQueries.cut (D.code axes) q V p.val t.val) :
    ExactBound (direction upper (cutOrder (axes D.axis).labels q)) (image P f)
      ⟨I.namedCut D.axis D.name, attained⟩ := by
  let K := D.code axes
  have HC : ProtectedCutQueries.namedCut K q =
      CutExtremumQueries.familyCut K D.sources upper q V ∧
      (attained = true ↔ ∃ u, D.sources (q u) = true ∧
        ProtectedCutQueries.cut K q V u = ProtectedCutQueries.namedCut K q) := by
    simpa only [Constraint.Holds, check] using H
  have named (t : Point axes q D.axis) :
      (I.namedCut D.axis D.name).val t ↔ ProtectedCutQueries.namedCut K q t.val := by
    change NamedCutPlan.inside (axes D.axis).labels q D.name t.val ↔ _
    simp only [NamedCutPlan.inside, NamedCutPlan.insideB, ProtectedCutQueries.namedCut,
      K, Constraint.code, Bool.and_eq_true]
  have same (p : Point axes q i) (hp : P p) :
      ProtectedCutQueries.cut K q V p.val = ProtectedCutQueries.namedCut K q ↔
      f p = I.namedCut D.axis D.name := by
    constructor
    · intro e
      apply Subtype.ext
      funext t
      exact propext ((code p hp t).trans ((Iff.of_eq (congrFun e t.val)).trans (named t).symm))
    · intro e
      funext t
      apply propext
      by_cases ht : (axes D.axis).labels.chain (q t) = true
      · let a : Point axes q D.axis := ⟨t, ht⟩
        exact (code p hp a).symm.trans ((Iff.of_eq (congrArg (fun z : Cut (axes D.axis).labels q => z.val a) e)).trans (named a))
      · simp [ProtectedCutQueries.cut, ProtectedCutQueries.namedCut, K, Constraint.code, ht]
  apply exactCut f upper
  · intro t
    have he : (I.namedCut D.axis D.name).val t ↔
        CutExtremumQueries.familyCut K D.sources upper q V t.val := (named t).trans (Iff.of_eq (congrFun HC.1 t.val))
    rw [he]
    change ((axes D.axis).labels.chain (q t.val) = true ∧
      (if upper then ∃ x, D.sources (q x) = true ∧ ProtectedCutQueries.cut K q V x t.val
        else ∀ x, D.sources (q x) = true → ProtectedCutQueries.cut K q V x t.val)) ↔ _
    simp only [t.property, true_and]
    cases upper
    · constructor
      · intro hall p hp
        exact (code p hp t).mpr (hall p.val ((mask _).mpr ⟨p, hp, rfl⟩))
      · intro hall u hu
        obtain ⟨p, hp, rfl⟩ := (mask _).mp hu
        exact (code p hp t).mp (hall p hp)
    · constructor
      · rintro ⟨u, hu, hr⟩
        obtain ⟨p, hp, rfl⟩ := (mask _).mp hu
        exact ⟨p, hp, (code p hp t).mpr hr⟩
      · rintro ⟨p, hp, hr⟩
        exact ⟨p.val, (mask _).mpr ⟨p, hp, rfl⟩, (code p hp t).mp hr⟩
  · rw [HC.2]
    constructor
    · rintro ⟨u, hu, e⟩
      obtain ⟨p, hp, rfl⟩ := (mask _).mp hu
      exact ⟨p, hp, (same p hp).mp e⟩
    · rintro ⟨p, hp, e⟩
      exact ⟨p.val, (mask _).mpr ⟨p, hp, rfl⟩, (same p hp).mpr e⟩

/-- In a nonempty class the sentinel does not change its extremum. The
register value at a node outside the class need not be the node itself. -/
theorem precedenceFromQuery {X : Type} {P : X → Prop} (value : X → Node)
    {a : Nat} {qs : Fin a → Query s r} {V : Node → Fin r → Node} (e : Fin a)
    (run : LocalRun (qs e) q V) (breaks : Breaks (qs e) q)
    (extrema : TreeExtrema.Exact (layout qs) V) (whole : (qs e).scope = .whole)
    (upper : Bool) (orientation : (qs e).lower = !upper)
    (present : ∃ u, (qs e).mask (q u) = true)
    (view : ∀ x, (∃ t, (qs e).mask (q t) = true ∧ V t (qs e).value = x) ↔ image P value x) :
    ExactBound (direction upper treeAxisOrder) (image P value)
      ⟨V [] (qs e).result, (qs e).resultHit (q [])⟩ := by
  have H := result_summary e run breaks extrema []
  simp only [whole, Scope.contains, and_true] at H
  change ExactBound (orientedOrder (!upper) treeAxisOrder) _ _
  rw [← orientation]
  refine ⟨?_, ?_, H.hit.trans (view _)⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := (view x).mpr hx
    exact H.sup.2.1 t ht
  · intro x hx
    obtain ⟨u, hu⟩ := present
    have bound t ht := hx _ ((view _).mp ⟨t, ht, rfl⟩)
    exact H.sup.2.2 x (direction_trans_le (sentinel_le_value run u) (bound u hu)) bound

end FO2PO.ProtectedTargetExtrema
