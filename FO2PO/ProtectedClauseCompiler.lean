import FO2PO.BinaryElim
import FO2PO.BlockCompression
import FO2PO.ProtectedTargetPlan

namespace FO2PO.ProtectedClauseCompiler

open NormalForm MixedProtectedWitnesses

/-- Use the descriptors of the greatest free domain computed by pruning. -/
def survivingOrbits {s r m c : Nat} (J : NormalForm.Input)
    (axes : Fin m → ProtectedCutPlan.Axis s r c)
    (allowed : CutOrbits.FreeOrbit J.colors m c → Bool)
    (T : MixedOrbitPruning.Tests J.colors m c) : List (CutOrbits.FreeOrbit J.colors m c) :=
  (MixedOrbitPruning.table J axes allowed T).greatest.map
    (MixedOrbitPruning.descriptor axes allowed)

theorem realizes_surviving_iff {s r m c : Nat} {J : NormalForm.Input}
    {axes : Fin m → ProtectedCutPlan.Axis s r c} {q : TreeQueries.Node → Fin s}
    (I : MixedFreeOrbits.Interpretation axes q) (pc : Fin c → TreeQueries.Node)
    (allowed : CutOrbits.FreeOrbit J.colors m c → Bool)
    (T : MixedOrbitPruning.Tests J.colors m c)
    (x : MixedFreeOrbits.Profile J.colors axes q) :
    (∃ o ∈ survivingOrbits J axes allowed T, MixedFreeOrbits.Realizes I pc x o) ↔
      ∃ y : MixedOrbitPruning.Domain I pc allowed, y.val = x ∧
        MixedOrbitPruning.index y ∈ (MixedOrbitPruning.table J axes allowed T).greatest := by
  constructor
  · rintro ⟨o, ho, hx⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
    let y : MixedOrbitPruning.Domain I pc allowed := ⟨x, a, hx⟩
    have same := MixedFreeOrbits.profile_unique I pc (MixedOrbitPruning.index_realizes y) hx
    have nodup : (MixedOrbitPruning.entries axes allowed).Nodup :=
      (List.filter_sublist ..).nodup (MixedFreeOrbits.enumerate_nodup axes)
    have index_eq : MixedOrbitPruning.index y = a :=
      Fin.ext (nodup.eq_of_getElem_eq (MixedOrbitPruning.index y).isLt a.isLt same)
    exact ⟨y, rfl, index_eq ▸ ha⟩
  · rintro ⟨y, rfl, hy⟩
    exact ⟨_, List.mem_map.mpr ⟨_, hy, rfl⟩, MixedOrbitPruning.index_realizes y⟩

/-- B6 and B7 use the direction from the protected source. A free B8 target
    has a cut gap at the source point on its protected chain. -/
def FreeWitness {s r m c k : Nat} {axes : Fin m → ProtectedCutPlan.Axis s r c}
    {q : TreeQueries.Node → Fin s} (F : Family k axes q) (i : Fin m)
    (p : Point axes q i) (cl : Clause k) (x : MixedFreeOrbits.Profile k axes q) : Prop :=
  match cl with
  | .b6 _ targets => x.color ∈ targets ∧ Comparison false i x (F.profile i p)
  | .b7 _ targets => x.color ∈ targets ∧ Comparison true i x (F.profile i p)
  | .b8 _ targets => x.color ∈ targets ∧ ¬ (x.lo i).val p ∧ (x.hi i).val p
  | _ => False

/-- Search the surviving free orbits for a target. The comparison arguments
    are indexed by the direction from the protected source. -/
def freeAnswer {k m c : Nat} (live : List (CutOrbits.FreeOrbit k m c))
    (compare : Bool → CutOrbits.FreeOrbit k m c → Bool)
    (gap : CutOrbits.FreeOrbit k m c → Bool) (cl : Clause k) : Bool :=
  live.any fun o =>
    match cl with
    | .b6 _ targets => targets.contains o.color && compare true o
    | .b7 _ targets => targets.contains o.color && compare false o
    | .b8 _ targets => targets.contains o.color && gap o
    | _ => false

/-- Combine the protected-target query with the search of surviving free orbits. -/
def witnessGuard {k m c : Nat} (live : List (CutOrbits.FreeOrbit k m c))
    (compare : Bool → CutOrbits.FreeOrbit k m c → Bool)
    (gap : CutOrbits.FreeOrbit k m c → Bool) (protectedAnswer : Bool)
    (source : Fin k) (cl : Clause k) : Bool :=
  !MixedOrbitPruning.requires source cl || (protectedAnswer || freeAnswer live compare gap cl)

theorem freeAnswer_iff {s r m c k : Nat} {axes : Fin m → ProtectedCutPlan.Axis s r c}
    {q : TreeQueries.Node → Fin s} (I : MixedFreeOrbits.Interpretation axes q)
    (pc : Fin c → TreeQueries.Node) (F : Family k axes q) (i : Fin m) (p : Point axes q i)
    (live : List (CutOrbits.FreeOrbit k m c))
    (compare : Bool → CutOrbits.FreeOrbit k m c → Bool)
    (gap : CutOrbits.FreeOrbit k m c → Bool)
    (compare_ok : ∀ upper o, o ∈ live → (compare upper o = true ↔
      ∃ x, MixedFreeOrbits.Realizes I pc x o ∧ Comparison (!upper) i x (F.profile i p)))
    (gap_ok : ∀ o, o ∈ live → (gap o = true ↔
      ∃ x, MixedFreeOrbits.Realizes I pc x o ∧ ¬ (x.lo i).val p ∧ (x.hi i).val p))
    (cl : Clause k) :
    freeAnswer live compare gap cl = true ↔
      ∃ o ∈ live, ∃ x, MixedFreeOrbits.Realizes I pc x o ∧ FreeWitness F i p cl x := by
  rw [freeAnswer, List.any_eq_true]
  have transfer (targets : List (Fin k)) (test : CutOrbits.FreeOrbit k m c → Bool)
      (P : MixedFreeOrbits.Profile k axes q → Prop)
      (test_ok : ∀ o, o ∈ live → (test o = true ↔ ∃ x, MixedFreeOrbits.Realizes I pc x o ∧ P x)) :
      (∃ o ∈ live, (targets.contains o.color && test o) = true) ↔
        ∃ o ∈ live, ∃ x, MixedFreeOrbits.Realizes I pc x o ∧ x.color ∈ targets ∧ P x := by
    constructor
    · rintro ⟨o, ho, h⟩
      obtain ⟨hc, ht⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨x, hx, hp⟩ := (test_ok o ho).mp ht
      exact ⟨o, ho, x, hx, hx.color ▸ List.contains_iff_mem.mp hc, hp⟩
    · rintro ⟨o, ho, x, hx, hc, hp⟩
      exact ⟨o, ho, (Bool.and_eq_true _ _).mpr
        ⟨List.contains_iff_mem.mpr (hx.color ▸ hc), (test_ok o ho).mpr ⟨x, hx, hp⟩⟩⟩
  cases cl with
  | b6 _ targets => exact transfer targets (compare true) _ (compare_ok true)
  | b7 _ targets => exact transfer targets (compare false) _ (compare_ok false)
  | b8 _ targets => exact transfer targets gap _ gap_ok
  | _ => simp [FreeWitness]

theorem prunedFreeAnswer_iff {s r m c : Nat} {J : NormalForm.Input}
    {axes : Fin m → ProtectedCutPlan.Axis s r c} {q : TreeQueries.Node → Fin s}
    (I : MixedFreeOrbits.Interpretation axes q) (pc : Fin c → TreeQueries.Node)
    (allowed : CutOrbits.FreeOrbit J.colors m c → Bool)
    (T : MixedOrbitPruning.Tests J.colors m c)
    (F : Family J.colors axes q) (i : Fin m) (p : Point axes q i)
    (compare : Bool → CutOrbits.FreeOrbit J.colors m c → Bool)
    (gap : CutOrbits.FreeOrbit J.colors m c → Bool)
    (compare_ok : ∀ upper o, o ∈ survivingOrbits J axes allowed T → (compare upper o = true ↔
      ∃ x, MixedFreeOrbits.Realizes I pc x o ∧ Comparison (!upper) i x (F.profile i p)))
    (gap_ok : ∀ o, o ∈ survivingOrbits J axes allowed T → (gap o = true ↔
      ∃ x, MixedFreeOrbits.Realizes I pc x o ∧ ¬ (x.lo i).val p ∧ (x.hi i).val p))
    (cl : Clause J.colors) :
    freeAnswer (survivingOrbits J axes allowed T) compare gap cl = true ↔
      ∃ y : MixedOrbitPruning.Domain I pc allowed,
        MixedOrbitPruning.index y ∈ (MixedOrbitPruning.table J axes allowed T).greatest ∧
        FreeWitness F i p cl y.val := by
  rw [freeAnswer_iff I pc F i p _ compare gap compare_ok gap_ok]
  constructor
  · rintro ⟨o, ho, x, hx, hw⟩
    obtain ⟨y, rfl, hy⟩ := (realizes_surviving_iff I pc allowed T x).mp ⟨o, ho, hx⟩
    exact ⟨y, hy, hw⟩
  · rintro ⟨y, hy, hw⟩
    obtain ⟨o, ho, hx⟩ := (realizes_surviving_iff I pc allowed T y.val).mpr ⟨y, rfl, hy⟩
    exact ⟨o, ho, y.val, hx, hw⟩

theorem witnessGuard_iff {k m c : Nat} (live : List (CutOrbits.FreeOrbit k m c))
    (compare : Bool → CutOrbits.FreeOrbit k m c → Bool)
    (gap : CutOrbits.FreeOrbit k m c → Bool) (protectedAnswer : Bool)
    (source : Fin k) (cl : Clause k) {hasProtected hasFree : Prop}
    (protected_ok : protectedAnswer = true ↔ hasProtected)
    (free_ok : freeAnswer live compare gap cl = true ↔ hasFree) :
    witnessGuard live compare gap protectedAnswer source cl = true ↔
      (MixedOrbitPruning.requires source cl = true → hasProtected ∨ hasFree) := by
  cases h : MixedOrbitPruning.requires source cl <;>
    simp [witnessGuard, h, protected_ok, free_ok]

theorem freeComparison_iff {s r m c k : Nat} {axes : Fin m → ProtectedCutPlan.Axis s r c}
    {q : TreeQueries.Node → Fin s} (F : Family k axes q) (forced : Fin k → Fin k → Prop)
    (i : Fin m) (p : Point axes q i) (x : MixedFreeOrbits.Profile k axes q) (upper : Bool) :
    Comparison (!upper) i x (F.profile i p) ↔
      if upper then (F.data forced).Q (.inr ⟨i, p⟩) (.inl x)
      else (F.data forced).Q (.inl x) (.inr ⟨i, p⟩) := by
  cases upper
  · change _ ↔ (F.data forced).Q (.inl x) (.inr ⟨i, p⟩)
    exact comparison_iff_Q F forced x i p true
  · change _ ↔ (F.data forced).Q (.inr ⟨i, p⟩) (.inl x)
    exact comparison_iff_Q F forced x i p false

theorem freeGap_sound {s r m c k : Nat} {axes : Fin m → ProtectedCutPlan.Axis s r c}
    {q : TreeQueries.Node → Fin s} (F : Family k axes q) (forced : Fin k → Fin k → Prop)
    (i : Fin m) (p : Point axes q i) (x : MixedFreeOrbits.Profile k axes q)
    (gap : ¬ (x.lo i).val p ∧ (x.hi i).val p) :
    (Sum.inr ⟨i, p⟩ : Vertex k axes q) ≠ Sum.inl x ∧
      ¬ (F.data forced).Q (.inr ⟨i, p⟩) (.inl x) ∧
      ¬ (F.data forced).Q (.inl x) (.inr ⟨i, p⟩) := by
  obtain ⟨hne, hqp, hpq⟩ := gap_excludes_Q F forced x i p gap
  exact ⟨Ne.symm hne, hpq, hqp⟩

/-- In the model used for extraction, B8 is witnessed by this gap whenever
    exactly the source is protected. -/
theorem extractedFreeGap_iff {J : NormalForm.Input} {M : ColoredOrder J.colors}
    (hM : Models J M) {p x : M.Domain}
    (hp : chainSpecified J (M.color p)) (hx : ¬ chainSpecified J (M.color x)) :
    let S := LinearExtension.protectedChain hM (M.color p)
    let a : S.Point := ⟨p, hp, rfl⟩
    Incomparable M p x ↔ ¬ S.lo x a ∧ S.hi x a := by
  have hne : p ≠ x := fun h => hx (h ▸ hp)
  change (p ≠ x ∧ ¬ M.lt p x ∧ ¬ M.lt x p) ↔ (¬ M.lt p x ∧ ¬ M.lt x p)
  exact ⟨And.right, And.intro hne⟩

/-- Global clauses inspect the colors that occur in the entire domain,
    including both protected points and surviving free orbits. -/
def colorAnswer {k : Nat} (present : Fin k → Bool) (cl : Clause k) : Bool :=
  match cl with
  | .b9 allowed => (List.finRange k).all fun t => !present t || allowed.contains t
  | .b10 targets => targets.any present
  | _ => true

theorem colorAnswer_iff {D : Type u} {k : Nat} (color : D → Fin k)
    (present : Fin k → Bool) (present_ok : ∀ t, present t = true ↔ ∃ x, color x = t)
    (cl : Clause k) :
    colorAnswer present cl = true ↔
      match cl with
      | .b9 allowed => ∀ x, color x ∈ allowed
      | .b10 targets => ∃ x, color x ∈ targets
      | _ => True := by
  cases cl with
  | b9 allowed =>
    simp only [colorAnswer, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem]
    constructor
    · intro h x
      have hx := (present_ok (color x)).mpr ⟨x, rfl⟩
      simpa [hx] using h (color x)
    · intro h t
      cases ht : present t with
      | false => exact Or.inl rfl
      | true =>
        obtain ⟨x, rfl⟩ := (present_ok t).mp ht
        exact Or.inr (h x)
  | b10 targets =>
    simp only [colorAnswer, List.any_eq_true, present_ok]
    constructor
    · rintro ⟨t, ht, x, rfl⟩
      exact ⟨x, ht⟩
    · rintro ⟨x, hx⟩
      exact ⟨color x, hx, x, rfl⟩
  | _ => simp [colorAnswer]

/-- The actual finite prefix of the decision procedure, from the original
    signature and sentence to inputs with protected entanglement. -/
def protectedBranches (input : Decision.Input) : List Decision.ProtectedInput :=
  (BinaryElim.normalize.branches input).flatMap BlockCompression.reduction.branches

theorem protectedBranches_correct (input : Decision.Input) :
    Decision.Sat input ↔ ∃ J ∈ protectedBranches input, Decision.ProtectedSat J := by
  rw [BinaryElim.normalize.correct input]
  constructor
  · rintro ⟨I, hI, hSat⟩
    obtain ⟨J, hJ, hSat⟩ := (BlockCompression.reduction.correct I).mp hSat
    exact ⟨J, List.mem_flatMap.mpr ⟨I, hI, hJ⟩, hSat⟩
  · rintro ⟨J, hJ, hSat⟩
    obtain ⟨I, hI, hJ⟩ := List.mem_flatMap.mp hJ
    exact ⟨I, hI, (BlockCompression.reduction.correct I).mpr ⟨J, hJ, hSat⟩⟩

end FO2PO.ProtectedClauseCompiler
